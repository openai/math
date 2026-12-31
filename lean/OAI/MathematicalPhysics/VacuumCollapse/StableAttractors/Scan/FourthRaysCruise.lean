module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysOptics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBootstrap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysGap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Scanning a ray

Work over a region for which we have a `Sound` atmosphere, on a trajectory segment
(possibly backward) satisfying `Cruise` (an approximate-ray condition invariant
under frequency scaling). Show it is read by the coarse scanner: `Cruise.scan`.
1. Quiet segments. After the covector correction, the equations are close to station.
   Control frequency size via the corrected covector itself (by Gronwall), then
   compare to the station ray (`Quiet.shadow`).
2. Through a waist. Corrected-covector evolution along the ruling. If the ray stays
   in the fan, this gives conservation of the label, so we have a `Turn`.
3. If not, all motion through the waist is small (bootstrap by testing against
   a covector outside the fan; the ray can't follow the fan guide).
4. Stitch coarse steps. First cut into short windows (subpower length) so all
   bursts (where the waist force can't be ignored) are at one lens; then cut each
   into two quiet portions and a core through the waist.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open scoped Accelerate FastAdditive

open StableAttractors.Extensions Scan.Extensions
open scoped Dominance EvRW Price VDom

open Ep Kit Atmosphere
open Set
open Real (exp log)

local notation "u1" => (1 : ℋ ℝ)

/-! ## Short interval estimates -/

def Mid (a b t : ℋ ℝ) : Prop := Ev (t ∈ uIcc a b)

variable {a b s t u : ℋ ℝ}

namespace Mid

lemma left : Mid a b a := Ev.all left_mem_uIcc
lemma right : Mid a b b := Ev.all right_mem_uIcc

lemma sub (hs : Mid a b s) (ht : Mid a b t) (hu : Mid s t u) : Mid a b u := by
  evt [hs, ht, hu]
  exact uIcc_subset_uIcc hs ht hu

lemma mem (ht : Mid a b t) : Ev (min a b ≤ t ∧ t ≤ max a b) := ht

end Mid

/-- Partition about one burst, if all bursts are clustered. Each resulting interval
is either quiet or short. -/
lemma sandwich (P : (ℋ ℝ) → (ℋ ℝ) → Prop) (loud : (ℋ ℝ) → Prop)
    {r : ℋ ℝ} (hr : Ev (0 ≤ r)) (le : Ev (a ≤ b))
    (cluster : ∀ {s t : ℋ ℝ}, Mid a b s → Mid a b t → loud s → loud t → Ev (|s - t| < r))
    (trans : ∀ {s t u : ℋ ℝ}, P s t → P t u → P s u)
    (step : ∀ {s t : ℋ ℝ}, Mid a b s → Mid a b t → Ev (s ≤ t) →
      (∀ {u : ℋ ℝ}, Mid s t u → loud u → Ev (t - s ≤ 2 * r)) → P s t) :
    P a b := by
  by_cases seen : ∃ t : ℋ ℝ, Mid a b t ∧ loud t
  swap
  · exact step .left .right le (fun m y => (seen ⟨_, m, y⟩).elim)
  obtain ⟨t, h, y⟩ := seen
  let i : ℋ ℝ := max a (t - r)
  let j : ℋ ℝ := min b (t + r)
  have win : Ev (a ≤ i ∧ i ≤ j ∧ j ≤ b) := by unfold i j; vdom [le, h.mem, hr]
  have hi : Mid a b i := win.mono fun h => Icc_subset_uIcc (by price only [h])
  have hj : Mid a b j := win.mono fun h => Icc_subset_uIcc (by price only [h])
  have core : Ev (j - i ≤ 2 * r) := by unfold i j; vdom []
  refine trans (step .left hi (win.mono fun w => w.1) ?_)
    (trans (step hi hj (win.mono fun w => w.2.1) (fun _ _ => core))
      (step hj .right (win.mono fun w => w.2.2) ?_))
  · intro u m loud'
    have near := cluster h (Mid.left.sub hi m) y loud'
    vdom [near, m.mem, show Ev (i = max a (t - r)) from .all rfl]
  · intro u m loud'
    have near := cluster h (hj.sub .right m) y loud'
    vdom [near, m.mem, show Ev (j = min b (t + r)) from .all rfl]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Mobile (a b : ℋ ℝ) (f : ℋ (ℝ → E)) : Prop :=
  ∀ ⦃t : ℋ ℝ⦄, Mid a b t → Ev (DifferentiableAt ℝ f t)

namespace Mobile
variable {f : ℋ (ℝ → E)}

lemma ev (df : Mobile a b f) : Ev (∀ t ∈ uIcc a b, DifferentiableAt ℝ f t) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  exact @df

lemma on (df : Mobile a b f) : Ev (DifferentiableOn ℝ f (uIcc a b)) :=
  df.ev.mono fun d _ h => (d _ h).differentiableWithinAt

lemma ratio {f g : ℋ (ℝ → ℝ)} (df : Mobile a b f) (dg : Mobile a b g) :
    ∃ t : ℋ ℝ, Mid a b t ∧ Ev ((f b - f a) * deriv g t = (g b - g a) * deriv f t) := by
  have h := (df.ev.and dg.ev).mono fun ⟨d, e⟩ =>
    cauchy_mvt_uIcc (fun t h => (d t h).hasDerivAt) (fun t h => (e t h).hasDerivAt)
  simpa only [Ev.exists_iff, Ev.and_iff, Mid] using! h

lemma scalar {f : ℋ (ℝ → ℝ)} (df : Mobile a b f) :
    ∃ t : ℋ ℝ, Mid a b t ∧ Ev (f b - f a = (b - a) * deriv f t) := by
  simpa using df.ratio (g := id) (by intro t _; exact Ev.all differentiableAt_id)

lemma vector (df : Mobile a b f) :
    ∃ t : ℋ ℝ, Mid a b t ∧ Ev (‖f b - f a‖ ≤ |b - a| * ‖deriv f t‖) := by
  have h := df.ev.mono fun d => mvt_uIcc_norm fun t h => (d t h).hasDerivAt.hasDerivWithinAt
  simpa only [Ev.exists_iff, Ev.and_iff, Mid] using! h

lemma lip (df : Mobile a b f) (bd : ∀ {t : ℋ ℝ}, Mid a b t → ordinary.Dom (deriv f t) 1) :
    ordinary.Dom (f b - f a) (b - a) := by
  obtain ⟨t, h, v⟩ := df.vector
  dominance only [v, bd h]

end Mobile

/-- Weight has bounded total (tested on primitives). -/
def Bill (a b : ℋ ℝ) (w : ℋ (ℝ → ℝ)) : Prop :=
  ∀ f : ℋ (ℝ → ℝ), Mobile a b f →
    (∀ {t : ℋ ℝ}, Mid a b t → ordinary.Dom (deriv f t) (w t)) →
    ordinary.Dom (f b - f a) 1

lemma bill_one (h : ordinary.Dom (b - a) 1) : Bill a b (fun _ => 1) := by
  intro f d e
  exact (d.lip e).trans h

lemma dom_of_log {x y : ℋ ℝ} (hx : Ev (0 < x)) (hy : Ev (0 < y))
    (bd : ordinary.Dom (log x - log y) 1) : ordinary.Dom x y := by
  obtain ⟨C, h⟩ := bd
  refine ⟨exp C, ?_⟩
  evt [h, hx, hy]
  rw [Real.norm_of_nonneg hx.le, abs_of_pos hy, ← div_le_iff₀ hy,
    ← Real.log_le_iff_le_exp (div_pos hx hy), Real.log_div hx.ne' hy.ne']
  price only [h]

namespace Bill
variable {w : ℋ (ℝ → ℝ)}

lemma apply (h : Bill a b w) (f : ℋ (ℝ → ℝ)) (bd : ∀ {t : ℋ ℝ}, Mid a b t →
    ∃ d : ℋ ℝ, Ev (HasDerivAt f d t) ∧ ordinary.Dom d (w t)) :
    ordinary.Dom (f b - f a) 1 := by
  apply h
  · intro _ ht
    obtain ⟨_, e, _⟩ := bd ht
    exact e.mono fun e => e.differentiableAt
  · intro _ ht
    obtain ⟨_, e, h⟩ := bd ht
    exact h.congr (e.mono fun e => e.deriv.symm)

/-- Gronwall via log of squared Euclidean norm, padded by the forcing scale. -/
lemma padded [FiniteDimensional ℝ E] (h : Bill a b w) (f : ℋ (ℝ → E))
    {ρ : ℋ ℝ} (p : Ev (0 < ρ)) (bd : ∀ {t : ℋ ℝ}, Mid a b t →
      ∃ d : ℋ E, Ev (HasDerivAt f d t) ∧ ordinary.Dom d (w t * (‖f t‖ + ρ))) :
    ordinary.Dom (f b) (‖f a‖ + ρ) := by
  suffices ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F], (E ≃L[ℝ] F) →
      ordinary.Dom (f b) (‖f a‖ + ρ) from this toEuclidean
  intro F _ _ L
  have hi (v : ℋ E) : ordinary.Dom (L v) ‖v‖ :=
    Gauge.Dom.self_norm.clm L.toContinuousLinearMap
  have lo (v : ℋ E) : ordinary.Dom v ‖L v‖ := by
    have r : ordinary.Dom (L v) ‖L v‖ := Gauge.Dom.self_norm
    simpa using r.clm L.symm.toContinuousLinearMap
  have pos (t : ℋ ℝ) : Ev (0 < ‖L (f t)‖ ^ 2 + ρ ^ 2) := p.mono fun _ => by positivity
  have hit := dom_of_log (pos b) (pos a) <| h.apply (fun t => log (‖L (f t)‖ ^ 2 + ρ ^ 2)) (by
    intro t ht
    obtain ⟨d, df, cost⟩ := bd ht
    refine ⟨(2 * inner ℝ (L (f t)) (L d)) / (‖L (f t)‖ ^ 2 + ρ ^ 2), ?_, ?_⟩
    · evt [df, pos t] with df pos
      exact (((L.hasFDerivAt.comp_hasDerivAt _ df).norm_sq).add_const _).log pos.ne'
    · dominance +defeq only [hi d, lo (f t), cost, p,
        Ev.all (abs_real_inner_le_norm (L (f t)) (L d))])
  dominance +defeq only [hit, p, lo (f b), hi (f a)]

end Bill

variable {x y : ℋ Node} {k : ℋ ℝ}

lemma Trim.jump (hx : Trim x) (cl : ¬ K.Lo 0 (y - x)) : PJump x y := by
  exact PJump.of_mom (m := 0) (by vdom [hx.lo])
    (by vdom [cl, node_sub x y]) (by vdom [cl, node_sub x y])

lemma jump_of_dil (hx : Ev x.ok) (hy : Ev y.ok) (p : Ev (0 < k))
    (j : PJump (x.dil k) (y.dil k)) : PJump x y := by
  have e : Ev ((x.dil k).gap (y.dil k) = x.gap y) := by
    evt [hx, hy, p]
    exact Node.gap_dil hx hy p
  exact pjump_iff.mpr ⟨hx, hy, by vdom [e, j.gap]⟩

lemma resize (hx : Ev x.ok) : ∃ k : ℋ ℝ, Ev (0 < k) ∧ Trim (x.dil k) := by
  exact ⟨x.freq⁻¹, hx.mono fun o => inv_pos.mpr o.pos, Trim.unit (hx.mono fun o => Node.len_dir o)⟩

variable [Epoch]

lemma trim_flow [Stage] (R : Region) (hx : Trim x) (short : ordinary.Dom (t - x.t) 1) :
    Trim (flow R.scene.g t x) := by
  obtain ⟨C, r⟩ := Stage.regular R
  obtain ⟨A, _, l⟩ := flow_bound C
  let y : ℋ Node := flow R.scene.g t x
  have m : Ev (|x.lf - y.lf| ≤ A * |t - x.t| ∧ 0 < y.freq) := by
    evt [r, hx.ok] with r h
    exact ⟨Node.abs_lf_le_gap.trans (l r h _), flow_ok r h⟩
  obtain ⟨m, p⟩ := Ev.and_iff.mp m
  have hi := dom_of_log p hx.ok (show ordinary.Dom (y.lf - x.lf) 1 by vdom [m, short])
  have lo := dom_of_log hx.ok p (show ordinary.Dom (x.lf - y.lf) 1 by vdom [m, short])
  exact ⟨hi.trans hx.hi, hx.lo.trans lo⟩

/-! ## Approximate-ray trajectories -/

abbrev Route := ℝ → Node

def zoom (k : ℝ) (z : Route) : Route := fun t => (z t).dil k

omit [Epoch] in
lemma zoom_d {z : Route} {t : ℝ} (d : DifferentiableAt ℝ z t) (k : ℝ) :
    HasDerivAt (zoom k z) ((deriv z t).dil k) t := by
  have h := d.hasDerivAt
  exact h.fst_val.prodMk (h.snd_val.fst_val.prodMk (h.node_p.const_smul k))

omit [Epoch] in
lemma dil_one (x : Node) : x.dil 1 = x :=
  Prod.ext rfl (Prod.ext rfl (one_smul ..))
omit [Epoch] in
lemma dil_dil (x : Node) (k l : ℝ) : (x.dil k).dil l = x.dil (l * k) :=
  Prod.ext rfl (Prod.ext rfl (smul_smul ..))

/-- Pointwise residual tested after a constant dilation to ordinary frequency. -/
structure Flying (A : ℋ Atmosphere) (R : Region) (z : ℋ Route) (t : ℋ ℝ) : Prop where
  good : Good A (z t).pt R
  time : Ev ((z t).t = t)
  ok : Ev (z t).ok
  diff : Ev (DifferentiableAt ℝ z t)
  error {k : ℋ ℝ} (p : Ev (0 < k)) (tr : Trim ((z t).dil k)) :
    H.Bd (-3) ((deriv z t).dil k - vec R.sun ((z t).dil k))

structure Cruise (A : ℋ Atmosphere) (R : Region) (a b : ℋ ℝ) (z : ℋ Route) : Prop where
  sound : Sound A R
  fly {t : ℋ ℝ} : Mid a b t → Flying A R z t

variable {A : ℋ Atmosphere} {R : Region} {z : ℋ Route}

namespace Flying
variable (f : Flying A R z t)
include f

lemma frame (tr : Trim (z t)) : Frame A R (z t) := ⟨f.good, tr⟩

lemma err (tr : Trim (z t)) : H.Bd (-3) (deriv z t - vec R.sun (z t)) := by
  have h := f.error (Ev.all zero_lt_one)
  simp only [dil_one] at h
  exact h tr

lemma scale (p : Ev (0 < k)) : Flying A R (zoom k z) t := by
  have d := f.diff.mono fun d => zoom_d d k
  refine ⟨f.good, f.time, (f.ok.and p).mono (fun ⟨h, p⟩ => Node.ok_dil h p),
    d.mono (fun d => d.differentiableAt), ?_⟩
  intro l q tr
  evrw [d.mono fun d => d.deriv]
  simp only [zoom, dil_dil] at tr ⊢
  exact f.error ((q.and p).mono fun ⟨q, p⟩ => mul_pos q p) tr

lemma pt_d : Ev (HasDerivAt (fun t => (z t).pt) (deriv z t).pt t) :=
  f.diff.mono fun d => d.hasDerivAt.node_pt

lemma speed [Stage] : ordinary.Dom (deriv z t).pt 1 := by
  obtain ⟨k, p, tr⟩ := resize f.ok
  have g : Frame A R ((z t).dil k) := ⟨f.good, tr⟩
  change ordinary.Dom ((deriv z t).dil k).pt 1
  vdom [g.base_ray (f.error p tr), (Stage.lit R tr).V_bd]

lemma tip_d (tr : Trim (z t)) :
    Ev (HasDerivAt (fun t => A.tip R (z t)) (𝒟 (A.tip R) (z t) (deriv z t)) t) := by
  evt [(f.frame tr).tip_reg, f.diff] with c d
  exact c.arc d.hasDerivAt rfl

lemma bend_d (tr : Trim (z t)) :
    Ev (HasDerivAt (fun t => A.bend R (z t)) (𝒟 (A.bend R) (z t) (deriv z t)) t) := by
  evt [(f.frame tr).bend_reg 1 le_top, f.diff] with c d
  exact c.arc d.hasDerivAt rfl

lemma tip_zoom (p : Ev (0 < k)) (tr : Trim (zoom k z t)) :
    Ev (DifferentiableAt ℝ (fun t => A.tip R (z t)) t ∧
      k • deriv (fun t => A.tip R (z t)) t = 𝒟 (A.tip R) (zoom k z t) (deriv (zoom k z) t)) := by
  evt [(f.scale p).tip_d tr, p] with d p
  have e := d.const_smul k⁻¹
  have hom : (fun t => A.tip R (zoom k z t)) = k • (fun t => A.tip R (z t)) :=
    funext fun t => A.tip_dil R p _
  rw [hom, inv_smul_smul₀ p.ne'] at e
  exact ⟨e.differentiableAt, by rw [e.deriv, smul_inv_smul₀ p.ne']⟩

lemma tip_diff : Ev (DifferentiableAt ℝ (fun t => A.tip R (z t)) t) := by
  obtain ⟨k, p, tr⟩ := resize f.ok
  exact (f.tip_zoom p tr).mono fun h => h.1

lemma tip_size :
    ordinary.Dom (A.tip R (z t)) (z t).freq ∧ ordinary.Dom (z t).freq ‖A.tip R (z t)‖ := by
  obtain ⟨k, p, tr⟩ := resize f.ok
  let x : ℋ Node := (z t).dil k
  have g : Frame A R x := ⟨f.good, tr⟩
  have hi : ordinary.Dom (A.tip R x) 1 := by unfold tip; vdom [g.lit.ξ_bd, g.valueψ]
  have lo : ordinary.Dom u1 ‖X.tail (A.tip R x)‖ := g.bend_trim.p_lo
  have e : Ev (x.freq = k * (z t).freq ∧ A.tip R x = k • A.tip R (z t)) := by
    evt [p]
    exact ⟨Node.freq_dil _ p, A.tip_dil R p _⟩
  have l : ordinary.Dom u1 ‖A.tip R x‖ := by dominance only [lo, tail (A.tip R x)]
  obtain ⟨ef, et⟩ := Ev.and_iff.mp e
  evrw [et] at l
  evrw [et] at hi
  constructor <;> dominance only [hi, l, g.trim.lo, g.trim.hi, ef, p]

variable [Stage]

lemma tip_slow (off : ¬ Ev (A.burst (z t).pt)) :
    ordinary.Dom (deriv (fun t => A.tip R (z t)) t) ‖A.tip R (z t)‖ := by
  obtain ⟨k, p, tr⟩ := resize f.ok
  have g := f.scale p
  have bd := (g.frame tr).tip_quiet_bd (g.err tr) off
  have e := (f.tip_zoom p tr).mono fun h => h.2
  have c := p.mono fun p => (z t).freq_dil p
  dominance only [tr.lo, c, bd, e, p, f.tip_size]

end Flying

structure Quiet (A : ℋ Atmosphere) (R : Region) (a b : ℋ ℝ) (z : ℋ Route) : Prop
    extends Cruise A R a b z where
  short : ordinary.Dom (b - a) 1
  off {t : ℋ ℝ} : Mid a b t → ¬ Ev (A.burst (z t).pt)

namespace Cruise
variable (c : Cruise A R a b z)
include c

lemma sub (hs : Mid a b s) (ht : Mid a b t) : Cruise A R s t z :=
  ⟨c.sound, fun hu => c.fly (hs.sub ht hu)⟩

lemma scale (p : Ev (0 < k)) : Cruise A R a b (zoom k z) :=
  ⟨c.sound, fun ht => (c.fly ht).scale p⟩

lemma mobile : Mobile a b z := by intro _ h; exact (c.fly h).diff

lemma tip_mobile : Mobile a b (fun t => A.tip R (z t)) := by
  intro _ h; exact (c.fly h).tip_diff

lemma outer (ext : R ≠ .interior) (short : ordinary.Dom (b - a) 1) : Quiet A R a b z :=
  ⟨c, short, fun h on => ext ((c.fly h).good.loud on).choose_spec.inner⟩

lemma lip [Stage] : ordinary.Dom ((z b).pt - (z a).pt) (b - a) := by
  apply Mobile.lip (f := fun t => (z t).pt)
  · intro _ h
    exact (c.fly h).pt_d.mono fun d => d.differentiableAt
  · intro _ h
    evrw [(c.fly h).pt_d.mono fun d => d.deriv]
    exact (c.fly h).speed

end Cruise

namespace Quiet
variable (q : Quiet A R a b z)
include q

lemma sub (hs : Mid a b s) (ht : Mid a b t) : Quiet A R s t z :=
  ⟨q.toCruise.sub hs ht, by vdom [hs.mem, ht.mem, q.short], fun hu => q.off (hs.sub ht hu)⟩

lemma scale (p : Ev (0 < k)) : Quiet A R a b (zoom k z) :=
  ⟨q.toCruise.scale p, q.short, fun h => q.off h⟩

variable [Stage]

lemma freq : ordinary.Dom (z b).freq (z a).freq := by
  have p : Ev (0 < (z a).freq) := (q.fly .left).ok
  have h := (bill_one q.short).padded (fun t => A.tip R (z t)) p (by
    intro t ht
    refine ⟨_, ((q.fly ht).tip_diff).mono (fun d => d.hasDerivAt), ?_⟩
    exact ((q.fly ht).tip_slow (q.off ht)).mono (by evt [p]; price only [p]))
  dominance only [h, (q.fly .left).tip_size, (q.fly .right).tip_size]

lemma trim (tr : Trim (z a)) : Trim (z b) :=
  ⟨q.freq.trans tr.hi, tr.lo.trans (q.sub .right .left).freq⟩

lemma shadow_bound (tr : Trim (z a)) {δ : ℋ ℝ}
    (lo : Ev (H.val ^ (-0.029 : ℝ) ≤ δ))
    (charge : ∀ {t : ℋ ℝ}, Mid a b t → ordinary.Dom (𝒟 (A.charge R) (z t).pt)
      (δ + ‖z t - flow R.scene.g t (z a)‖)) :
    ordinary.Dom (z b - flow R.scene.g b (z a)) δ := by
  have p : Ev (0 < δ) := lo.mono fun q => (Real.rpow_pos_of_pos H.pos _).trans_le q
  let f : ℋ Route := fun t => A.bend R (z t)
  let g : ℋ Route := fun t => flow R.scene.g t (z a)
  have tz {t : ℋ ℝ} (h : Mid a b t) := (q.sub .left h).trim tr
  have fr {t : ℋ ℝ} (h : Mid a b t) := (q.fly h).frame (tz h)
  have close {t : ℋ ℝ} (h : Mid a b t) : ordinary.Dom (f t - z t) δ := by
    unfold f
    dominance only [(fr h).bend_close, lo]
  obtain ⟨_, r⟩ := Stage.regular R
  have dg (t : ℋ ℝ) : Ev (HasDerivAt g (vec R.scene.g (g t)) t) := by
    evt [r, tr.ok] with r o
    exact (hasDerivAt_id' t).prodMk (flows r o t).hasDerivAt
  have ta := (q.fly .left).time
  have ini : Ev (g a = z a) := by
    evt [ta]
    conv_lhs => rw [← ta]
    exact flow_refl
  have d := (bill_one q.short).padded (fun t => f t - g t) p (by
    intro t h
    have d := ((q.fly h).bend_d (tz h)).and (dg t)
      |>.mono fun ⟨d, e⟩ => d.sub e
    refine ⟨_, d, ?_⟩
    have tg : Trim (g t) := trim_flow R tr (by vdom [ta, (q.sub .left h).short])
    simp only [one_mul]
    have c := charge h
    change ordinary.Dom _ (δ + ‖z t - g t‖) at c
    have near : ordinary.Dom (𝒟 (A.bend R) (z t) (deriv z t) - vec R.scene.g (z t))
        (δ + ‖z t - g t‖) := by
      dominance +defeq only [lo, c, (fr h).bend_ray ((q.fly h).err (tz h))]
    vdom [Stage.vec_lip R (tz h) tg, close h, p, near])
  change ordinary.Dom (z b - g b) δ
  vdom [d, close (t := b) .right, close (t := a) .left, ini, p]

lemma shadow (tr : Trim (z a)) : ¬ K.Lo 0 (z b - flow R.scene.g b (z a)) := by
  have := Stage.ladder'
  have d := q.shadow_bound tr (δ := diffB ^ (-0.05 : ℝ)) (by dominance only) (by
    intro t ht
    dominance +defeq only [(q.fly ht).good.quiet (q.off ht)])
  dominance only [d]

lemma jump : PJump (flow R.scene.g b (z a)) (z b) := by
  obtain ⟨_, r⟩ := Stage.regular R
  have o := (q.fly .left).ok
  obtain ⟨k, p, tr⟩ := resize o
  refine jump_of_dil ((r.and o).mono fun ⟨r, o⟩ => flow_ok r o) (q.fly .right).ok p ?_
  have j := ((q.scale p).trim tr).jump (close_symm ((q.scale p).shadow tr))
  have e : Ev (flow R.scene.g b (zoom k z a) = (flow R.scene.g b (z a)).dil k) := by
    evt [r, o, p]
    exact flow_dil r o p
  unfold PJump at j
  evrw [e] at j
  exact PJump.symm j

lemma glide (len : Ev (a ≤ b ∧ b - a ≤ 1)) (D : ℋ (Set Bend)) :
    PGlide {R.scene with bends := D} (z a) (z b) := by
  have ta := (q.fly .left).time
  have tb := (q.fly .right).time
  refine pglide_iff.mpr ⟨(q.fly .left).ok, (q.fly .right).ok,
    by vdom [ta, tb, len], by vdom [ta, tb, len], ?_, ?_⟩
  · evrw [tb]
    exact q.jump.gap
  · intro u h
    evrw [ta, tb] at h
    exact ⟨_, (q.fly h).good.zone, (q.sub .left h).jump.pt⟩

end Quiet

/-! ## Near a waist -/

local notation "I" => Region.interior
local notation "g₀" => Region.interior.scene.g

lemma dr_pos : 0 < dr := Epoch.tiny_pos _
lemma shutter_pos [Cur] : 0 < shutter := Real.rpow_pos_of_pos H.pos _
lemma shutter_small : ¬ K.Lo 0 shutter := by dominance only [dr_pos, a_pos]
variable {l : ℋ Lens}

lemma bend_mem (ok : Ev l.Ok) : Ev (l.bend ∈ (I).scene.bends) :=
  ok.mono fun o => ⟨_, o, rfl⟩

structure Heart (A : ℋ Atmosphere) (a b : ℋ ℝ) (z : ℋ Route) (l : ℋ Lens) : Prop
    extends Cruise A .interior a b z where
  lens : Ev l.Ok
  tight {t : ℋ ℝ} : Mid a b t → K.g.Dom ((z t).pt - l.pt) (shutter ^ (0.5 : ℝ))

open Scan.Stage Ep.Stage

namespace Heart
variable (h : Heart A a b z l)
include h

lemma sub (hs : Mid a b s) (ht : Mid a b t) : Heart A s t z l :=
  ⟨h.toCruise.sub hs ht, h.lens, fun hu => h.tight (hs.sub ht hu)⟩

lemma scale (p : Ev (0 < k)) : Heart A a b (zoom k z) l :=
  ⟨h.toCruise.scale p, h.lens, fun ht => h.tight ht⟩

lemma span : K.g.Dom (b - a) (shutter ^ (0.5 : ℝ)) := by
  have ta := (h.fly .left).time
  have tb := (h.fly .right).time
  change Ev ((z a).pt 0 = _) at ta
  change Ev ((z b).pt 0 = _) at tb
  vdom [ta, tb, h.tight .left, h.tight .right]

lemma short : ¬ K.Lo 0 (b - a) := by dominance only [h.span, dr_pos, a_pos]

lemma close (ht : Mid a b t) : ¬ K.Lo 0 ((z t).pt - l.pt) := by
  dominance only [h.tight ht, dr_pos, a_pos]

end Heart

lemma Burst.congr {l m : ℋ Lens} {x : ℋ (X 4)}
    (h : Burst A x R l) (e : Ev (l = m)) : Burst A x R m := by
  refine ⟨h.inner, ?_, ?_, ?_, ?_⟩
  · evrw [← e]; exact h.ok
  · evrw [← e]; exact h.near
  · obtain ⟨u, r, g⟩ := h.guided
    evrw [e] at g
    exact ⟨u, r, g⟩
  · evrw [← e]; exact h.along

variable [Stage]

lemma lenses {l m : ℋ Lens} (l' : Ev l.Ok) (m' : Ev m.Ok) (cl : ¬ K.Lo 0 (l.pt - m.pt)) :
    Ev (l = m) :=
  (kit.wiring.knot (show Ev (Knot.bend l).Ok from l') (show Ev (Knot.bend m).Ok from m')
    (show Close l.pt m.pt by vdom [cl])).mono
    fun e => Knot.bend.inj e

namespace Heart
variable (h : Heart A a b z l)
include h

lemma burst (ht : Mid a b t) (on : Ev (A.burst (z t).pt)) : Burst A (z t).pt I l := by
  obtain ⟨m, w⟩ := (h.fly ht).good.loud on
  have c : ¬ K.Lo 0 ((z t).pt - m.pt) := by vdom [w.near, shutter_small]
  exact Burst.congr w (lenses w.ok h.lens (by vdom [c, h.close ht]))

/-! ### Inside the fan: conservation of the ruling label -/

lemma near_pair (ht : Mid a b t) (tr : Trim (z t)) :
    ¬ K.Lo 0 (A.tip I (z t) ⬝ᵥ l.bend.vel - pair l (z t).p) := by
  let y : ℋ Node := .mk l.pt (z t).p
  have pt : Ev (y.pt = l.pt) := Ev.all (Node.pt_mk ..)
  have p : Ev (y.p = (z t).p) := Ev.all rfl
  have yp : Trim y := ⟨tr.hi, tr.lo⟩
  have near : ¬ K.Lo 0 (A.tip I (z t) - ξ g₀ y) := by
    vdom [h.close ht, pt, p, ((h.fly ht).frame tr).tip_near, (lit I tr).ξ_lip (lit I yp),
      seeds g₀ (z t) g₀ y, Stage.lip I (z t).pt y.pt]
  have b : ¬ K.Lo 0 ((A.tip I (z t) - ξ g₀ y) ⬝ᵥ l.bend.vel) := by
    dominance only [near, dot_bd ordinary (A.tip I (z t) - ξ g₀ y) l.bend.vel, bend_finite h.lens]
  change ¬ K.Lo 0 ((A.tip I (z t) - Ray.cov (g₀ y.pt) 0 (z t).p) ⬝ᵥ _) at b
  evrw [pt] at b
  simp only [sub_dotProduct] at b
  exact b

lemma pair_deriv (ht : Mid a b t) (tr : Trim (z t)) :
    K.Bd 0 (𝒟 (A.tip I) (z t) (deriv z t) ⬝ᵥ l.bend.vel) := by
  have d := (h.fly ht).err tr
  have f := (h.fly ht).frame tr
  have vel := bend_finite h.lens
  by_cases on : Ev (A.burst (z t).pt)
  · exact f.tip_along d _ (by vdom [vel]) (h.burst ht on).along
  dominance only [vel, f.tip_quiet_bd d on,
    dot_bd ordinary (𝒟 (A.tip I) (z t) (deriv z t)) l.bend.vel]

lemma log_test (ht : Mid a b t) (fan : Fan l (z t).dir) :
    let f : ℋ (ℝ → ℝ) := fun s => log (A.tip I (z s) ⬝ᵥ l.bend.vel)
    (¬ K.Lo 0 (f t - label (I).scene l.bend (z t))) ∧
      Ev (DifferentiableAt ℝ f t) ∧ K.Bd 0 (deriv f t) := by
  intro f
  have pos : Ev (0 < (z t).freq) := (h.fly ht).ok
  let k : ℋ ℝ := (z t).freq⁻¹
  have p : Ev (0 < k) := pos.mono fun p => inv_pos.mpr p
  have tr : Trim (zoom k z t) := Trim.unit (pos.mono fun o => Node.len_dir o)
  let F : ℋ (ℝ → ℝ) := fun s => A.tip I (z s) ⬝ᵥ l.bend.vel
  have near : ¬ K.Lo 0 (k * F t - pair l (z t).dir) := by
    have e : Ev (k * F t = A.tip I (zoom k z t) ⬝ᵥ l.bend.vel) := by
      evt [p]
      rw [zoom, A.tip_dil _ p, smul_dotProduct]
      rfl
    evrw [e]
    exact (h.scale p).near_pair ht tr
  have lo : ordinary.Dom u1 (k * F t) := by vdom [near, fan.bounds]
  have nz : Ev (F t ≠ 0) := by dominance only [lo]
  constructor
  · have e : Ev (log (k * F t) = f t - (z t).lf) := by
      evt [p, nz]
      rw [Real.log_mul p.ne' nz, add_comm, Real.log_inv]
      rfl
    change ¬ K.Lo 0 (f t - ((z t).lf + log (pair l (z t).dir)))
    vdom [log_difference lo fan.bounds.2, near, e]
  let m : ℋ ℝ := deriv (fun t => A.tip I (z t)) t ⬝ᵥ l.bend.vel
  let M : ℋ ℝ := 𝒟 (A.tip I) (zoom k z t) (deriv (zoom k z) t) ⬝ᵥ l.bend.vel
  have d : Ev (HasDerivAt f (m / F t) t ∧ k * m = M) := by
    evt [(h.fly ht).tip_zoom p tr, nz] with d g
    have e := d.1.hasDerivAt.dotProd (hasDerivAt_const _ l.bend.vel)
    simp only [dotProduct_zero, add_zero] at e
    refine ⟨e.log g, ?_⟩
    unfold M
    rw [← d.2, smul_dotProduct]; rfl
  obtain ⟨d, e⟩ := Ev.and_iff.mp d
  refine ⟨d.mono (fun d => d.differentiableAt), ?_⟩
  evrw [d.mono fun d => d.deriv]
  dominance +defeq only [p, nz, e, lo, show K.Bd 0 M from (h.scale p).pair_deriv ht tr]

lemma through (fans : ∀ t : ℋ ℝ, Mid a b t → Fan l (z t).dir) :
    PTurn (I).scene l.bend (z a) (z b) := by
  refine pturn_iff.mpr ⟨(h.fly .left).ok, (h.fly .right).ok, bend_mem h.lens,
    h.close .left, h.close .right, (fans _ .left).near, (fans _ .right).near, ?_⟩
  let f : ℋ (ℝ → ℝ) := fun s => log (A.tip I (z s) ⬝ᵥ l.bend.vel)
  have m {t : ℋ ℝ} (ht : Mid a b t) := h.log_test ht (fans t ht)
  change ∀ {t : ℋ ℝ}, Mid a b t → (¬ K.Lo 0 (f t - _)) ∧ Ev (DifferentiableAt ℝ f t) ∧
    K.Bd 0 (deriv f t) at m
  have d : Mobile a b f := by intro _ ht; exact (m ht).2.1
  obtain ⟨t, p, e⟩ := d.scalar
  have s : ¬ K.Lo 0 (f b - f a) := by dominance only [e, h.short, (m p).2.2]
  vdom [s, (m .left).1, (m .right).1]

end Heart

/-! ### Off fan: negligible interaction

If a direction p outside the fan is seen, all motion through this
short portion is small. Bootstrap this on a portion where the momentum
already stays close to p (after dilation). Test displacement against
the covector built from p; small along ray, large along fan guide.
-/

structure Test (l : ℋ Lens) (p : ℋ (X 3)) : Prop where
  lens : Ev l.Ok
  unit : Ev (len p = 1)
  out : ¬ Fan l p

def test [Cur] (l : Lens) (p : X 3) := Ray.cov (stationI l.pt) 0 p

variable {p : ℋ (X 3)}
local notation "ℓ" => (test l p)

namespace Test
variable (j : Test l p)
include j

omit [Stage] in
lemma trim : Trim (.mk l.pt p) := .unit j.unit

lemma bd : ordinary.Dom ℓ 1 := reg_inside.coat_bound _ (Aim.shell j.unit)

lemma transv {v : ℋ (X 4)} (h : InFan l v) : K.Lo 0 (ℓ ⬝ᵥ v) := by
  obtain ⟨_, pos, θ, m, c⟩ := h
  let q : ℋ (X 3) := (Cast.fan l θ).z.2
  have ok : Ev (Cast.fan l θ).Ok := j.lens.and m
  have u : Ev (len q = 1) := (atlas.and ok).mono fun ⟨a, o⟩ => (a.flight o).unit
  have sep : K.Lo 0 (p - q) := by
    by_contra n
    exact j.out ⟨j.lens, j.unit, q, m.mono (fun m => ⟨θ, m, rfl⟩), n⟩
  have e : Ev (fanVel l θ = tangent stationI l.pt q) := by
    evt [Stage.velocity ok, u, (adm l.pt).temporal] with v u g
    exact v.trans (clock_vel g (len_pos.mp (u.symm ▸ zero_lt_one)))
  have low : K.Lo 0 (v 0 * (ℓ ⬝ᵥ fanVel l θ)) := by
    evrw [e]
    change K.Lo 0 (v 0 * (coat stationI l.pt p ⬝ᵥ _))
    dominance +defeq only [pos, reg_inside.transverse (P := K.g) l.pt j.unit u (by vdom! [sep])]
  have small : ¬ K.Lo 0 (ℓ ⬝ᵥ (v - v 0 • fanVel l θ)) := by
    dominance +defeq only [dot_bd ordinary ℓ (v - v 0 • fanVel l θ), j.bd, c, shutter_small]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at small
  vdom! [low, small]

omit j in
lemma center : Ev (ℓ ⬝ᵥ V g₀ (.mk l.pt p) = 0) := by
  evt [(adm l.pt).temporal] with g
  simp only [V, seed, Seed.V, Node.pt_mk]
  rw [dotProduct_smul]
  change _ • (Ray.cov (stationI l.pt) 0 p ⬝ᵥ Ray.vel (stationI l.pt) 0 p) = _
  rw [Ray.vel, ← Mat.bil_eq_dot, Ray.inv_bil_cov g (Ray.radicand_nonneg g le_rfl p), neg_zero,
    smul_zero]

end Test

omit [Stage] [Epoch] in
lemma dot_mean (v : ℋ (X 4)) (f f' : ℋ (ℝ → X 4))
    (d : ∀ {t : ℋ ℝ}, Mid a b t → Ev (HasDerivAt f (f' t) t)) :
    ∃ t : ℋ ℝ, Mid a b t ∧ Ev (v ⬝ᵥ f b - v ⬝ᵥ f a = (b - a) * (v ⬝ᵥ f' t)) := by
  let g : ℋ (ℝ → ℝ) := fun t => v ⬝ᵥ f t
  have dg {t : ℋ ℝ} (ht : Mid a b t) : Ev (HasDerivAt g (v ⬝ᵥ f' t) t) := by
    evt [d ht] with d
    simpa only [zero_dotProduct, zero_add] using! (hasDerivAt_const _ v).dotProd d
  have m : Mobile a b g := by intro _ ht; exact (dg ht).mono fun d => d.differentiableAt
  obtain ⟨t, h, e⟩ := m.scalar
  evrw [(dg h).mono fun d => d.deriv] at e
  exact ⟨t, h, e⟩

structure Drift (A : ℋ Atmosphere) (a b : ℋ ℝ) (z : ℋ Route) (l : ℋ Lens) (p : ℋ (X 3)) : Prop
    extends Heart A a b z l where
  test_ok : Test l p
  near {t : ℋ ℝ} : Mid a b t → ¬ K.Lo 0 ((z t).p - p)

local notation "Δs" => (shutter ^ (0.5 : ℝ))

namespace Drift
variable (h : Drift A a b z l p)
include h

omit [Stage] in
lemma sub (hs : Mid a b s) (ht : Mid a b t) : Drift A s t z l p :=
  ⟨h.toHeart.sub hs ht, h.test_ok, fun hu => h.near (hs.sub ht hu)⟩

omit [Stage] in
lemma trim (ht : Mid a b t) : Trim (z t) :=
  h.test_ok.trim.near (show Cv ((z t).p - p) 0 from cv_zero_iff.mpr (by vdom [h.near ht]))

lemma along (ht : Mid a b t) : ¬ K.Lo 0 (ℓ ⬝ᵥ (deriv z t).pt) := by
  let y : ℋ Node := .mk l.pt p
  have yp : Ev (y.pt = l.pt ∧ y.p = p) := Ev.all ⟨Node.pt_mk .., rfl⟩
  have yt : Trim y := h.test_ok.trim
  have tr := h.trim ht
  have f := h.fly ht
  have c : ¬ K.Lo 0 ((deriv z t).pt - V g₀ y) := by
    vdom [yp, h.close ht, h.near ht, (f.frame tr).base_ray (f.err tr),
      (lit I tr).V_lip (lit I yt), seeds g₀ (z t) g₀ y, Stage.lip I (z t).pt y.pt]
  have d : ¬ K.Lo 0 (ℓ ⬝ᵥ ((deriv z t).pt - V g₀ y)) := by
    dominance +defeq only [c, h.test_ok.bd, dot_bd ordinary ℓ ((deriv z t).pt - V g₀ y)]
  simp only [dotProduct_sub] at d
  vdom! [d, Test.center (l := l) (p := p)]

local notation "B" => (diffB ^ (-0.08 : ℝ))
local notation "g" => A.guide l

lemma endpoint (ht : Mid a b t) (on : Ev (A.burst (z t).pt)) :
    ∃ u : ℋ ℝ, Ev (|u| ≤ 8 * shutter) ∧ K.g.Dom (t - g u 0) B ∧
      K.g.Dom (ℓ ⬝ᵥ (z t).pt - ℓ ⬝ᵥ g u) B := by
  obtain ⟨u, r, c⟩ := (h.burst ht on).guided
  refine ⟨u, r, ?_, ?_⟩
  · have ta : Ev ((z t).pt 0 = t) := (h.fly ht).time
    vdom [c, ta]
  · simp only [← dotProduct_sub]
    dominance +defeq only [h.test_ok.bd, c, dot_bd ordinary ℓ ((z t).pt - g u)]

lemma narrow (left : Ev (A.burst (z a).pt)) (right : Ev (A.burst (z b).pt)) :
    K.g.Dom (b - a) B := by
  obtain ⟨u, r, x, c⟩ := h.endpoint .left left
  obtain ⟨v, s, y, d⟩ := h.endpoint .right right
  have gg {w : ℋ ℝ} (hw : Mid u v w) :=
    h.sound.guide rfl l h.lens w (by vdom [r, s, hw.mem])
  have gap : K.g.Dom (b - a) (|v - u| + |B|) := by
    have m : Mobile u v g := by intro _ h; exact (gg h).1
    have lip := m.lip fun hw => (gg hw).2.1
    vdom [lip, x, y]
  obtain ⟨w, rw', e⟩ := dot_mean (a := u) (b := v) ℓ g (deriv g)
    fun h => (gg h).1.mono fun d => d.hasDerivAt
  obtain ⟨t, ht, f⟩ := dot_mean (a := a) (b := b) ℓ (fun t => (z t).pt) (fun t => (deriv z t).pt)
    fun ht => (h.fly ht).pt_d
  have lo := h.test_ok.transv (gg rw').2.2
  have c1 : K.g.Dom ((v - u) * (ℓ ⬝ᵥ deriv g w))
      (|(b - a) * (ℓ ⬝ᵥ (deriv z t).pt)| + |B|) := by
    evrw [← e, ← f]
    vdom! [c, d]
  dominance +defeq only [gap, c1, lo, h.along ht]

lemma slow_forward (le : Ev (a ≤ b)) : K.g.Dom (A.tip I (z b) - A.tip I (z a)) Δs := by
  have := Stage.ladder'
  refine sandwich (fun s t => K.g.Dom (A.tip I (z t) - A.tip I (z s)) Δs)
    (fun t => Ev (A.burst (z t).pt)) (Ev.all (sq_nonneg shutter)) le ?_ ?_ ?_
  · intro s t hs ht y y'
    dominance only [(h.sub ht hs).narrow y' y]
  · intro _ _ _ x y
    vdom [x, y]
  intro s t hs ht le short
  obtain ⟨u, m, e⟩ := (h.sub hs ht).tip_mobile.vector
  have tr := h.trim (hs.sub ht m)
  have f := h.fly (hs.sub ht m)
  evrw [(f.tip_d tr).mono fun d => d.deriv] at e
  by_cases y : Ev (A.burst (z u).pt)
  · have tiny : Ev (|t - s| ≤ 2 * shutter ^ 2) := by vdom [short m y, le]
    dominance only [e, tiny, (f.frame tr).tip_crude (f.err tr)]
  · dominance only [e, (f.frame tr).tip_quiet_bd (f.err tr) y, (h.sub hs ht).span]

lemma slow : K.g.Dom (A.tip I (z b) - A.tip I (z a)) Δs := by
  by_cases le : Ev (a ≤ b)
  · exact h.slow_forward le
  have rev : Ev (b ≤ a) := by vdom [le]
  vdom [(h.sub .right .left).slow_forward rev]

lemma motion : K.g.Dom ((z b).p - (z a).p) Δs := by
  have := Stage.ladder'
  have d : K.g.Dom ((A.bend I (z b)).p - (A.bend I (z a)).p) Δs := by
    change K.g.Dom (X.tail (A.tip I (z b)) - X.tail (A.tip I (z a))) _
    vdom [h.slow, tails (A.tip I (z b)) (A.tip I (z a))]
  have c {t : ℋ ℝ} (ht : Mid a b t) : K.g.Dom ((A.bend I (z t)).p - (z t).p) Δs := by
    dominance only [((h.fly ht).frame (h.trim ht)).bend_close, node_sub (A.bend I (z t)) (z t)]
  vdom [c (t := a) .left, c (t := b) .right, d]

end Drift

namespace Heart
variable (h : Heart A a b z l)
include h

lemma bootstrap (j : Test l (z a).p) : ¬ K.Lo 0 ((z b).p - (z a).p) := by
  let r : ℋ ℝ := shutter ^ (0.1 : ℝ)
  have s : ¬ K.Lo 0 r := by unfold r; dominance only [dr_pos, a_pos]
  have p : Ev (0 ≤ r) := Ev.all (Real.rpow_nonneg shutter_pos.le _)
  let f : ℋ (ℝ → ℝ) := fun t => ‖(z t).p - (z a).p‖
  have step : Ev (∀ t ∈ uIcc a b, (∀ u ∈ uIcc a t, f u ≤ r) → f t < r) := by
    simp only [Ev.forall_iff, Ev.imp_iff, f]
    intro t m lo
    have d : Drift A a t z l (z a).p := ⟨h.sub .left m, j, fun u => by vdom [lo _ u, s]⟩
    unfold r
    dominance only [d.motion, dr_pos, a_pos]
  have hi : Ev (f b < r) := by
    evt [p, h.mobile.on, step] with p d step
    refine bootstrap_uIcc ?_ (by simpa [f] using p) step b right_mem_uIcc
    exact (d.continuousOn.snd.snd.sub continuousOn_const).norm
  unfold f at hi
  vdom [hi, s]

lemma jump (out : ¬ Fan l (z a).dir) : PJump (z a) (z b) := by
  have o := (h.fly .left).ok
  let k : ℋ ℝ := (z a).freq⁻¹
  have p : Ev (0 < k) := o.mono fun o => inv_pos.mpr o.pos
  refine jump_of_dil o (h.fly .right).ok p ?_
  let x : ℋ Node := zoom k z a
  let y : ℋ Node := zoom k z b
  have j : Test l x.p := ⟨h.lens, o.mono (fun o => Node.len_dir o), out⟩
  have g := h.scale p
  have tr : Trim x := Trim.unit j.unit
  have cx : ¬ K.Lo 0 (x.pt - l.pt) := g.close .left
  have cy : ¬ K.Lo 0 (y.pt - l.pt) := g.close .right
  have m : ¬ K.Lo 0 (y.p - x.p) := g.bootstrap j
  exact tr.jump (y := y) (by vdom [node_sub y x, m, cx, cy])

/-- Transmission through the waist. -/
lemma step : PJump (z a) (z b) ∨ PTurn (I).scene l.bend (z a) (z b) := by
  by_cases bad : ∃ t : ℋ ℝ, Mid a b t ∧ ¬ Fan l (z t).dir
  · obtain ⟨t, m, out⟩ := bad
    exact .inl (((h.sub m .left).jump out).symm.trans ((h.sub m .right).jump out))
  exact .inr (h.through fun t m => by_contra fun n => bad ⟨t, m, n⟩)

end Heart

/-! ## Stitching -/

/-- Restrict allowed turns, provided actual passages through lenses are accepted. -/
def Booking (R : Region) (a b : ℋ ℝ) (z : ℋ Route) (D : ℋ (Set Bend)) : Prop :=
  ∀ (l : ℋ Lens), Ev l.Ok →
    ∀ s t : ℋ ℝ, Mid a b s → Mid a b t →
      PTurn R.scene l.bend (z s) (z t) →
      PReach {R.scene with bends := D} (z s) (z t)

namespace Cruise
variable (c : Cruise A R a b z) {D : ℋ (Set Bend)}
include c

lemma cluster (d : ¬ K.Lo 0 (b - a)) (left : Ev (A.burst (z a).pt))
    (right : Ev (A.burst (z b).pt)) : Ev (|b - a| < Δs) := by
  obtain ⟨l, w⟩ := (c.fly .left).good.loud left
  obtain ⟨m, v⟩ := (c.fly .right).good.loud right
  have n : ¬ K.Lo 0 ((z a).pt - l.pt) := by vdom [w.near, shutter_small]
  have k : ¬ K.Lo 0 ((z b).pt - m.pt) := by vdom [v.near, shutter_small]
  have eq := lenses v.ok w.ok (by vdom [n, k, d, c.lip])
  have ta : Ev ((z a).pt 0 = a) := (c.fly .left).time
  have tb : Ev ((z b).pt 0 = b) := (c.fly .right).time
  have small : K.g.Dom (b - a) shutter := by vdom [ta, tb, w.near, (Burst.congr v eq).near]
  dominance only [small, shutter_small]

lemma mesh : ∃ d : ℋ ℝ, Ev (0 < d ∧ d ≤ 1) ∧ K.Lo 0 d ∧
    ∀ {s t : ℋ ℝ}, Mid a b s → Mid a b t → Ev (A.burst (z s).pt) → Ev (A.burst (z t).pt) →
      Ev (|s - t| ≤ d) → Ev (|s - t| < Δs) := by
  let P : ℋ (ℝ → Prop) := fun x => ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
    A.burst (z s).pt → A.burst (z t).pt → |s - t| ≤ x⁻¹ → |s - t| < Δs
  obtain ⟨x, bd, h⟩ := Gauge.Dom.underspill (G := K.g) (p := P) (by
    intro x big pos
    simp only [P, Ev.forall_iff, Ev.imp_iff]
    intro s hs t ht y y' le
    exact (c.sub ht hs).cluster (by dominance only [big, pos, le]) y' y)
  obtain ⟨pos, h⟩ := Ev.and_iff.mp h
  refine ⟨x⁻¹, ?_, by dominance only [pos, bd], ?_⟩
  · exact pos.mono fun p => ⟨inv_pos.mpr (zero_lt_one.trans_le p), inv_le_one_of_one_le₀ p⟩
  · simp only [P, Ev.forall_iff, Ev.imp_iff] at h
    exact fun hs ht => h _ hs _ ht

lemma window (book : Booking R a b z D) (len : Ev (a ≤ b ∧ b - a ≤ 1))
    (cl : ∀ {s t : ℋ ℝ}, Mid a b s → Mid a b t →
      Ev (A.burst (z s).pt) → Ev (A.burst (z t).pt) → Ev (|s - t| < Δs)) :
    PReach {R.scene with bends := D} (z a) (z b) := by
  refine sandwich (fun s t => PReach {R.scene with bends := D} (z s) (z t))
    (fun t => Ev (A.burst (z t).pt)) (.all (Real.rpow_nonneg shutter_pos.le _))
    (len.mono fun h => h.1) cl (fun x y => x.trans y) ?_
  intro s t hs ht le short
  by_cases off : ∀ u : ℋ ℝ, Mid s t u → ¬ Ev (A.burst (z u).pt)
  · have q : Quiet A R s t z :=
      ⟨c.sub hs ht, by vdom [hs.mem, ht.mem, len], off _⟩
    exact (q.glide (by vdom [hs.mem, ht.mem, le, len]) D).free.reach
  push Not at off
  obtain ⟨u, m, on⟩ := off
  obtain ⟨l, w⟩ := (c.fly (hs.sub ht m)).good.loud on
  cases w.inner
  have near : K.g.Dom ((z u).pt - l.pt) Δs := by dominance only [w.near, shutter_small]
  have core : Heart A s t z l := by
    refine ⟨c.sub hs ht, w.ok, ?_⟩
    intro v k
    have dist : Ev (|v - u| ≤ 2 * Δs) := by vdom [m.mem, k.mem, le, short m on]
    vdom [near, dist, ((c.sub hs ht).sub m k).lip]
  exact core.step.elim (fun j => j.free.reach) (book l w.ok _ _ hs ht)

lemma booked (book : Booking R a b z D) (ab : Ev (a ≤ b)) (dur : K.Bd 0 (b - a)) :
    PReach {R.scene with bends := D} (z a) (z b) := by
  obtain ⟨d, bounds, lo, m⟩ := c.mesh
  obtain ⟨n, t, bn, left, right, s⟩ := grid ab dur (bounds.mono fun h => h.1) lo
  unfold PReach
  evrw [← left, ← right]
  refine PReach.chain (fun i => z (t i)) (Ev.all (Nat.zero_le _)) ?_ (by simpa using! bn) ?_
  · evrw [left]; exact (c.fly .left).ok
  intro i _
  have r := s.mono fun s => s i
  have x : Mid a b (t i) := r.mono fun h => Icc_subset_uIcc (by price only [h])
  have y : Mid a b (t (i + 1)) := r.mono fun h => Icc_subset_uIcc (by price only [h])
  refine (c.sub x y).window ?_ (by vdom [r, bounds]) ?_
  · intro l o _ _ u v
    exact book l o _ _ (x.sub y u) (x.sub y v)
  · intro _ _ u v on on'
    exact m (x.sub y u) (x.sub y v) on on' (by vdom [r, u.mem, v.mem])

lemma scan (ab : Ev (a ≤ b)) (dur : K.Bd 0 (b - a)) : PReach R.scene (z a) (z b) :=
  c.booked (D := R.scene.bends) (fun _ _ _ _ _ _ t => t.reach) ab dur

end Cruise

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
