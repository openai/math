module

public import OAI.Analysis.AsymptoticField.ChangeOfScale.Order
public import OAI.Analysis.AsymptoticField.StandardScale.ScaleSensitiveJetAlgebras
public import OAI.Analysis.AsymptoticField.Flow.Definition
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Descending calculus

Compatibility of values at all lifts over an open set (`Over`), with all
derivatives upstairs `M` (on moderate directions), gives descent of regularity
and full matching of jets (`Match`). See `Over.reg`, `Over.matchAt`.
We don't need to wrangle a priori uniformity: pointwise moderateness suffices.

Other tools: projecting integrals (`Rel.ci`) and ODE paths (`traj`).
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace ChangeOfScale.Zoom

open Filter Set
open scoped Topology FastNormed FastCol
open FastAv

variable [Zoom]

/-! ## Intervals

Use a clamped representative so we don't need to extrapolate. -/

section

variable {Y Y' F : Type} [Model Y (fun _ => F)] [Model Y' (fun _ => F)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ↑z[𝓡] Y] [↑z[MN Y F]]
  [NormedAddCommGroup Y'] [NormedSpace ↓z[𝓡] Y'] [↓z[MN Y' F]]

section
variable {a b : ↑z[𝓡]} {a' b' : ↓z[𝓡]} {f : ↑z[𝓡] → Y} {g : ↓z[𝓡] → Y'}

private theorem common_interval (ha : a ↡ a') (hb : b ↡ b')
    (hf : NearlyInternalOn f (uIcc a b))
    (h : ∀ ⦃t t'⦄, t ∈ uIcc a b → t ↡ t' → f t ↡ g t') :
    ∃ F, RepOn F f (uIcc a b) ∧ RepOn F g (uIcc a' b') := by
  obtain ⟨F, hf⟩ := hf
  obtain ⟨l, hl, hl'⟩ := ha.min hb
  obtain ⟨r, hr, hr'⟩ := ha.max hb
  refine ⟨fun i v => F i (max (l i) (min (r i) v)), ?_, ?_⟩
  · intro u t ht hu
    have hrep := ↑z[hl.max (hr.min hu)]
    rw [min_eq_right ht.2, max_eq_right ht.1] at hrep
    exact hf ht hrep
  · intro u t' ht' hu'
    obtain ⟨t, hu⟩ := lift_represents ↑z[𝓡] hu'
    have hrep := ↑z[hl.max (hr.min hu)]
    have hrep' := ↓z[hl'.max (hr'.min hu')]
    rw [min_eq_right ht'.2, max_eq_right ht'.1] at hrep'
    have ht : max (min a b) (min (max a b) t) ∈ uIcc a b :=
      ⟨le_max_left .., max_le inf_le_sup (min_le_left ..)⟩
    exact (h ht ⟨_, hrep, hrep'⟩).descend (hf ht hrep)

theorem ni_interval (ha : a ↡ a') (hb : b ↡ b')
    (hf : NearlyInternalOn f (uIcc a b))
    (h : ∀ ⦃t t'⦄, t ∈ uIcc a b → t ↡ t' → f t ↡ g t') :
    NearlyInternalOn g (uIcc a' b') := by
  obtain ⟨_, _, hg⟩ := common_interval ha hb hf h
  exact ⟨_, hg⟩

theorem Rel.ci (ha : a ↡ a') (hb : b ↡ b')
    (hf : NearlyInternalOn f (uIcc a b))
    (h : ∀ ⦃t t'⦄, t ∈ uIcc a b → t ↡ t' → f t ↡ g t') :
    intervalIntegral a b f ↡ intervalIntegral a' b' g := by
  obtain ⟨_, hf, hg⟩ := common_interval ha hb hf h
  obtain ⟨_, ha, ha'⟩ := ha
  obtain ⟨_, hb, hb'⟩ := hb
  obtain ⟨_, hm, hr⟩ := ↑z[exists_pos_rapid]
  exact ⟨_, ↑z[hf.ci ha hb hm hr], ↓z[hg.ci ha' hb' hm (rapid_switch hr)]⟩

end

/-! ## Projecting trajectories, using CI and near-internality -/

variable {a b : ↑z[𝓡]} {a' b' : ↓z[𝓡]}
variable {v : ↑z[𝓡] → Y → Y} {w : ↓z[𝓡] → Y' → Y'}
variable {f : ↑z[𝓡] → Y} {g : ↓z[𝓡] → Y'}

private theorem traj_link (ha : a ↡ a') (hb : b ↡ b')
    (hf : ↑z[CTraj v f (uIcc a b)]) (hv : NearlyInternalOn (fun t => v t (f t)) (uIcc a b))
    (h : ∀ ⦃t s⦄, t ∈ uIcc a b → t ↡ s → f t ↡ g s)
    (hd : ∀ ⦃t s⦄, t ∈ uIcc a b → t ↡ s → v t (f t) ↡ w s (g s)) :
    ↓z[CTraj w g (uIcc a' b')] := by
  let := wee
  refine ⟨ni_interval ha hb ↑z[hf.ni] h, ?_⟩
  have he (s) (hs : s ∈ uIcc a' b') :
      g s = ↓z[intervalIntegral a' s (fun t => w t (g t))] + g a' := by
    obtain ⟨t, ht, hr⟩ := ha.lift_uIcc hb hs
    have hs := ordConnected_uIcc.uIcc_subset left_mem_uIcc ht
    have hc : intervalIntegral a t
      (fun t => v t (f t)) ↡ intervalIntegral a' s (fun t => w t (g t)) :=
      ha.ci hr ↑z[hv.mono hs] (fun _ _ hu => hd (hs hu))
    rw [↑z[intervalIntegral_eq_sub (hf.ni.mono hs) (fun t hu => (hf.deriv t (hs hu)).mono hs)]] at hc
    exact sub_eq_iff_eq_add.mp (((h ht hr).sub (h left_mem_uIcc ha)).eq hc)
  intro s hs
  exact ((hasDerivWithinAt_intervalIntegral ordConnected_uIcc (ni_interval ha hb hv hd)
    left_mem_uIcc hs).add_const (g a')).congr he (he s hs)

/-- If a trajectory stays moderate, and projected velocity values there
are the desired ones, we obtain a projected trajectory. -/
theorem traj (ha : a ↡ a') (hb : b ↡ b')
    (hf : ↑z[CTraj v f (uIcc a b)]) (hv : NearlyInternalOn (fun t => v t (f t)) (uIcc a b))
    (hm : ∀ t ∈ uIcc a b, M (f t))
    (hd : ∀ ⦃t s y⦄, t ∈ uIcc a b → t ↡ s → f t ↡ y → v t (f t) ↡ w s y) :
    ∃ g, ↓z[CTraj w g (uIcc a' b')] ∧ ∀ ⦃t s⦄, t ∈ uIcc a b → t ↡ s → f t ↡ g s := by
  let := big
  have fibers {t u} {s : ↓z[𝓡]} (ht : t ∈ uIcc a b) (hu : u ∈ uIcc a b)
      (h1 : t ↡ s) (h2 : u ↡ s) : f u - f t ↡ (0 : Y') := by
    have hs := ordConnected_uIcc.uIcc_subset ht hu
    obtain ⟨r, hr, h⟩ := NearlyInternalOn.exists_cmag_sub_le (hf.ni.mono hs)
      (f' := fun t => v t (f t)) (fun t hr => (hf.deriv t (hs hr)).mono hs)
    obtain ⟨s', -, hrs⟩ := ha.exists_uIcc hb (hs hr)
    have hx := hd (hs hr) hrs ((hm _ (hs hr)).rel Y')
    have hh := (h2.sub h1).abs.mul hx.cmag
    rw [sub_self, abs_zero, zero_mul] at hh
    exact hh.of_le_zero h
  classical
  choose k hk hkr using fun s (hs : s ∈ uIcc a' b') => ha.lift_uIcc hb hs
  let g s := if hs : s ∈ uIcc a' b' then lower Y' (f (k s hs)) else 0
  have he {t s} (ht : t ∈ uIcc a b) (hr : t ↡ s) : f t ↡ g s := by
    obtain ⟨s', hs, hs'⟩ := ha.exists_uIcc hb ht
    obtain rfl := hr.eq hs'
    rw [show g s = _ from dite_eq_left hs]
    exact ((hm _ (hk s hs)).rel Y').of_sub (fibers (hk s hs) ht (hkr s hs) hr)
  exact ⟨g, traj_link ha hb hf hv @he (fun _ _ ht hr => hd ht hr (he ht hr)), @he⟩

theorem cflow_of_traj (ha : a ↡ a') (hb : b ↡ b')
    (hf : ↑z[CTraj v f (uIcc a b)]) (hv : NearlyInternalOn (fun t => v t (f t)) (uIcc a b))
    (hm : ∀ t ∈ uIcc a b, M (f t))
    (hd : ∀ ⦃t s y⦄, t ∈ uIcc a b → t ↡ s → f t ↡ y → v t (f t) ↡ w s y)
    {x' : Y'} (ha' : f a ↡ x') (h : ↓z[GoodFlow w a' b' x']) :
    f b ↡ cflow w a' b' x' := by
  obtain ⟨g, hg, hfg⟩ := traj ha hb hf hv hm hd
  rw [← ↓z[h.unique _ right_mem_uIcc _ hg ((hfg left_mem_uIcc ha).eq ha')]]
  exact hfg right_mem_uIcc hb

end

section

/-! ## Near-internality

A small-scale domain pulls back to all big-scale lifts. If values project everywhere
there, near-internality descends by taking the same representative.
-/

variable (X : Type) {X' E : Type} [Model X (fun _ => E)] [Model X' (fun _ => E)]

/-- Full pullback by projection. -/
def roof (S : Set X') : Set X := {x | ∃ x' ∈ S, x ↡ x'}

variable {X}

theorem Rel.roof {x : X} {x' : X'} (hx : x ↡ x') {S : Set X'} (h : x' ∈ S) :
    x ∈ roof X S := ⟨_, h, hx⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ↑z[𝓡] X] [↑z[MN X E]]
  [NormedAddCommGroup X'] [NormedSpace ↓z[𝓡] X'] [↓z[MN X' E]]

theorem roof_open {S : Set X'} (h : IsOpen S) : IsOpen (roof X S) := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨x', hx', hx⟩
  obtain ⟨ε, he, hs⟩ := Metric.isOpen_iff.mp h x' hx'
  obtain ⟨u, hu, hu'⟩ := ↓z[NormedField.exists_norm_lt 𝓡 he]
  let r := raise ↑z[𝓡] |u|
  have hr : r ↡ |u| := rel_raise _ _
  have hr0 := hr.pos (abs_pos.mpr (norm_pos_iff.mp hu))
  refine ⟨‖r‖, norm_pos_iff.mpr hr0.ne', fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hl : ↑z[cmag (y - x) ≤ r] := le_of_not_gt fun g =>
    hy.not_ge ↑z[by simpa using norm_mono hr0.le g.le]
  have hm : M y := by simpa using (m_of_le hr.m hl).add hx.m
  obtain ⟨y', hy⟩ := hm.exists X'
  apply hy.roof
  apply hs
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt _ hu'
  let := wee
  simpa [norm_abs_eq_norm] using norm_mono (cmag_nonneg _) ((hy.sub hx).cmag.le hr hl)

theorem forall₂_raise (ws : List X') : List.Forall₂ Rel (ws.map (raise X)) ws := by
  induction ws with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (rel_raise _ _) ih

variable {Y Y' F : Type} [Model Y (fun _ => F)] [Model Y' (fun _ => F)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ↑z[𝓡] Y] [↑z[MN Y F]]
  [NormedAddCommGroup Y'] [NormedSpace ↓z[𝓡] Y'] [↓z[MN Y' F]]

/-- Compatibility on `S`, testing all lifts. -/
def Over (S : Set X') (f : X → Y) (g : X' → Y') : Prop :=
  ∀ ⦃x x'⦄, x' ∈ S → x ↡ x' → f x ↡ g x'

theorem Over.ni {f : X → Y} {g : X' → Y'} {S : Set X'}
    (h : Over S f g) (hf : NearlyInternalOn f (roof X S)) : NearlyInternalOn g S := by
  obtain ⟨H, hf⟩ := hf
  refine ⟨H, fun u x' hx' hu' => ?_⟩
  obtain ⟨x, hu⟩ := lift_represents X hu'
  have hx : x ↡ x' := ⟨_, hu, hu'⟩
  exact (h hx' hx).descend (hf (hx.roof hx') hu)

/-! ## Linearity -/

variable {x y : X} {x' : X'}

theorem Rel.kernel_linear (A : X →L[↑z[𝓡]] Y)
    (ha : ∀ v : X, M v → M (A v)) (hx : x ↡ (0 : X')) :
    A x ↡ (0 : Y') := by
  obtain ⟨v, hv, e⟩ := ↑z[cmag_scale_unit x]
  obtain ⟨_, hv'⟩ := (ha v (m_of_le M.one hv)).exists Y'
  simpa only [← map_smul, e, ↓z[cmag_zero], zero_smul] using hx.cmag.smul hv'

theorem linear_descend [↓z[FiniteDimensional 𝓡 X']] (A : X →L[↑z[𝓡]] Y)
    (ha : ∀ v : X, M v → M (A v)) :
    ∃ B : X' →L[↓z[𝓡]] Y', ∀ ⦃v w⦄, v ↡ w → A v ↡ B w := by
  let b (w : X') := lower Y' (A (raise X w))
  have hb {v : X} {w : X'} (hv : v ↡ w) : A v ↡ b w := by
    have hw := rel_raise X w
    refine ((ha _ hw.m).rel Y').of_sub ?_
    rw [← map_sub]
    exact Rel.kernel_linear (X' := X') A ha (by simpa using hv.sub hw)
  let B : X' →ₗ[↓z[𝓡]] Y' :=
    { toFun := b
      map_add' v w := by
        have hv := rel_raise X v
        have hw := rel_raise X w
        exact (hb (hv.add hw)).eq (by rw [map_add]; exact (hb hv).add (hb hw))
      map_smul' c v := by
        have hc := rel_raise ↑z[𝓡] c
        have hv := rel_raise X v
        exact (hb (hc.smul hv)).eq (by rw [map_smul]; exact hc.smul (hb hv)) }
  exact ⟨B.toContinuousLinearMap, @hb⟩

/-! ## Regular, with all derivatives moderate -/

/-- Pointwise moderation condition on all derivatives. -/
def Bounds (f : X → Y) (x : X) : Prop :=
  ∀ vs : List X, (∀ v ∈ vs, M v) → M ↑z[cds univ vs f x]

variable {f : X → Y} {S : Set X'}

/-- Regularity and moderateness of derivatives above `S`. -/
structure MReg (S : Set X') (f : X → Y) : Prop where
  base : IsOpen S
  reg : ↑z[RegularOn f (roof X S)]
  bounds : ∀ x ∈ roof X S, Bounds f x

/-- VJet control at moderate inverse scale gives moderateness of derivatives. -/
theorem bounds_vjet {r a : ↑z[𝓡]} (hf : ↑z[VJet .arch (VScale.arch.ball r) f x a])
    (hr : r ≠ 0) (hm : M r⁻¹) (ha : M a) : Bounds f x := by
  let := big
  intro vs hv
  induction vs using List.reverseRecOn generalizing f a with
  | nil => exact m_of_arch ha hf.eval
  | append_singleton vs v ih =>
    simp only [List.forall_mem_append, List.forall_mem_singleton] at hv
    rw [cds_append]
    refine ih (hf.offset.dirDerivWithin_span ?_) ((hv.2.cmag.mul hm).mul ha) hv.1
    refine .of_scaled ?_ (VScale.arch.into_ball r)
    rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
    exact VScale.arch.refl _

section

omit [↑z[MN Y F]] [NormedSpace ℝ F] in
private theorem MReg.step (hf : MReg S f) {v} (hv : M v) :
    MReg S ↑z[dirDerivWithin univ v f] := by
  let := big
  refine ⟨hf.base, hf.reg.cds_univ (roof_open hf.base) [v], fun y hy vs h => ?_⟩
  rw [← cds_singleton, ← cds_append]
  exact hf.bounds _ hy _ (by simpa [or_imp, forall_and, hv] using h)

omit [↑z[MN X E]] [↓z[MN X' E]] [↑z[MN Y F]] [NormedSpace ℝ E]
  [NormedSpace ↓z[𝓡] X'] [NormedSpace ℝ F] in
private theorem MReg.df (hf : MReg S f) (hx : x ∈ roof X S) (v) (hv : M v) :
    M ↑z[fderiv 𝓡 f x v] := by
  let := big
  rw [← dirDerivWithin_univ]
  exact hf.bounds _ hx [v] (by simpa using hv)

end

variable [FiniteDimensional ℝ F]

/-- Key MVT: changing lift doesn't change projected value. -/
private theorem MReg.fiber (hf : MReg S f)
    (hx' : x' ∈ S) (hx : x ↡ x') (hy : y ↡ x') :
    f y - f x ↡ (0 : Y') := by
  have hyx : y - x ↡ (0 : X') := by simpa using hy.sub hx
  let := big
  have hu (t : 𝓡) (ht : t ∈ Icc 0 1) : x + t • (y - x) ∈ roof X S := by
    rw [← uIcc_of_le zero_le_one] at ht
    obtain ⟨t', -, ht⟩ := Rel.zero.exists_uIcc .one ht
    exact Rel.roof (by simpa using hx.add (ht.smul hyx)) hx'
  obtain ⟨t, ht, h⟩ := exists_cmag_line hf.reg.ni
    (fun _ hz => hf.reg.diff.differentiableAt ((roof_open hf.base).mem_nhds hz)) hu
  have h0 := Rel.kernel_linear (Y' := Y') _ (hf.df (hu _ ht)) hyx
  have hm := h0.cmag
  rw [↓z[cmag_zero]] at hm
  exact hm.of_le_zero h

variable (X' Y') in
/-- A candidate projection of a function. -/
def shadow (f : X → Y) (x' : X') := lower Y' (f (raise X x'))

theorem MReg.shadow_over (hf : MReg S f) : Over S f (shadow X' Y' f) := by
  intro x x' hx' hx
  have hv := rel_raise X x'
  have hm := hf.bounds _ (hv.roof hx') [] (by simp)
  exact (hm.rel Y').of_sub (hf.fiber hx' hv hx)

/-! ## Descending derivatives

Construct tentative derivative field `D` downstairs; show it's the derivative
by descending the increment formula. The construction of `D` effectively uses
moderateness through order two (`MReg.fiber` applied to derivative).
-/

variable [↓z[FiniteDimensional 𝓡 X']]

private theorem make_linear (hf : MReg S f) :
    ∃ D : X' → X' →L[↓z[𝓡]] Y', ∀ ⦃v w⦄, v ↡ w →
      Over S ↑z[dirDerivWithin univ v f] (fun x' => D x' w) := by
  let := big
  choose D hD using fun x' (hx : x' ∈ S) =>
    linear_descend (X' := X') (Y' := Y') _ (hf.df ((rel_raise X x').roof hx))
  classical
  refine ⟨fun x' => if h : x' ∈ S then D x' h else 0, ?_⟩
  intro v w hv x x' hx' hx
  simp only [dite_eq_left hx']
  have hbase : dirDerivWithin univ v f (raise X x') ↡ D x' hx' w := by
    rw [dirDerivWithin_univ]
    exact hD x' hx' hv
  exact hbase.of_sub ((hf.step hv.m).fiber hx' (rel_raise _ _) hx)

variable {g : X' → Y'}

omit [FiniteDimensional ℝ F] in
private theorem dlinear (h : Over S f g) (hs : IsOpen S) (hf : ↑z[RegularOn f (roof X S)])
    {D : X' → X' →L[↓z[𝓡]] Y'}
    (hD : ∀ ⦃v w⦄, v ↡ w → Over S ↑z[dirDerivWithin univ v f] (fun x' => D x' w)) :
    ∀ x' ∈ S, HasFDerivAt g (D x') x' := by
  have hr (v : X) : ↑z[RegularOn (dirDerivWithin univ v f) (roof X S)] :=
    ↑z[hf.cds_univ (roof_open hs) [v]]
  intro x' hx'
  refine ↓z[(hasFDerivWithinAt_of_intervalIntegral_segment (.of_isOpen hs)
    (fun w => (hD (rel_raise X w)).ni ↑z[(hr _).ni]) ?_ hx').hasFDerivAt (hs.mem_nhds hx')]
  intro z' w hm
  let := big
  let z := raise X z'
  let v := raise X w
  have hz : z ↡ z' := rel_raise _ _
  have hv : v ↡ w := rel_raise _ _
  have ml : MapsTo (fun t => z + t • v) (uIcc (0 : 𝓡) 1) (roof X S) := by
    intro t ht
    obtain ⟨t', ht', ht⟩ := Rel.zero.exists_uIcc .one ht
    exact (hz.add (ht.smul hv)).roof (hm ht')
  have big_ci : intervalIntegral 0 1
    (fun t => dirDerivWithin univ v f (z + t • v)) = f (z + v) - f z := by
    refine (intervalIntegral_congr ?_).trans
      (intervalIntegral_dirDerivWithin_segment hf.ni hf.diff ml)
    intro t ht
    beta_reduce
    exact (cds_of_mem_nhds ((roof_open hs).mem_nhds (ml ht)) [v]).symm
  have hc : intervalIntegral 0 1 (fun t => dirDerivWithin univ v f (z + t • v)) ↡
      intervalIntegral 0 1 (fun t => D (z' + t • w) w) := by
    refine Rel.zero.ci .one ((hr v).ni.comp (by fun_prop) ml) ?_
    intro t t' htb ht
    obtain ⟨_, ht', htu⟩ := Rel.zero.exists_uIcc .one htb
    exact hD hv (hm (ht.eq htu ▸ ht')) (hz.add (ht.smul hv))
  rw [big_ci] at hc
  exact hc.eq ((h (by simpa using hm right_mem_uIcc) (hz.add hv)).sub
    (h (by simpa using hm left_mem_uIcc) hz))

private theorem Over.deriv (h : Over S f g) (hf : MReg S f) :
    ↓z[DifferentiableOn 𝓡 g S] ∧
      ∀ ⦃v w⦄, v ↡ w → Over S ↑z[dirDerivWithin univ v f] ↓z[dirDerivWithin univ w g] := by
  obtain ⟨D, hD⟩ := make_linear (Y' := Y') hf
  have hd := dlinear h hf.base hf.reg hD
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
  intro v w hv x x' hx' hx
  have de : ↓z[dirDerivWithin univ w g x'] = D x' w := by
    let := wee
    rw [dirDerivWithin_univ, (hd x' hx').fderiv]
  rw [de]
  exact hD hv hx' hx

private theorem Over.jets (h : Over S f g) (hf : MReg S f)
    {vs : List X} {ws : List X'} (hvw : List.Forall₂ Rel vs ws) :
    MReg S ↑z[cds univ vs f] ∧ Over S ↑z[cds univ vs f] ↓z[cds univ ws g] := by
  induction hvw with
  | nil => exact ⟨hf, h⟩
  | cons hv _ ih => exact ⟨ih.1.step hv.m, (ih.2.deriv ih.1).2 hv⟩

/-- Regularity descends under `MReg` and compatibility of values. -/
theorem Over.reg (h : Over S f g) (hf : MReg S f) : ↓z[RegularOn g S] := by
  let := wee
  refine (regularOn_iff_cds hf.base.uniqueDiffOn).mpr fun ws => ?_
  obtain ⟨hm, hj⟩ := h.jets hf (forall₂_raise ws)
  have hd := (hj.deriv hm).1
  have hi := hj.ni ↑z[hm.reg.ni]
  exact ⟨hi.congr (fun _ hx => cds_of_mem_nhds (hf.base.mem_nhds hx) _),
    hd.congr (fun _ hx => cds_of_mem_nhds (hf.base.mem_nhds hx) _)⟩

/-- Full matching of jets at a pair of points. -/
def Match (f : X → Y) (g : X' → Y') (x : X) (x' : X') : Prop :=
  ∀ ⦃vs ws⦄, List.Forall₂ Rel vs ws → cds univ vs f x ↡ cds univ ws g x'

/-- Pointwise full compatibility of derivatives. -/
theorem Over.matchAt (h : Over S f g) (hs : IsOpen S) (hf : ↑z[RegularOn f (roof X S)])
    (hb : ∀ z ∈ roof X S, Bounds f z)
    (hx : x ↡ x') (hs' : x' ∈ S) :
    Match f g x x' :=
  fun _ _ hv => (h.jets ⟨hs, hf, hb⟩ hv).2 hs' hx

end

namespace Match

variable {X X' E : Type} [Model X (fun _ => E)] [Model X' (fun _ => E)]
  [NormedAddCommGroup X] [NormedSpace ↑z[𝓡] X]
  [NormedAddCommGroup X'] [NormedSpace ↓z[𝓡] X']
variable {Y Y' F : Type} [Model Y (fun _ => F)] [Model Y' (fun _ => F)]
  [NormedAddCommGroup Y] [NormedSpace ↑z[𝓡] Y]
  [NormedAddCommGroup Y'] [NormedSpace ↓z[𝓡] Y']
variable {f : X → Y} {g : X' → Y'} {x : X} {x' : X'}

theorem value (h : Match f g x x') : f x ↡ g x' := h .nil

theorem cd (h : Match f g x x') {v : X} {w : X'} (hv : v ↡ w) :
    dirDerivWithin univ v f x ↡ dirDerivWithin univ w g x' := h (.cons hv .nil)

theorem fderiv (h : Match f g x x') {v : X} {w : X'} (hv : v ↡ w) :
    fderiv 𝓡 f x v ↡ fderiv 𝓡 g x' w := by
  simpa only [dirDerivWithin_univ] using h.cd hv

theorem congr (h : Match f g x x') {f' : X → Y} {g' : X' → Y'}
    (hf : f' =ᶠ[𝓝 x] f) (hg : g' =ᶠ[𝓝 x'] g) : Match f' g' x x' := by
  intro vs ws hv
  rw [↑z[cds_congr_nhds hf], ↓z[cds_congr_nhds hg]]
  exact h hv

end Match

end ChangeOfScale.Zoom

end

end OAI.Analysis.AsymptoticField
