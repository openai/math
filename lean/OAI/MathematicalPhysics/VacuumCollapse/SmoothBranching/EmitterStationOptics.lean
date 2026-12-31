module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterStationConcord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Geometric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJInput
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerBase
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Ray concordance and sliced returns

See `Concord` for the ray/slope passage API. Here we also set up
its specialization to a discretely self-similar chamber, including
intertwining contact returns and reading the affine seam exponent from
the contact multiplier. See `Emitter.Facet.Day`.

We finish with chaining lemmas for repeating a short return. In
particular the same classification of trapping applies to long
returns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions

section
namespace Bichar

open _root_.Set _root_.Filter Coord
open Slope hiding Lives aff
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {g : Met} {s t : ℝ} {z : Z} {e : Phase}

public lemma toSlope_normed (g : Met) (s : ℝ) (e : Phase) :
    toSlope g s (normed e) = toSlope g s e :=
  Prod.ext rfl (vel_dir ..)

public lemma ofSlope_eq (g : Met) (s : ℝ) (z : Z) :
    ofSlope g s z = normed (z.1, mom (g (pos s z)) (vec z)) := rfl

public lemma Regular.isMetricAt_two {x : V 4} (h : Regular g x) :
    IsMetricAt 2 g x :=
  ⟨h.cd, h.sliced_near.mono fun _ a => a.isSymm, h.sliced.det_ne⟩

namespace Optics

lemma nu (hz : b g s z = 0) : bil (g (pos s z)) (vec z) (vec z) = 0 := neg_eq_zero.mp hz

lemma cdP (h : Regular g (tx s e.1)) (hp : e.2 ≠ 0) :
    ContDiffAt ℝ 2 (toSlope g s) e :=
  let hg := h.cd.comp e (contDiffAt_const.tx contDiffAt_fst)
  let hv := (cd_vel h.sliced hp).comp e (hg.prodMk contDiffAt_snd)
  contDiffAt_fst.prodMk hv

lemma cdL (h : Regular g (pos s z)) (hz : b g s z = 0) :
    ContDiffAt ℝ 2 (ofSlope g s) z := by
  have hg := h.cd.comp z (contDiffAt_const.tx contDiffAt_fst)
  have hv : ContDiffAt ℝ 2 vec z := contDiffAt_const.tx contDiffAt_snd
  have hd := cd_mom.contDiffAt.comp z (hg.prodMk hv)
  exact (cd_normed (mom_ne h.sliced (nu hz) zero_lt_one)).comp z (contDiffAt_fst.prodMk hd)

lemma nullP (h : Regular g (tx s e.1)) (hp : e.2 ≠ 0) : b g s (toSlope g s e) = 0 :=
  neg_eq_zero.mpr (tang_null h.sliced hp)

lemma unitL (h : Regular g (pos s z)) (hz : b g s z = 0) : rad (ofSlope g s z).2 = 1 :=
  rad_normed (mom_ne h.sliced (nu hz) zero_lt_one)

lemma LP (h : Regular g (tx s e.1)) (hp : e.2 ≠ 0) :
    ofSlope g s (toSlope g s e) = normed e := by
  rw [ofSlope_eq, ← normed_rescale (neg_pos.mpr (aff_neg h.sliced hp))]
  exact congrArg normed (Prod.ext rfl (mom_tang h.sliced hp))

lemma PL (h : Regular g (pos s z)) (hz : b g s z = 0) :
    toSlope g s (ofSlope g s z) = z := by
  rw [ofSlope_eq, toSlope_normed]
  have hv := tang_mom h.sliced (nu hz) zero_lt_one
  rw [show vec z 0 = 1 from rfl, one_smul] at hv
  refine Prod.ext rfl ?_
  simpa only [tang, vec, toSlope, pos, sp_tx] using congrArg sp hv

-- Normalize at the price of adding a multiple of velocity.

lemma normalize {V B : ℝ → SmoothBranching.V 4} {G : SmoothBranching.V 4}
    (hd : HasDerivAt B (-(B t 0) • G) t)
    (hv : ∀ᶠ u in 𝓝 t, 0 < B u 0 ∧ B u = B u 0 • V u) :
    HasDerivAt V (-G + G 0 • V t) t := by
  obtain ⟨ht, he⟩ := hv.self_of_nhds
  have h := hasDerivAt_pi.mp hd 0
  rw [Pi.smul_apply, smul_eq_mul] at h
  replace h := (h.inv ht.ne').smul hd
  have hd' : -(-(B t 0) * G 0) / (B t 0)^2 = G 0 * (B t 0)⁻¹ := by field_simp
  have ht' : (B t 0)⁻¹ • B t = V t := inv_smul_eq_iff₀ ht.ne' |>.2 he
  rw [Pi.inv_apply, neg_smul, smul_neg, inv_smul_smul₀ ht.ne', hd', mul_smul, ht'] at h
  exact h.congr_of_eventuallyEq (hv.mono fun u a =>
    ((inv_smul_eq_iff₀ a.1.ne').2 a.2).symm)

abbrev P (g : Met) (s : ℝ) (e : Phase) (u : ℝ) := toSlope g u (ray g s e u)
abbrev B (g : Met) (s : ℝ) (e : Phase) (u : ℝ) := beam g u (ray g s e u)

variable [CurvatureAPI]

lemma dB (h : Lives g s e t) :
    HasDerivAt (B g s e)
      (-(B g s e t 0) • gamma g t (P g s e t)) t := by
  have hd := h.parallel
  have he : B g s e t = B g s e t 0 • vec (P g s e t) :=
    light_eq h.finish.1.sliced h.finish.2
  unfold B at he
  rw [he, christApply_smul_right, ← neg_smul] at hd
  exact hd

lemma dP (h : Lives g s e t) :
    HasDerivAt (P g s e) (rhs g (t, P g s e t)) t := by
  let F := P g s e
  have dx : HasDerivAt (fun u => pos u (F u)) (vec (F t)) t := h.base_deriv
  have dv : HasDerivAt (fun u => vec (F u))
      (-gamma g t (F t) + q g t (F t) • vec (F t)) t :=
    normalize (dB h) (h.eventually_end.mono fun _ a =>
      ⟨beam_pos a.finish, light_eq a.finish.1.sliced a.finish.2⟩)
  have hd := dx.sp.prodMk dv.sp
  simp only [sp_add, sp_neg, sp_smul, vec, pos, sp_tx] at hd
  exact hd

variable [Slope.API]

lemma project (h : Lives g s e t) :
    Slope.Lives g s (toSlope g s e) t ∧
      flow g s (toSlope g s e) t = P g s e t := by
  have sol : (evol g).Sol (P g s e) (uIcc s t) := fun u hu =>
    ⟨(h.sub hu).finish.1.isMetricAt_two, (dP (h.sub hu)).hasDerivWithinAt⟩
  have hf := (evol_good g).eq_of_sol isPreconnected_Icc sol left_mem_uIcc right_mem_uIcc
  have he : P g s e s = toSlope g s e := by rw [P, ray_self]
  rw [he] at hf
  exact ⟨⟨_, sol, he⟩, hf⟩

variable [AffAPI]

lemma ratio (h : Lives g s e t) :
    theta g s (toSlope g s e) t =
      aff (g (tx s e.1)) e.2 / aff (g (tx t (ray g s e t).1)) (ray g s e t).2 := by
  let F u := theta g s (toSlope g s e) u * B g s e u 0
  have hd (u) (hu : u ∈ uIcc s t) : HasDerivWithinAt F 0 (uIcc s t) u := by
    obtain ⟨ha, hb⟩ := project (h.sub hu)
    have hv := hasDerivAt_pi.mp (dB (h.sub hu)) 0
    have hi := ha.theta_deriv.mul hv
    rw [hb, Pi.smul_apply, smul_eq_mul, ← q, neg_mul, mul_right_comm _ (q ..), mul_assoc, mul_neg,
      add_neg_cancel] at hi
    exact hi.hasDerivWithinAt
  have hc := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ => 0) hd (by simp) left_mem_uIcc right_mem_uIcc
  apply (eq_div_iff (aff_neg h.finish.1.sliced h.finish.2).ne).2
  have he : F t = F s := by simpa [sub_eq_zero] using hc
  simpa [F, B, beam, light_time, theta_refl] using he

omit [CurvatureAPI] in
lemma path (h : Slope.Lives g s z t) (hz : b g s z = 0)
    (hg : ∀ u ∈ uIcc s t, Regular g (pos u (flow g s z u))) :
    GeoPath g (uIcc s t)
      (fun u => pos u (flow g s z u))
      (fun u => (theta g s z u)⁻¹ • vec (flow g s z u)) where
  regular := hg
  null u hu := by
    have hb : b g u (flow g s z u) = 0 := by rw [(h.sub hu).b_flow, hz, zero_mul]
    rw [bil_smul_smul, nu hb, mul_zero]
  pos u _ := mul_pos (inv_pos.mpr (theta_pos ..)) zero_lt_one
  deriv u hu := by
    have hn := (theta_pos g s z u).ne'
    refine ⟨theta g s z u, ?_⟩
    rw [smul_inv_smul₀ hn, christApply_smul_right, ← gamma]
    have a := h.sub hu
    refine ⟨a.deriv_pos.hasDerivWithinAt, ?_⟩
    have hd := (a.theta_deriv.inv hn).smul a.deriv_vec
    have he : ∀ q : ℝ, -(theta g s z u * q) / (theta g s z u) ^ 2 =
        -((theta g s z u)⁻¹ * q) := by intro; field_simp
    rw [Pi.inv_apply, he, neg_smul, mul_smul, smul_add, smul_neg, add_neg_cancel_right] at hd
    exact hd.hasDerivWithinAt

lemma liftPath (h : Slope.Lives g s z t) (hz : b g s z = 0)
    (hg : ∀ u ∈ uIcc s t, Regular g (pos u (flow g s z u))) :
    Lives g s (ofSlope g s z) t := by
  have hp := ((path h hz hg).ham.endpoint isPreconnected_Icc left_mem_uIcc right_mem_uIcc).1
  rw [flow_self, theta_refl, inv_one, one_smul, launchPhase, pos, sp_tx] at hp
  exact lives_normed.mpr hp

public lemma concord : Concord where
  toSlope_diff h hp := (cdP h hp).differentiableAt (by decide)
  ofSlope_diff h hz := (cdL h hz).differentiableAt (by decide)
  b_toSlope := nullP
  rad_ofSlope := unitL
  ofSlope_toSlope := LP
  toSlope_ofSlope := PL
  lives_toSlope h := (project h).1
  flow_toSlope h := (project h).2
  theta_toSlope := ratio
  lives_ofSlope := liftPath

end Optics
end Bichar
end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Bichar.Optics.concord

@[expose] section

namespace Emitter.Facet

open _root_.Set _root_.Filter Coord Bichar
open Slope hiding Lives aff
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ### A period of the contracting chamber -/

/-- Discrete self-similarity, in physical variables. -/
def Turn (g : Met) (T : ℝ) : Prop :=
  window g T (Real.exp (-T)) = g

abbrev Hull (D : Set (V 3)) : Set (V 4) := sp ⁻¹' D

/-- A period, and the relation between a normalized and physical metric.

There is slight flexibility in that the relation need only hold in the germ
of a spatial disk. -/
structure Day (D : Set (V 3)) (T : ℝ) (i g : Met) : Prop where
  turn : Turn g T
  reg : ∀ x ∈ Hull D, Regular i x
  germ : ∀ x ∈ Hull D, g =ᶠ[𝓝 x] contracting 0 i

variable {D : Set (V 3)} {i g : Met} {T s t : ℝ} {e : Phase} {z : Z} {x : V 4}

namespace Turn

lemma shift (p : Turn g T) (x : V 4) :
    g (tx T 0 + x) = Real.exp (-T) ^ 2 • g x :=
  (inv_smul_eq_iff₀ (pow_ne_zero _ (Real.exp_ne_zero _))).mp (congrFun p x)

lemma of_shift (p : ∀ x : V 4, g (tx T 0 + x) = Real.exp (-T) ^ 2 • g x) :
    Turn g T :=
  funext fun x => (inv_smul_eq_iff₀ (pow_ne_zero _ (Real.exp_ne_zero _))).mpr (p x)

lemma zero (g : Met) : Turn g 0 :=
  of_shift (fun x => by simp)

lemma add (p : Turn g s) (q : Turn g t) : Turn g (s + t) :=
  of_shift (fun x => by
    rw [show tx (s+t) (0 : V 3) = tx s 0 + tx t 0 by rw [← tx_add, zero_add],
      add_assoc, p.shift, q.shift, neg_add, Real.exp_add, mul_pow, mul_smul])

lemma rep (p : Turn g T) (n : ℕ) : Turn g (n * T) := by
  induction n with
  | zero => simpa using zero g
  | succ n ih => simpa [add_mul] using ih.add p

lemma seam (p : Turn g T) (x : V 3) :
    g (tx T x) = Real.exp (-T) ^ 2 • g (tx 0 x) := by
  simpa [← tx_add] using p.shift (tx 0 x)

lemma seam_toSlope (p : Turn g T) (e : Phase) :
    toSlope g T e = toSlope g 0 e := by
  rw [toSlope, p.seam, vel_scale (pow_pos (Real.exp_pos _) _)]
  rfl

lemma of_periodic (p : Function.Periodic i (tx T 0)) :
    Turn (contracting 0 i) T := by
  refine of_shift (fun x => ?_)
  rw [add_comm, contracting, p, contracting, smul_smul, ← Real.exp_nat_mul, ← Real.exp_add]
  simp only [Pi.add_apply, stamp, Pi.zero_apply, add_zero, tx_zero]
  push_cast
  rw [neg_add, mul_add, add_comm]

end Turn

lemma regular_contracting (h : Regular i x) :
    Regular (contracting 0 i) x where
  cd := by
    unfold contracting stamp
    exact (contDiffAt_const.mul
      ((contDiff_apply ℝ ℝ 0).contDiffAt.neg.add contDiffAt_const)).exp.smul h.cd
  sliced_near := h.sliced_near.mono fun _ h => h.smul (Real.exp_pos _)

namespace Day

lemma subset (d : Day D T i g) {E : Set (V 3)} (h : E ⊆ D) :
    Day E T i g :=
  ⟨d.turn, fun x hx => d.reg x (h hx), fun x hx => d.germ x (h hx)⟩

lemma rep (d : Day D T i g) (n : ℕ) : Day D (n*T) i g :=
  ⟨d.turn.rep n, d.reg, d.germ⟩

lemma regular (d : Day D T i g) (x : V 4) (hx : x ∈ Hull D) : Regular g x :=
  (regular_contracting (d.reg x hx)).congr (d.germ x hx)

lemma atSlice (d : Day D T i g) (s : ℝ) {x : V 3} (hx : x ∈ D) : Regular g (tx s x) :=
  d.regular _ (show sp (tx s x) ∈ D by simpa)

private lemma zone (d : Day D T i g) :
    ∃ U : Set (V 4), IsOpen U ∧ Hull D ⊆ U ∧
      (∀ x ∈ U, Regular i x) ∧ (∀ x ∈ U, Regular g x) ∧
      (∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ g x = r • i x) := by
  let U := {x | Regular i x ∧ Regular g x ∧ g =ᶠ[𝓝 x] contracting 0 i}
  exact ⟨U,
    isOpen_iff_mem_nhds.mpr fun x hx =>
      hx.1.eventually.and (hx.2.1.eventually.and hx.2.2.eventually_nhds),
    fun x hx => ⟨d.reg x hx, d.regular x hx, d.germ x hx⟩,
    fun _ h => h.1, fun _ h => h.2.1, fun _ h => ⟨_, Real.exp_pos _, h.2.2.self_of_nhds⟩⟩

lemma convertRay (d : Day D T i g) (h : Through i (Hull D) s e t) :
    Lives g s e t ∧ ray g s e t = ray i s e t := by
  obtain ⟨_, ho, hu, _, hg, hc⟩ := d.zone
  obtain ⟨a, b⟩ := (h.mono hu).conformal ho hg hc
  exact ⟨a.lives, b⟩

lemma convertBack (d : Day D T i g) (h : Through g (Hull D) s e t) :
    Through i (Hull D) s e t := by
  obtain ⟨_, ho, hu, hi, hg, hc⟩ := d.zone
  have a := (through_conformal ho hi hg hc).mp (h.mono hu)
  refine ⟨a.lives, fun u hm => ?_⟩
  rw [← ((a.sub hm).conformal ho hg hc).2]
  exact h.mem u hm

variable [Concord]

lemma project (d : Day D T i g) (h : Through i (Hull D) s e t) :
    Slope.Lives g s (toSlope g s e) t ∧
      flow g s (toSlope g s e) t = toSlope g t (pRay i s e t) := by
  obtain ⟨hl, he⟩ := d.convertRay h
  exact ⟨hl.lives_toSlope, by rw [hl.flow_toSlope, he, pRay, toSlope_normed]⟩

lemma stays (d : Day D T i g) (h : Through i (Hull D) s e t) :
    Stays g s (toSlope g s e) t D := by
  refine ⟨(d.project h).1, fun u hu => ?_⟩
  rw [(d.project (h.sub hu)).2]
  have hx : sp (tx u (ray i s e u).1) ∈ D := h.mem u hu
  rw [sp_tx] at hx
  exact hx

lemma through (d : Day D T i g) (h : Stays g s z t D) (hn : b g s z = 0) :
    Through i (Hull D) s (ofSlope g s z) t := by
  have hl := h.lives.lives_ofSlope hn fun u hu => d.atSlice u (h.mem u hu)
  refine d.convertBack ⟨hl, fun u hu => ?_⟩
  have he : toSlope g s (ofSlope g s z) = z :=
    (d.atSlice s h.start).toSlope_ofSlope hn
  have hf := (hl.sub hu).flow_toSlope
  rw [he] at hf
  have hx := h.mem u hu
  rw [hf] at hx
  change sp (tx u _) ∈ D
  rw [sp_tx]
  exact hx

lemma end_eq (d : Day D T i g) (h : Through i (Hull D) 0 e T) :
    flow g 0 (toSlope g 0 e) T = toSlope g 0 (pRay i 0 e T) :=
  (d.project h).2.trans (d.turn.seam_toSlope _)

lemma end_germ (d : Day D T i g) (h : Through i (Hull D) 0 e T) :
    (fun x => flow g 0 (toSlope g 0 x) T) =ᶠ[𝓝 e] fun x => toSlope g 0 (pRay i 0 x T) := by
  obtain ⟨_, ho, hu, _, hg, hc⟩ := d.zone
  apply ((tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    ((h.mono hu).eventually ho)).mono
  intro x hx
  change Through _ _ 0 x T at hx
  dsimp only
  obtain ⟨a, hb⟩ := hx.conformal ho hg hc
  rw [a.lives.flow_toSlope, hb, d.turn.seam_toSlope, pRay, toSlope_normed]

end Day

/-- A passing state, in slope coordinates. -/
def pass (D : Set (V 3)) (g : Met) (T : ℝ) : Set Z :=
  {z | Stays g 0 z T D ∧ b g 0 z = 0}

/-- A fixed return. -/
def loop (D : Set (V 3)) (g : Met) (T : ℝ) : Set Z :=
  {z ∈ pass D g T | flow g 0 z T = z}

/-- Analog of `pass` in bicharacteristic coordinates. -/
structure Span (D : Set (V 3)) (i : Met) (T : ℝ) (e : Phase) : Prop where
  unit : rad e.2 = 1
  through : Through i (Hull D) 0 e T

/-- Analog of `loop`. -/
structure Loop (D : Set (V 3)) (i : Met) (T : ℝ) (e : Phase) : Prop
    extends Span D i T e where
  fixed : pRay i 0 e T = e

lemma Span.start (h : Span D i T e) : e.1 ∈ D := by
  have a : sp (tx 0 e.1) ∈ D := h.through.start
  rwa [sp_tx] at a

lemma Span.finish (h : Span D i T e) : (pRay i 0 e T).1 ∈ D := by
  have a : sp (tx T (pRay i 0 e T).1) ∈ D := h.through.finish
  rwa [sp_tx] at a

namespace Day

variable [Concord] (d : Day D T i g)
include d

lemma project_span (h : Span D i T e) :
    toSlope g 0 e ∈ pass D g T ∧ ofSlope g 0 (toSlope g 0 e) = e :=
  let a := d.atSlice 0 h.start
  let hp := h.through.lives.start.2
  ⟨⟨d.stays h.through, a.b_toSlope hp⟩, (a.ofSlope_toSlope hp).trans (normed_eq h.unit)⟩

lemma lift_pass (h : z ∈ pass D g T) :
    Span D i T (ofSlope g 0 z) ∧ toSlope g 0 (ofSlope g 0 z) = z :=
  let a : Regular g (pos 0 z) := d.atSlice 0 h.1.start
  ⟨⟨a.rad_ofSlope h.2, d.through h.1 h.2⟩, a.toSlope_ofSlope h.2⟩

lemma lift_end (h : z ∈ pass D g T) :
    pRay i 0 (ofSlope g 0 z) T = ofSlope g 0 (flow g 0 z T) := by
  obtain ⟨a, he⟩ := d.lift_pass h
  have hp := a.through.lives.p_rev.start.2
  have hf := d.end_eq a.through
  rw [he] at hf
  rw [hf, (d.atSlice 0 a.finish).ofSlope_toSlope hp, normed_eq a.through.lives.rad_pRay]

lemma project_loop (h : Loop D i T e) :
    toSlope g 0 e ∈ loop D g T :=
  ⟨(d.project_span h.toSpan).1, by rw [d.end_eq h.through, h.fixed]⟩

lemma lift_loop (h : z ∈ loop D g T) :
    Loop D i T (ofSlope g 0 z) :=
  ⟨(d.lift_pass h.1).1, by rw [d.lift_end h.1, h.2]⟩

/-! ### Frequency -/

def gain (g : Met) (e : Phase) : ℝ :=
  -aff (g (tx 0 e.1)) e.2

omit [Concord] in
lemma gain_pos (hx : e.1 ∈ D) (hp : rad e.2 = 1) :
    0 < gain g e :=
  neg_pos.mpr (aff_neg (d.atSlice 0 hx).sliced (rad_pos_iff.mp (hp ▸ zero_lt_one)))

lemma theta_eq (h : Span D i T e) :
    theta g 0 (toSlope g 0 e) T =
      gain g e / gain g (pRay i 0 e T) * mult i 0 e T * Real.exp (-T) ^ 2 := by
  obtain ⟨hl, he⟩ := d.convertRay h.through
  let f := pRay i 0 e T
  let w := ray i 0 e T
  let r := rad w.2
  have hr : 0 < r := h.through.lives.rad_pos
  have hw : r • f.2 = w.2 := rad_smul_dir w.2
  have hf : aff (g (tx 0 w.1)) w.2 = r * aff (g (tx 0 f.1)) f.2 :=
    (congrArg (aff _) hw.symm).trans (aff_smul _ _ hr.le)
  rw [hl.theta_toSlope, he, d.turn.seam, aff_scale (by positivity), hf, mult, h.unit, gain, gain, neg_div_neg_eq]
  change _ / (_ * (r * _)) = _ * (1 / r) * _
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul, mul_assoc, f]

lemma theta_loop (h : Loop D i T e) {k : ℝ} (hk : mult i 0 e T = Real.exp (T*k)) :
    theta g 0 (toSlope g 0 e) T = Real.exp (T * (k - 2)) := by
  rw [d.theta_eq h.toSpan, h.fixed, div_self (d.gain_pos h.start h.unit).ne',
    one_mul, hk, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

omit [Concord] in
lemma log_gain_bdd (hc : IsCompact D) :
    ∃ C, ∀ e : Phase, e.1 ∈ D → rad e.2 = 1 → |Real.log (gain g e)| ≤ C := by
  have h : ContinuousOn (fun e => Real.log (gain g e))
      (D ×ˢ {y : V 3 | rad y = 1}) := by
    rintro e ⟨hx, hy⟩
    change rad e.2 = 1 at hy
    have hg := d.atSlice 0 hx
    have hd := hg.cd.comp e (contDiffAt_const.tx contDiffAt_fst)
    have hn : e.2 ≠ 0 := rad_pos_iff.mp (by rw [hy]; exact zero_lt_one)
    have ha := (cd_aff hg.sliced hn).comp e (hd.prodMk contDiffAt_snd)
    have hga : ContinuousAt (gain g) e := ha.continuousAt.neg
    exact (hga.log (d.gain_pos hx hy).ne').continuousWithinAt
  obtain ⟨C, hC⟩ := (hc.prod (isCompact_rad_eq 1)).exists_bound_of_continuousOn h
  exact ⟨C, fun e hx hy => hC e ⟨hx, hy⟩⟩

/-- Za4 / Ih1: long-period strict loss of affine speed.
We use a chamber-wide frequency bound, available here from damping. -/
lemma eventual_half (hc : IsCompact D) (hT : 0 < T)
    {b C : ℝ} (hb : b < 2)
    (hf : ∀ t ≥ 0, ∀ e, Span D i t e → Real.log (mult i 0 e t) ≤ C + b * t) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ pass D g (n*T), theta g 0 z (n*T) < 1/2 := by
  obtain ⟨M, hM⟩ := d.log_gain_bdd hc
  have h : Tendsto (fun n : ℕ => (2-b)*(n*T)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hT).const_mul_atTop (sub_pos.mpr hb)
  filter_upwards [h.eventually (eventually_gt_atTop (C + 2*M - Real.log (1/2)))]
    with n hn z hz
  have d' := d.rep n
  obtain ⟨a, he⟩ := d'.lift_pass hz
  have hl := a.through.lives
  have hx := (d.gain_pos a.start a.unit).ne'
  have hy := (d.gain_pos a.finish hl.rad_pRay).ne'
  have hz' := div_ne_zero hx hy
  apply (Real.log_lt_log_iff (theta_pos ..) (by positivity)).mp
  rw [← he, d'.theta_eq a, Real.log_mul (mul_ne_zero hz' hl.mult_pos.ne') (by positivity),
    Real.log_mul hz' hl.mult_pos.ne', Real.log_div hx hy, Real.log_pow, Real.log_exp]
  push_cast
  linarith only [hn, hf _ (by positivity) _ a, (abs_le.mp (hM _ a.start a.unit)).2,
    (abs_le.mp (hM _ a.finish hl.rad_pRay)).1]

end Day

/-! ### Contact transfer -/

def loomCheck (e : Phase) : Phase →ₗ[ℝ] ℝ × ℝ where
  toFun v := (taut e v, e.2 ⬝ᵥ v.2)
  map_add' u v := by simp [taut, dotProduct_add]
  map_smul' c v := by simp [taut, dotProduct_smul]

/-- Contact plane in unit momenta. -/
def loom (e : Phase) : Submodule ℝ Phase := (loomCheck e).ker

variable {v : Phase}

lemma mem_loom :
    v ∈ loom e ↔ taut e v = 0 ∧ e.2 ⬝ᵥ v.2 = 0 :=
  Prod.ext_iff (x := loomCheck e v) (y := 0)

lemma loom_dim (e : Phase) : 4 ≤ Module.finrank ℝ (loom e) := by
  have h := (loomCheck e).finrank_range_add_finrank_ker
  have h' := (loomCheck e).range.finrank_le
  rw [show Module.finrank ℝ Phase = 6 from by simp [Phase, V]] at h
  rw [show Module.finrank ℝ (ℝ × ℝ) = 2 from by simp] at h'
  unfold loom
  omega

lemma tang_pair_zero {G : Mat 4 4} (hg : Sliced G) (hp : e.2 ≠ 0) (hv : v ∈ loom e) :
    bil G (tang G e.2) (tx 0 v.1) = 0 := by
  rw [bil, ← transpose_mulVec_dot, hg.isSymm.eq, dot_tx_zero]
  apply (mul_eq_zero.mp ?_).resolve_left (aff_neg hg hp).ne
  have hm := mom_tang hg hp
  rw [Bichar.mom, sp_neg, neg_smul, smul_neg, neg_neg] at hm
  rw [← smul_eq_mul, ← smul_dotProduct, hm]
  exact (mem_loom.mp hv).1

def shuttle (g : Met) (e : Phase) : Phase →L[ℝ] Z :=
  fderiv ℝ (toSlope g 0) e

def returnShuttle (g : Met) (e : Phase) : Z →L[ℝ] Phase :=
  fderiv ℝ (ofSlope g 0) (toSlope g 0 e)

section Shuttle

variable [Concord] (h : Regular g (tx 0 e.1)) (hu : rad e.2 = 1)
include h hu

lemma left_shuttle (hv : v ∈ loom e) :
    returnShuttle g e (shuttle g e v) = v := by
  have hp := rad_pos_iff.mp (hu ▸ zero_lt_one)
  have hd := (h.toSlope_diff hp).hasFDerivAt
  have hd' := (h.ofSlope_diff (z := toSlope g 0 e) (h.b_toSlope hp)).hasFDerivAt.comp e hd
  have hn : ∀ᶠ x in 𝓝 e, Regular g (tx 0 x.1) :=
    (continuousAt_const.tx continuousAt_fst).tendsto.eventually h.eventually
  have he : normed =ᶠ[𝓝 e] ofSlope g 0 ∘ toSlope g 0 := by
    filter_upwards [hn, continuousAt_snd.eventually_ne hp] with x hx hy
    exact (hx.ofSlope_toSlope hy).symm
  have hf := (hd'.congr_of_eventuallyEq he).fderiv
  exact (DFunLike.congr_fun hf.symm v).trans (fderiv_normed_fix hu (mem_loom.mp hv).2)

lemma shuttle_ne (hv : v ∈ loom e) (hn : v ≠ 0) : shuttle g e v ≠ 0 := by
  intro he
  exact hn (by rw [← left_shuttle h hu hv, he, map_zero])

variable [Slope.API]

lemma contact_shuttle (hv : v ∈ loom e) :
    shuttle g e v ∈ contact g 0 (toSlope g 0 e) := by
  have hp := rad_pos_iff.mp (hu ▸ zero_lt_one)
  have hd := (h.toSlope_diff hp).hasFDerivAt
  refine mem_contact.mpr ⟨?_, ?_⟩
  · have hm : (shuttle g e v).1 = v.1 :=
      DFunLike.congr_fun (hd.fst.unique hasFDerivAt_fst) v
    rw [hm]
    exact tang_pair_zero h.sliced hp hv
  · have hn : ∀ᶠ x in 𝓝 e, Regular g (tx 0 x.1) :=
      (continuousAt_const.tx continuousAt_fst).tendsto.eventually h.eventually
    have he : (fun _ => (0:ℝ)) =ᶠ[𝓝 e] b g 0 ∘ toSlope g 0 := by
      filter_upwards [hn, continuousAt_snd.eventually_ne hp] with x hx hy
      exact (hx.b_toSlope hy).symm
    have hc := (contDiffAt_b (z := toSlope g 0 e) h.isMetricAt_two).comp
      (toSlope g 0 e) (contDiffAt_const.prodMk contDiffAt_id)
    have hb : DifferentiableAt ℝ (b g 0) (toSlope g 0 e) := hc.differentiableAt (by decide)
    have hf := (hb.hasFDerivAt.comp e hd).congr_of_eventuallyEq he
    exact DFunLike.congr_fun (hf.unique (hasFDerivAt_const ..)) v

lemma onto_shuttle [ContactAPI] {u} (hv : u ∈ contact g 0 (toSlope g 0 e)) :
    ∃ v ∈ loom e, shuttle g e v = u := by
  let L := (shuttle g e).toLinearMap.restrict fun _ => contact_shuttle h hu
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro x hx
    apply Subtype.ext
    by_contra hn
    exact shuttle_ne h hu x.property hn (congrArg Subtype.val hx)
  have hs : Function.Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi
    apply (LinearMap.finrank_le_finrank_of_injective hi).antisymm
    rw [finrank_contact (z := toSlope g 0 e) (h.isMetricAt_two.of_le (by decide)) (h.b_toSlope
      (rad_pos_iff.mp (hu ▸ zero_lt_one)))]
    exact loom_dim e
  obtain ⟨v, he⟩ := hs ⟨u, hv⟩
  exact ⟨v, v.property, congrArg Subtype.val he⟩

end Shuttle

def shootD (i : Met) (e : Phase) (T : ℝ) : Phase →L[ℝ] Phase :=
  phaseD (pRay i) 0 e T

lemma Loop.loom_map (h : Loop D i T e) (hv : v ∈ loom e) :
    shootD i e T v ∈ loom e := by
  have hl := h.through.lives
  have hx := hl.taut_pRay_unit h.unit v
  have hy := hl.p_phaseD_dot v
  rw [h.fixed] at hx hy
  rw [(mem_loom.mp hv).1, mul_zero] at hx
  exact mem_loom.mpr ⟨hx, hy⟩

lemma Loop.dtaut_map (h : Loop D i T e) (hv : v ∈ loom e) {w} (hw : w ∈ loom e) :
    dtaut (shootD i e T v) (shootD i e T w) = mult i 0 e T * dtaut v w :=
  h.through.lives.dtaut_pRay_unit h.unit (mem_loom.mp hv).1 (mem_loom.mp hw).1

namespace Day

variable [Concord] [Slope.API] (d : Day D T i g) (h : Loop D i T e)
include d h

lemma conjugate (v : Phase) :
    Dflow g 0 (toSlope g 0 e) T (shuttle g e v) = shuttle g e (shootD i e T v) := by
  have hd : HasFDerivAt (toSlope g 0) (shuttle g e) e :=
    ((d.atSlice 0 h.start).toSlope_diff h.through.lives.start.2).hasFDerivAt
  have he : HasFDerivAt (toSlope g 0) (shuttle g e) (pRay i 0 e T) := by rwa [h.fixed]
  exact Bichar.square hd (d.project h.through).1.hasFDerivAt
    (phaseD_deriv h.through.lives.p_cd1) he (d.end_germ h.through) v

lemma eigen (hv : v ∈ loom e) (hn : v ≠ 0) {r : ℝ} (he : shootD i e T v = r • v) :
    ∃ w ∈ contact g 0 (toSlope g 0 e), w ≠ 0 ∧ Dflow g 0 (toSlope g 0 e) T w = r • w :=
  let a := d.atSlice 0 h.start
  ⟨_, contact_shuttle a h.unit hv, shuttle_ne a h.unit hv hn,
    by rw [d.conjugate h, he, map_smul]⟩

end Day

/-! ### Growth of projected returns -/

namespace Growth

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : X →L[ℝ] X} {B : Y →L[ℝ] Y} {S : Submodule ℝ X} {F : Submodule ℝ Y}
  {r : ℝ}

lemma bound_iff (hr : 0 ≤ r) :
    ¬ Grows A S r ↔ ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ∀ n : ℕ, ‖(A ^ n) x‖ ≤ C * r ^ n * ‖x‖ := by
  unfold Grows
  push Not
  constructor
  · rintro ⟨C, h⟩
    refine ⟨|C|, abs_nonneg _, fun x hx n => (h x hx n).trans ?_⟩
    gcongr
    exact le_abs_self _
  · rintro ⟨C, _, h⟩
    exact ⟨C, h⟩

lemma of_transfer (hr : 0 ≤ r) (L : X →L[ℝ] Y) (M : Y →L[ℝ] X)
    (hm : ∀ x ∈ S, L x ∈ F)
    (he : ∀ x ∈ S, ∀ n : ℕ, (A ^ n) x = M ((B ^ n) (L x))) :
    Grows A S r → Grows B F r := by
  contrapose
  simp only [bound_iff hr]
  rintro ⟨C, hc, h⟩
  refine ⟨‖M‖*C*‖L‖, by positivity, fun x hx n => ?_⟩
  rw [he x hx n]
  calc
    _ ≤ ‖M‖*(C*r^n*‖L x‖) := (M.le_opNorm _).trans (by gcongr; exact h _ (hm _ hx) n)
    _ ≤ ‖M‖*(C*r^n*(‖L‖*‖x‖)) := by gcongr; exact L.le_opNorm _
    _ = _ := by ring

lemma transfer_iff (hr : 0 ≤ r) (L : X →L[ℝ] Y) (M : Y →L[ℝ] X)
    (inv : ∀ x ∈ S, A x ∈ S)
    (hm : ∀ x ∈ S, L x ∈ F) (hl : ∀ x ∈ S, M (L x) = x)
    (hs : ∀ y ∈ F, ∃ x ∈ S, L x = y)
    (he : ∀ x, B (L x) = L (A x)) :
    Grows A S r ↔ Grows B F r := by
  have eq (n : ℕ) (x) : (B ^ n) (L x) = L ((A ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, he]
  constructor
  · refine of_transfer hr L M hm fun x hx n => ?_
    rw [eq, hl]
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact inv _ ih
  · refine of_transfer hr M L ?_ fun y hy n => ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hs y hy
      rwa [hl x hx]
    · obtain ⟨x, hx, rfl⟩ := hs y hy
      rw [eq, hl x hx]

lemma pow_iff (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    Grows (A ^ m) S (r ^ m) ↔ Grows A S r := by
  apply not_iff_not.mp
  rw [bound_iff (pow_pos hr m).le, bound_iff hr.le]
  constructor
  · rintro ⟨C, hc, h⟩
    obtain ⟨k, _, hk⟩ := (Finset.range m).exists_max_image (fun j => ‖A ^ j‖ / r ^ j)
      ⟨0, Finset.mem_range.mpr hm⟩
    let D := ‖A ^ k‖ / r ^ k
    have hd : 0 ≤ D := by unfold D; positivity
    refine ⟨D*C, mul_nonneg hd hc, fun x hx n => ?_⟩
    let j := n%m
    let l := n/m
    have hj : ‖A ^ j‖ ≤ D * r ^ j :=
      (div_le_iff₀ (pow_pos hr j)).mp (hk j (Finset.mem_range.mpr (Nat.mod_lt n hm)))
    rw [show n = j+m*l from (Nat.mod_add_div n m).symm, pow_add, pow_add, pow_mul, pow_mul,
      mul_apply_eq_comp]
    calc
      _ ≤ D * r^j * (C * (r^m)^l * ‖x‖) :=
        ((A^j).le_opNorm _).trans (mul_le_mul hj (h x hx l) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  · rintro ⟨C, hc, h⟩
    refine ⟨C, hc, fun x hx n => ?_⟩
    rw [← pow_mul, ← pow_mul]
    exact h _ hx _

lemma visible (hr : 0 < r) {s : ℝ} (hs : r < s)
    {x} (hx : x ∈ S) (L : X →L[ℝ] Y) (hx' : L x ≠ 0)
    (he : ∀ n : ℕ, s * ‖L ((A^n) x)‖ ≤ ‖L (A ((A^n) x))‖) :
    Grows A S r := by
  by_contra h
  obtain ⟨C, _, hC⟩ := (bound_iff hr.le).mp h
  have hl := norm_pos_iff.mpr hx'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖L‖*C*‖x‖/‖L x‖)
    ((one_lt_div hr).mpr hs)
  rw [div_pow, div_lt_div_iff₀ hl (pow_pos hr _)] at hn
  apply hn.not_ge
  calc
    _ ≤ ‖L ((A ^ n) x)‖ := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc, pow_succ', mul_apply_eq_comp]
        exact (mul_le_mul_of_nonneg_left ih (hr.trans hs).le).trans (he n)
    _ ≤ ‖L‖ * (C * r^n * ‖x‖) :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x hx n) (norm_nonneg _))
    _ = _ := by ring

lemma eigen (hr : 0 < r) {s : ℝ} (hs : r < s)
    {x} (hx : x ∈ S) (hn : x ≠ 0) (he : A x = s • x) :
    Grows A S r := by
  refine visible hr hs hx (ContinuousLinearMap.id ℝ X) hn fun n => ?_
  have hf : A ((A^n) x) = s • ((A^n) x) := by
    rw [← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp, he, map_smul]
  change s * ‖(A^n) x‖ ≤ ‖A ((A^n) x)‖
  rw [hf, norm_smul, Real.norm_of_nonneg (hr.trans hs).le]

lemma dual (hr : 0 < r) (L : X →L[ℝ] X →L[ℝ] ℝ)
    (inv : ∀ x ∈ S, A x ∈ S)
    (he : ∀ x ∈ S, ∀ y ∈ S, L (A x) (A y) = r * L x y)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (hn : L x y ≠ 0)
    (hd : Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0)) :
    Grows A S r := by
  by_contra h
  obtain ⟨C, _, hC⟩ := (bound_iff hr.le).mp h
  have hi z (hz : z ∈ S) (n : ℕ) : (A^n) z ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact inv _ ih
  have ht : Tendsto (fun n : ℕ => ‖L ((A^n) x)‖ * (C*‖y‖)) atTop (𝓝 0) := by
    simpa using ((L.continuous.tendsto 0).comp hd).norm.mul_const (C*‖y‖)
  have hl := norm_pos_iff.mpr hn
  apply hl.not_ge
  refine ge_of_tendsto' ht fun n => ?_
  have hp : r^n * L x y = L ((A^n) x) ((A^n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        he _ (hi x hx n) _ (hi y hy n)]
  apply (mul_le_mul_iff_right₀ (pow_pos hr n)).mp
  calc
    r^n * ‖L x y‖ = ‖L ((A^n) x) ((A^n) y)‖ := by
      rw [← hp, norm_mul, Real.norm_of_nonneg (pow_pos hr n).le]
    _ ≤ ‖L ((A^n) x)‖ * (C * r^n * ‖y‖) :=
      ((L _).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC _ hy n) (norm_nonneg _))
    _ = _ := by ring

end Growth

lemma Day.growth_iff [Concord] [Slope.API] [ContactAPI] (d : Day D T i g)
    (h : Loop D i T e) {r : ℝ} (hr : 0 ≤ r) :
    Grows (Dflow g 0 (toSlope g 0 e) T) (contact g 0 (toSlope g 0 e)) r ↔
      Grows (shootD i e T) (loom e) r :=
  let a := d.atSlice 0 h.start
  (Growth.transfer_iff hr (shuttle g e) (returnShuttle g e)
    (fun _ => h.loom_map)
    (fun _ => contact_shuttle a h.unit)
    (fun _ => left_shuttle a h.unit)
    (fun _ => onto_shuttle a h.unit)
    (d.conjugate h)).symm

/-! ### Chaining -/

def Chain (D : Set (V 3)) (g : Met) (T : ℝ) (u : ℤ → Z) : Prop :=
  (∀ j, u j ∈ pass D g T) ∧ (∀ j, flow g 0 (u j) T = u (j+1))

/-- Short-period Morse diagram of all complete chains. -/
def Diagram (D : Set (V 3)) (g : Met) (T : ℝ) : Prop :=
  ∃ rank : Z → ℕ, ∀ u, Chain D g T u →
    (∃ p ∈ loop D g T, ∀ j, u j = p) ∨
      ∃ p ∈ loop D g T, ∃ q ∈ loop D g T,
        Tendsto u atBot (𝓝 p) ∧ Tendsto u atTop (𝓝 q) ∧ rank p < rank q

namespace Turn

variable [Slope.API]

lemma stays_shift (p : Turn g s) :
    Stays g s z (s+t) D ↔ Stays g 0 z t D := by
  simpa only [show window g s (Real.exp (-s)) = g from p, add_zero] using
    (stays_window (g:=g) (a:=s) (s:=0) (z:=z) (t:=t) (K:=D) (Real.exp_ne_zero (-s))).symm

lemma flow_shift (p : Turn g s) (z : Z) (t : ℝ) :
    flow g s z (s+t) = flow g 0 z t := by
  have h := flow_window (g:=g) (a:=s) (s:=0) (z:=z) (t:=t) (Real.exp_ne_zero (-s))
  unfold Turn at p
  rw [p, add_zero] at h
  exact h.symm

lemma loop_add (p : Turn g s) (h : z ∈ loop D g s) (h' : z ∈ loop D g t) :
    z ∈ loop D g (s+t) := by
  have ha := h.1.1
  have hb : Stays g s (flow g 0 z s) (s+t) D := by
    rw [h.2, p.stays_shift]
    exact h'.1.1
  have hc := ha.trans hb
  exact ⟨⟨hc, h.1.2⟩, by rw [← ha.lives.flow_flow hc.lives, h.2, p.flow_shift, h'.2]⟩

lemma loop_rep (p : Turn g T) (h : z ∈ loop D g T) (n : ℕ) :
    z ∈ loop D g (n*T) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact ⟨⟨h.1.1.sub left_mem_uIcc, h.1.2⟩, flow_self ..⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (p.rep n).loop_add ih h

lemma deriv_rep (p : Turn g T) (h : z ∈ loop D g T) (n : ℕ) :
    Dflow g 0 z (n*T) = Dflow g 0 z T ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, Dflow_self, pow_zero]; rfl
  | succ n ih =>
    have a := p.loop_rep h n
    have b := p.loop_rep h (n+1)
    rw [← a.1.1.lives.Dflow_flow b.1.1.lives, a.2, ih, pow_succ', Nat.cast_succ, add_mul, one_mul]
    unfold Dflow
    simp only [(p.rep n).flow_shift]
    rfl

variable [AffAPI]

omit [Slope.API] in
lemma theta_shift (p : Turn g s) (z : Z) (t : ℝ) :
    theta g s z (s+t) = theta g 0 z t := by
  have h := theta_window (g:=g) (a:=s) (s:=0) (z:=z) (t:=t) (Real.exp_ne_zero (-s))
  unfold Turn at p
  rw [p, add_zero] at h
  exact h.symm

lemma theta_rep (p : Turn g T) (h : z ∈ loop D g T) (n : ℕ) :
    theta g 0 z (n*T) = theta g 0 z T ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, theta_refl, pow_zero]
  | succ n ih =>
    have a := p.loop_rep h n
    have b := p.loop_rep h (n+1)
    rw [a.1.1.lives.theta_comp b.1.1.lives, a.2, ih, pow_succ, Nat.cast_succ, add_mul, one_mul,
      (p.rep n).theta_shift]

private lemma pass_slice {u : ℝ} (p : Turn g s) (hn : b g 0 z = 0)
    (ha : Stays g 0 z s D) (hb : Stays g 0 z (s+u) D) :
    flow g 0 z s ∈ pass D g u ∧ flow g 0 (flow g 0 z s) u = flow g 0 z (s+u) := by
  have a := ha.lives
  have hw := ha.symm
  have hv := hw.trans (by rw [a.flow_back]; exact hb)
  refine ⟨⟨p.stays_shift.mp hv, ?_⟩, (p.flow_shift _ _).symm.trans (a.flow_flow hb.lives)⟩
  have hc := b_window g s (Real.exp (-s)) 0 (flow g 0 z s)
  unfold Turn at p
  rw [p, add_zero, a.b_flow, hn, zero_mul, mul_zero] at hc
  exact hc

variable {u : ℤ → Z} {n : ℕ}

lemma refine_chain (p : Turn g T) (hn : 0 < n) (ht : 0 ≤ T) (h : Chain D g (n*T) u) :
    ∃ v, Chain D g T v ∧ ∀ j : ℤ, v (n*j) = u j := by
  let v (m : ℤ) := flow g 0 (u (m/n)) (((m%n : ℤ) : ℝ)*T)
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  have f (k j : ℤ) (h0 : 0 ≤ k) (hk : k < n) :
      v (k+n*j) = flow g 0 (u j) (k*T) := by
    obtain ⟨a, b⟩ := (Int.ediv_emod_unique (q := j) hn').mpr ⟨rfl, h0, hk⟩
    unfold v; rw [a, b]
  have crop (j : ℤ) : v (n*j) = u j := by simpa [flow_self] using f 0 j le_rfl hn'
  have f' (k j : ℤ) (h0 : 0 ≤ k) (hk : k ≤ n) :
      v (k+n*j) = flow g 0 (u j) (k*T) := by
    rcases hk.lt_or_eq with ht | rfl
    · exact f k j h0 ht
    · rw [Int.cast_natCast, h.2, ← crop, mul_add, mul_one, add_comm]
  have stays (k j : ℤ) (h0 : 0 ≤ k) (hk : k ≤ n) :
      Stays g 0 (u j) (k*T) D := by
    refine (h.1 j).1.sub ?_
    rw [uIcc_of_le (by positivity)]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht⟩
  have step (k j : ℤ) (h0 : 0 ≤ k) (hk : k < n) :
      v (k+n*j) ∈ pass D g T ∧ flow g 0 (v (k+n*j)) T = v (k+n*j+1) := by
    have pp : Turn g (k*T) := by
      have e : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg h0
      rw [← e]; exact p.rep _
    have a := stays (k+1) j (by omega) (by omega)
    rw [add_right_comm k _ 1, f k j h0 hk, f' (k+1) j (by omega) (by omega)]
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul] at a ⊢
    exact pp.pass_slice (h.1 j).2 (stays k j h0 hk.le) a
  have all (m : ℤ) : v m ∈ pass D g T ∧ flow g 0 (v m) T = v (m+1) := by
    rw [← Int.emod_add_mul_ediv m n]
    exact step _ _ (Int.emod_nonneg _ hn'.ne') (Int.emod_lt_of_pos _ hn')
  exact ⟨v, ⟨fun m => (all m).1, fun m => (all m).2⟩, crop⟩

lemma diagram_rep (p : Turn g T) (hn : 0 < n) (ht : 0 ≤ T) (hd : Diagram D g T) :
    Diagram D g (n*T) ∧ loop D g (n*T) = loop D g T := by
  obtain ⟨rank, h⟩ := hd
  have hn' : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  have tb : Tendsto (fun j : ℤ => n*j) atBot atBot := by
    refine tendsto_atBot.2 fun i => ?_
    filter_upwards [eventually_le_atBot i, eventually_le_atBot 0] with j hj h0
    exact (show (n:ℤ)*j ≤ j from by simpa using mul_le_mul_of_nonpos_right hn' h0).trans hj
  have tt : Tendsto (fun j : ℤ => n*j) atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop 0] with j hj h0
    exact hj.trans (le_mul_of_one_le_left h0 hn')
  have all (u) (hu : Chain D g (n*T) u) :
      (∃ p ∈ loop D g T, ∀ j, u j = p) ∨
        ∃ p ∈ loop D g T, ∃ q ∈ loop D g T,
          Tendsto u atBot (𝓝 p) ∧ Tendsto u atTop (𝓝 q) ∧ rank p < rank q := by
    obtain ⟨v, hv, he⟩ := p.refine_chain hn ht hu
    rw [← funext he]
    rcases h v hv with ⟨x, hx, hc⟩|⟨x, hx, y, hy, hb, ht', hr⟩
    · exact Or.inl ⟨x, hx, fun j => hc _⟩
    · exact Or.inr ⟨x, hx, y, hy, hb.comp tb, ht'.comp tt, hr⟩
  have eq : loop D g (n*T) = loop D g T := by
    refine Subset.antisymm ?_ (fun _ hx => p.loop_rep hx n)
    rintro x ⟨hx, hf⟩
    rcases all (fun _ => x) ⟨fun _ => hx, fun _ => hf⟩ with
      ⟨y, hy, he⟩ | ⟨y, hy, _, _, hb, _⟩
    · rwa [he 0]
    · rwa [← tendsto_nhds_unique hb tendsto_const_nhds]
  refine ⟨⟨rank, ?_⟩, eq⟩
  rw [eq]; exact all

end Turn
end Emitter.Facet

end
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
