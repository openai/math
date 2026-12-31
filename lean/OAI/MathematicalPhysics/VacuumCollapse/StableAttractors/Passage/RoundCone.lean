module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Model
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTests
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCross
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Round model: tools for cone tests and winding arguments

* Asymptotes and fast variations (`spin_kernel_iff`: since rotations are
  carried along, fast ones fix the asymptote; converse by dimension).
* `Noether`: conservation through the switch; `Round.through_spin` by duality.
* `Round.arc_lower`: regularized winding integral grows at least logarithmically.

This file contains tools used in both `RoundAPI` (cone tests, signal reach) and
`SwingGeomAPI` (winding selection and caustics).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set

open scoped Price
open Cyl
open Filter Topology Ray
open scoped Matrix

/-! ### Attraction in the spherical model -/

def infinity : Side → Filter ℝ
  | .inner => atBot
  | .outer => atTop

instance (s) : (infinity s).NeBot := by cases s <;> unfold infinity <;> infer_instance

lemma infinity_late (s : Side) (a b : ℝ) :
    ∀ᶠ t in infinity s, b ≤ s.sign * (t - a) := by
  cases s
  · exact (eventually_le_atBot (a - b)).mono fun t ht => by simp only [Side.sign]; price
  · exact (eventually_ge_atTop (a + b)).mono fun t ht => by simp only [Side.sign]; price

lemma tends_exp (s : Side) (a C : ℝ) {r} (hr : r < 0) :
    Tendsto (fun t => C * Real.exp (r * |t - a|)) (infinity s) (𝓝 0) := by
  have ht : Tendsto (fun t => |t - a|) (infinity s) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [infinity_late s a b] with t h
    price [s.sign_abs]
  simpa only [mul_zero] using!
    (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg hr)).const_mul C

namespace Model

variable (M : Model)

abbrev label := Cyl.label M.s M.G sphereH

abbrev kernel := fast M.s M.G sphereH

abbrev dray := dflow M.G

section
variable (u : ℝ) {z : Phase 3} (hx : len z.1 ≤ 1) (hp : z.2 ≠ 0)
include hx hp

lemma label_mem : M.label u z ∈ shell 3 := (M.attractor 0).label_mem u hx hp

lemma tends_dir :
    Tendsto (fun t => M.dray u t z) (infinity M.s)
      (𝓝 (M.pole (M.label u z))) := by
  have hm : 0 < M.κ / 4 := by price [M.rate_pos]
  have hr : M.κ / 2 < M.κ := by price
  obtain ⟨C, _, h⟩ := (M.attractor 0).asymptote (M.growth hm) hm (M.gain hr)
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tends_exp M.s u C (r := -(M.κ / 2 - M.κ / 4)) (by price))
  have hl := M.label_mem u hx hp
  have hn := ne_zero_of_mem_shell hl
  filter_upwards [infinity_late M.s u 0] with t ht
  specialize h u t z hx hp ht
  rw [M.hor_flow 0 t hn, ang_of_mem hl, M.lift t hn, ang_of_mem hl] at h
  exact h

lemma tends_len :
    Tendsto (fun t => len (M.ray u t z).1) (infinity M.s) (𝓝 0.25) := by
  have h := continuous_len.continuousAt.tendsto.comp (M.tends_dir u hx hp).fst_nhds
  rw [M.pole_r (M.label_mem u hx hp)] at h
  exact h

lemma tends_ang :
    Tendsto (fun t => ang (M.ray u t z).1) (infinity M.s) (𝓝 (M.label u z)) := by
  have hl := M.label_mem u hx hp
  have hn := len_pos.mp (by price [M.pole_r hl] : 0 < len (M.pole (M.label u z)).1)
  have h := (continuousAt_ang hn).tendsto.comp (M.tends_dir u hx hp).fst_nhds
  rw [M.pole_ang hl] at h
  exact h

lemma tends_fast {w} (hw : w ∈ M.kernel u z) :
    Tendsto (fun t => fderiv ℝ (M.dray u t) z w) (infinity M.s) (𝓝 0) := by
  have hm : 0 < M.κ / 4 := by price [M.rate_pos]
  have hr : M.κ / 2 < M.κ := by price
  obtain ⟨C, _, h⟩ := (M.attractor 0).fast_decay (M.growth hm) hm (M.gain hr)
  have ht := (tends_exp M.s u C (r := -(M.κ / 2 - M.κ / 4)) (by price)).mul_const
    ‖fderiv ℝ dir z w‖
  rw [zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  exact (infinity_late M.s u 0).mono fun t he => h u t z hx hp he w hw

end

variable {u t : ℝ} {z : Phase 3}

lemma Seg.dray_fst {M : Model} (h : M.Seg u t z) (w) :
    (fderiv ℝ (M.dray u t) z w).1 = (fderiv ℝ (M.ray u t) z w).1 := by
  have i := h.push w
  exact (congrArg Prod.fst (i.fst.pair (i.snd.ang h.ne)).velocity :)

lemma cross_swap {a b : X 3} (hab : a ⨯₃ b = 0) : b ⨯₃ a = 0 := by
  rw [← cross_anticomm, hab, neg_zero]

lemma cross_span {a b : X 3} (hb : b ≠ 0) (hab : a ⨯₃ b = 0) :
    ∃ c : ℝ, a = c • b := by
  have e := angular_basis hb (cross_swap hab)
  rw [ang, smul_smul] at e
  exact ⟨_, e⟩

lemma cross_same {a b x : X 3} (hx : x ≠ 0) (ha : a ⨯₃ x = 0) (hb : b ⨯₃ x = 0) :
    a ⨯₃ b = 0 := by
  obtain ⟨c, rfl⟩ := cross_span hx hb
  rw [map_smul, ha, smul_zero]

/-- Kernel contained in axis must coincide with axis. -/
private lemma axis_kernel {x : X 3} (hx : x ≠ 0) (L : X 3 →ₗ[ℝ] X 3)
    (ht : ∀ a, x ⬝ᵥ L a = 0)
    (hl : ∀ a, L a = 0 → a ⨯₃ x = 0)
    (a : X 3) : L a = 0 ↔ a ⨯₃ x = 0 := by
  refine ⟨hl a, fun ha => ?_⟩
  have : ¬ Function.Injective L := by
    intro h
    obtain ⟨b, rfl⟩ := LinearMap.surjective_of_injective h x
    exact hx (by simpa using ht b)
  rw [injective_iff_map_eq_zero] at this
  push Not at this
  obtain ⟨b, hb, hn⟩ := this
  obtain ⟨c, rfl⟩ := cross_span hn (cross_same hx ha (hl b hb))
  rw [map_smul, hb, smul_zero]

variable (u : ℝ) (hx : len z.1 ≤ 1) (hp : z.2 ≠ 0)
include hx hp

lemma orthogonal_J : M.label u z ⬝ᵥ J z = 0 := by
  have hc : Continuous (· ⬝ᵥ J z) := by unfold dotProduct; fun_prop
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp (M.tends_ang u hx hp))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [infinity_late M.s u 0] with t ht
  change 0 = ang (M.ray u t z).1 ⬝ᵥ J z
  rw [← (M.attracted hx hp ht).angular, ang, smul_dotProduct, J, dot_self_cross, smul_zero]

lemma tends_fast_pos {w} (hw : w ∈ M.kernel u z) :
    Tendsto (fun t => (fderiv ℝ (M.ray u t) z w).1) (infinity M.s) (𝓝 0) := by
  refine (M.tends_fast u hx hp hw).fst_nhds.congr' ?_
  exact (infinity_late M.s u 0).mono fun _ ht => (M.attracted hx hp ht).dray_fst _

/-- Among rotations, exactly those fixing the asymptote generate fast variations. -/
lemma spin_kernel_iff (a) :
    spin a z ∈ M.kernel u z ↔ a ⨯₃ M.label u z = 0 := by
  let R := (crossProduct.flip z.1).prod (crossProduct.flip z.2)
  refine axis_kernel (ne_zero_of_mem_shell (M.label_mem u hx hp))
    ((fderiv ℝ (M.label u) z).toLinearMap.comp R)
    (fun _ => (M.attractor 0).label_tangent u hx hp _) ?_ a
  intro b hb
  -- At later slices the rotational variation of position goes to zero.
  have h : b ⨯₃ ((0.25 : ℝ) • M.label u z) = 0 := by
    apply tendsto_nhds_unique
      (((crossCLM b).continuous.tendsto _).comp (M.tends_dir u hx hp).fst_nhds)
    refine (M.tends_fast_pos u hx hp (w := spin b z) hb).congr' ?_
    filter_upwards [infinity_late M.s u 0] with t ht
    rw [(M.attracted hx hp ht).map_spin ht]; rfl
  rw [map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (by price)

end Model

/-! ### Conserved quantities through the switch -/

open Model

namespace Noether

variable {g : Pair} (hg : Cyl.Good 3 g)
variable {u t : ℝ} {z : Phase 3} {s : Side}

lemma dboth {x} (hx : x ∈ over) (a : X 3) (b : ℝ) :
    fderiv ℝ (cross .inner) x (X.cons b (a ⨯₃ X.tail x)) =
      X.cons (-b) (a ⨯₃ X.tail (cross .inner x)) := by
  have i := Moves.id x (X.cons b (a ⨯₃ X.tail x))
  have ht : Moves X.tail x _ (X.tail x) (a ⨯₃ X.tail x) := i.tail
  change len (X.tail x) ∈ Icc 0.5 1 at hx
  have hp : 0 < len (X.tail x) := by price
  have n := (ht.len_ang (len_pos.mp hp)).change rfl (Model.ang_cross _ _)
  have f := (Moves.const _ _ 1.5 |>.sub n).div n hp.ne'
  have h := ((n.sub (i.apply 0)).cons (f.smul ht)).velocity
  simp only [sub_zero, zero_mul, mul_zero, zero_div, zero_smul, add_zero, zero_sub] at h
  change _ = X.cons (-b) (a ⨯₃ (((1.5 - rad x) / rad x) • X.tail x))
  rw [map_smul]
  exact h

lemma pair_cost (F : GField) (t z) (a : X 3) (b : ℝ) :
    Ray.momentum F 0 t z ⬝ᵥ X.cons b (a ⨯₃ z.1) = -H F 0 t z * b + a ⬝ᵥ J z := by
  change X.cons (-H F 0 t z) z.2 ⬝ᵥ _ = _
  rw [X.dot_cons, triple_product_permutation, J]

include hg

lemma cross_both (hx : event t z ∈ over) :
    let v := cross .inner (event t z) 0
    let w := crossPhase g .inner t z
    H (g .outer) 0 v w = -H (g .inner) 0 t z ∧ J w = J z := by
  intro v w
  have h (a b) : -H (g .inner) 0 t z * b + a ⬝ᵥ J z =
      -H (g .outer) 0 v w * (-b) + a ⬝ᵥ J w := by
    rw [← pair_cost, ← pair_cost, ← hg.crossPhase_momentum .inner hx, dotProduct_comm,
      Mat.dot_tp_mv, jac_mv]
    change _ ⬝ᵥ fderiv ℝ (cross .inner) _ (X.cons b (a ⨯₃ X.tail (event t z))) = _
    rw [dboth hx]
    rfl
  constructor
  · specialize h 0 1
    rw [zero_dotProduct, zero_dotProduct] at h
    price
  · apply Model.dot_ext
    intro a
    specialize h a 0
    price

abbrev rim (g : Pair) := rimTime g 0.5

/-- At radius 0.5 (core) ⟷ 1 (cap), energy flips sign; J preserved. -/
structure Switch (g : Pair) (u : ℝ) (z : Phase 3) (t : ℝ) (w : Phase 3) : Prop where
  after : u < t
  seg : Segment (g .inner) u t z (tube 1)
  ray : w = flow (g .inner) 0 u t z
  half : len w.1 = 0.5
  angle : ang (newborn g u z).1 = ang w.1
  energy : H (g .outer) 0 (birth g u z) (newborn g u z) = -H (g .inner) 0 t w
  angular : J (newborn g u z) = J w

lemma switch (he : Exits g u z) :
    Switch g u z (rim g u z) (through g .inner u (rim g u z) z) := by
  have h0 : (0.5 : ℝ) ∈ Icc 0.5 1 := by price
  set t := rim g u z
  set w := through g .inner u t z
  have ht := he.rimTime_mem hg h0
  have hr : len w.1 = 0.5 := (he.len_eq_iff hg h0 ht.2).mpr rfl
  have hr' : rad (event t w) = 0.5 := hr
  have hx : event t w ∈ over := show rad _ ∈ Icc 0.5 1 from by rw [hr']; exact h0
  obtain ⟨e, j⟩ := cross_both hg hx
  rw [cross_time] at e
  change H _ _ (rad (event t w) - t) _ = _ at e
  rw [hr'] at e
  exact ⟨ht.1, (he.inner_iff hg).mpr ht.2, rfl, hr,
    Cyl.ang_cross (s := .inner) (x := event t w) (by price), e, j⟩

variable (he : Exits g u z) (ht : Window g s u t z)
include he ht

lemma push (v) : Moves (through g s u t) z v (through g s u t z)
    (fderiv ℝ (through g s u t) z v) :=
  Moves.of_diff ((he.reg hg ht).right.right.differentiableAt (by decide))

lemma sliding : ∃ r : Phase 3 → ℝ,
    r z = t ∧ DifferentiableAt ℝ r z ∧ ∀ q, Window g s u (r q) q := by
  cases s with
  | inner =>
    change t ≤ endTime g u z at ht
    have hr := he.reg_rim hg (R := 1) (by price)
    refine ⟨fun q => endTime g u q + (t - endTime g u z), by price,
      (hr.right.differentiableAt (by decide)).add_const _, fun q => ?_⟩
    change _ ≤ endTime _ _ _
    price
  | outer =>
    change birth g u z ≤ t at ht
    have hr := he.reg_birth hg
    refine ⟨fun q => birth g u q + (t - birth g u z), by price,
      (hr.right.differentiableAt (by decide)).add_const _, fun q => ?_⟩
    change birth _ _ _ ≤ _
    price

end Noether

namespace Round

variable {a : Profile} {g : Pair} (h : Round a g)

abbrev core := h.on .inner

abbrev cap := h.on .outer

include h

lemma g3 : Cyl.Good 3 g := h.good.of_le (by decide)

variable {u t : ℝ} {z : Phase 3} (he : Exits g u z)
include he

lemma core_seg (ht : t ≤ endTime g u z) : h.core.Seg u t z :=
  (he.inner_iff h.g3).mpr ht

lemma cap_seg (ht : birth g u z ≤ t) :
    h.cap.Seg (birth g u z) t (newborn g u z) := he.outer h.g3 ht

lemma birth_energy :
    h.cap.e (newborn g u z) = -h.core.e z := by
  have q := Noether.switch h.g3 he
  have e : H h.cap.G 0 _ _ = -H h.core.G 0 _ _ := q.energy
  rw [h.cap.H_eq, h.core.H_eq, q.ray,
    show h.core.e _ = h.core.e z from Seg.energy (M := h.core) q.seg] at e
  exact e

lemma birth_J : J (newborn g u z) = J z :=
  let q := Noether.switch h.g3 he
  q.angular.trans (Seg.angular (M := h.core) q.seg)

variable {s : Side} (ht : Window g s u t z)
include ht

lemma through_J : J (through g s u t z) = J z := by
  cases s
  · exact (h.core_seg he ht).angular
  · exact (h.cap_seg he ht).angular.trans (h.birth_J he)

/-- Differentiate angular momentum conservation right up to the window endpoints,
by sliding the endpoint time (costs nothing as J is a first integral). -/
lemma through_dJ (w) :
    fderiv ℝ J (through g s u t z) (fderiv ℝ (through g s u t) z w) =
      fderiv ℝ J z w := by
  have hd (q) : DifferentiableAt ℝ J q := (regJ _).differentiableAt (by decide)
  have hr : fderiv ℝ J (through g s u t z) (rhs (g s) 0 t (through g s u t z)) = 0 := by
    change fderiv ℝ J (through g s u t z) (rhs (h.on s).G _ _ _) = _
    rw [(h.on s).rhs_eq]
    exact (h.on s).J_rhs (he.mem h.g3 ht) (he.good h.g3 ht).snd_ne
  obtain ⟨r, rfl, dr, hwin⟩ := Noether.sliding h.g3 he ht
  have i := (Moves.const _ _ u).pair ((Moves.of_diff (v := w) dr).pair (Moves.id z w))
  have j := ((i.along ((he.reg h.g3 ht).differentiableAt (by decide))).change rfl
    (he.fderiv_all h.g3 ht 0 (fderiv ℝ r z w) w)).along (hd _)
  rw [map_add, map_smul, hr, smul_zero, zero_add, zero_smul, sub_zero] at j
  have ev : ∀ᶠ q in 𝓝 z, Exits g u q :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (he.eventually h.g3)
  exact j.eq (.of_diff (hd _)) (ev.mono fun q hq => h.through_J hq (hwin q))

lemma through_spin (b) :
    fderiv ℝ (through g s u t) z (spin b z) = spin b (through g s u t z) := by
  apply omega_ext
  intro w
  obtain ⟨w, rfl⟩ := (he.bijective h.g3 ht).2 w
  apply (he.omega_through h.g3 ht _ _).trans
  rw [← dJ_omega, ← dJ_omega, h.through_dJ he ht]

end Round

/-! ### Bi-attraction -/

abbrev roundHs : Side → Horizon := fun _ => sphereH

lemma Round.both {a g} (h : Round a g) : BiAttractor g roundHs where
  good := h.good.of_le (by decide)
  period := ⟨1, by price, fun s => ⟨h.periodic _ _, fun _ => rfl⟩⟩
  attractor s := (h.on s).attractor 0

/-! ## Regularized winding integral -/

lemma mono_c {a b} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d ≥ 0, HasDerivAt f d x) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf <;>
    rw [interior_Icc] <;> intro x hx <;> obtain ⟨d, hn, he⟩ := hd x hx
  · exact he.differentiableAt.differentiableWithinAt
  · exact he.deriv.symm ▸ hn

lemma mono_d {a b} {f : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, ∃ d ≥ 0, HasDerivAt f d x) : MonotoneOn f (Icc a b) :=
  mono_c (fun x hx => by
    obtain ⟨_, _, h⟩ := hd x hx
    exact h.continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))

namespace Profile
variable (a : Profile)

abbrev base := a.c .inner

abbrev far := -a.c .outer

abbrev κ := a.rate .inner

/-- Clipped speed; its reciprocal is a regularization of
`1/√(−V)` between horizons. -/
def speed (y : ℝ) := Real.sqrt (max (a.κ ^ 2) (-a.V y))

def arc (y : ℝ) := ∫ z in a.base..y, (a.speed z)⁻¹

def delay (y : ℝ) := ∫ z in a.base..y, (a.speed z)⁻¹ ^ 2

lemma speed_sq (y) : a.speed y ^ 2 = max (a.κ ^ 2) (-a.V y) :=
  Real.sq_sqrt (by price)

lemma pot_inner : a.pot .inner = a.V := by
  funext y
  simp [pot, Side.sign]

end Profile

namespace Round

variable {a : Profile} {g : Pair} (h : Round a g)
include h

lemma width_one : a.base + 1 < a.far := h.span

lemma positive : 0 < a.κ := h.core.rate_pos

lemma zero : a.V a.base = 0 := by rw [← a.pot_inner]; exact h.horizon _

lemma slope : deriv a.V a.base = -(2 * a.κ) := by
  rw [← a.pot_inner]
  exact h.core.κ_eq

lemma lower_dV {y} (hy : y ∈ Icc a.base (a.base + 1)) :
    -(2 * a.κ) - 4 * (y - a.base) ≤ deriv a.V y := by
  have hm : MonotoneOn (fun y => deriv a.V y + 4 * y) (Icc a.base (a.base + 1)) := by
    apply mono_d
    intro z hz
    have hd : DifferentiableAt ℝ (deriv a.V) z :=
      (show CAt 1 _ _ from (h.reg z).derivWithin le_rfl).differentiableAt (by decide)
    refine ⟨_, ?_, hd.hasDerivAt.add ((hasDerivAt_id' z).const_mul 4)⟩
    price! [h.curv z hz]
  have q := hm (left_mem_Icc.mpr (by price)) hy hy.1
  price [h.slope]

lemma lower_V {y} (hy : y ∈ Icc a.base (a.base + 1)) :
    -a.V y ≤ 2 * a.κ * (y - a.base) + 2 * (y - a.base) ^ 2 := by
  have hm : MonotoneOn (fun y => a.V y + 2 * a.κ * y + 2 * (y - a.base) ^ 2)
      (Icc a.base (a.base + 1)) := by
    apply mono_d
    intro z hz
    have i := hasDerivAt_id' z
    refine ⟨_, ?_, (((h.reg z).differentiableAt (by decide)).hasDerivAt.add
      (i.const_mul (2 * a.κ))).add (((i.sub_const a.base).pow 2).const_mul 2)⟩
    norm_num
    price! only [h.lower_dV hz]
  have q := hm (left_mem_Icc.mpr (by price)) hy hy.1
  price [h.zero]

lemma speed_cont : Continuous a.speed :=
  (continuous_const.max
    (continuous_iff_continuousAt.mpr (fun y => (h.reg y).continuousAt)).neg).sqrt

lemma speed_pos (y) : 0 < a.speed y := by
  rw [Profile.speed, Real.sqrt_pos]
  price [h.positive]

lemma speed_upper {y} (hy : y ∈ Icc a.base (a.base + 1)) :
    a.speed y ≤ 2 * (a.κ + (y - a.base)) := by
  price [h.lower_V hy, a.speed_sq y, h.positive]

lemma arc_der (y) : HasDerivAt a.arc (a.speed y)⁻¹ y := by
  have hc : Continuous (fun z => (a.speed z)⁻¹) :=
    h.speed_cont.inv₀ (fun z => (h.speed_pos z).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma delay_der (y) : HasDerivAt a.delay ((a.speed y)⁻¹ ^ 2) y := by
  have hc : Continuous (fun z => (a.speed z)⁻¹ ^ 2) :=
    (h.speed_cont.inv₀ (fun z => (h.speed_pos z).ne')).pow _
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma arc_lower : -Real.log a.κ ≤ 2 * (a.arc a.far - a.arc a.base) := by
  have hp := h.positive
  have hm : MonotoneOn (fun y => 2 * a.arc y - Real.log (a.κ + (y - a.base)))
      (Icc a.base (a.base + 1)) := by
    apply mono_d
    intro y hy
    refine ⟨_, ?_, ((h.arc_der y).const_mul 2).sub
      ((((hasDerivAt_id' y).sub_const a.base).const_add a.κ).log (by price))⟩
    price [h.speed_upper hy, h.speed_pos y]
  have hn : MonotoneOn a.arc (Icc (a.base + 1) a.far) :=
    mono_d fun y _ => ⟨_, inv_nonneg.mpr (h.speed_pos y).le, h.arc_der y⟩
  have h₁ : a.base ≤ a.base + 1 := by price
  have h₂ := h.width_one.le
  have h₃ := hm ⟨le_rfl, h₁⟩ ⟨h₁, le_rfl⟩ h₁
  have h₄ := hn ⟨le_rfl, h₂⟩ ⟨h₂, le_rfl⟩ h₂
  dsimp only at h₃
  rw [sub_self, add_zero, add_sub_cancel_left] at h₃
  price +logs

lemma span_arc (small : a.κ < Real.exp (-100)) : Real.pi < a.arc a.far - a.arc a.base := by
  price +logs [h.arc_lower, h.positive, Real.pi_le_four]

end Round

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
