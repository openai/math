module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import Mathlib.Analysis.Normed.Operator.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Prices on raw varying normed spaces

We often have to do a calculation before passing to K values (one reason:
we may have a large varying normed space). A convenience wrapper `RPrice`
for handling prices on raw quantities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open scoped Topology

variable [Zoom] {p q : ℝ}

section

variable {E : Hy Type} [∀ [UIdx], SeminormedAddCommGroup E]

/-- The sequence has price p, i.e. is norm-bounded by the p-th power
up to subpower losses. -/
def RPrice (p : ℝ) (x : Family E) : Prop := ‖x‖ ≲[thin] stepR p

namespace RPrice

variable {x y : Family E}

theorem bound (hx : RPrice p x) : ‖x‖ ≲[thin] stepR p := hx

theorem moderate (hx : RPrice p x) : Moderate ‖x‖ := .of_thin hx

theorem exists_of_moderate (hx : Moderate ‖x‖) : ∃ y, RPrice y x := by
  obtain ⟨u,h⟩ := moderate_iff.mp hx
  exact ⟨u, Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (h.mono fun h => (le_abs_self _).trans h)⟩

theorem mono (hx : RPrice p x) (hq : q ≤ p) : RPrice q x :=
  hx.bound.trans (stepR_thin_iff.mpr hq)

theorem close (h : ∀ u < p, RPrice u x) : RPrice p x := thin_close h

theorem strict (hx : RPrice p x) (hq : q < p) : ‖x‖ ≺ stepR q :=
  Budget.StrictBound.strict (b := thin) fun g => stepR_thin_strict_iff.mpr hq (g.trans hx)

theorem lt (hx : RPrice p x) (hq : q < p) : Ev (‖x‖ < stepR q) := by
  filter_upwards [(hx.strict hq).lt] with _ h
  rwa [abs_norm, abs_of_pos (stepR_pos _)] at h

theorem le (hx : RPrice p x) (hq : q < p) : Ev (‖x‖ ≤ stepR q) := (hx.lt hq).mono le_of_lt

theorem of_le (h : Ev (‖x‖ ≤ stepR p)) : RPrice p x :=
  Budget.Bound.of_le (.of_forall (norm_nonneg _)) h

variable {F : Hy Type} [∀ [UIdx], SeminormedAddCommGroup F]

theorem of_norm_le {z : Family F} (hz : RPrice p z) (h : Ev (‖x‖ ≤ ‖z‖)) : RPrice p x :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) h).trans hz

theorem congr (hx : RPrice p x) (h : Ev (x = y)) : RPrice p y :=
  hx.of_norm_le (h.mono fun e => (congrArg _ e).ge)

theorem of_le_real {a : Hy ℝ} (ha : RPrice p a) (h : Ev (‖x‖ ≤ a)) : RPrice p x :=
  ha.of_norm_le (h.mono fun h => h.trans (le_abs_self _))

theorem zero : RPrice p (E := E) 0 :=
  of_le (.of_forall (fun [_] => by rw [norm_zero]; exact (stepR_pos _).le))

theorem add (hx : RPrice p x) (hy : RPrice p y) : RPrice p (x + y) :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le _ _))).trans (hx.bound.add hy)

theorem neg (hx : RPrice p x) : RPrice p (-x) :=
  hx.of_norm_le (.of_forall (norm_neg _).le)

theorem sub (hx : RPrice p x) (hy : RPrice p y) : RPrice p (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem sub_symm (h : RPrice p (x - y)) : RPrice p (y - x) := by
  simpa only [neg_sub] using h.neg

theorem sub_trans {z : Family E} (h : RPrice p (x - y)) (g : RPrice p (y - z)) :
    RPrice p (x - z) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem pair {y : Family F} (hx : RPrice p x) (hy : RPrice p y) : RPrice p (x, y) :=
  hx.bound.max hy

theorem fst {z : Family (E × F)} (h : RPrice p z) : RPrice p z.1 :=
  h.of_norm_le (.of_forall (le_max_left ..))

theorem snd {z : Family (E × F)} (h : RPrice p z) : RPrice p z.2 :=
  h.of_norm_le (.of_forall (le_max_right ..))

theorem norm (hx : RPrice p x) : RPrice p ‖x‖ := hx.bound.abs

theorem real {a : Hy ℝ} (ha : RPrice p a) : a ≲[thin] stepR p :=
  (thin.of_bound (abs_same _).2).trans ha

theorem step (p : ℝ) : RPrice p (stepR p) := (Budget.Bound.refl _).abs

theorem const {E : Type} [SeminormedAddCommGroup E] (x : E) : RPrice 0 x := by
  rw [RPrice]
  simp only [stepR_zero]
  exact Budget.Bound.const _

variable {k : Type} [NontriviallyNormedField k]
variable [∀ [UIdx], NormedSpace k E] [∀ [UIdx], NormedSpace k F]

theorem mul {a b : Hy k} (ha : RPrice p a) (hb : RPrice q b) : RPrice (p + q) (a * b) := by
  rw [RPrice]
  simp only [norm_mul, stepR_add]
  exact ha.bound.mul hb

theorem pow {a : Hy k} (ha : RPrice p a) (n : ℕ) : RPrice (n*p) (a ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact const _
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul ha

theorem smul {a : Hy k} (ha : RPrice p a) (hx : RPrice q x) : RPrice (p + q) (a • x) := by
  rw [RPrice]
  simp only [norm_smul, stepR_add]
  exact ha.bound.mul hx

theorem app {L : Family (E →L[k] F)} (hL : RPrice p L) (hx : RPrice q x) :
    RPrice (p + q) (L x) :=
  (hL.norm.mul hx.norm).of_le_real (.of_forall (L.le_opNorm x))

theorem via_unit [NormedAlgebra ℝ k] {L : Family (E →L[k] F)}
    (h : ∀ x : Family E, Ev (‖x‖ = 1) → RPrice p (L x)) : RPrice p L := by
  refine close fun u hu => of_le ?_
  have hu : Ev (∀ x, ‖x‖ = 1 → ‖L x‖ ≤ stepR u) :=
    ev_forall'.mpr fun x => ev_imp.mpr fun hx => (h x hx).le hu
  exact hu.mono fun h => ContinuousLinearMap.opNorm_le_of_unit_norm (stepR_pos _).le h

end RPrice
end

namespace RPrice

variable {E F k : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {x : Hy E}

theorem via_near {a : E} (hx : Near (𝓝 a) x) : RPrice 0 x :=
  let ⟨_, _, h⟩ := hx.bounded
  (const _).of_le_real (h.mono le_of_lt)

theorem near_zero (hx : RPrice p x) (hp : 0 < p) : Near (𝓝 (0 : E)) x := by
  have hn : ‖x‖ ≺ 1 := by simpa only [stepR_zero] using hx.strict hp
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr hn)

theorem map [NontriviallyNormedField k] [NormedSpace k E] [NormedSpace k F]
    (hx : RPrice p x) (L : E →L[k] F) : RPrice p (L x) := by
  simpa only [zero_add] using (const L).app hx

end RPrice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
