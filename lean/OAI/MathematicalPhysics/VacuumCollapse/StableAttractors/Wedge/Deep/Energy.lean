module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep.Dissipation -- internal
import Mathlib.MeasureTheory.Integral.DivergenceTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Box inequality, local pullback, and conclusion

Final stage of the deep energy argument (`Deep.energy`). The dissipative current
from the previous files gives integral bounds, here on the cap of **one** pulled
back spacetime box chosen for the target point. The divergence theorem does
double duty for the Sobolev step.

* `extract`: box integral + trace inequality.
* `Scene.Patch`: the geometry of the box (all but the cap are outflow).
* `Scene.Patch.final_mass`: apply `extract` to the pulled-back current and mass.
* `Scene.step`: thus the estimates required by `finish_of_step`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep

set_option autoImplicit false

-- begin internal

section

open Gauge
open scoped Accelerate EstAuto

/-! ## Box divergence theorem -/

section
open Extensions
open Set MeasureTheory
variable {n : ℕ}

def cube (n : ℕ) : Set (X n) := Icc (-1) 1

def tube (n : ℕ) (a b : ℝ) : Set (X (n+1)) := Icc (X.cons a (-1)) (X.cons b 1)

variable {a b : ℝ}

theorem cube_mem {x : X n} : x ∈ cube n ↔ ∀ i, x i ∈ Icc (-1) 1 :=
  ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem tube_mem {x : X (n+1)} :
    x ∈ tube n a b ↔ x 0 ∈ Icc a b ∧ X.tail x ∈ cube n := by
  simp only [tube, cube, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
    X.cons_zero, X.cons_succ, X.tail_apply]
  exact and_and_and_comm

theorem cons_mem {t : ℝ} {x : X n} :
    X.cons t x ∈ tube n a b ↔ t ∈ Icc a b ∧ x ∈ cube n := by simp [tube_mem]

theorem cube_tube (n) : cube (n+1) = tube n (-1) 1 := by
  ext x
  rw [cube_mem, tube_mem, cube_mem, Fin.forall_fin_succ]
  rfl

theorem integral_cube_const (c : ℝ) :
    ∫ _x in cube n, c = 2^n * c := by
  rw [setIntegral_const, cube, Measure.real, Real.volume_Icc_pi_toReal (fun i => by norm_num)]
  norm_num

/-- C¹ with outward side flux (including the initial face). -/
structure Outflow (a : ℝ) (J : X (n+1) → X (n+1)) (x : X (n+1)) : Prop where
  reg : CAt 1 J x
  bot : x 0 = a → J x 0 ≤ 0
  left (i : Fin n) : x i.succ = -1 → J x i.succ ≤ 0
  right (i : Fin n) : x i.succ = 1 → 0 ≤ J x i.succ

theorem cap_le (hab : a ≤ b) {J : X (n+1) → X (n+1)}
    (h : ∀ x ∈ tube n a b, Outflow a J x) :
    (∫ y in cube n, J (X.cons b y) 0) ≤ ∫ x in tube n a b, diverge J x := by
  let A : X (n+1) := X.cons a (-1)
  let B : X (n+1) := X.cons b 1
  let f := fun i x => J x i
  have le : A ≤ B := by simp [A, B, Pi.le_def, Fin.forall_fin_succ, hab]
  have cf (i) : COn 1 (f i) (Icc A B) := fun _ hx => contDiffAt_pi.mp (h _ hx).reg i
  have cd : ContinuousOn (diverge J) (Icc A B) :=
    continuousOn_finsetSum _ fun i _ =>
      ((cf i).pd i (l := 0) (by simp)).continuousOn
  have dt := integral_divergence_of_hasFDerivAt_off_countable' A B le f
    (fun i => fderiv ℝ (f i)) ∅ countable_empty (fun i => (cf i).continuousOn)
    (fun x hx i => by
      have q j := hx.1 j trivial
      exact ((cf i x ⟨fun j => (q j).1.le, fun j => (q j).2.le⟩).diff le_rfl).hasFDerivAt)
    (cd.integrableOn_compact isCompact_Icc)
  -- Discard all boundary terms except the final cap.
  apply le_trans _ dt.ge
  rw [Fin.sum_univ_succ]
  apply le_add_of_le_of_nonneg
  · have ea : A ∘ (0 : Fin (n+1)).succAbove = -1 := by ext; simp [A]
    have eb : B ∘ (0 : Fin (n+1)).succAbove = 1 := by ext; simp [B]
    rw [ea, eb]
    simp only [A, B, X.cons_zero, Fin.insertNth_zero]
    exact (le_sub_self_iff _).mpr (setIntegral_nonpos measurableSet_Icc fun y hy =>
      (h _ (cons_mem.mpr ⟨left_mem_Icc.mpr hab, hy⟩)).bot (by simp))
  · refine Finset.sum_nonneg fun i _ => sub_nonneg.mpr (le_trans
      (setIntegral_nonpos measurableSet_Icc fun y hy => ?_)
      (setIntegral_nonneg measurableSet_Icc fun y hy => ?_))
    · apply (h _ ?_).left i
      · simp [A]
      · exact Fin.insertNth_mem_Icc.mpr ⟨left_mem_Icc.mpr (le _), hy⟩
    · apply (h _ ?_).right i
      · simp [B]
      · exact Fin.insertNth_mem_Icc.mpr ⟨right_mem_Icc.mpr (le _), hy⟩

theorem cap_deriv (hab : a ≤ b) {f : X (n+1) → ℝ} (hf : COn 1 f (tube n a b))
    (hbot : ∀ x ∈ tube n a b, x 0 = a → f x ≤ 0) :
    (∫ y in cube n, f (X.cons b y)) ≤ ∫ x in tube n a b, pd 0 f x := by
  let J := fun x => X.cons (f x) (0 : X n)
  have hj : ∀ x ∈ tube n a b, Outflow a J x := fun x hx =>
    ⟨(hf x hx).xcons contDiffAt_const, hbot x hx, by simp [J], by simp [J]⟩
  simpa [diverge, J, Fin.sum_univ_succ] using cap_le hab hj

/-! ## Trace on the cube -/

/-- One rung of an iteration for extracting pointwise bounds. -/
structure Rung (c : ℝ) (f g : X n → ℝ) (x : X n) : Prop where
  reg : CAt 1 f x
  nn : 0 ≤ f x
  bot (i : Fin n) : x i = -1 → f x ≤ 0
  slope (i : Fin n) : pd i f x ≤ c * g x

variable {c : ℝ}

theorem Rung.face {f g : X (n+1) → ℝ} {t : ℝ} {x : X n} (h : Rung c f g (X.cons t x)) :
    Rung c (fun y => f (X.cons t y)) (fun y => g (X.cons t y)) x where
  reg := h.reg.slice
  nn := h.nn
  bot i hi := h.bot i.succ (by simpa using hi)
  slope i := (pd_slice i h.reg.diff1).trans_le (h.slope i.succ)

theorem rung_step (hc : 0 ≤ c) {f g h : X (n+1) → ℝ}
    (hf : ∀ x ∈ cube (n+1), Rung c f g x) (hg : ∀ x ∈ cube (n+1), Rung c g h x)
    (hb : b ∈ Icc (-1) 1) :
    (∫ y in cube n, f (X.cons b y)) ≤ c * ∫ x in cube (n+1), g x := by
  have sub : tube n (-1) b ⊆ cube (n+1) := by
    rw [cube_tube]
    simp only [subset_def, tube_mem]
    exact fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans hb.2⟩, hx.2⟩
  have cf : COn 1 f (tube n (-1) b) := fun _ hx => (hf _ (sub hx)).reg
  have cg : COn 1 g (cube (n+1)) := fun _ hx => (hg _ hx).reg
  have ig : IntegrableOn (fun x => c * g x) (cube (n+1)) volume :=
    (cg.continuousOn.integrableOn_compact isCompact_Icc).const_mul _
  refine (cap_deriv hb.1 cf (fun _ hx => (hf _ (sub hx)).bot 0)).trans ?_
  rw [← integral_const_mul]
  refine le_trans (setIntegral_mono_on ?_ (ig.mono_set sub) measurableSet_Icc
    (fun _ hx => (hf _ (sub hx)).slope 0))
    (setIntegral_mono_set ig ?_ (Filter.Eventually.of_forall sub))
  · exact (cf.pd 0 (l := 0) (by simp)).continuousOn.integrableOn_compact isCompact_Icc
  · exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => mul_nonneg hc (hg x hx).nn

/-- Restrict successively to coordinate slices (hence to a point). Each time, bound
the slice integral by the whole cube integral of the next rung using `cap_deriv`
(vertical current in `cap_le`). -/
theorem trace_cube (hc : 0 ≤ c) (f : ℕ → X n → ℝ)
    (h : ∀ j ≤ n, ∀ x ∈ cube n, Rung c (f j) (f (j+1)) x)
    {x : X n} (hx : x ∈ cube n) :
    f 0 x ≤ c^n * ∫ y in cube n, f n y := by
  induction n with
  | zero =>
    have e : ∀ y, f 0 y = f 0 x := fun y => congrArg _ (Subsingleton.elim ..)
    rw [funext e, integral_cube_const]
    simp
  | succ n ih =>
    rw [cube_tube, tube_mem] at hx
    have ih := ih (fun j y => f j (X.cons (x 0) y)) (by
      intro j hj y hy
      exact (h j (by omega) _ (by rw [cube_tube]; exact cons_mem.mpr ⟨hx.1, hy⟩)).face) hx.2
    rw [X.cons_tail] at ih
    rw [pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left
      (rung_step hc (h _ (by omega)) (h _ le_rfl) hx.1) (pow_nonneg hc _))

/-- Summary: extract pointwise estimates on the cap. The top rung is controlled
(up to a remainder) by the cap flux of a current meeting the conditions of the
divergence inequality `cap_le`. -/
theorem extract (hab : a ≤ b) (hc : 0 ≤ c) {α σ : ℝ} (hα : 0 < α)
    (J : X (n+1) → X (n+1)) (f : ℕ → X n → ℝ)
    (hj : ∀ x ∈ tube n a b, Outflow a J x ∧ diverge J x ≤ 0)
    (hf : ∀ j ≤ n, ∀ y ∈ cube n, Rung c (f j) (f (j+1)) y)
    (cap : ∀ y ∈ cube n, α * f n y ≤ J (X.cons b y) 0 + σ)
    {x : X n} (hx : x ∈ cube n) :
    f 0 x ≤ c^n * (2^n * σ / α) := by
  refine (trace_cube hc f hf hx).trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hα).mpr ?_) (pow_nonneg hc _))
  have ij : IntegrableOn (fun y => J (X.cons b y) 0) (cube n) volume := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro y hy
    have h := (hj _ (cons_mem.mpr ⟨right_mem_Icc.mpr hab, hy⟩)).1.reg.slice
    exact (contDiffAt_pi.mp h 0).continuousAt.continuousWithinAt
  have ik : IntegrableOn (fun _ => σ) (cube n) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have cf : COn 1 (f n) (cube n) := fun _ hy => (hf n le_rfl _ hy).reg
  calc
    _ ≤ ∫ y in cube n, J (X.cons b y) 0 + σ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on
        ((cf.continuousOn.integrableOn_compact isCompact_Icc).const_mul α)
        (ij.add ik) measurableSet_Icc cap
    _ ≤ 2^n * σ := by
      rw [integral_add ij ik, integral_cube_const]
      apply add_le_of_nonpos_left
      exact (cap_le hab (fun y hy => (hj y hy).1)).trans
        (setIntegral_nonpos measurableSet_Icc (fun y hy => (hj y hy).2))

end

/-! ## Chain rule -/

namespace FD

variable {n : ℕ} {x : X n} {i : Fin n}

theorem unscaled {f : X n → ℝ} {a} (h : FD x i 1 f a) : pd i f x = a :=
  (one_mul _).symm.trans h.eq

theorem coord (j) :
    FD x i 1 (fun x => x j) (if j = i then 1 else 0) :=
  (slot j contDiffAt_id (hasDerivAt_id' _)).congr (by simp [eq_comm])

theorem chain {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype α] [Axes E α]
    {φ : X n → E} {v : α → ℝ} {g : E → ℝ}
    (h : ∀ j, FD x i 1 (fun y => Axes.coord j (φ y)) (v j)) (hg : CAt 1 g (φ x)) :
    FD x i 1 (fun y => g (φ y)) (∑ j, v j * pd j g (φ x)) := by
  have r : CAt 1 φ x := by
    rw [← funext fun y => Axes.expansion (φ y)]
    exact ContDiffAt.sum fun j _ => (h j).reg.smul contDiffAt_const
  refine ⟨hg.chain r, ?_⟩
  rw [one_mul, pd_comp _ (hg.diff le_rfl) (r.diff le_rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pd_clm _ _ (r.diff le_rfl), (h j).unscaled, smul_eq_mul]

end FD

/-! ## Triangular Jacobian and pullback -/

/-- Change of coordinates with constant positive diagonal widths and a shear in z. -/
structure Shear (φ s : X 4 → X 4) (w : X 4) (x : X 4) : Prop where
  pos (i) : 0 < w i
  zero : s x 1 = 0
  flat (i) : FD x 1 1 (fun y => s y i) 0
  jac (i j) : FD x i 1 (fun y => φ y j)
    (w i * ((if j = i then 1 else 0) - if j = 1 then s x i else 0))

def normal (s : X 4) : X 4 := fun i => (if i = 1 then 1 else 0) + s i

/-- Pullback current, also subtracting a time component. -/
def liftCurrent (φ s : X 4 → X 4) (w : X 4) (J : X 4 → X 4)
    (g : ℝ → ℝ) (x : X 4) (i : Fin 4) : ℝ :=
  (w i)⁻¹ * (J (φ x) i + if i = 1 then dotProduct (s x) (J (φ x)) else 0)
    - clock i * g (x 0)

namespace Shear

variable {φ s : X 4 → X 4} {w : X 4} {x : X 4}

theorem pull_t (hw : w 0 = 1) (J g) :
    liftCurrent φ s w J g x 0 = J (φ x) 0 - g (x 0) := by
  simp [liftCurrent, clock, hw]

theorem pull_z (J g) :
    liftCurrent φ s w J g x 1 = (w 1)⁻¹ * dotProduct (normal (s x)) (J (φ x)) := by
  simp [liftCurrent, clock, dotProduct, normal, add_mul, Finset.sum_add_distrib]

theorem pull_zero {J} (h : J (φ x) = 0) {i} (hi : i ≠ 0) (g) :
    liftCurrent φ s w J g x i = 0 := by simp [liftCurrent, h, dotProduct, clock, hi]

variable (hs : Shear φ s w x)
include hs

theorem reg : CAt 1 φ x := contDiffAt_pi.mpr fun j => (hs.jac 0 j).reg

theorem chain {f : X 4 → ℝ} (hf : CAt 1 f (φ x)) (i) :
    FD x i 1 (fun y => f (φ y)) (w i * (pd i f (φ x) - s x i * pd 1 f (φ x))) := by
  refine (FD.chain (hs.jac i) hf).congr ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  simp [sub_mul, Finset.sum_sub_distrib]

theorem lift {J : X 4 → X 4} (hj : CAt 1 J (φ x))
    {g : ℝ → ℝ} {d} (hg : CAt 1 g (x 0)) (hd : HasDerivAt g d (x 0)) :
    CAt 1 (liftCurrent φ s w J g) x ∧
    diverge (liftCurrent φ s w J g) x = diverge J (φ x) - d := by
  -- Cross term from z shift, canceled by the z flux correction.
  let cross (i) := s x i * pd 1 (fun y => J y i) (φ x)
  have chainJ (i j) := hs.chain (contDiffAt_pi.mp hj j) i
  have h (i) : FD x i 1 (fun y => liftCurrent φ s w J g y i)
      (pd i (fun y => J y i) (φ x) - cross i +
        (if i = 1 then ∑ j, cross j else 0) -
        if i = 0 then d else 0) := by
    have correction : FD x i 1 (fun y => if i = 1 then dotProduct (s y) (J (φ y)) else 0)
        (w i * (if i = 1 then ∑ j, cross j else 0)) := by
      split_ifs
      · subst i
        rw [Finset.mul_sum]
        refine FD.sum fun j _ => ((hs.flat j).mul (chainJ 1 j)).congr ?_
        simp [cross, hs.zero, mul_left_comm]
      · rw [mul_zero]; exact .const _
    refine ((FD.cmul _ ((chainJ i i).add correction)).sub (FD.cmul _ (FD.slot 0 hg hd))).congr ?_
    rw [← mul_add, inv_mul_cancel_left₀ (hs.pos i).ne']
    congr 1
    unfold clock
    split <;> simp
  refine ⟨contDiffAt_pi.mpr fun i => (h i).reg, ?_⟩
  unfold diverge
  simp_rw [fun i => (h i).unscaled]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

end Shear

/-! ## Localized patch

Normalized coordinates `x` for endpoint `p`, with time `x 0` unchanged;
spatial coordinates in the cube. `Patch.map` rolls this semi-infinite tube
underneath the graph, with angular widths essentially the frame widths at p,
and bounded z thickness (enough to reach from p down into the vanishing region).

We'll check:
* `at_tip` and `region`: hits p and stays in the region of estimates;
* `below_wall`: the bottom-z and angular faces are in the vanishing region;
* `good`: outflow through the top-z face;
* `shear`: Jacobian form to pull back our current.
-/
namespace Scene
open scoped Dominance

variable {ι : Type} [Fintype ι] {D : Deep ι} (S : Scene D)

def width [Cur] (p : X 4) (i : Fin 2) : ℝ := D.s (p 0) (tr i) / S.ε

def labels [Cur] (p x : X 4) : X 2 := fun i => p (tr i) + S.width p i * x (tr i)

variable {p x : ℋ (X 4)}

def Inside (p x : ℋ (X 4)) := Ev (x 0 ≤ p 0 ∧ X.tail x ∈ cube 3)

/-- Parameters for such a patch: just the z width. -/
structure Patch (p : ℋ (X 4)) where
  endpoint : D.Region p
  L : ℋ ℝ
  bd : D.G.Dom L 1
  pos : Ev (0 < L)
  large {x : ℋ (X 4)} : Inside p x → Ev (D.graph (x 0, S.labels p x) - L < -D.B)

theorem Inside.le (h : Inside p x) : Ev (x 0 ≤ p 0) := h.mono (·.1)

theorem Inside.z (h : Inside p x) : Ev (|x 1| ≤ 1) :=
  h.mono fun h => abs_le.mpr (cube_mem.mp h.2 0)

theorem Inside.y (h : Inside p x) (i) : Ev (|x (tr i)| ≤ 1) :=
  h.mono fun h => abs_le.mpr (cube_mem.mp h.2 i.succ)

theorem near_base (hp : D.Region p) (hx : Inside p x) : D.Near (S.labels p x) := by
  have b : D.G.Dom (S.labels p x - ang p) S.ε := by
    refine Dom.pi fun i => ?_
    change D.G.Dom (p (tr i) + D.s (p 0) (tr i) / S.ε * x (tr i) - p (tr i)) S.ε
    simp only [add_sub_cancel_left]
    dominance! only [S.ok.y_small hp.time i, S.rise hp.time, hx.y i, S.gap]
  exact hp.near.move (by dominance! only [b, S.gap])

theorem exists_patch (hp : D.Region p) : Nonempty (S.Patch p) := by
  obtain ⟨c, bd, h⟩ := Dom.uniform (G := D.G)
    (x := fun x : X 4 => D.graph (x 0, S.labels p x)) (a := fun _ => 1)
    (p := fun x => x 0 ≤ p 0 ∧ X.tail x ∈ cube 3)
    (fun x (hx : Inside p x) => (S.ok.graph (hp.time.mono hx.le) (S.near_base hp hx)).val)
  refine ⟨⟨hp, c + |D.B| + 1, by dominance only [bd, S.ok.B], ?_, ?_⟩⟩
  · evt [h]
    linarith only [h.1, abs_nonneg D.B]
  · intro x hx
    unfold Inside at hx
    evt [h, hx]
    have hh := h.2 x hx
    rw [Real.norm_eq_abs, abs_one, mul_one] at hh
    linarith only [(le_abs_self _).trans hh, le_abs_self D.B]

namespace Patch
open scoped EvRW

variable {S} (P : S.Patch p)

/-- Squared angular distance in cube coordinates. -/
def radius (x : X 4) : ℝ := ∑ i, x (tr i) * x (tr i)

theorem radius_nn (x : X 4) : 0 ≤ radius x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem le_radius (x : X 4) (i) : x (tr i)^2 ≤ radius x := by
  rw [sq]
  exact Finset.single_le_sum (f := fun i => x (tr i) * x (tr i))
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

omit [Fintype ι] in
theorem radius_bd (hx : Inside p x) : D.G.Dom (radius x) 1 := by
  unfold radius
  refine Dom.sum _ fun i _ => ?_
  dominance only [hx.y i]

section
variable [Cur]

/-- Growth factor from the past towards endpoint p, slower than either
frame rate. It speeds up the z drop off center to pay for the angular tilt. -/
def progress (_P : S.Patch p) (t : ℝ) : ℝ := Real.exp ((D.b.κ/5) * (t-p 0))

def gap (_P : S.Patch p) : ℝ := D.graph (p 0, ang p) - p 1

def dropZ (x : X 4) : ℝ :=
  P.gap + (P.L + P.progress (x 0)) * radius x + P.L * (1 - x 1)

def map (x : X 4) : X 4 :=
  X.cons (x 0) (X.cons (D.graph (x 0, S.labels p x) - P.dropZ x) (S.labels p x))

/-- Widths. -/
def w : X 4 := X.cons 1 (X.cons P.L (S.width p))

/-- Add to dz to get the conormal to a constant-cube-z slice. -/
def tilt (x : X 4) : X 4 :=
  X.cons
    ((D.b.κ/5) * P.progress (x 0) * radius x -
      pd (.inl ()) D.graph (x 0, S.labels p x))
    (X.cons 0 fun i =>
      (S.width p i)⁻¹ * (P.L + P.progress (x 0)) * 2 * x (tr i) -
      pd (.inr i) D.graph (x 0, S.labels p x))

theorem w_t : P.w 0 = 1 := rfl
theorem w_z : P.w 1 = P.L := rfl
theorem w_y (i) : P.w (tr i) = S.width p i := by simp [w, tr]

variable (x : X 4)

theorem map_t : P.map x 0 = x 0 := rfl
theorem map_z : P.map x 1 = D.graph (x 0, S.labels p x) - P.dropZ x := rfl
theorem map_y (i) : P.map x (tr i) = p (tr i) + S.width p i * x (tr i) := by
  simp [map, tr, labels]

theorem map_ang : ang (P.map x) = S.labels p x := by simp [ang, map]

theorem tilt_t : P.tilt x 0 =
    (D.b.κ/5) * P.progress (x 0) * radius x - pd (.inl ()) D.graph (x 0, S.labels p x) := rfl

theorem tilt_z : P.tilt x 1 = 0 := rfl

theorem tilt_y (i) : P.tilt x (tr i) =
    (S.width p i)⁻¹ * (P.L + P.progress (x 0)) * 2 * x (tr i) -
    pd (.inr i) D.graph (x 0, S.labels p x) := by simp [tilt, tr]

end

attribute [local simp] w_t w_z w_y map_t map_y map_ang tilt_z

def tip : X 3 := X.cons 1 0

theorem tip_mem : tip ∈ cube 3 := by
  simp [cube_mem, Fin.forall_fin_succ, tip]

theorem at_tip [Cur] : P.map (X.cons (p 0) tip) = p := by
  let x := X.cons (p 0) tip
  have hz : x 1 = 1 := rfl
  have hy (i) : x (tr i) = 0 := by simp [x, tr, tip]
  have e : (x 0, S.labels p x) = (p 0, ang p) := by
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [labels, hy, mul_zero, add_zero]; rfl
  change P.map x = _
  funext i
  cases i using slots with
  | t => rfl
  | z => simp [map_z, e, dropZ, radius, hy, hz, gap]
  | y => simp [hy]

theorem w_pos (i) : Ev (0 < P.w i) := by
  cases i using slots with
  | t => exact .all one_pos
  | z => exact P.pos
  | y i =>
    simp only [w_y]
    exact S.ep.mono fun e => div_pos (D.s_pos ..) e

theorem gap_nn : Ev (0 ≤ P.gap) := P.endpoint.below.mono sub_nonneg.mpr

theorem gap_bd : D.G.Dom P.gap 1 :=
  (S.ok.graph P.endpoint.time P.endpoint.near).val.sub P.endpoint.z

theorem progress_pos (t : ℋ ℝ) : Ev (0 < P.progress t) := .all (Real.exp_pos _)

variable (hx : Inside p x)
include P hx

theorem time : D.Time (x 0) := P.endpoint.time.mono hx.le

theorem graph : D.G.Sym ⊤ D.graph (x 0, S.labels p x) 1 1 :=
  S.ok.graph (P.time hx) (S.near_base P.endpoint hx)

theorem progress_bd : D.G.Dom (P.progress (x 0)) 1 := by
  have h : Ev (P.progress (x 0) ≤ 1) := by
    evt [hx.le] with le
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg S.ok.κ.le (by norm_num)) (sub_nonpos.mpr le))
  dominance only [h, P.progress_pos (x 0)]

theorem drop_nn : Ev (0 ≤ P.dropZ x) := by
  evt [P.gap_nn, P.pos, P.progress_pos (x 0), hx.z] with g l q z
  have : 0 ≤ 1 - x 1 := sub_nonneg.mpr (abs_le.mp z).2
  have r := radius_nn x
  unfold dropZ
  positivity

theorem region : D.Region (P.map x) where
  time := P.time (x := x) hx
  near := by
    change D.Near (ang (P.map x))
    simpa using S.near_base P.endpoint hx
  z := by
    simp only [map_z, dropZ]
    dominance! only [P.bd, P.progress_bd hx, P.gap_bd, (P.graph hx).val,
      radius_bd (D := D) hx, hx.z]
  below := by
    change Ev (_ ≤ D.graph (x 0, ang (P.map x)))
    evt [P.drop_nn hx] with h
    rw [map_ang, map_z]
    exact sub_le_self _ h

def Wall (x : X 4) : Prop := x 1 = -1 ∨ ∃ i, |x (tr i)| = 1

omit P hx in
theorem wall_left (x : X 4) (i : Fin 3) (h : x i.succ = -1) : Wall x := by
  cases i using Fin.cases with
  | zero => exact .inl h
  | succ i => exact .inr ⟨i, by simp [tr, h]⟩

theorem below_wall (hw : Ev (Wall x)) : Ev (P.map x 1 < -D.B) := by
  evt [P.large hx, P.gap_nn, P.pos, P.progress_pos (x 0), hx.z, hw] with b g l q z wall
  rw [map_z]
  refine (sub_le_sub_left ?_ _).trans_lt b
  unfold dropZ
  have r := radius_nn x
  rcases wall with hz | ⟨i, hi⟩
  · rw [hz]
    linear_combination g + l.le + (P.L + P.progress (x 0)) * r
  · have h := le_radius x i
    rw [← sq_abs, hi] at h
    linear_combination g + P.L * h + radius x * q.le + P.L * (abs_le.mp z).2

/-! ## Margin survives localization -/

theorem frame_width (i) :
    D.G.Dom (D.s (x 0) (tr i)) (P.progress (x 0) * S.ε * S.width p i) := by
  have h : Ev (D.s (x 0) (tr i) ≤ P.progress (x 0) * D.s (p 0) (tr i)) := by
    evt [hx.le] with le
    have e (t) := D.s_exp t (tr i)
    simp only [bend_y] at e
    unfold progress
    rw [e, e, ← Real.exp_add, Real.exp_le_exp]
    have b := sub_nonneg.mpr (S.ok.rate_bd i)
    have k := S.ok.κ
    linear_combination ((D.rate i - 1/5) * D.b.κ) * le
  unfold width
  dominance! only [h, S.ep, D.sp (x 0) (tr i)]

theorem gradient (j : Unit ⊕ Fin 2) :
    D.G.Dom (pd j D.graph (x 0, S.labels p x)) 1 := by
  simpa using ((P.graph hx).pd (l := ⊤) j le_top).val

theorem tilt_bd : D.G.Dom (P.tilt x 0) 1 := by
  simp only [tilt_t]
  dominance only [P.progress_bd hx, radius_bd (D := D) hx, P.gradient hx (.inl ())]

theorem margin :
    Ev (0 < P.tilt x 0) ∧ D.G.Dom (D.rise (x 0)) (P.tilt x 0) ∧
    D.G.Dom (P.progress (x 0) * radius x) (P.tilt x 0) := by
  obtain ⟨hn, bd⟩ := S.ok.margin (P.time hx) (S.near_base P.endpoint hx)
  have r : Ev (0 ≤ radius x) := .all (radius_nn _)
  have q := P.progress_pos (x 0)
  have pos : Ev (0 < -pd (.inl ()) D.graph (x 0, S.labels p x)) := hn.mono neg_pos.mpr
  simp only [tilt_t, sub_eq_add_neg]
  constructor
  · evt [pos, r, q]
    exact add_pos_of_nonneg_of_pos (by have k := S.ok.κ; positivity) pos
  · constructor <;> dominance! only [bd, pos, q, r, S.ok.κ]

theorem tilt_trans (i) :
    D.G.Dom (D.s (x 0) (tr i) * P.tilt x (tr i)) (S.ε * √(P.tilt x 0)) := by
  obtain ⟨pos, lo, r⟩ := P.margin hx
  simp only [tilt_y, mul_sub]
  apply Dom.sub
  · have h : Ev (x (tr i)^2 ≤ radius x) := .all (le_radius ..)
    dominance only [P.frame_width hx i, P.progress_bd hx, h, r, pos, P.bd]
  · dominance only [S.ok.y_small (P.time hx) i, lo, S.rise (P.time hx), pos,
      P.gradient hx (.inr i), S.gap]

theorem good : S.Good (P.map x) (D.s (P.map x 0) * normal (P.tilt x)) := by
  obtain ⟨pos, lo, -⟩ := P.margin hx
  apply S.good_of_small (P.region hx)
  · simpa [normal] using pos
  · simp [normal]
  · simpa [normal] using P.tilt_bd hx
  · simpa [normal] using lo
  · refine Dom.pi fun i => ?_
    simpa [across, normal] using P.tilt_trans hx i

theorem at_cap (he : Ev (x 0 = p 0)) (i : Fin 4) (hi : i ≠ 0) :
    D.G.Dom (P.w i) (D.s (x 0) i / S.ε) ∧ D.G.Dom (P.w i * P.tilt x i) 1 := by
  cases i using slots with
  | t => exact (hi rfl).elim
  | z =>
    simp only [tilt_z, s_z, w_z]
    constructor <;> dominance only [P.bd, S.gap, S.ep]
  | y i =>
    have b : D.G.Dom (P.w (tr i)) (D.s (x 0) (tr i) / S.ε) := by
      evrw [he]
      simp only [w_y, width]
      exact .refl
    exact ⟨b, by dominance only [b, P.tilt_trans hx i, P.tilt_bd hx, S.ep, (P.margin hx).1]⟩

/-! ## The patch has a shear Jacobian -/

section
open scoped Est
omit P hx
variable [Cur] (y : X 4)

theorem y_fd (i j) :
    FD y i 1 (fun x => S.labels p x j)
      (S.width p j * if tr j = i then 1 else 0) :=
  ((FD.const _).add ((FD.coord (tr j)).cmul _)).congr (zero_add _)

theorem via_base {g : ℝ × X 2 → ℝ} (hg : CAt 1 g (y 0, S.labels p y)) (i) :
    FD y i 1 (fun x => g (x 0, S.labels p x))
      ((if 0 = i then pd (.inl ()) g (y 0, S.labels p y) else 0) +
       ∑ j, if tr j = i then S.width p j * pd (.inr j) g (y 0, S.labels p y) else 0) := by
  let v : Unit ⊕ Fin 2 → ℝ
    | .inl _ => if 0 = i then 1 else 0
    | .inr j => S.width p j * if tr j = i then 1 else 0
  refine (FD.chain (φ := fun x => (x 0, S.labels p x)) (g := g) (v := v) ?_ hg).congr ?_
  · exact fun | .inl () => FD.coord 0 | .inr j => y_fd y i j
  · simp [Fintype.sum_sum_type, v]

omit [Cur] in
theorem tr_eq (i j) : tr i = tr j ↔ i = j := by simp [tr]

def dr (y : X 4) (i : Fin 4) : ℝ :=
  ∑ j, if tr j = i then 2 * y (tr j) else 0

omit [Cur] in
theorem radius_fd (i) : FD y i 1 radius (dr y i) := by
  refine FD.sum fun j _ => ((FD.coord (tr j)).mul (FD.coord (tr j))).congr ?_
  split <;> ring

include P

theorem progress_fd (i) :
    FD y i 1 (fun x => P.progress (x 0)) (if i = 0 then D.b.κ/5 * P.progress (y 0) else 0) := by
  have h := exp_line (D.b.κ/5) (p 0) (y 0)
  exact (FD.slot 0 h.1 h.2).congr (by simp [progress, mul_comm])

theorem flat (hg : CAt 2 D.graph (y 0, S.labels p y)) (i) :
    FD y 1 1 (fun x => P.tilt x i) 0 := by
  have g (j : Unit ⊕ Fin 2) : FD y 1 1 (fun x => pd j D.graph (x 0, S.labels p x)) 0 := by
    apply (via_base y (hg.pd j (show (1 : ℕ∞)+1 ≤ 2 from le_rfl)) 1).congr
    simp
  cases i using slots with
  | z => exact .const _
  | t =>
    simp only [tilt_t]
    est_core [g, P.progress_fd y 1, radius_fd y 1]
    simp [dr]
  | y j =>
    simp only [tilt_y]
    est_core [g, P.progress_fd y 1, @FD.coord]
    simp

theorem jac (hg : CAt 1 D.graph (y 0, S.labels p y)) (hw : ∀ i, 0 < P.w i) (i j) :
    FD y i 1 (fun x => P.map x j)
      (P.w i * ((if j = i then 1 else 0) - if j = 1 then P.tilt y i else 0)) := by
  cases j using slots with
  | t =>
    apply (FD.coord 0).congr
    by_cases h : 0 = i
    · subst i; simp
    · simp [h]
  | y j =>
    simp only [map_y]
    apply (y_fd (p := p) (S := S) y i j).congr
    by_cases h : tr j = i
    · subst i; simp
    · simp [h]
  | z =>
    simp only [map_z, dropZ]
    est_core [via_base y hg i, P.progress_fd y i, radius_fd y i, @FD.coord]
    cases i using slots with
    | t => simp [tilt_t, dr, mul_assoc]
    | z => simp [dr]
    | y i =>
      have wn : S.width p i ≠ 0 := by simpa using (hw (tr i)).ne'
      simp [tilt_y, dr, tr_eq, (tr_ne_t i).symm, (tr_ne_z i).symm, mul_sub, mul_assoc, wn]

end

theorem shear : Ev (Shear P.map P.tilt P.w x) := by
  evt [(P.graph hx).uc 2 le_top, Ev.forall_finite.mpr P.w_pos] with hg hw
  exact ⟨hw, rfl, P.flat x hg, P.jac x (hg.of_le (by decide)) hw⟩

/-! ## Apply the cube inequality

Our rungs are the sums of squared weighted fields (`mass`) to successive orders,
pulled back on the cap. For our current, `sink` absorbs the source and initial
flux, and pays for the pointwise `final_mass` estimate. Compare the hypotheses
of `extract` to `rung`, `outflow` and `endpoint_flux`.
-/

theorem wall_zero (k) : Ev (Wall x → S.mass k (P.map x) = 0) := by
  refine Ev.imp_iff.mpr fun hw => ?_
  have h : Ev (∀ I ∈ words k, pds I D.u (P.map x) = 0) :=
    ev_finset fun I _ => S.field.vanishes (P.region hx) (P.below_wall hx hw) I
  evt [h]
  exact Finset.sum_eq_zero fun I hi => by simp [U, h I hi]

theorem rolled_slope (he : Ev (x 0 = p 0)) (k) (i : Fin 4) (hi : i ≠ 0) :
    Ev (pd i (fun y => S.mass k (P.map y)) x ≤
      D.R / S.ε^400 * S.mass (k+1) (P.map x)) := by
  have eq : Ev (pd i (fun y => S.mass k (P.map y)) x =
      P.w i * pd i (S.mass k) (P.map x) -
      P.w i * P.tilt x i * pd 1 (S.mass k) (P.map x)) := by
    evt [P.shear hx, S.mass_reg (P.region hx) k] with h hm
    simpa only [mul_sub, mul_assoc] using (h.chain hm i).unscaled
  have nn : Ev (0 ≤ S.mass (k+1) (P.map x)) := .all (S.mass_nonneg ..)
  have d := S.mass_slope (P.region hx) k i hi
  have dz := S.mass_slope (P.region hx) k 1 (by decide)
  simp only [map_t, s_z] at d dz
  evrw [eq]
  obtain ⟨w, s⟩ := P.at_cap hx he i hi
  dominance only [d, dz, w, s, nn, S.gap, S.ep, S.ok.Rp, D.sp (x 0) i]

def endMass [Cur] (k : ℕ) (y : X 3) : ℝ := S.mass k (P.map (X.cons (p 0) y))

omit hx in
theorem rung (k) :
    Ev (∀ y ∈ cube 3, Rung (D.R / S.ε^400) (P.endMass k) (P.endMass (k+1)) y) := by
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  have hy' : Inside p (X.cons (p 0) y) := by simpa [Inside] using hy
  have sl : Ev (∀ i : Fin 3, pd i.succ (fun y => S.mass k (P.map y)) (X.cons (p 0) y) ≤
      D.R / S.ε^400 * P.endMass (k+1) y) :=
    Ev.forall_finite.mpr fun i => P.rolled_slope hy' (.all rfl) k i.succ (Fin.succ_ne_zero _)
  evt [P.shear hy', S.mass_reg (P.region hy') k, P.wall_zero hy' k, sl]
    with hs hm wall sl
  have r := hm.chain hs.reg
  exact ⟨r.slice, S.mass_nonneg ..,
    fun i hi => (wall (wall_left _ i (by simpa using hi))).le,
    fun i => (pd_slice i r.diff1).trans_le (sl i)⟩

variable (F : S.Form)

def trial [Cur] : X 4 → X 4 :=
  liftCurrent P.map P.tilt P.w (S.current F.P) (S.sink (p 0))

theorem outflow {t : ℋ ℝ}
    (init : Ev (x 0 = t → S.current F.P (P.map x) 0 ≤ S.sink (p 0) (x 0))) :
    Ev (Outflow t (P.trial F) x ∧ diverge (P.trial F) x ≤ 0) := by
  have wall : Ev (Wall x → S.current F.P (P.map x) = 0) :=
    Ev.imp_iff.mpr fun hw => S.current_zero (P.region hx) (P.below_wall hx hw) _
  evt [wall, init, P.shear hx, S.current_reg F (P.region hx),
      S.current_nonneg F (P.region hx) _ (P.good hx),
      S.divergence_le F (P.region hx) P.endpoint.time hx.le]
    with wall init hs reg top d
  obtain ⟨r, e⟩ := hs.lift reg (S.sink_reg (p 0) _) (S.sink_deriv ..)
  unfold trial
  rw [e]
  refine ⟨⟨r, ?_, ?_, ?_⟩, sub_nonpos.mpr d⟩
  · rw [Shear.pull_t P.w_t]; exact fun h => sub_nonpos.mpr (init h)
  · exact fun i hi =>
      (Shear.pull_zero (wall (wall_left _ i hi)) (Fin.succ_ne_zero _) _).le
  · intro i hi
    cases i using Fin.cases with
    | zero =>
      rw [show (0 : Fin 3).succ = 1 from rfl, Shear.pull_z]
      exact mul_nonneg (inv_pos.mpr (hs.pos 1)).le top
    | succ i =>
      have e : x (tr i) = 1 := hi
      exact (Shear.pull_zero (wall (.inr ⟨i, by simp [e]⟩)) (Fin.succ_ne_zero _) _).ge

omit hx in
theorem endpoint_flux :
    Ev (∀ y ∈ cube 3, S.amp (p 0) * P.endMass S.J y ≤
      P.trial F (X.cons (p 0) y) 0 + S.sink (p 0) (p 0)) := by
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  have hy' : Inside p (X.cons (p 0) y) := by simpa [Inside] using hy
  evt [S.current_time F (P.region hy')] with h
  rw [trial, Shear.pull_t P.w_t, X.cons_zero, sub_add_cancel]
  exact h

omit hx in
theorem final_mass (k : ℕ) (hk : k+3 = S.J) :
    Ev (S.mass k p ≤ (D.R / S.ε^400)^3 * (2^3 * S.sink (p 0) (p 0) / S.amp (p 0))) := by
  obtain ⟨F⟩ := Lyapunov.form S
  obtain ⟨t, lt, init⟩ := S.current_initial F P.endpoint.time
  have hj : Ev (∀ x ∈ tube 3 t (p 0), Outflow t (P.trial F) x ∧ diverge (P.trial F) x ≤ 0) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun h => ?_
    have hx : Inside p x := by
      unfold Inside
      evt [h]
      exact ⟨(tube_mem.mp h).1.2, (tube_mem.mp h).2⟩
    exact P.outflow hx F (Ev.imp_iff.mpr fun e => init _ (P.region hx) e)
  have hf : Ev (∀ j ∈ Finset.Iic 3, ∀ y ∈ cube 3, Rung (D.R / S.ε^400)
      (P.endMass (k+j)) (P.endMass (k+(j+1))) y) :=
    ev_finset fun j _ => P.rung (k+j)
  evt [hj, hf, P.endpoint_flux F, lt, S.amp_pos (p 0), S.ok.Rp, S.ep]
    with hj hf cap lt amp r ep
  have e : S.mass k p = P.endMass (k+0) tip := by rw [endMass, at_tip, Nat.add_zero]
  rw [e]
  exact extract lt.le (by positivity) amp _ (fun j => P.endMass (k+j)) hj
    (fun j h => hf j (Finset.mem_Iic.mpr h)) (by rw [hk]; exact cap) tip_mem

end Patch

theorem step (I : Word) (hj : I.length + 3 = S.J) (hp : D.Region p) :
    D.G.Dom (pds I D.u p)
      (D.size D.n 4 (p 0) * D.bill I (p 0) / S.ε^(2000*(I.length+1))) := by
  obtain ⟨P⟩ := S.exists_patch hp
  apply S.from_mass
  dominance only [P.final_mass _ hj, show Ev (0 ≤ S.mass I.length p) from .all (S.mass_nonneg ..)]

end Scene

end

-- end internal

/-- Deep energy estimate: under graph outflow, wave and field assumptions,
obtain residual-size decay (with a fixed R-loss) through all priced derivatives,
at any sequence of points in the region. See `Third.Wedge.Deep` for the setup. -/
public theorem energy {ι : Type} [Fintype ι] (D : Deep ι)
    (ho : D.Ok) (ha : D.Wave) (hu : D.Field)
    {x : ℋ (X 4)} (hx : D.Region x) :
    D.G.Sym ⊤ D.u x (D.costs (x 0)) (D.size D.n 4 (x 0)) := /-impl-/
  finish_of_step ho hu (fun I ε sl wk _ hy =>
    Scene.step ⟨I.length+3, ε, sl, ho, ha, hu, wk⟩ I rfl hy) hx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep
