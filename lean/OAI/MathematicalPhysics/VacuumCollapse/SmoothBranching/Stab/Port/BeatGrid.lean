module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Hit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Algebra of beat grids

Here we handle mainly algebraic identities, pointwise in the ultra index.
See `SmoothBranching.Stab.Port.Grid` for the conventions: rows along
axis 0, columns along axis 1; false and true respectively. We include

* formulas for row, column and mixed difference coefficients
  (`one` for a single, `two` both), packing grids by those coefficients;
* product formulas, with explicit `step` error terms;
* the complex coefficient operators `Beat.coeff`, single or mixed;
* some tools for complexified coefficients. We may work either in
  `Cx`, or in concrete coordinates on pointwise data;
* demodulated `slot` and `mode`, Leibniz and calculus with these.

This file is about identities (also for arbitrarily large data); size
estimates and actual negligible-error versions of product and chain
rules are to come.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Generic Distr
open scoped FastInstances

-- For faster typeclass search in algebraic expressions on the grid.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid AddCommGroup.toAddGroup
  AddCommMonoid.toAddMonoid AddMonoid.toAddZeroClass

namespace Grid

/-- Holding non-input axis fixed at base. -/
def single {E : Sort*} (i b : Bool) (u : Grid E) : E :=
  if i then u none (some b) else u (some b) none

def spoke (i : Bool) : Finset ℕ := if i then {1} else {0}

lemma spoke_subset (i : Bool) : spoke i ⊆ axes := by cases i <;> decide

lemma cases_axes {s : Finset ℕ} (hs : s ⊆ axes) :
    s = ∅ ∨ (∃ i, s = spoke i) ∨ s = axes := by
  have e : axes.powerset = {∅, spoke false, spoke true, axes} := by decide
  simpa [e, or_assoc] using Finset.mem_powerset.mpr hs

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UIdx]

def one (i b : Bool) (u : Grid E) : E := coef (spoke i) b b u

def two (b c : Bool) (u : Grid E) : E := coef axes b c u

private lemma singleton_coef (i : ℕ) (u : Cu E) :
    Generic.coef {i} u = vertex ∅ (delta i u) := by
  rw [show ({i} : Finset ℕ) = insert i ∅ by simp, Generic.coef_insert (by simp), Generic.coef_empty]

private lemma spoke_coef (i b c : Bool) (u : Grid E) :
    coef (spoke i) b c u = step⁻¹ • (single i (if i then c else b) u - base u) := by
  cases i
  · exact singleton_coef 0 (cube b c u)
  · exact singleton_coef 1 (cube b c u)

lemma one_eq (i b : Bool) (u : Grid E) :
    one i b u = step⁻¹ • (single i b u - base u) := by
  simp [one, spoke_coef]

lemma coef_spoke (i b c : Bool) (u : Grid E) :
    coef (spoke i) b c u = one i (if i then c else b) u := by
  rw [one_eq, spoke_coef]

lemma two_eq (b c : Bool) (u : Grid E) :
    two b c u = step⁻¹ • (step⁻¹ • (u (some b) (some c) - single false b u) -
      one true c u) := by
  rw [two, coef, show axes = insert 1 {0} by decide,
      Generic.coef_insert (by decide), singleton_coef, one_eq]
  rfl

lemma single_eq (i b : Bool) (u : Grid E) :
    single i b u = base u + step • one i b u := by
  rw [one_eq, smul_inv_smul₀ step_pos.ne', add_sub_cancel]

lemma pair_eq (b c : Bool) (u : Grid E) :
    u (some b) (some c) = base u + step • one false b u +
      step • (one true c u + step • two b c u) := by
  rw [← single_eq, two_eq, smul_inv_smul₀ step_pos.ne', add_sub_cancel,
      smul_inv_smul₀ step_pos.ne', add_sub_cancel]

/-- Make a grid with specified coefficients. -/
def pack (x : E) (v w : Bool → Bool → E) : Grid E
  | none, none => x
  | some b, none => x + step • v false b
  | none, some c => x + step • v true c
  | some b, some c => x + step • v false b + step • (v true c + step • w b c)

lemma pack_self (u : Grid E) :
    pack (base u) (fun i b => one i b u) (fun b c => two b c u) = u := by
  funext a b
  symm
  cases a <;> cases b
  · rfl
  · exact single_eq true _ u
  · exact single_eq false _ u
  · exact pair_eq _ _ u

section
variable (x : E) (v w : Bool → Bool → E)

@[simp]
lemma base_pack : base (pack x v w) = x := rfl

@[simp]
lemma one_pack (i b : Bool) : one i b (pack x v w) = v i b := by
  have e : single i b (pack x v w) = x + step • v i b := by cases i <;> rfl
  rw [one_eq, base_pack, e, add_sub_cancel_left, inv_smul_smul₀ step_pos.ne']

@[simp]
lemma two_pack (b c : Bool) : two b c (pack x v w) = w b c := by
  rw [two_eq, single_eq, one_pack, one_pack, base_pack, pack, add_sub_cancel_left,
      inv_smul_smul₀ step_pos.ne', add_sub_cancel_left, inv_smul_smul₀ step_pos.ne']
end

lemma test_coef (P : E → Prop) (u : Grid E) :
    (∀ s ⊆ axes, ∀ b c, P (coef s b c u)) ↔
      P (base u) ∧ (∀ i b, P (one i b u)) ∧ ∀ b c, P (two b c u) := by
  refine ⟨fun h => ⟨?_, fun i b => h _ (spoke_subset i) _ _, h axes le_rfl⟩, ?_⟩
  · rw [← coef_base u false false]
    exact h _ (Finset.empty_subset _) _ _
  rintro ⟨hx,hv,hw⟩ s hs b c
  rcases cases_axes hs with rfl | ⟨i,rfl⟩ | rfl
  · rwa [coef_base]
  · rw [coef_spoke]; exact hv ..
  · exact hw b c

/-! ## Linearity -/

def coefL (s : Finset ℕ) (b c : Bool) : Grid E →ₗ[ℝ] E where
  toFun := coef s b c
  map_add' u v := Generic.coef_add s (cube b c u) (cube b c v)
  map_smul' a u := Generic.coef_smul s a (cube b c u)

variable {F : Type*} [AddCommGroup F] [Module ℝ F]
variable {L : Type*} [FunLike L E F] [LinearMapClass L ℝ E F]

lemma coef_map (s : Finset ℕ) (b c : Bool) (f : L) (u : Grid E) :
    coef s b c (fun t z => f (u t z)) = f (coef s b c u) :=
  Generic.coef_map s f (cube b c u)

lemma one_map (i b : Bool) (f : L) (u : Grid E) :
    one i b (fun t z => f (u t z)) = f (one i b u) :=
  coef_map _ _ _ f u

lemma two_map (b c : Bool) (f : L) (u : Grid E) :
    two b c (fun t z => f (u t z)) = f (two b c u) :=
  coef_map _ _ _ f u

variable {α : Type*}

lemma coef_apply (s : Finset ℕ) (b c : Bool) (u : Grid (α → E)) (x : α) :
    coef s b c u x = coef s b c (fun t z => u t z x) :=
  (coef_map s b c (LinearMap.proj x) u).symm

lemma one_apply (i b : Bool) (u : Grid (α → E)) (x : α) :
    one i b u x = one i b (fun t z => u t z x) :=
  coef_apply _ _ _ u x

lemma two_apply (b c : Bool) (u : Grid (α → E)) (x : α) :
    two b c u x = two b c (fun t z => u t z x) :=
  coef_apply _ _ _ u x

/-! ## Products -/

variable {D : Type*} [AddCommGroup D] [Module ℝ D]
variable (B : E →ₗ[ℝ] F →ₗ[ℝ] D)

private lemma delta_B (x x' : E) (y y' : F) :
    step⁻¹ • (B (x + step • x') (y + step • y') - B x y) =
      B x y' + B x' y + step • B x' y' := by
  rw [map_add B, map_smul B, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_add, map_smul, map_smul, add_assoc, add_sub_cancel_left,
      ← smul_add, inv_smul_smul₀ step_pos.ne', add_assoc]

omit [UIdx] in
private lemma single_B (i b : Bool) (u : Grid E) (v : Grid F) :
    single i b (fun t z => B (u t z) (v t z)) = B (single i b u) (single i b v) := by
  cases i <;> rfl

lemma one_bilin (i b : Bool) (u : Grid E) (v : Grid F) :
    one i b (fun t z => B (u t z) (v t z)) =
      B (base u) (one i b v) + B (one i b u) (base v) + step • B (one i b u) (one i b v) := by
  rw [one_eq, single_B, single_eq, single_eq]
  exact delta_B ..

def spill (u : Grid E) (v : Grid F) (b c : Bool) :=
  B (one false b u + one true c u) (two b c v) +
  B (two b c u) (one false b v + one true c v + step • two b c v)

lemma two_bilin (b c : Bool) (u : Grid E) (v : Grid F) :
    two b c (fun t z => B (u t z) (v t z)) =
      B (base u) (two b c v) + B (two b c u) (base v) +
      (B (one false b u) (one true c v) + B (one true c u) (one false b v)) +
      step • spill B u v b c := by
  rw [two_eq, single_B, single_eq, single_eq, pair_eq b c u, pair_eq b c v, one_bilin, delta_B]
  rw [inv_smul_eq_iff₀ step_pos.ne']
  simp only [spill, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
  abel
end

end Grid

namespace Beat

open Grid
open Complex (I)

/-! ## Combining real and imaginary probes -/

section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def combine (a : Bool → E) := a false + I • a true

def combine₂ (a : Bool → Bool → E) := combine (fun b => combine (a b))

lemma combine₂_eq (a : Bool → Bool → E) :
    combine₂ a = (a false false - a true true) + I • (a false true + a true false) := by
  simp only [combine₂, combine]
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_add, sub_eq_add_neg]
  ac_rfl

lemma combine₂_swap (a : Bool → Bool → E) : combine₂ (fun b c => a c b) = combine₂ a := by
  rw [combine₂_eq, combine₂_eq, add_comm (a true false)]

lemma combine_add (a b : Bool → E) :
    combine (fun i => a i + b i) = combine a + combine b := by
  rw [combine, smul_add, add_add_add_comm]
  rfl

lemma combine₂_add (a b : Bool → Bool → E) :
    combine₂ (fun i j => a i j + b i j) = combine₂ a + combine₂ b := by
  simp only [combine₂, combine_add]

lemma combine_sub (a b : Bool → E) :
    combine (fun i => a i - b i) = combine a - combine b := by
  simp only [combine, smul_sub]
  abel

lemma combine₂_sub (a b : Bool → Bool → E) :
    combine₂ (fun i j => a i j - b i j) = combine₂ a - combine₂ b := by
  simp only [combine₂, combine_sub]

lemma combine_smul {R : Type*} [Semiring R] [Module R E] [SMulCommClass ℂ R E]
    (c : R) (a : Bool → E) :
    combine (fun i => c • a i) = c • combine a := by
  rw [combine, smul_comm, ← smul_add]
  rfl

lemma combine₂_smul {R : Type*} [Semiring R] [Module R E] [SMulCommClass ℂ R E]
    (c : R) (a : Bool → Bool → E) :
    combine₂ (fun i j => c • a i j) = c • combine₂ a := by
  simp only [combine₂, combine_smul]

variable {F D : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup D] [Module ℂ D]
variable {L : Type*} [FunLike L E F] [LinearMapClass L ℂ E F]

lemma combine_map (f : L) (a : Bool → E) :
    combine (fun i => f (a i)) = f (combine a) := by
  simp [combine]

lemma combine₂_map (f : L) (a : Bool → Bool → E) :
    combine₂ (fun i j => f (a i j)) = f (combine₂ a) := by
  simp only [combine₂, combine_map]

lemma combine₂_bilin (B : E →ₗ[ℂ] F →ₗ[ℂ] D) (a : Bool → E) (b : Bool → F) :
    combine₂ (fun i j => B (a i) (b j)) = B (combine a) (combine b) := by
  simp only [combine₂, combine_map]
  exact combine_map (B.flip _) _
end

/-! ## Beat coefficients -/

section
variable {E F : Type}
  [AddCommGroup E] [Module ℝ E] [Module ℂ E]
  [AddCommGroup F] [Module ℝ F] [Module ℂ F]
  [UIdx]

lemma coeff_some (i : Bool) (u : Grid E) :
    coeff (some i) u = combine (fun b => one i b u) := rfl

lemma coeff_none (u : Grid E) :
    coeff none u = combine₂ (fun b c => two b c u) := (combine₂_eq (fun b c => two b c u)).symm

lemma coeff_add (j : Option Bool) (u v : Grid E) :
    coeff j (u + v) = coeff j u + coeff j v := by
  have h (s b c) : coef s b c (u + v) = coef s b c u + coef s b c v :=
    map_add (coefL ..) u v
  cases j
  · simp only [coeff_none, two, h, combine₂_add]
  · simp only [coeff_some, one, h, combine_add]

variable [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]

lemma coeff_map (j : Option Bool) (f : E →ₗ[ℂ] F) (u : Grid E) :
    coeff j (fun t z => f (u t z)) = f (coeff j u) := by
  have h (s b c) : coef s b c (fun t z => f (u t z)) = f (coef s b c u) :=
    coef_map s b c (f.restrictScalars ℝ) u
  cases j <;> simp only [coeff_none, coeff_some, two, one, h, combine₂_map, combine_map]

def coeffL (j : Option Bool) : Grid E →ₗ[ℂ] E where
  toFun := coeff j
  map_add' := coeff_add j
  map_smul' c u := coeff_map j (c • LinearMap.id) u

lemma coeff_apply {α : Type} (j : Option Bool) (u : Grid (α → E)) (x : α) :
    coeff j u x = coeff j (fun t z => u t z x) :=
  (coeff_map j (LinearMap.proj x) u).symm

/-! ## Product coefficients -/

variable {D : Type} [AddCommGroup D] [Module ℝ D] [Module ℂ D] [IsScalarTower ℝ ℂ D]
variable (B : E →ₗ[ℂ] F →ₗ[ℂ] D)

lemma coeff_some_bilin (i : Bool) (u : Grid E) (v : Grid F) :
    coeff (some i) (fun t z => B (u t z) (v t z)) =
      B (base u) (coeff (some i) v) + B (coeff (some i) u) (base v) +
      step • combine (fun b => B (one i b u) (one i b v)) := by
  have h (b) : one i b (fun t z => B (u t z) (v t z)) =
      B (base u) (one i b v) + B.flip (base v) (one i b u) + step • B (one i b u) (one i b v) :=
    one_bilin (B.restrictScalars₁₂ ℝ ℝ) i b u v
  simp only [coeff_some, h, combine_add, combine_smul]
  rw [combine_map, combine_map, LinearMap.flip_apply]

lemma coeff_none_bilin (u : Grid E) (v : Grid F) :
    coeff none (fun t z => B (u t z) (v t z)) =
      B (base u) (coeff none v) + B (coeff none u) (base v) +
        (B (coeff (some false) u) (coeff (some true) v) +
         B (coeff (some true) u) (coeff (some false) v)) +
      step • combine₂ (spill (B.restrictScalars₁₂ ℝ ℝ) u v) := by
  have h (b c) : two b c (fun t z => B (u t z) (v t z)) =
      B (base u) (two b c v) + B.flip (base v) (two b c u) +
        (B (one false b u) (one true c v) + B.flip (one false b v) (one true c u)) +
      step • spill (B.restrictScalars₁₂ ℝ ℝ) u v b c :=
    two_bilin (B.restrictScalars₁₂ ℝ ℝ) b c u v
  simp only [coeff_none, coeff_some, h, combine₂_add, combine₂_smul, combine₂_map]
  rw [combine₂_bilin B (fun b => one false b u) (fun c => one true c v),
      combine₂_bilin B.flip (fun b => one false b v) (fun c => one true c u)]
  rfl
end

/-! ## Complexification helpers -/

section
variable {E F D : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup D] [Module ℝ D]

def prolongReal [Module ℂ D] [IsScalarTower ℝ ℂ D] (f : E →ₗ[ℝ] D) :
    Cx E →ₗ[ℝ] D :=
  f.comp (Cx.probe 1) + I • f.comp (Cx.probe (-I))

/-- Universal property. -/
def prolong [Module ℂ D] [IsScalarTower ℝ ℂ D] (f : E →ₗ[ℝ] D) :
    Cx E →ₗ[ℂ] D where
  toFun := prolongReal f
  map_add' := map_add _
  map_smul' z x := by
    have hi : prolongReal f (I • x) = I • prolongReal f x := by
      change f ((I • x) 1) + I • f ((I • x) (-I)) = I • (f (x 1) + I • f (x (-I)))
      simp [smul_add, smul_smul, add_comm]
    change prolongReal f (z • x) = z • prolongReal f x
    rw [show z = z.re • (1 : ℂ) + z.im • I by simp]
    simp only [add_smul, smul_assoc, one_smul, map_add, map_smul, hi]

lemma prolong_apply [Module ℂ D] [IsScalarTower ℝ ℂ D] (f : E →ₗ[ℝ] D) (x : Cx E) :
    prolong f x = f x.re + I • f x.im := rfl

@[simp]
lemma prolong_single [Module ℂ D] [IsScalarTower ℝ ℂ D] (f : E →ₗ[ℝ] D) (x : E) :
    prolong f (Cx.single x) = f x := by simp [prolong_apply]

def liftOne : (E →ₗ[ℝ] F) →ₗ[ℝ] (Cx E →ₗ[ℂ] Cx F) where
  toFun := Cx.map
  map_add' _ _ := LinearMap.ext fun _ => Cx.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => Cx.ext fun _ => rfl

@[simp]
lemma liftOne_apply (f : E →ₗ[ℝ] F) (x : Cx E) (w : ℂ) : liftOne f x w = f (x w) := rfl

@[simp]
lemma liftOne_single (f : E →ₗ[ℝ] F) (x : E) :
    liftOne f (Cx.single x) = Cx.single (f x) :=
  Cx.ext fun _ => by simp

def liftTwo (B : E →ₗ[ℝ] F →ₗ[ℝ] D) : Cx E →ₗ[ℂ] Cx F →ₗ[ℂ] Cx D :=
  prolong (liftOne.comp B)

@[simp]
lemma liftTwo_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] D) (x : Cx E) (y : Cx F) (w : ℂ) :
    liftTwo B x y w = B x.re (y w) + B x.im (y (w * I)) := rfl

@[simp]
lemma liftTwo_single (B : E →ₗ[ℝ] F →ₗ[ℝ] D) (x : E) (y : F) :
    liftTwo B (Cx.single x) (Cx.single y) = Cx.single (B x y) := by
  rw [liftTwo, prolong_single, LinearMap.comp_apply, liftOne_single]
end

abbrev cxReal : Cx ℝ ≃ₗ[ℂ] ℂ := Cx.realEquiv.symm

@[simp]
lemma cxReal_single (x : ℝ) : cxReal (Cx.single x) = x :=
  Complex.ext (Cx.single_re _) (Cx.single_im _)

def cxVec {α : Type*} : Cx (α → ℝ) ≃ₗ[ℂ] (α → ℂ) :=
  Cx.piEquiv.trans (LinearEquiv.piCongrRight (fun _ => cxReal))

@[simp]
lemma cxVec_single {α : Type*} (x : α → ℝ) : cxVec (Cx.single x) = fun i => (x i : ℂ) :=
  funext fun i => Complex.ext (congrFun (Cx.single_re x) i) (congrFun (Cx.single_im x) i)

/-! ## Slot notation

Positive degrees only; `base` means degree zero. `frequency` in
`Hit` accepts actual phase functions, while here we use just a pair of
arguments at a point. Columns already signed on input.
-/

def angle (a : Bool → ℝ) : Option Bool → ℝ
  | none => a false + a true
  | some i => a i

def demod [UIdx] (a : Bool → ℝ) (j : Option Bool) : ℂ :=
  osc (K * angle a j)

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [UIdx]

def slot [Module ℂ E] (a : Bool → ℝ) (j : Option Bool) (u : Grid E) : E :=
  demod a j • coeff j u

def mode (a : Bool → ℝ) (j : Option Bool) (u : Grid E) : Cx E :=
  slot a j (fun t z => Cx.single (u t z))

lemma slot_map [Module ℂ E] [Module ℂ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    (a : Bool → ℝ) (j : Option Bool) (f : E →ₗ[ℂ] F) (u : Grid E) :
    slot a j (fun t z => f (u t z)) = f (slot a j u) := by
  rw [slot, slot, map_smul, coeff_map]

lemma mode_to [Module ℂ F] [IsScalarTower ℝ ℂ F]
    (a : Bool → ℝ) (j : Option Bool) (f : Cx E →ₗ[ℂ] F) (u : Grid E) :
    f (mode a j u) = slot a j (fun t z => f (Cx.single (u t z))) :=
  (slot_map a j f _).symm

lemma mode_map (a : Bool → ℝ) (j : Option Bool) (f : E →ₗ[ℝ] F) (u : Grid E) :
    mode a j (fun t z => f (u t z)) = liftOne f (mode a j u) := by
  rw [mode_to]
  simp only [liftOne_single, mode]

lemma mode_scalar (a : Bool → ℝ) (j : Option Bool) (u : Grid ℝ) :
    cxReal (mode a j u) = slot a j (fun t z => (u t z : ℂ)) := by
  simpa only [LinearEquiv.coe_coe, cxReal_single] using mode_to a j cxReal.toLinearMap u

lemma mode_vector {α : Type} (a : Bool → ℝ) (j : Option Bool) (u : Grid (α → ℝ)) :
    cxVec (mode a j u) = slot a j (fun t z i => (u t z i : ℂ)) := by
  simpa only [LinearEquiv.coe_coe, cxVec_single] using mode_to a j cxVec.toLinearMap u

end

/-! ## Slot calculus -/

lemma demod_none [UIdx] (a : Bool → ℝ) :
    demod a none = demod a (some false) * demod a (some true) := by
  simp [demod, angle, osc, mul_add, add_mul, Complex.exp_add]
  exact mul_comm ..

lemma demod_ne [UIdx] (a : Bool → ℝ) (j) : demod a j ≠ 0 := Complex.exp_ne_zero _

lemma demod_opp [UIdx] (a : Bool → ℝ) (j) : demod (-a) j = (demod a j)⁻¹ := by
  have : angle (-a) j = -angle a j := by cases j <;> simp [angle, add_comm]
  simp [demod, this, osc, Complex.exp_neg]

section
variable {E F D : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup D]
  [Module ℂ E] [Module ℂ F] [Module ℂ D] [UIdx]
variable (a : Bool → ℝ)

lemma demod_bilin (B : E →ₗ[ℂ] F →ₗ[ℂ] D) (v : E) (w : F) :
    demod a none • B v w = B (demod a (some false) • v) (demod a (some true) • w) := by
  rw [map_smul B, LinearMap.smul_apply, map_smul, smul_smul, demod_none]

variable [Module ℝ E] [Module ℝ F] [Module ℝ D]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ D]

lemma slot_some_bilin (B : E →ₗ[ℂ] F →ₗ[ℂ] D) (i : Bool) (u : Grid E) (v : Grid F) :
    slot a (some i) (fun t z => B (u t z) (v t z)) =
      B (base u) (slot a (some i) v) + B (slot a (some i) u) (base v) +
      demod a (some i) • step • combine (fun b => B (one i b u) (one i b v)) := by
  simp only [slot, coeff_some_bilin, map_smul, LinearMap.smul_apply, smul_add]

lemma slot_none_bilin (B : E →ₗ[ℂ] F →ₗ[ℂ] D) (u : Grid E) (v : Grid F) :
    slot a none (fun t z => B (u t z) (v t z)) =
      B (base u) (slot a none v) + B (slot a none u) (base v) +
        (B (slot a (some false) u) (slot a (some true) v) +
         B (slot a (some true) u) (slot a (some false) v)) +
      demod a none • step • combine₂ (spill (B.restrictScalars₁₂ ℝ ℝ) u v) := by
  simp only [slot, coeff_none_bilin, map_smul, LinearMap.smul_apply, smul_add, smul_smul,
    demod_none]
  rw [mul_comm (demod a (some true))]
end

/-! ## Differentiating -/

section
open scoped FastInstances.Normed
variable {E F D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {x : E} {u : Grid (E → F)}

lemma cd_lin {k : WithTop ℕ∞} (h : ∀ b c, ContDiffAt ℝ k (u b c) x)
    (L : Grid F →ₗ[ℝ] D) :
    ContDiffAt ℝ k (fun t => L (fun b c => u b c t)) x :=
  L.toContinuousLinearMap.contDiff.comp_contDiffAt _
    (contDiffAt_pi.mpr fun b => contDiffAt_pi.mpr (h b))

lemma d_lin (h : ∀ b c, DifferentiableAt ℝ (u b c) x) (L : Grid F →ₗ[ℝ] D) :
    DifferentiableAt ℝ (fun t => L (fun b c => u b c t)) x ∧
    ∀ v, fderiv ℝ (fun t => L (fun b c => u b c t)) x v =
      L (fun b c => fderiv ℝ (u b c) x v) := by
  have hu := hasFDerivAt_pi.mpr fun b => hasFDerivAt_pi.mpr fun c => (h b c).hasFDerivAt
  have hd := L.toContinuousLinearMap.hasFDerivAt.comp x hu
  exact ⟨hd.differentiableAt, fun v => DFunLike.congr_fun hd.fderiv v⟩

variable [UIdx]

lemma fderiv_coef (h : ∀ b c, DifferentiableAt ℝ (u b c) x)
    (s : Finset ℕ) (b c : Bool) :
    fderiv ℝ (coef s b c u) x = coef s b c (fun i j => fderiv ℝ (u i j) x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [show coef s b c u = fun t => _ from funext (coef_apply s b c u)]
  exact ((d_lin h (coefL s b c)).2 v).trans (coef_map s b c
    (ContinuousLinearMap.apply ℝ F v) (fun i j => fderiv ℝ (u i j) x))

variable {a : E → Bool → ℝ} (j : Option Bool)

/-- Phase function, extracting a slot. -/
def carrier (a : E → Bool → ℝ) (j : Option Bool) (t : E) := angle (a t) j

lemma d_demod (ha : DifferentiableAt ℝ (carrier a j) x) :
    DifferentiableAt ℝ (fun t => demod (a t) j) x ∧
    ∀ v, fderiv ℝ (fun t => demod (a t) j) x v =
      demod (a x) j * (I * -(↑(K * fderiv ℝ (carrier a j) x v) : ℂ)) := by
  have hd := ((Complex.ofRealCLM.hasFDerivAt.comp _ (ha.hasFDerivAt.const_mul K)).neg.mul_const I).cexp
  exact ⟨hd.differentiableAt, fun v => DFunLike.congr_fun hd.fderiv v⟩

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

lemma d_slot (h : ∀ b c, DifferentiableAt ℝ (u b c) x)
    (ha : DifferentiableAt ℝ (carrier a j) x) (v : E) :
    slot (a x) j (fun b c => fderiv ℝ (u b c) x v) =
      fderiv ℝ (fun t => slot (a t) j (fun b c => u b c t)) x v +
      (I * K * (fderiv ℝ (carrier a j) x v : ℂ)) • slot (a x) j (fun b c => u b c x) := by
  let f t := coeff j (fun b c => u b c t)
  let r t := demod (a t) j
  have hd := d_lin h ((coeffL j).restrictScalars ℝ)
  have hf : fderiv ℝ f x v = coeff j (fun b c => fderiv ℝ (u b c) x v) := hd.2 v
  have hr : fderiv ℝ r x v = -(I * K * (fderiv ℝ (carrier a j) x v : ℂ) * r x) := by
    refine ((d_demod j ha).2 v).trans ?_
    unfold r
    push_cast
    ring
  change r x • _ = fderiv ℝ (r • f) x v + _ • r x • f x
  rw [fderiv_smul (c := r) (f := f) (d_demod j ha).1 hd.1]
  change r x • _ = r x • fderiv ℝ f x v + fderiv ℝ r x v • f x + _
  rw [hf, hr, neg_smul, smul_smul, neg_add_cancel_right]

end

/-! ## Chain rule

A fixed smooth function applied to a grid (real) sends the mixed
coefficient by its derivative plus a Hessian correction, with
higher order error. The following algebra converts this relation
from ordinary difference coefficients into the demodulated chain
rule. Later we'll estimate errors.
-/

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [UIdx]
  (a : Bool → ℝ) (L : E →ₗ[ℝ] F) (H : E →ₗ[ℝ] E →ₗ[ℝ] F)

lemma mode_some (i : Bool) (u : Grid E) :
    mode a (some i) u =
      demod a (some i) • combine (fun b => Cx.single (one i b u)) := by
  simp only [mode, slot, coeff_some, one_map]

lemma mode_none (u : Grid E) :
    mode a none u =
      demod a none • combine₂ (fun b c => Cx.single (two b c u)) := by
  simp only [mode, slot, coeff_none, two_map]

lemma mode_single (i : Bool) (u : Grid E) (v : Grid F) :
    mode a (some i) v - liftOne L (mode a (some i) u) =
      demod a (some i) • combine
        (fun b => Cx.single (one i b v - L (one i b u))) := by
  rw [mode_some, mode_some, map_smul, ← combine_map, ← smul_sub]
  simp only [map_sub, combine_sub, liftOne_single]

lemma mode_mixed (u : Grid E) (v : Grid F) :
    mode a none v - (liftOne L (mode a none u) +
      liftTwo H (mode a (some false) u) (mode a (some true) u)) =
      demod a none • combine₂
        (fun b c => Cx.single (two b c v - (L (two b c u) + H (one false b u) (one true c u)))) := by
  rw [mode_none, mode_none, mode_some, mode_some, ← demod_bilin, map_smul, ← combine₂_map,
      ← combine₂_bilin, ← smul_add, ← smul_sub]
  simp only [map_sub, map_add, combine₂_sub, combine₂_add, liftOne_single, liftTwo_single]
end

/-! ## Two differences via secants

Take a grid and its four real corners on a face, with values in E.
Write the four as
```
X  Y
Z  W
```
where X–Y is axis 1 (column coefficient above), X–Z is axis 0
(row coefficient). Suppose we have a secant `d` of f in a neighborhood
and a secant `H` of d (e.g. chord derivatives from `Ultra.Chord`).
The mixed coefficient for f is
```
  d(W,Z) two
  + H((W,Z),(Y,X)) (row + step•two, row) column
```
Thus near X up to `step`, the Hessian correction comes automatically
as the derivative *along diagonal pairs*.
-/

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [UIdx]

lemma two_fold (b c : Bool) (u : Grid E) :
    step⁻¹ • (u (some b) (some c) - single false b u) =
      one true c u + step • two b c u := by
  rw [two_eq, smul_inv_smul₀ step_pos.ne', add_sub_cancel]

lemma pair_diff (b c : Bool) (u : Grid E) :
    step⁻¹ • ((u (some b) (some c), single false b u) - (single true c u, base u)) =
      (one false b u + step • two b c u, one false b u) := by
  refine Prod.ext ?_ (one_eq false b u).symm
  change step⁻¹ • (u (some b) (some c) - single true c u) =
    one false b u + step • two b c u
  rw [inv_smul_eq_iff₀ step_pos.ne', pair_eq b c u, single_eq, smul_add, smul_add]
  abel

omit [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [UIdx] in
lemma single_map (f : E → F) (i b : Bool) (u : Grid E) :
    single i b (fun t z => f (u t z)) = f (single i b u) := by cases i <;> rfl
end

section
open scoped FastInstances.Normed
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [UIdx]

lemma one_secant (i b : Bool) (f : E → F) (u : Grid E)
    (d : E →L[ℝ] F) (hd : d (single i b u - base u) = f (single i b u) - f (base u)) :
    one i b (fun t z => f (u t z)) = d (one i b u) := by
  rw [one_eq, one_eq, single_map, map_smul, hd]
  rfl

lemma two_secant (b c : Bool) (f : E → F) (u : Grid E)
    (d₀ d₁ : E →L[ℝ] F) (H : E × E →L[ℝ] E →L[ℝ] F)
    (hd₀ : d₀ (single true c u - base u) = f (single true c u) - f (base u))
    (hd₁ : d₁ (u (some b) (some c) - single false b u) =
      f (u (some b) (some c)) - f (single false b u))
    (hH : H ((u (some b) (some c), single false b u) - (single true c u, base u)) = d₁ - d₀) :
    two b c (fun t z => f (u t z)) =
      d₁ (two b c u) + H (one false b u + step • two b c u, one false b u) (one true c u) := by
  rw [← pair_diff, map_smul, hH, smul_apply, sub_apply, two_eq, one_secant _ _ _ _ _ hd₀,
      single_map, ← hd₁, ← map_smul, two_fold, map_add, map_smul, inv_smul_eq_iff₀ step_pos.ne',
      smul_add, smul_inv_smul₀ step_pos.ne']
  abel
end

/-! ## Pure modes

A grid with one prescribed coefficient. Useful e.g. to make a
correction affecting the mixed coefficient only.
-/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [UIdx]

def part (x : Cx E) : Bool → E := fun b => if b then x.im else x.re

def stamp (j : Option Bool) (x : Cx E) : Grid E :=
  pack 0 (fun i b => if some i = j then part x b else 0)
    (fun b c => if none = j ∧ b = false then part x c else 0)

lemma mode_stamp (a : Bool → ℝ) (i j : Option Bool) (x : Cx E) :
    mode a i (stamp j x) = if i = j then demod a i • x else 0 := by
  have e : Cx.single x.re + I • Cx.single x.im = x := x.split.symm
  cases i
  · rw [mode_none]
    by_cases h : none = j
    · subst j
      simp [stamp, combine₂, combine, part, e]
    · simp [stamp, combine₂, combine, h]
  · rename_i i
    rw [mode_some]
    by_cases h : some i = j
    · subst j
      simp [stamp, combine, part, e]
    · simp [stamp, combine, h]

end

end Beat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port
