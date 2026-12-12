module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.SimpleIdeals
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Algebra.Module.Submodule.Union
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-!
# Product columns

Rational coordinates for tensoring all the absolute factors of the
Lie algebra.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor

open Matrix
open OAI.NumberTheory.Transcendence Groups
open Pink

namespace FaithfulTensor

open Function
open Module (Dual)

abbrev Tuple (G : QGrp) := (i : Atom G) → i.U
abbrev Tensor (G : QGrp) := MultilinearMap ℂ (fun i : Atom G => i.U) ℂ

variable {G : QGrp} [Fintype (Atom G)]

/-- Evaluation tensor on tuples of Lie algebra elements. -/
def form (f : Dual ℂ G.Mat) : Tensor G :=
  (MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap fun i => f ∘ₗ i.U.subtype

lemma form_apply (f : Dual ℂ G.Mat) (x : Tuple G) :
    form f x = ∏ i, f (x i) := rfl

/-- A basis of the span of the forms, rational on the ambient matrix space. -/
structure Frame (G : QGrp) [Fintype (Atom G)] where
  J : Type
  [fintype : Fintype J]
  [dec : DecidableEq J]
  test : J → Dual ℂ G.Mat
  rat (j) (σ : GalC) (x) : twist σ (test j x) = test j (twist σ x)
  indep : LinearIndependent ℂ (fun j => form (test j))
  cover (f : Dual ℂ G.Mat) :
    form f ∈ Submodule.span ℂ (Set.range fun j => form (test j))

attribute [instance] Frame.fintype Frame.dec

lemma exists_frame (G : QGrp) [Fintype (Atom G)] : Nonempty (Frame G) := by
  let p (y : G.Mat) : Dual ℂ G.Mat := {
    toFun := fun x => ∑ i, ∑ j, x i j * y i j
    map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum, mul_assoc] }
  have surj : Surjective p := by
    intro f
    refine ⟨of (fun i j => f (single i j 1)), LinearMap.ext fun x => ?_⟩
    change ∑ i, ∑ j, x i j * f (single i j 1) = _
    change ∑ i, ∑ j, x i j • f (single i j 1) = _
    simp_rw [← map_smul, ← map_sum, smul_single, smul_eq_mul, mul_one,
      ← matrix_eq_sum_single]
  have reg : VRegular fun y => form (p y) := by
    let b (i : Atom G) := Module.finBasis ℂ i.U
    let eval (x : Tuple G) : Dual ℂ (Tensor G) :=
      { toFun := fun t => t x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    apply VRegular.of_map (LinearMap.pi fun v : (i : Atom G) → Fin (Module.finrank ℂ i.U) =>
      eval (fun i => b i (v i)))
    · exact fun _ _ e => Module.Basis.ext_multilinear b (congrFun e)
    · refine vRegular_pi.mpr fun v => vRegular_complex.mpr ?_
      change Regular fun y => ∏ i, p y (b i (v i))
      exact regular_finsetProd _ fun i _ => regular_finsetSum _ fun r _ =>
        regular_finsetSum _ fun s _ =>
          regular_const.mul (regular_matrix_iff.mp regular_id r s)
  let v := fun y : {y : G.Mat // IsRationalPoint ℚ y} => form (p y.val)
  obtain ⟨J, a, _, span, ind⟩ := exists_linearIndependent' ℂ v
  classical
  have := ind.finite
  refine ⟨{ J := J
            fintype := Fintype.ofFinite _
            test := fun j => p (a j).val
            rat := ?_
            indep := ind
            cover := ?_ }⟩
  · intro j σ x
    have rat (r s) : twist σ ((a j).val r s) = (a j).val r s :=
      congrArg (fun y : G.Mat => y r s) ((a j).property σ (.rat σ))
    dsimp only [p, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [twist_finsetSum, twist_mul, rat]
    rfl
  · intro f
    obtain ⟨y, rfl⟩ := surj f
    apply span.ge
    refine zClosure_minimal (s := {y | IsRationalPoint ℚ y}) ?_
      (reg.zClosed_mem (Submodule.span ℂ (Set.range v))) (a := y) ?_
    · exact fun z h => Submodule.subset_span ⟨⟨z, h⟩, rfl⟩
    · rw [zClosure_matrix_isRationalPoint]; trivial

namespace Frame

variable (F : Frame G)

def col : MultilinearMap ℂ (fun i : Atom G => i.U) (F.J → ℂ) :=
  MultilinearMap.pi fun j => form (F.test j)

lemma col_apply (x : Tuple G) (j : F.J) :
    F.col x j = ∏ i, F.test j (x i) := rfl

lemma row (f : Dual ℂ G.Mat) : ∃ a, ∀ x, a ⬝ᵥ F.col x = form f x := by
  obtain ⟨a, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (F.cover f)
  refine ⟨a, fun x => ?_⟩
  rw [← h, _root_.sum_apply]
  rfl

lemma col_ne (x : Tuple G) (hx : ∀ i, x i ≠ 0) : F.col x ≠ 0 := by
  obtain ⟨f, h⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun i => (x i).val) (fun i e => hx i (Subtype.ext e))
  obtain ⟨a, ha⟩ := F.row f
  intro z
  have e := (ha x).symm
  rw [form_apply, z, dotProduct_zero] at e
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => h i)) e

lemma span_col : Submodule.span ℂ (Set.range F.col) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  refine bot_unique fun f h => ?_
  rw [Submodule.mem_dualAnnihilator] at h
  let a (j : F.J) := f (Pi.single j 1)
  have e (y) : a ⬝ᵥ y = f y := by
    rw [dotProduct_comm]
    change ∑ j, y j • f (Pi.single j 1) = _
    simp_rw [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single]
  have z : a = 0 := by
    refine funext (Fintype.linearIndependent_iff.mp F.indep a ?_)
    apply MultilinearMap.ext
    intro x
    rw [_root_.sum_apply]
    exact (e (F.col x)).trans (h _ (Submodule.subset_span ⟨x, rfl⟩))
  show f = 0
  exact LinearMap.ext fun y => by rw [← e, z, zero_dotProduct]; rfl

abbrev Mat := Matrix F.J F.J ℂ

lemma ext_col {B C : F.Mat} (h : ∀ x, B *ᵥ F.col x = C *ᵥ F.col x) : B = C := by
  apply Matrix.toLin'.injective
  exact LinearMap.ext_on F.span_col (by rintro _ ⟨x, rfl⟩; exact h x)

/-! ## Representation -/

omit [Fintype (Atom G)] in
def act (g : G) (x : Tuple G) : Tuple G := fun i =>
  ⟨Ad G g (x i), i.stable g (x i).property⟩

lemma exists_mat (g : G) : ∃ B : F.Mat, ∀ x, B *ᵥ F.col x = F.col (act g x) := by
  choose row hr using fun j => F.row (F.test j ∘ₗ Ad G g)
  exact ⟨of row, fun x => funext fun j => hr j x⟩

def mat (g : G) : F.Mat := (F.exists_mat g).choose

lemma apply_col (g : G) (x : Tuple G) :
    F.mat g *ᵥ F.col x = F.col (act g x) :=
  (F.exists_mat g).choose_spec x

def rep : G →* GL F.J ℂ :=
  MonoidHom.toHomUnits {
    toFun := F.mat
    map_one' := F.ext_col fun x => by
      rw [apply_col, one_mulVec]
      exact congrArg F.col (funext fun i => Subtype.ext (by
        change Ad G 1 _ = _
        rw [map_one]; rfl))
    map_mul' := fun g h => F.ext_col fun x => by
      rw [apply_col, ← mulVec_mulVec, apply_col, apply_col]
      exact congrArg F.col (funext fun i => Subtype.ext (by
        change Ad G (g*h) _ = _
        rw [map_mul]; rfl)) }

lemma rep_val (g : G) : (F.rep g).val = F.mat g := rfl

lemma reg_mat : VRegular F.mat := by
  apply VRegular.of_map Matrix.toLin'.toLinearMap Matrix.toLin'.injective
  refine vRegular_linearMap.mpr fun v => ?_
  have m : v ∈ Submodule.span ℂ (Set.range F.col) := F.span_col.ge trivial
  induction m using Submodule.span_induction with
  | mem v h =>
    obtain ⟨x, rfl⟩ := h
    change VRegular fun g => F.mat g *ᵥ F.col x
    simp_rw [apply_col]
    refine vRegular_pi.mpr fun j => vRegular_complex.mpr ?_
    simp_rw [col_apply]
    exact regular_finsetProd _ fun i _ =>
      coeffRegular_ambientAd G.sub (x i) (F.test j)
  | zero => simp_rw [map_zero]; exact vRegular_const
  | add _ _ _ _ a b => simp_rw [map_add]; exact a.add b
  | smul _ _ _ a => simp_rw [map_smul]; exact a.smul regular_const

lemma regular : Regular F.rep :=
  (regular_units_hom_iff _).mpr (vRegular_matrix.mp F.reg_mat)

lemma twist_col (σ : GalC) (y x : Tuple G)
    (h : ∀ i, twist σ (y i).val = (x (perm σ i)).val) :
    twist σ (F.col y) = F.col x := by
  funext j
  change twist σ (F.col y j) = _
  simp only [col_apply, twist_finsetProd, F.rat, h]
  exact Equiv.prod_comp (perm σ) (fun i => F.test j (x i))

lemma twist_rep (σ : GalC) (g : G) :
    twist σ (F.rep g) = F.rep (G.gal σ g) := by
  apply Units.ext
  change twist σ (F.mat g) = F.mat (G.gal σ g)
  refine F.ext_col fun x => ?_
  let y : Tuple G := fun i =>
    ⟨twist σ.symm (x (perm σ i)).val, (mem_twistSub σ i.U).mp (x (perm σ i)).property⟩
  have h (i) : twist σ (y i).val = (x (perm σ i)).val := twist_twist_symm ..
  rw [apply_col, ← F.twist_col σ y x h, ← twist_matrix_mulVec, apply_col]
  refine F.twist_col σ _ _ fun i => ?_
  change twist σ (Ad G g (y i)) = _
  rw [twist_ad, h]; rfl

end Frame
end FaithfulTensor
end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor
