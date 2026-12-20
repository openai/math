module

public import OAI.NumberTheory.BSD.C11.TwoCol
public import OAI.NumberTheory.BSD.C11.G.Broadcast
public import OAI.NumberTheory.BSD.C11.C.Lift.Transverse
public import OAI.NumberTheory.BSD.C11.F.ColProbe
public import OAI.NumberTheory.BSD.C11.B.Biform
public import OAI.NumberTheory.BSD.C11.Tag
import OAI.NumberTheory.BSD.C04.Herm.Basic
public import OAI.NumberTheory.BSD.C11.G.PlaneTest
public import OAI.NumberTheory.BSD.C11.G.Cross.Mat
public import OAI.NumberTheory.BSD.C11.C.Gauge.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.G.Bridge
open Matrix Filter Cross Plane

lemma area_p (flip : Bool) :
    area (p flip true false) (p flip true true) ≠ 0 := by
  cases flip <;> decide

lemma twist_det (flip : Bool) (n : ℕ) : (twist flip n).mat.det = -(n : ℤ)^2 := by
  cases flip <;> simp [twist, pow_two]

lemma twist_symm (flip : Bool) (n : ℕ) : (twist flip n).mat.IsSymm := by
  simp [twist, isSymm_diagonal]

lemma signs_eventually (flip : Bool) (T : Mat) (h : ℤ) :
    ∀ᶠ n in atTop, ∀ pm,
      h < form ((twist flip n).mat + T) (p flip true pm) ∧
      form ((twist flip n).mat + T) (p flip false pm) < 0 := by
  rw [eventually_all]
  intro pm
  have hform n q : form (twist flip n).mat q = (twist flip n).quad q := by
    simp [form,Herm.quad_eq]
  filter_upwards [eventual_shear (form T (p flip true pm)) 199 h (by decide),
                  eventual_shear (-(form T (p flip false pm))) 199 0 (by decide)] with n h1 h2
  simp [form_add,hform,twist_quad_p]
  omega

variable {ι : Type} {ε : ι → ℤ}

lemma atRow_twoCol (p : Vec) (i : ι) :
    atRow (twoCol ε *ᵥ p) i = ε i • p :=
  funext fun k => by simp [atRow,twoCol_mulVec]

lemma prim_twoCol (h : ∀ i, ε i = 1 ∨ ε i = -1) (flip pos pm : Bool) (i : ι) :
    Prim (atRow (twoCol ε *ᵥ p flip pos pm) i) := by
  rw [atRow_twoCol]
  rcases h i with he | he <;> simpa [he, Prim, IsCoprime.neg_neg_iff] using p_coprime flip pos pm

lemma dot_twoCol (flip pos pm : Bool) (i : ι) :
    transverse flip pos pm ⬝ᵥ (fun k => ((twoCol ε *ᵥ p flip pos pm) (i,k) : ℝ)) = 0 := by
  simp only [twoCol_mulVec, Int.cast_mul]
  change transverse flip pos pm ⬝ᵥ ((ε i : ℝ) • (fun k => (p flip pos pm k : ℝ))) = 0
  rw [dotProduct_smul, transverse_dotProduct_p, smul_zero]

/-- Compatibility `Offset.power.slope` with the matrix used in crossings. -/
lemma sum_form_twoCol [Fintype ι] (h : ∀ i, ε i = 1 ∨ ε i = -1)
    (T : ι → Mat) (p : Vec) :
    ∑ i, form (T i) (atRow (twoCol ε *ᵥ p) i) = form (∑ i, T i) p := by
  rw [form, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atRow_twoCol, form]
  rcases h i with he | he <;> simp [he, mulVec_neg]

open scoped Quaternion

lemma transverse_broadcast [Fintype ι] (ε : ι → ℤ) (flip pos pm : Bool) (i : ι) :
    (broadcast ι (transverse flip pos pm))ᴴ *
      QCol.ofInt (oneRow i (atRow (twoCol ε *ᵥ p flip pos pm) i)) = 0 := by
  classical
  ext a b : 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · have h := congrArg (fun x : ℝ => (x : ℍ))
      (dot_twoCol (ε := ε) flip pos pm i)
    have cast (n : ℤ) : ((n : ℝ) : ℍ) = n := map_intCast (algebraMap ℝ ℍ) n
    simpa [QCol.ofInt_apply, oneRow_apply, atRow, dotProduct,cast] using h
  · intro j _ hji
    simp [QCol.ofInt_apply, oneRow_apply, hji]
  · simp

lemma broadcast_colProbe (ι : Type) (x : Fin 2 → ℝ) :
    broadcast ι x = colProbe x 1 := by
  ext a b : 1
  simp [Algebra.smul_def]

lemma eval_blocks_broadcast [Fintype ι] [DecidableEq ι]
    (t : ι → Tag) (x : Fin 2 → ℝ) :
    (QHerm.blocks (.refl _) (fun i => QHerm.ofReal (t i).g)).eval (broadcast ι x) =
      (∑ i, t i).g.quad x := by
  rw [QHerm.eval_blocks, Tag.g, Prod.fst_sum, Herm.quad_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (QHerm.ofReal (t i).g).eval (QCol.ofReal x) = _
  rw [← QHerm.quad_re, QHerm.re_ofReal]

end OAI.NumberTheory.BSD.C11.G.Bridge
