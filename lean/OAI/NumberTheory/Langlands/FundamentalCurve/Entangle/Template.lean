module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Cross

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

abbrev Signed (ι : Type) := Fin 2 × ι

variable {ι : Type}

/-- Insert a column in one sign. -/
def atSign (d : Fin 2) : (ι → ℝ) →ₗ[ℝ] (Signed ι → ℝ) where
  toFun x i := if i.1=d then x i.2 else 0
  map_add' x y := by ext; simp; split <;> simp
  map_smul' c x := by ext; simp

/-- Column copied in both signs. -/
def diagVec : (ι → ℝ) →ₗ[ℝ] (Signed ι → ℝ) where
  toFun x i := x i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restrict a column to one sign. -/
def getSign (d : Fin 2) : (Signed ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := x (d,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable (d e : Fin 2) (x : ι → ℝ) (u : Signed ι → ℝ)

lemma atSign_apply i : atSign d x i = if i.1=d then x i.2 else 0 := rfl
lemma diagVec_apply i : diagVec x i = x i.2 := rfl
lemma getSign_apply i : getSign d u i = u (d,i) := rfl

@[simp] lemma get_atSign : getSign e (atSign d x) = if e=d then x else 0 := by
  ext; by_cases h : e=d <;> simp [getSign_apply,atSign_apply,h]

@[simp] lemma get_diagVec : getSign d (diagVec x) = x := rfl

lemma at_getSign : atSign 0 (getSign 0 u) + atSign 1 (getSign 1 u) = u := by
  ext ⟨d,i⟩; fin_cases d <;> simp [atSign_apply,getSign_apply]

lemma diagVec_eq : diagVec x = atSign 0 x + atSign 1 x := (at_getSign (diagVec x)).symm

lemma getSign_ext {u v : Signed ι → ℝ} (h : ∀ d, getSign d u = getSign d v) : u = v := by
  calc
    _ = _ := (at_getSign u).symm
    _ = v := by rw [h,h,at_getSign]

end

/-- Signed moment, total across both blocks. -/
def moment : Test (Signed ι) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun X := of fun i j => ∑ b, (sym X b (0,i) (0,j) - sym X b (1,i) (1,j))
  map_add' _ _ := by
    ext
    simp only [of_apply,map_add,Pi.add_apply,Matrix.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  map_smul' _ _ := by
    ext
    simp only [of_apply,map_smul,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum,mul_sub]

lemma moment_apply (X : Test (Signed ι)) (i j : ι) :
    moment X i j = ∑ b, (sym X b (0,i) (0,j) - sym X b (1,i) (1,j)) := rfl

@[simp] lemma moment_sym (X : Test (Signed ι)) : moment (sym X) = moment X := by
  ext; simp only [moment_apply,sym_sym]

lemma moment_probe (b : Fin 2) (u : Signed ι → ℝ) :
    moment (probe b u) = vecMulVec (getSign 0 u) (getSign 0 u) -
      vecMulVec (getSign 1 u) (getSign 1 u) := by
  ext; rw [moment_apply,sym_probe,Finset.sum_eq_single b]
  · rw [probe_apply, ite_eq_left rfl]; rfl
  · intro a _ h; simp [probe_apply,h]
  · simp

@[simp] lemma moment_probe_diag (b : Fin 2) (x : ι → ℝ) :
    moment (probe b (diagVec x)) = 0 := by simp [moment_probe]

variable [Fintype ι]

/-- Frobenius pairing. -/
def frob (ι : Type) [Fintype ι] : Form (Matrix ι ι ℝ) :=
  ⟨fun X Y => ∑ i, ∑ j, X i j * Y i j, by
    constructor
    · intros; simp only [mul_comm]
    · intros; simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    · intros; simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]⟩

lemma frob_apply (X Y : Matrix ι ι ℝ) :
    frob ι X Y = ∑ i, ∑ j, X i j * Y i j := rfl

lemma frob_nonneg (X : Matrix ι ι ℝ) : 0 ≤ frob ι X X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma frob_vec (x y u v : ι → ℝ) :
    frob ι (vecMulVec x y) (vecMulVec u v) = (x ⬝ᵥ u) * (y ⬝ᵥ v) := by
  rw [frob_apply,dotProduct,dotProduct,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intros
  apply Finset.sum_congr rfl; intros
  simp only [vecMulVec_apply]; ring

/-- Signed GOE covariance template. -/
def template (ι : Type) [Fintype ι] : Form (Test (Signed ι)) := (frob ι).pull moment
lemma template_apply (X Y : Test (Signed ι)) :
    template ι X Y = frob ι (moment X) (moment Y) := rfl

lemma sees_template : SeesSym (template ι) := by
  intro X Y; simp only [template_apply,moment_sym]

lemma template_nonneg (X : Test (Signed ι)) : 0 ≤ template ι X X := frob_nonneg _

lemma template_probe (a b : Fin 2) (u v : Signed ι → ℝ) :
    template ι (probe a u) (probe b v) =
      (getSign 0 u ⬝ᵥ getSign 0 v)^2 - (getSign 0 u ⬝ᵥ getSign 1 v)^2 -
      (getSign 1 u ⬝ᵥ getSign 0 v)^2 + (getSign 1 u ⬝ᵥ getSign 1 v)^2 := by
  simp only [template_apply,moment_probe,Form.sub1,Form.sub2,frob_vec]
  ring

@[simp] lemma template_atSign (a b d e : Fin 2) (x y : ι → ℝ) :
    template ι (probe a (atSign d x)) (probe b (atSign e y)) =
      if d=e then (x ⬝ᵥ y)^2 else -(x ⬝ᵥ y)^2 := by
  fin_cases d <;> fin_cases e <;> simp [template_probe]

@[simp] lemma template_diag (a : Fin 2) (x : ι → ℝ) (Y) :
    template ι (probe a (diagVec x)) Y = 0 := by simp [template_apply]

lemma template_mix (a d e : Fin 2) (x y : ι → ℝ) :
    template ι (mix a (atSign d x) (atSign e y)) (mix a (atSign d x) (atSign e y)) =
      if d=e then ((x ⬝ᵥ y)^2 + (x ⬝ᵥ x)*(y ⬝ᵥ y)) / 2 else 0 := by
  by_cases h : d=e
  · subst e
    rw [mix_polar,←map_add]
    simp [-map_add,add_dotProduct,dotProduct_add,dotProduct_comm y x]
    ring
  · have hz : moment (mix a (atSign d x) (atSign e y)) = 0 := by
      fin_cases d <;> fin_cases e
      · contradiction
      · simp [mix_polar,moment_probe]
      · simp [mix_polar,moment_probe]
      · contradiction
    simp [template_apply,h,hz]

/-- Signed GOE seed Euler form. -/
def templateE (κ : Fin 2 → ℝ) (ι : Type) [Fintype ι] : Form (Test (Signed ι)) :=
  template ι - cross κ (template ι)

lemma sees_templateE (κ) : SeesSym (templateE κ ι) :=
  sees_template.sub (sees_cross _ _)

lemma templateE_atSign (κ) (a b d e : Fin 2) (x y : ι → ℝ) :
    templateE κ ι (probe a (atSign d x)) (probe b (atSign e y)) =
      (if d=e then (x ⬝ᵥ y)^2 else -(x ⬝ᵥ y)^2) -
      (if a=b ∧ d=e then κ a * (((x ⬝ᵥ y)^2 + (x ⬝ᵥ x)*(y ⬝ᵥ y)) / 2) else 0) := by
  rw [templateE,Form.sub_app,template_atSign,cross_probe,template_mix]
  by_cases h : d=e <;> simp [h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
