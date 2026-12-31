module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Template

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

abbrev ST (ι : Type) := Test (Signed ι)
abbrev SS (ι : Type) [Fintype ι] := State (ST ι)

variable {ι j k : Type}

/-- Same change of coordinates in each sign. -/
def signedMap (C : Matrix ι j ℝ) : Matrix (Signed ι) (Signed j) ℝ :=
  of fun i k => if i.1=k.1 then C i.2 k.2 else 0

lemma signedMap_apply (C : Matrix ι j ℝ) i k :
    signedMap C i k = if i.1=k.1 then C i.2 k.2 else 0 := rfl

@[simp] lemma signedMap_one [DecidableEq ι] : signedMap (1 : Matrix ι ι ℝ) = 1 := by
  ext ⟨d,i⟩ ⟨e,k⟩
  by_cases h : d=e <;> simp [signedMap_apply,Matrix.one_apply,h]

@[simp] lemma signedMap_transpose (C : Matrix ι j ℝ) :
    signedMap Cᵀ = (signedMap C)ᵀ := by
  ext; simp [signedMap_apply,eq_comm]

variable [Fintype j] (C : Matrix ι j ℝ)

@[simp] lemma get_signedMap (d : Fin 2) (u : Signed j → ℝ) :
    getSign d (signedMap C *ᵥ u) = C *ᵥ getSign d u := by
  ext i
  simp only [getSign_apply,mulVec,dotProduct,Fintype.sum_prod_type,signedMap_apply]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ h; simp [Ne.symm h]
  · simp

@[simp] lemma signedMap_at (d : Fin 2) (x : j → ℝ) :
    signedMap C *ᵥ atSign d x = atSign d (C *ᵥ x) := by
  apply getSign_ext; intro e; by_cases h : e=d <;> simp [h]

@[simp] lemma signedMap_diag (x : j → ℝ) :
    signedMap C *ᵥ diagVec x = diagVec (C *ᵥ x) := by
  apply getSign_ext; intro e; simp

lemma signedMap_mul (D : Matrix j k ℝ) :
    signedMap (C*D) = signedMap C * signedMap D := by
  ext ⟨d,i⟩ ⟨e,k⟩
  simp only [signedMap_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · by_cases h : d=e <;> simp [h]
  · intro f _ h; simp [Ne.symm h]
  · simp

/-- Change of coordinates synchronously across signs and blocks. -/
def turn : ST j →ₗ[ℝ] ST ι := substitute fun _ => signedMap C

lemma turn_apply (X : ST j) (b : Fin 2) :
    turn C X b = signedMap C * X b * (signedMap C)ᵀ := rfl

@[simp] lemma turn_probe (b : Fin 2) (u : Signed j → ℝ) :
    turn C (probe b u) = probe b (signedMap C *ᵥ u) := substitute_probe ..

@[simp] lemma turn_mix (b : Fin 2) (u v : Signed j → ℝ) :
    turn C (mix b u v) = mix b (signedMap C *ᵥ u) (signedMap C *ᵥ v) := substitute_mix ..

@[simp] lemma turn_one [DecidableEq j] : turn (1 : Matrix j j ℝ) = .id := by
  apply LinearMap.ext; intro X; funext b
  simp [turn_apply]

lemma turn_mul [Fintype k] (D : Matrix j k ℝ) :
    turn (C*D) = (turn C).comp (turn D) := by
  apply LinearMap.ext; intro X
  simp only [turn,signedMap_mul,LinearMap.comp_apply,substitute_comp]

variable [Fintype ι]

lemma turn_mem : MapsTo (turn C) (tests (Signed j)) (tests (Signed ι)) :=
  fun _ h => substitute_mem _ h

/-- Pullback of a state through synchronous change of coordinates. -/
def project : SS ι →ₗ[ℝ] SS j := State.pullLin (tests _) (turn C)

lemma project_def (s : SS ι) :
    project C s = s.pull (tests (Signed j)) (turn C) := rfl

lemma project_project [Fintype k] (D : Matrix j k ℝ) (s : SS ι) :
    project D (project C s) = project (C*D) s := by
  simp only [project_def,turn_mul]
  exact State.pull_comp _ _ _ (turn_mem D)

lemma project_one [DecidableEq ι] {s : SS ι} (h : Legal (tests _) s) :
    project 1 s = s := by rw [project_def, turn_one,h.pull_id]

/-- A frame of orthonormal columns. -/
def Frame : Prop := ∀ x y : j → ℝ, (C *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ y

lemma frame_iff [DecidableEq j] : Frame C ↔ Cᵀ * C = 1 := by
  have e (x y) : (C *ᵥ x) ⬝ᵥ (C *ᵥ y) = ((Cᵀ * C) *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec]
  constructor
  · intro h
    ext a b
    have := h (Pi.single b 1) (Pi.single a 1)
    rw [e,mulVec_single_one] at this
    simpa [Matrix.one_apply,Pi.single_apply] using this
  · intro h x y; rw [e,h,one_mulVec]

lemma frame_one [DecidableEq j] : Frame (1 : Matrix j j ℝ) := by simp [frame_iff]

variable {C}

lemma Frame.mul [Fintype k] {D : Matrix j k ℝ} (h : Frame C) (g : Frame D) : Frame (C*D) :=
  fun x y => by rw [←mulVec_mulVec,←mulVec_mulVec,h,g]

lemma Frame.transpose {D : Matrix j j ℝ} (h : Frame D) : Frame Dᵀ := by
  classical
  rw [frame_iff,transpose_transpose]
  exact mul_eq_one_comm.mp ((frame_iff D).mp h)

lemma Frame.signed (h : Frame C) : Frame (signedMap C) := by
  classical
  rw [frame_iff,←signedMap_transpose,←signedMap_mul,(frame_iff C).mp h,signedMap_one]

lemma Frame.template_pull (h : Frame C) :
    (template ι).pull (turn C) = template j := by
  refine SeesSym.ext (sees_template.pull _) sees_template ?_
  intro a b x y
  simp only [Form.pull_app,turn_probe,template_probe,get_signedMap,h _ _]

lemma Frame.template_turn (h : Frame C) (X Y) :
    template ι (turn C X) (turn C Y) = template j X Y := by rw [←h.template_pull]; rfl

lemma Frame.templateE_pull (h : Frame C) (κ) :
    (templateE κ ι).pull (turn C) = templateE κ j := by
  rw [templateE,templateE,←h.template_pull,turn,cross_pull]; rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
