module

public import OAI.NumberTheory.Langlands.CellOps
public import OAI.NumberTheory.Langlands.LTensorGap

/-! Tensor operations on completed forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac ENNReal
open Filter Topology

universe u
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

variable [LocalCore C] [SemTensor C] [TailTensor C]
open scoped NNReal
open EBT Geometry.Langlands.Finish

namespace CForm

open Geometry.Langlands

variable {K H : ℝ≥0}

omit [SemTensor C] [TailTensor C] in
theorem exists_bound (P : FG C) : ∃ K : ℝ≥0, ∀ e, genLen e P ≤ K := by
  obtain ⟨r,hr⟩ := (isCompact_range (continuous_genLen P)).bddAbove
  exact ⟨r.toNNReal, fun e ↦ (hr (Set.mem_range_self e)).trans (by simp)⟩

def tensor : CForm P → CForm Q → CForm (P ⊗ₒ Q) := Finish.map₂ LForm.tensor

@[simp] theorem tensor_mk (L : LForm P) (M : LForm Q) :
    tensor (mk L) (mk M) = mk (L.tensor M) := by
  obtain ⟨K,hK⟩ := exists_bound Q
  obtain ⟨H,hH⟩ := exists_bound P
  apply map₂_mk
  apply uniform_separate (K := K) (H := H)
  · intro M L L' t
    have e : (L'.tensor M).shift t = (L'.shift t).tensor M := by
      simpa using (L'.tensor_shift M t 0).symm
    simpa [e] using LForm.egap_tensor_left L (L'.shift t) M hK
  · intro L M M' t
    simpa [LForm.tensor_shift_right] using LForm.egap_tensor_right L M (M'.shift t) hH

@[fun_prop] theorem continuous_tensor {X : Type*} [TopologicalSpace X]
    {u : X → CForm P} {v : X → CForm Q} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t ↦ tensor (u t) (v t)) := by unfold tensor; fun_prop

section
variable (x : CForm P) (y : CForm Q) (z : CForm R) {S : FG C}

theorem tensor_assoc :
    reframe (tAssoc P Q R) (tensor (tensor x y) z) = tensor x (tensor y z) := by
  refine ind₃ x y z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.tensor_assoc]

theorem tensor_braid :
    reframe (tBraid P Q) (tensor x y) = tensor y x := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.tensor_braid]

theorem tensor_reframe (e : IsoA P R) (f : IsoA Q S) :
    tensor (reframe e x) (reframe f y) = reframe (e.tensor f) (tensor x y) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.tensor_reframe]

theorem tensor_eshift (s t : ℝ) :
    tensor (eshift x s) (eshift y t) = eshift (tensor x y) (s+t) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.tensor_shift]

theorem unit_tensor :
    reframe (tLUnit P) (tensor (mk (LForm.base (tUnit (FB C)))) x) = x := by
  refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _
  rw [tensor_mk, reframe_mk, LForm.unit_tensor]

theorem inf_tensor (x' : CForm P) :
    tensor (x ⊓ x') y = tensor x y ⊓ tensor x' y := by
  refine ind₃ x y x' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.inf_tensor]

theorem sup_tensor (x' : CForm P) :
    tensor (x ⊔ x') y = tensor x y ⊔ tensor x' y := by
  refine ind₃ x y x' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.sup_tensor]

theorem restrict_tensor {f : Mor R P} (hf : f.Monic) :
    tensor (restrict hf x) y =
      restrict ((tRight_exact Q).map_monic hf) (tensor x y) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.restrict_tensor]

theorem project_tensor {f : Mor P R} (hf : f.Epic) :
    tensor (project hf x) y =
      project ((tRight_exact Q).map_epic hf) (tensor x y) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.project_tensor]

theorem tensor_unit :
    reframe (tRUnit P) (tensor x (mk (LForm.base (tUnit (FB C))))) = x := by
  refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _
  rw [tensor_mk, reframe_mk, LForm.tensor_unit]

theorem tensor_inf (x' : CForm P) :
    tensor y (x ⊓ x') = tensor y x ⊓ tensor y x' := by
  refine ind₃ x y x' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.tensor_inf]

theorem tensor_sup (x' : CForm P) :
    tensor y (x ⊔ x') = tensor y x ⊔ tensor y x' := by
  refine ind₃ x y x' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.tensor_sup]

theorem tensor_restrict {f : Mor R P} (hf : f.Monic) :
    tensor y (restrict hf x) =
      restrict ((tLeft_exact Q).map_monic hf) (tensor y x) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.tensor_restrict]

theorem tensor_project {f : Mor P R} (hf : f.Epic) :
    tensor y (project hf x) =
      project ((tLeft_exact Q).map_epic hf) (tensor y x) := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.tensor_project]

end

theorem Integral.tensor {S : FG C} {x : CForm P} {x' : CForm R} {y : CForm Q} {y' : CForm S}
    {f : Mor P R} {g : Mor Q S} (hf : Integral x x' f) (hg : Integral y y' g) :
    Integral (tensor x y) (tensor x' y') (f ⊗ₐ g) := by
  refine ind_integral hf (closed_integral (by fun_prop) (by fun_prop)) ?_
  intro _ _ hx
  refine ind_integral hg (closed_integral (by fun_prop) (by fun_prop)) ?_
  intro _ _ hy
  rw [tensor_mk, tensor_mk, integral_mk]
  exact hx.tensor hy

theorem egap_tensor_left (x x' : CForm P) (y : CForm Q) (h : ∀ e, genLen e Q ≤ K) :
    egap (tensor x y) (tensor x' y) ≤ K * egap x x' := by
  refine ind₃ x x' y (isClosed_le (by fun_prop) ?_) ?_
  · exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (continuous_egap continuous_fst continuous_snd.fst)
  · intro _ _ _
    rw [tensor_mk, tensor_mk, egap_mk, egap_mk]
    exact LForm.egap_tensor_left _ _ _ h

theorem egap_tensor_right (x : CForm P) (y y' : CForm Q) (h : ∀ e, genLen e P ≤ K) :
    egap (tensor x y) (tensor x y') ≤ K * egap y y' := by
  rw [← egap_reframe (tBraid ..), tensor_braid, tensor_braid]
  exact egap_tensor_left _ _ _ h

theorem eshift_tensor_left (x : CForm P) (y : CForm Q) (t : ℝ) :
    eshift (tensor x y) t = tensor (eshift x t) y := by simpa using (tensor_eshift x y t 0).symm

theorem eshift_tensor_right (x : CForm P) (y : CForm Q) (t : ℝ) :
    eshift (tensor x y) t = tensor x (eshift y t) := by simpa using (tensor_eshift x y 0 t).symm

theorem lip_tensor_left (h : ∀ e, genLen e Q ≤ K) (y : CForm Q) :
    Lip K (fun x : CForm P ↦ tensor x y) := by
  intro x x' t
  rw [eshift_tensor_left]
  exact egap_tensor_left _ _ _ h

theorem lip_tensor_right (h : ∀ e, genLen e P ≤ H) (x : CForm P) :
    Lip H (tensor (Q := Q) x) := by
  intro y y' t
  rw [eshift_tensor_right]
  exact egap_tensor_right _ _ _ h

theorem same_tensor {x x' : CForm P} {y y' : CForm Q} (hx : Same x x') (hy : Same y y') :
    Same (tensor x y) (tensor x' y') := by
  obtain ⟨K,h⟩ := exists_bound Q
  obtain ⟨H,k⟩ := exists_bound P
  exact same_separate (lip_tensor_left h) (lip_tensor_right k) hx hy

end CForm

namespace LForm.Cell
variable {L : LForm P} {M : LForm Q}

def tensor (x : Cell L) (y : Cell M) : Cell (L.tensor M) :=
  ⟨CForm.tensor x.val y.val, by
    rw [← CForm.tensor_mk]
    exact CForm.same_tensor x.same y.same⟩

@[simp] theorem val_tensor (x : Cell L) (y : Cell M) :
    (tensor x y).val = CForm.tensor x.val y.val := rfl

@[simp] theorem tensor_zero : tensor (0 : Cell L) (0 : Cell M) = 0 :=
  EBT.Cell.ext (CForm.tensor_mk ..)

theorem tensor_shift (x : Cell L) (y : Cell M) (s t : ℝ) :
    tensor (BT.shift x s) (BT.shift y t) = BT.shift (tensor x y) (s+t) :=
  EBT.Cell.ext (CForm.tensor_eshift ..)

theorem dist_tensor (x x' : Cell L) (y y' : Cell M)
    {K H : ℝ≥0} (hl : ∀ e, genLen e Q ≤ K) (hr : ∀ e, genLen e P ≤ H) :
    dist (tensor x y) (tensor x' y') ≤ √K * dist x x' + √H * dist y y' :=
  dist_separate (CForm.lip_tensor_left hl) (CForm.lip_tensor_right hr) rfl rfl

@[fun_prop] theorem continuous_tensor {X : Type*} [TopologicalSpace X]
    {u : X → Cell L} {v : X → Cell M} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t ↦ tensor (u t) (v t)) := by
  obtain ⟨K,h⟩ := CForm.exists_bound Q
  obtain ⟨H,k⟩ := CForm.exists_bound P
  have lip : LipschitzWith (NNReal.sqrt K + NNReal.sqrt H)
      (fun p : Cell L × Cell M ↦ tensor p.1 p.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (dist_tensor _ _ _ _ h k).trans ?_
    rw [NNReal.coe_add, add_mul, Real.coe_sqrt, Real.coe_sqrt, Prod.dist_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (Real.sqrt_nonneg _))
  exact lip.continuous.comp (hu.prodMk hv)

end LForm.Cell
end OAI.NumberTheory.Langlands
