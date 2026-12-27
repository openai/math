module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.HolPlane

/-!
# Extracting a rational intertwiner
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology


variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W] {X : Rzn V} {Y : Rzn W}

local notation "VC" => ℂ ⊗[ℚ] V
local notation "WC" => ℂ ⊗[ℚ] W
local notation "FC" => VC →ₗ[ℂ] WC

private def downV (d : ℂ →ₗ[ℚ] ℚ) : WC →ₗ[ℚ] W :=
  (TensorProduct.lid ℚ W).toLinearMap ∘ₗ d.rTensor W

private def down (d : ℂ →ₗ[ℚ] ℚ) : (FC) →ₗ[ℚ] V →ₗ[ℚ] W where
  toFun f := downV d ∘ₗ f.restrictScalars ℚ ∘ₗ emb ℂ
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

private theorem down_on (d : ℂ →ₗ[ℚ] ℚ) (a : V →ₗ[ℚ] W) (z : ℂ) :
    down d (z • a.baseChange ℂ) = d z • a := by
  ext; simp [down, downV, ←tmul_eq_smul_emb]

private theorem downV_row (d : ℂ →ₗ[ℚ] ℚ) (e : W →ₗ[ℚ] ℚ) (x : WC) :
    d (BC.row e x) = e (downV d x) := by
  induction x with
  | add _ _ h k => simp [h,k]
  | tmul z w =>
    simp only [downV, BC.row_tmul, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, lid_tmul, map_smul]
    rw [mul_comm,←Algebra.smul_def,map_smul]
    exact mul_comm _ _

private theorem down_ne {f : FC} (hf : f ≠ 0) : ∃ d, down d f ≠ 0 := by
  by_contra! h
  apply hf
  let b := Free.chooseBasis ℚ ℂ
  apply LinearMap.ext
  intro x
  induction x with
  | add _ _ u v => simp [u,v]
  | tmul z v =>
    simp only [tmul_eq_smul_emb,map_smul,LinearMap.zero_apply]
    congr 1
    refine row_extQ fun e => b.ext_elem fun i => ?_
    have : downV (b.coord i) (f (emb ℂ v)) = 0 :=
      DFunLike.congr_fun (h _) v
    simpa [this] using downV_row (b.coord i) e (f (emb ℂ v))

private def transport (X : Rzn V) (Y : Rzn W) (g : GalAbs ℚ) : (FC) →ₗ[ℂ] (FC) where
  toFun f := Y.rhoC g ∘ₗ f ∘ₗ X.rhoC g⁻¹
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

private theorem transport_eq (h : X.Acts ⊤) (g : GalAbs ℚ) (f k : FC) :
    transport X Y g f = k ↔ ∀ x, k (X.rhoC g x) = Y.rhoC g (f x) := by
  constructor
  · rintro rfl x
    simp [transport,← End.mul_apply,←h.rhoC_mul trivial trivial]
  · intro hf
    ext x
    simp [transport,←hf,← End.mul_apply,←h.rhoC_mul trivial trivial]

/-- Extracting a rational global intertwiner, when rational Hodge maps
are carried to rational maps under Galois conjugation. -/
theorem HolPlane.exists_rat (h : HolPlane X) (k : HolPlane Y) (mem : X.Acts ⊤)
    (rat : ∀ a : V →ₗ[ℚ] W, (∀ x ∈ X.F 1, a.baseChange ℂ x ∈ Y.F 1) →
      ∀ g, ∃ b : V →ₗ[ℚ] W, ∀ x,
        b.baseChange ℂ (X.rhoC g x) = Y.rhoC g (a.baseChange ℂ x))
    (f : FC) (hf : ∀ g x, f (X.rhoC g x) = Y.rhoC g (f x)) (ne : f ≠ 0) :
    ∃ a : V →ₗ[ℚ] W, a ≠ 0 ∧ (∀ x ∈ X.F 1, a.baseChange ℂ x ∈ Y.F 1) ∧
      ∀ g x, a.baseChange ℂ (X.rhoC g x) = Y.rhoC g (a.baseChange ℂ x) := by
  obtain ⟨d,hd⟩ := down_ne ne
  let gud (f : FC) :=
    (∀ x ∈ X.F 1, (down d f).baseChange ℂ x ∈ Y.F 1) ∧
    ∀ g, transport X Y g ((down d f).baseChange ℂ) =
      (down d (transport X Y g f)).baseChange ℂ
  have main : ∀ z : ℂ, gud (z • f) := by
    have sp := h.span k f (Eventually.of_forall hf)
    clear hf ne hd
    induction sp using Submodule.span_induction with
    | zero => simp [gud]
    | add u v _ _ hu hv =>
      intro z
      rw [smul_add]
      constructor
      · intro x hx
        rw [map_add,LinearMap.baseChange_add,LinearMap.add_apply]
        exact Submodule.add_mem _ ((hu z).1 x hx) ((hv z).1 x hx)
      · intro g
        rw [map_add,LinearMap.baseChange_add,map_add,map_add,map_add,LinearMap.baseChange_add,
          (hu z).2,(hv z).2]
    | smul c u _ hu =>
      intro z; rw [smul_smul]; exact hu _
    | mem _ ht =>
      obtain ⟨a,rfl,ha⟩ := ht
      intro z
      constructor
      · intro x hx
        rw [down_on,LinearMap.baseChange_smul,LinearMap.smul_apply]
        exact Submodule.smul_of_tower_mem _ _ (ha x hx)
      · intro g
        obtain ⟨b,hb⟩ := rat a ha g
        rw [down_on,map_smul,(transport_eq mem ..).mpr hb,down_on,
          LinearMap.baseChange_smul,LinearMap.baseChange_smul,
          LinearMap.map_smul_of_tower,(transport_eq mem ..).mpr hb]
  obtain ⟨dhol,dgal⟩ := (by simpa using main 1 : gud f)
  exact ⟨_,hd,dhol,fun g => (transport_eq mem ..).mp (by
    rw [dgal,(transport_eq mem ..).mpr (hf g)])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
