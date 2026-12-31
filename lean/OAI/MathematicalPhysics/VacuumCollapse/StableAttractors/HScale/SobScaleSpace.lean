module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra
public import Mathlib.Analysis.InnerProductSpace.l2Space
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bundled Hilbert spaces for HScale

Use this for the mathlib API, e.g. limits, integrals, continuous linear maps.
Values compute definitionally for the algebra, and the norm is definitionally
`S.norm s` of the value.

For the inner product we transport along `S.encode` (an isometry into ℓ²).
And the retraction `S.decode` proves completeness: encode a Cauchy sequence,
then decode the limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

open scoped FastAdditive
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℂ E] (S : HScale E) (s : ℝ)

def submodule : Submodule ℂ E where
  carrier := {x | S.Has s x}
  zero_mem' := S.has_zero s
  add_mem' := Has.add
  smul_mem' z _ := Has.smul z

namespace Space

instance : Zero (S.Space s) := ⟨⟨0, S.has_zero s⟩⟩
instance : Add (S.Space s) := ⟨fun x y => ⟨_, x.property.add y.property⟩⟩
instance : Neg (S.Space s) := ⟨fun x => ⟨_, x.property.neg⟩⟩
instance : Sub (S.Space s) := ⟨fun x y => ⟨_, x.property.sub y.property⟩⟩
instance : SMul ℂ (S.Space s) := ⟨fun z x => ⟨_, x.property.smul z⟩⟩

instance : SMul ℕ (S.Space s) :=
  ⟨fun n x => ⟨_, (S.submodule s).nsmul_mem x.property n⟩⟩

instance : SMul ℤ (S.Space s) :=
  ⟨fun n x => ⟨_, (S.submodule s).toAddSubgroup.zsmul_mem x.property n⟩⟩

lemma val_injective : Function.Injective (val : S.Space s → E) := fun _ _ => Space.ext

instance : AddCommGroup (S.Space s) :=
  (val_injective S s).addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℂ (S.Space s) :=
  (val_injective S s).module ℂ
    (⟨⟨val, rfl⟩, fun _ _ => rfl⟩ : S.Space s →+ E) (fun _ _ => rfl)

def valLinear : S.Space s →ₗ[ℂ] E where
  toFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def groupNorm : AddGroupNorm (S.Space s) where
  toFun x := S.norm s x.val
  map_zero' := S.norm_zero s
  add_le' x y := x.property.norm_add_le y.property
  neg' x := x.property.norm_neg
  eq_zero_of_map_eq_zero' x e := Space.ext (x.property.norm_eq_zero.mp e)

instance : NormedAddCommGroup (S.Space s) :=
  (groupNorm S s).toNormedAddCommGroup

instance : NormedSpace ℂ (S.Space s) where
  norm_smul_le z x := (x.property.bd.smul z).norm_le

@[simp] lemma val_zero : (0 : S.Space s).val = 0 := rfl

variable {S s} (x y : S.Space s)

@[simp] lemma val_add : (x+y).val = x.val + y.val := rfl
@[simp] lemma val_neg : (-x).val = -x.val := rfl
@[simp] lemma val_sub : (x-y).val = x.val - y.val := rfl
@[simp] lemma val_smul (z : ℂ) : (z • x).val = z • x.val := rfl

lemma norm_def : ‖x‖ = S.norm s x.val := rfl

lemma bd : S.Bd s x.val ‖x‖ := x.property.bd

lemma dist_def : dist x y = S.norm s (x.val - y.val) :=
  dist_eq_norm_sub x y

end Space

/-- Isometric embedding into ℓ². -/
def encode : S.Space s →ₗᵢ[ℂ] L2 S.Idx where
  toFun x := ⟨_, x.bd.toSq.mem⟩
  map_add' x y := lp.ext (((weight S.w s).comp S.readLinear).map_add x.val y.val)
  map_smul' z x := lp.ext (((weight S.w s).comp S.readLinear).map_smul z x.val)
  norm_map' _ := (sqNorm_l2 rfl).symm

lemma encode_eq (x : S.Space s) :
    ⇑(S.encode s x) = weight S.w s (S.read x.val) := rfl

instance : InnerProductSpace ℂ (S.Space s) where
  inner x y := inner ℂ (S.encode s x) (S.encode s y)
  norm_sq_eq_re_inner x :=
    ((congrArg (· ^ 2) ((S.encode s).norm_map x)).symm).trans
      (InnerProductSpace.norm_sq_eq_re_inner _)
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left x y z := by
    change inner ℂ (S.encode s (x+y)) _ = _
    rw [map_add, inner_add_left]
  smul_left x y r := by
    change inner ℂ (S.encode s (r • x)) _ = _
    rw [map_smul, inner_smul_left]

instance : InnerProductSpace ℝ (S.Space s) :=
  InnerProductSpace.rclikeToReal ℂ _

def unweight : L2 S.Idx →ₗ[ℂ] (S.Idx → ℂ) where
  toFun x := weight S.w (-s) x
  map_add' x y := map_add _ (⇑x) (⇑y)
  map_smul' z x := map_smul _ z (⇑x)

lemma sq_unweight (x : L2 S.Idx) : Sq S.w s (S.unweight s x) ‖x‖ :=
  sq_of_l2 (weight_right S.one_le) le_rfl

def decodeLinear : L2 S.Idx →ₗ[ℂ] S.Space s where
  toFun x := ⟨_, S.has_write (S.sq_unweight s x)⟩
  map_add' x y := Space.ext (by
    change S.write (S.unweight s (x+y)) = _
    rw [map_add]
    exact S.write_add (S.sq_unweight s x).moderate (S.sq_unweight s y).moderate)
  map_smul' z x := Space.ext (by
    change S.write (S.unweight s (z • x)) = _
    rw [map_smul]
    exact S.write_smul z (S.sq_unweight s x).moderate)

/-- Retraction from ℓ². -/
def decode : L2 S.Idx →L[ℂ] S.Space s :=
  (S.decodeLinear s).mkContinuous (S.cost s)
    fun x => (S.bd_write (S.sq_unweight s x)).norm_le

lemma decode_val (x : L2 S.Idx) :
    (S.decode s x).val = S.write (weight S.w (-s) x) := rfl

lemma decode_encode (x : S.Space s) : S.decode s (S.encode s x) = x := by
  apply Space.ext
  rw [decode_val, encode_eq, weight_left S.one_le]
  exact x.property.write_read

instance : CompleteSpace (S.Space s) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  have hc : CauchySeq (S.encode s ∘ x) :=
    (S.encode s).isometry.uniformContinuous.comp_cauchySeq hx
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S.decode s y, (((S.decode s).continuous.tendsto y).comp hy).congr'
    (Filter.Eventually.of_forall fun n => S.decode_encode s (x n))⟩

/-- Read a coordinate. -/
def coord (i : S.Idx) : S.Space s →L[ℂ] ℂ :=
  ((LinearMap.proj i).comp (S.readLinear.comp (Space.valLinear S s))).mkContinuous
    (S.w i ^ (-s)) fun x => x.bd.coord_le i

lemma coord_apply (i : S.Idx) (x : S.Space s) :
    S.coord s i x = S.read x.val i := rfl

variable {S s}

lemma Has.norm_smul (z : ℂ) {x} (h : S.Has s x) :
    S.norm s (z • x) = ‖z‖ * S.norm s x :=
  _root_.norm_smul z (⟨x, h⟩ : S.Space s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
