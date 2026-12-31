module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Subloci of raw data with a seminorm

`RawSpace` is a bookkeeping aid for working with fields with seminorms
on their good subspace (membership predicate `Has`). `S.El` is the bundled
element type for interfacing with mathlib.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open Filter Topology

/-- A predicate `Has` picking out a subspace of `E`, and a seminorm on it given
on raw elements (no guarantees outside the subspace). -/
structure RawSpace (E : Type) [AddCommGroup E] [Module ℝ E] where
  Has : E → Prop
  size : E → ℝ
  zero : Has 0
  add {x y} : Has x → Has y → Has (x + y)
  smul (c : ℝ) {x} : Has x → Has (c • x)
  nonneg {x} : Has x → 0 ≤ size x
  add_le {x y} : Has x → Has y → size (x + y) ≤ size x + size y
  size_smul (c : ℝ) {x} : Has x → size (c • x) = |c| * size x

namespace RawSpace

variable {E : Type} [AddCommGroup E] [Module ℝ E] (S : RawSpace E)

/-- The seminorm separates points of the subspace. -/
class Sep : Prop where
  eq_zero {x} : S.Has x → S.size x = 0 → x = 0

def Converges {ι : Type*} (l : Filter ι) (x : ι → E) (y : E) : Prop :=
  Tendsto (fun i => S.size (x i - y)) l (𝓝 0)

/-- Completeness of the subspace, formulated on raw data. -/
class Complete : Prop where
  limit {x : ℕ → E} : (∀ i, S.Has (x i)) →
    (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, S.size (x i - x j) < ε) →
    ∃ y, S.Has y ∧ S.Converges atTop x y

@[simp] lemma size_zero : S.size 0 = 0 := by simpa using S.size_smul 0 S.zero

lemma neg {x} (hx : S.Has x) : S.Has (-x) := by simpa using S.smul (-1) hx

lemma sub {x y} (hx : S.Has x) (hy : S.Has y) : S.Has (x - y) := by
  rw [sub_eq_add_neg]
  exact S.add hx (S.neg hy)

lemma size_neg {x} (hx : S.Has x) : S.size (-x) = S.size x := by
  simpa using S.size_smul (-1) hx

/-- Bundled elements. We use a fresh type (rather than the submodule subtype) to
give it the topology of the seminorm, regardless of any topology on all of `E`. -/
@[ext]
structure El where
  val : E
  has : S.Has val

instance : Zero S.El := ⟨⟨0, S.zero⟩⟩
instance : Add S.El := ⟨fun x y => ⟨_, S.add x.has y.has⟩⟩
instance : Neg S.El := ⟨fun x => ⟨_, S.neg x.has⟩⟩
instance : Sub S.El := ⟨fun x y => ⟨_, S.sub x.has y.has⟩⟩
instance : SMul ℝ S.El := ⟨fun c x => ⟨_, S.smul c x.has⟩⟩

def submodule : Submodule ℝ E where
  carrier := {x | S.Has x}
  zero_mem' := S.zero
  add_mem' := S.add
  smul_mem' := S.smul

instance : SMul ℕ S.El := ⟨fun n x => ⟨_, S.submodule.nsmul_mem x.has n⟩⟩
instance : SMul ℤ S.El := ⟨fun n x => ⟨_, S.submodule.toAddSubgroup.zsmul_mem x.has n⟩⟩

lemma injective : Function.Injective (El.val : S.El → E) := fun _ _ => El.ext

instance : AddCommGroup S.El :=
  S.injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ S.El :=
  S.injective.module ℝ
    (⟨⟨El.val, rfl⟩, fun _ _ => rfl⟩ : S.El →+ E) (fun _ _ => rfl)

def valLinear : S.El →ₗ[ℝ] E where
  toFun := El.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def elSeminorm : AddGroupSeminorm S.El where
  toFun x := S.size x.val
  map_zero' := S.size_zero
  add_le' x y := S.add_le x.has y.has
  neg' x := S.size_neg x.has

instance : SeminormedAddCommGroup S.El :=
  S.elSeminorm.toSeminormedAddCommGroup

instance : NormedSpace ℝ S.El where
  norm_smul_le c x := le_of_eq (S.size_smul c x.has)

lemma dist_eq (x y : S.El) : dist x y = S.size (x.val - y.val) :=
  dist_eq_norm_sub x y

instance [S.Sep] : NormedAddCommGroup S.El where
  __ := (inferInstance : SeminormedAddCommGroup S.El)
  eq_of_dist_eq_zero {x y} h := by
    rw [dist_eq] at h
    exact El.ext (sub_eq_zero.mp (Sep.eq_zero (S.sub x.has y.has) h))

lemma tendsto_iff {ι : Type*} (l : Filter ι) (x : ι → S.El) (y : S.El) :
    Tendsto x l (𝓝 y) ↔ S.Converges l (fun i => (x i).val) y.val := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq]
  rfl

instance [S.Complete] : CompleteSpace S.El := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  rw [Metric.cauchySeq_iff] at hx
  simp_rw [dist_eq] at hx
  obtain ⟨y, hy, h⟩ := Complete.limit (fun i => (x i).has) hx
  exact ⟨⟨y, hy⟩, (S.tendsto_iff ..).mpr h⟩

lemma complete_of [CompleteSpace S.El] : S.Complete := by
  refine ⟨fun {x} hx hc => ?_⟩
  have hc' : CauchySeq (fun i => (⟨x i, hx i⟩ : S.El)) := by
    rw [Metric.cauchySeq_iff]
    simp_rw [dist_eq]
    exact hc
  obtain ⟨y, h⟩ := cauchySeq_tendsto_of_complete hc'
  have h' := (S.tendsto_iff ..).mp h
  exact ⟨y.val, y.has, h'⟩

lemma val_zero : (0 : S.El).val = 0 := rfl

variable {S} (x y : S.El)

lemma val_add : (x + y).val = x.val + y.val := rfl
lemma val_neg : (-x).val = -x.val := rfl
lemma val_sub : (x - y).val = x.val - y.val := rfl
lemma val_smul (c : ℝ) : (c • x).val = c • x.val := rfl
lemma norm_eq : ‖x‖ = S.size x.val := rfl

end RawSpace

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
