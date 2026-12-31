module

public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.Algebra.Langlands.BlockCell
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.QC.Free
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-! # Open affine cell in a framed Grassmannian -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Grass
open Space Algebra.Langlands.BlockCell

variable {k : Type} [CommRing k] {X : Space k} {M : QC X} {ι : Type}

structure BlockBasis (M : QC X) (ι : Type) where
  val {A : CommAlgCat.{0} k} (x : X A) : Module.Basis ι A (M.obj x)
  map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (x : X A) (i : ι) :
    M.mapL φ rfl (val x i) = val (X.map φ x) i

namespace BlockBasis

open Algebra.Langlands

variable (b : BlockBasis M ι) (P : ι → Prop) [Fintype (Subtype P)]
  {r : ℕ} (e : Nat.card (Subtype P) = r)

@[expose] def cell (e : Nat.card (Subtype P) = r) : AffSpace X (Index P) ⟶ Grass M r where
  app v := ⟨v.1, BlockCell.pt (b.val v.1) P v.2 e⟩
  naturality φ v := by
    symm
    apply map_eq_iff.mpr
    refine ⟨rfl, unique _ _ _ _ _ (fun j => ?_)⟩
    rw [QuotientPoint.kernel_map]
    have t := rel_mem (b.val v.1) P v.2 e j
    have s : M.mapL φ rfl (rel (b.val v.1) P v.2 j) ∈
        spanMap (M.mapL φ rfl) (BlockCell.pt (b.val v.1) P v.2 e).kernel :=
      (spanMap_le.mp (le_refl (spanMap (M.mapL φ rfl) (BlockCell.pt (b.val v.1) P v.2 e).kernel))) t
    simp only [rel,map_add,map_sum,LinearMap.map_smulₛₗ,b.map] at s
    exact s


@[reassoc]
lemma cell_π : b.cell P e ≫ π M r = AffSpace.π .. := rfl

instance : Mono (b.cell P e) := by
  refine (Space.mono_iff_injective _).mpr ?_
  rintro A ⟨x,u⟩ ⟨y,v⟩ h
  have q : x = y := congrArg Point.base h
  subst y
  change (⟨x,_⟩ : Point M r A) = ⟨x,_⟩ at h
  exact Prod.ext rfl (BlockCell.injective (b.val x) P e (eq_of_heq (Point.mk.inj h).2))

private def sec (i : ι) : M.Sec where
  eval x := b.val x i
  naturality φ h := by subst h; exact b.map φ _ i

lemma open_cell : OpenImm (b.cell P e) := by
  let v (i : Subtype P) : (Q M r).Sec := QC.Sec.map (q M r) ((b.sec i).pull _)
  have hf := (hasRank_Q M r).isBundle.isFinite
  refine OpenImm.of_open _ (hf.isOpen_surjLocus (QC.freeLift v)) ?_
  rintro A ⟨x,y⟩
  erw [← hf.surj_iff]
  refine Iff.trans ?_ (BlockCell.exists_iff (b.val x) P e y
    ((QC.freeLift v).appL ⟨x,y⟩) (fun i => QC.freeLift_app v ⟨x,y⟩ i))
  constructor
  · rintro ⟨⟨w,t⟩,h⟩
    cases h
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨⟨x,t⟩,rfl⟩

end BlockBasis
end OAI.NumberTheory.Langlands.AG.Grass
