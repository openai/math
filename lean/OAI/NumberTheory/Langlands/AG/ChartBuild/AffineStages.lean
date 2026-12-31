module

public import OAI.NumberTheory.Langlands.AG.ChartBuild.Cover
public import OAI.NumberTheory.Langlands.AG.InvSystem.Spreading
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.ChartBuild.SystemPerfect
import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-! # Perfect affine spaces as limits of perfect QP affines -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Space InvSystem
variable {k : Type} [Field k] (A : CommAlgCat.{0} k)

private abbrev Stage := {S : Subalgebra k A // S.FG}
private abbrev poly (i : Stage A) := CommAlgCat.of k i.val

private local instance : Nonempty (Stage A) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
private local instance : IsDirectedOrder (Stage A) :=
  ⟨fun i j => ⟨⟨_,i.prop.sup j.prop⟩, show i.val ≤ i.val ⊔ j.val from le_sup_left,
    show j.val ≤ i.val ⊔ j.val from le_sup_right⟩⟩

private def diagram : InvSystem k (Stage A) where
  obj i := Spec (poly A i)
  map e := Spec.map (CommAlgCat.ofHom (Subalgebra.inclusion e))
  map_refl _ := rfl
  map_trans _ _ := rfl

private def cone (i : Stage A) : Spec A ⟶ Spec (poly A i) :=
  Spec.map (CommAlgCat.ofHom i.val.val)

private lemma poly_mem (a : A) : ∃ i : Stage A, a ∈ i.val :=
  ⟨⟨_,Subalgebra.fg_def.mpr ⟨{a},Set.finite_singleton a,rfl⟩⟩,
    Algebra.subset_adjoin (Set.mem_singleton _)⟩

private lemma poly_limit : (diagram A).IsLimit (cone A) where
  comm _ := rfl
  uniq x y h := CommAlgCat.hom_ext (AlgHom.ext fun a =>
    let ⟨i,ha⟩ := poly_mem A a
    ConcreteCategory.congr_hom (h i) ⟨a,ha⟩)
  lift {C} x h := by
    change ∀ i, poly A i ⟶ C at x
    let K := fun i : Stage A => i.val
    have hu : ⊤ ≤ ⨆ i, K i := by
      intro a _
      obtain ⟨i,ha⟩ := poly_mem A a
      exact le_iSup K i ha
    let f := Subalgebra.iSupLift K (fun i j => exists_ge_ge i j) (fun i => (x i).hom)
      (fun _ _ e => congrArg CommAlgCat.Hom.hom (h e).symm) ⊤ hu
    refine ⟨CommAlgCat.ofHom (f.comp ((AlgHom.id k A).codRestrict ⊤ (fun _ => trivial))),
      fun i => CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)⟩
    change f ⟨a.val,trivial⟩ = _
    exact Subalgebra.iSupLift_mk K a _

private lemma poly_qp [AmpleAPI] (i : Stage A) : QP (Spec (poly A i)) := by
  apply affine_qp (.spec _)
  have h : LocallyFiniteType (Spec.map (fromBase (poly A i))) := by
    refine locally_spec.mpr ?_
    exact RingHom.finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType _).mp i.prop)
  exact h.comp ((OpenImm.of_isIso (ptIso k).inv).locally _)

theorem perfection_stages [AmpleAPI] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] :
    ∃ (ι : Type) (_ : Preorder ι) (_ : Nonempty ι) (_ : IsDirectedOrder ι)
      (s : InvSystem k ι) (π : ∀ i, (Spec A).perfection p ⟶ s.obj i),
      s.IsAffineLimit π ∧ ∀ i, PerfectQP (s.obj i) ∧ IsAffine (s.obj i) := by
  let s := perfectSystem p (diagram A)
  have ha (i) : IsAffine (s.obj i) := (IsAffine.spec _).perfection p
  refine ⟨Stage A, inferInstance, inferInstance, inferInstance, s, _,
    { toIsLimit := perfectSystem_limit p (poly_limit A)
      stage := ?_
      transition := fun _ => (ha _).affine (ha _) _ },
    fun i => ⟨(poly_qp A i).perfection p,ha i⟩⟩
  intro i
  have := (ha i).qcSepScheme
  change QcqsScheme (s.obj i)
  infer_instance

end OAI.NumberTheory.Langlands.AG.ChartBuild
