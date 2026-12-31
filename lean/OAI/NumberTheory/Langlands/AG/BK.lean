module

public import OAI.NumberTheory.Langlands.AG.BundTensor
public import OAI.NumberTheory.Langlands.ShortSeq
import Mathlib.GroupTheory.FreeAbelianGroup
import OAI.NumberTheory.Langlands.AG.QC.TensorHom

/-!
# Integral Grothendieck group of bundles

This uses pointwise short exact sequences (of bundle objects, no scheme
hypothesis required). Unlike `K0`, coefficients are integral because we
want to push into the multiplicative group of power series units.
-/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]
  {X Y : Space k}

@[expose] public section

/-- Pointwise short exact sequence. -/
def QC.PShortSeq {M N P : QC X} (f : M ⟶ N) (g : N ⟶ P) : Prop :=
  ∀ ⦃A⦄ (x : X A), ShortSeq (f.app x) (g.app x)

lemma QC.PShortSeq.pull {M N P : QC X} {f : M ⟶ N} {g : N ⟶ P}
    (h : QC.PShortSeq f g) (p : Y ⟶ X) :
    QC.PShortSeq ((pull p).map f) ((pull p).map g) :=
  fun _ x => h (p.app x)

end

section

open FreeAbelianGroup

namespace BK

inductive Rel : FreeAbelianGroup (Bund X) → Prop
| iso {M N : Bund X} (e : M.obj ≅ N.obj) : Rel (of M - of N)
| seq {M N P : Bund X} {f : M.obj ⟶ N.obj} {g : N.obj ⟶ P.obj}
    (h : QC.PShortSeq f g) : Rel (of N - (of M + of P))

def rels (X : Space k) : AddSubgroup (FreeAbelianGroup (Bund X)) :=
  AddSubgroup.closure {x | BK.Rel x}

end BK

end

public section

/-- Integral K group of bundles. -/
def BK (X : Space k) := FreeAbelianGroup (Bund X) ⧸ BK.rels X

namespace BK

@[no_expose] instance : AddCommGroup (BK X) := by unfold BK; infer_instance

private def q : FreeAbelianGroup (Bund X) →+ BK X := QuotientAddGroup.mk' (rels X)

/-- Class of bundle. -/
def cl (M : Bund X) : BK X := q (FreeAbelianGroup.of M)

variable {M N P : Bund X}

private lemma q_rel {x} (h : Rel x) : q (X := X) x = 0 :=
  (QuotientAddGroup.eq_zero_iff ..).mpr (AddSubgroup.subset_closure h)

lemma iso (e : M.obj ≅ N.obj) : cl M = cl N := by
  rw [cl, cl, ← sub_eq_zero, ← map_sub]
  exact q_rel (.iso e)

lemma seq {f : M.obj ⟶ N.obj} {g : N.obj ⟶ P.obj}
    (h : QC.PShortSeq f g) : cl N = cl M + cl P := by
  rw [cl, cl, cl, ← sub_eq_zero, ← map_add, ← map_sub]
  exact q_rel (.seq h)

lemma zero (h : ∀ ⦃A⦄ (x : X A), Subsingleton (M.obj.obj x)) : cl M = 0 := by
  apply left_eq_add.mp
  apply seq (f := 𝟙 _) (g := 𝟙 _)
  intro A x
  have := h x
  exact ⟨Function.injective_id, fun y =>
    iff_of_true (Subsingleton.elim ..) ⟨y, rfl⟩, Function.surjective_id⟩

variable {G : Type*} [AddCommGroup G]

lemma ext {f g : BK X →+ G} (h : ∀ M, f (cl M) = g (cl M)) : f = g := by
  have e : f.comp q = g.comp q := FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  have surj : Function.Surjective (q (X := X)) := QuotientAddGroup.mk'_surjective _
  obtain ⟨x, rfl⟩ := surj x
  exact DFunLike.congr_fun e x

/-- Descent criterion. -/
structure Desc (w : Bund X → G) : Prop where
  iso {M N : Bund X} : (M.obj ≅ N.obj) → w M = w N
  seq {M N P : Bund X} {f : M.obj ⟶ N.obj} {g : N.obj ⟶ P.obj} :
    QC.PShortSeq f g → w N = w M + w P

/-- Descend an additive invariant of bundles. -/
def lift (w : Bund X → G) (hw : Desc w) : BK X →+ G :=
  QuotientAddGroup.lift (rels X) (FreeAbelianGroup.lift w) (by
    apply (AddSubgroup.closure_le _).mpr
    intro x (hx : Rel x)
    change FreeAbelianGroup.lift w x = 0
    cases hx with
    | iso e => simp only [map_sub, FreeAbelianGroup.lift_apply_of, hw.iso e, sub_self]
    | seq h => simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, hw.seq h, sub_self])

lemma lift_cl (w : Bund X → G) (hw : Desc w) (M : Bund X) :
    lift w hw (cl M) = w M := FreeAbelianGroup.lift_apply_of w M

/-- Pullback on K groups. -/
def pull (p : Y ⟶ X) : BK X →+ BK Y :=
  lift (fun E => cl ((Bund.pull p).obj E))
    ⟨fun e => iso ((QC.pull p).mapIso e), fun h => seq (h.pull p)⟩

lemma pull_cl (p : Y ⟶ X) (E : Bund X) : pull p (cl E) = cl ((Bund.pull p).obj E) :=
  lift_cl ..

end BK

/-- Bundle Hom. -/
@[expose, instance_reducible]
def Bund.homObj (E F : Bund X) : Bund X :=
  ⟨QC.homObj E F.obj, F.property.homObj E⟩

namespace BK

private def homL (E : Bund X) : BK X →+ BK X :=
  lift (fun F => cl (E.homObj F)) {
    iso e := iso (QC.homObjIso E E (Iso.refl _) e)
    seq {M N P f g} h := by
      apply seq (f := QC.homObjMap E E (𝟙 _) f) (g := QC.homObjMap E E (𝟙 _) g)
      intro A x
      have := (P.property x).projective
      exact ShortSeq.postcomp (f := f.appL x) (g := g.appL x) (E.obj.obj x) (h x) }

private lemma homL_cl (E F : Bund X) : homL E (cl F) = cl (E.homObj F) :=
  lift_cl ..

/-- Biadditive Hom operation on bundle classes. -/
def hom : BK X →+ BK X →+ BK X :=
  lift homL {
    iso e := ext fun Q => by
      rw [homL_cl, homL_cl]
      exact iso (QC.homObjIso _ _ e (Iso.refl _))
    seq {M N P f g} h := ext fun Q => by
      rw [AddMonoidHom.add_apply, homL_cl, homL_cl, homL_cl, add_comm]
      apply seq (f := QC.homObjMap P N g (𝟙 _)) (g := QC.homObjMap N M f (𝟙 _))
      intro A x
      have := (P.property x).projective
      exact ShortSeq.precomp (f := f.appL x) (g := g.appL x) (Q.obj.obj x) (h x) }

lemma hom_cl (E F : Bund X) : hom (cl E) (cl F) = cl (E.homObj F) := by
  rw [hom, lift_cl, homL_cl]

end BK

end

end OAI.NumberTheory.Langlands.AG
