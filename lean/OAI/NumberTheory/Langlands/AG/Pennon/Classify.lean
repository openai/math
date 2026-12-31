module

public import OAI.NumberTheory.Langlands.AG.PennonBasic
public import OAI.NumberTheory.Langlands.AG.QC.SplitIncl.Split
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Classifying split line inclusions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace Pennon
open QC
section

variable {M N : QC X} (L : Line Y) {f : Y ⟶ X} {j : L.sheaf ⟶ (QC.pull f).obj M} (h : SplitIncl j)

def classify : Y ⟶ Pennon M where
  app x := ⟨f.app x,.range (L.isLine x) (h x)⟩
  naturality φ x := by
    symm
    apply map_eq (f.naturality ..).symm
    rintro _ ⟨v,rfl⟩
    exact ⟨_,j.naturality φ rfl v⟩

def classifies : L.sheaf ⟶ (QC.pull (classify L h)).obj (sheet M) :=
  Hom.mk' (fun x => (j.appL x).rangeRestrict) fun φ e v => Subtype.ext (j.naturality φ e v)

instance : IsIso (classifies L h) := by
  apply isIso_of_app_bijective
  exact fun _ x => (LinearEquiv.ofInjective _ (h x).injective).bijective

end
variable {M N : QC X}
variable {j : M ⟶ N} (h : SplitIncl j)

include h

lemma push_incl : SplitIncl (incl M ≫ (QC.pull (π M)).map j) :=
  fun _ x => (h x.1).comp (split M x)

abbrev push : Pennon M ⟶ Pennon N :=
  classify (flag M) (push_incl h)

lemma push_inj : Function.Injective ((push h).app (A := A)) := by
  rintro ⟨x,l⟩ ⟨y,l'⟩ e
  obtain rfl : x = y := congrArg Sigma.fst e
  refine congrArg (Sigma.mk x) (l.unique ?_)
  let u := (push h).app ⟨x,l⟩
  let v := (push h).app ⟨x,l'⟩
  have t : u.2 = v.2 := eq_of_heq (Sigma.mk.inj e).2
  intro z hz
  have : j.app x z ∈ u.2.sub := ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨a,ha⟩ := show j.app x z ∈ v.2.sub by rw [← t]; exact this
  exact ((h x).injective ha) ▸ a.2

instance : Mono (push h) :=
  ⟨fun _ _ e => hom_ext fun _ x => push_inj h (congrArg (fun f => f.app x) e)⟩

end OAI.NumberTheory.Langlands.AG.Pennon
