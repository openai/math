module

public import OAI.NumberTheory.Langlands.Subline
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
public import OAI.NumberTheory.Langlands.AG.DSpace

/-!
# The space of sublines
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable (M : QC X)

def pennonD : DSpace X where
  obj {C} x := Subline C (M.obj x)
  map φ h l := l.map (M.isBC φ h)
  map_id x l := l.map_unique _ _ fun v hv => by
    change M.map _ _ _ ∈ _
    simpa
  map_map φ ψ h h' l := by
    symm
    refine l.map_unique _ _ fun v hv => ?_
    change M.map _ _ _ ∈ _
    rw [← M.map_map φ ψ h h']
    exact Subline.map_mem _ _ _ (l.map_mem _ v hv)

/-- Space of direct summand lines. -/
abbrev Pennon := (pennonD M).space

namespace Pennon

abbrev π : Pennon M ⟶ X := (pennonD M).π

variable {M}

lemma base {x : Pennon M A} {y : Pennon M B}
    {φ : A ⟶ B} (h : (Pennon M).map φ x = y) : X.map φ x.1 = y.1 :=
  congrArg Sigma.fst h

lemma moves {x : Pennon M A} {y : Pennon M B}
    {φ : A ⟶ B} (h : (Pennon M).map φ x = y) :
    ∀ v ∈ x.2.sub, M.map φ (base h) v ∈ y.2.sub := by
  subst y
  exact x.2.map_mem (M.isBC φ rfl)

lemma map_eq {x : Pennon M A} {y : Pennon M B}
    {φ : A ⟶ B} (h : X.map φ x.1 = y.1)
    (t : ∀ v ∈ x.2.sub, M.map φ h v ∈ y.2.sub) :
    (Pennon M).map φ x = y :=
  ((pennonD M).map_eq _ _ _ h).mpr (x.2.map_unique (M.isBC φ h) _ t)

variable (M)

/-- Tautological line. -/
def sheet : QC (Pennon M) :=
  QC.mk'
    (fun x => ModuleCat.of _ x.2.sub)
    (fun φ h => (M.mapL φ (base h)).restrict (moves h))
    (fun _ _ => Subtype.ext (M.map_id ..))
    (fun φ ψ h h' _ => Subtype.ext (M.map_map φ ψ (base h) (base h') _))
    (fun {_ _ x y} φ h => x.2.isBC (M.isBC φ (base h)) y.2 (moves h))

abbrev flag : QC.Line (Pennon M) :=
  ⟨sheet M,fun _ x => x.2.rank⟩

def incl : sheet M ⟶ (QC.pull (π M)).obj M :=
  QC.Hom.mk' (fun x => x.2.sub.subtype) fun _ _ _ => rfl

lemma split (x : Pennon M A) : LeftSplit ((incl M).appL x) := x.2.split

abbrev pull (f : Y ⟶ X) : Pennon ((QC.pull f).obj M) ⟶ Pennon M :=
  (pennonD M).pullMap f

end OAI.NumberTheory.Langlands.AG.Pennon
