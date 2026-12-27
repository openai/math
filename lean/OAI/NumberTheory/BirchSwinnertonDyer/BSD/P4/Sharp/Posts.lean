module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DropFace.DropFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds

/-!
# Coface concentration and omission
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Sharp
open SharedCat

variable {I : Type} [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

def attachTo (D J : Finset I) : Subsets J ⥤ Finset I :=
  (show Monotone (fun s : Subsets J => D ∪ s.val) from
    fun _ _ h => Finset.union_subset_union le_rfl h).functor

/-- Concentration on cofaces of every nonempty face (within A). -/
def Cofaces (X : Finset I ⥤ C) (A : Set I) : Prop :=
  ∀ D J : Finset I, D.Nonempty → Disjoint D J → ↑D ⊆ A → ↑J ⊆ A →
  ∀ n : ℤ, n < J.card → ((cubeFr J).cochain (attachTo D J ⋙ X)).ExactAt n

theorem attachTo_singleton (z : I) (J : Finset I) :
    attachTo {z} J = DropFace.insertVertex J z := by
  exact CategoryTheory.Functor.ext (fun s => Finset.singleton_union z s.val)
    (by intros; exact Subsingleton.elim ..)

namespace Cofaces

open HomologicalComplex

variable {A : Set I} {X Y Z : Finset I ⥤ C}

lemma subset (x : Cofaces X A) {B : Set I} (h : B ⊆ A) :
    Cofaces X B :=
  fun D J hn hd hD hJ => x D J hn hd (hD.trans h) (hJ.trans h)

lemma iso (x : Cofaces X A) (e : X ≅ Y) :
    Cofaces Y A :=
  fun D J hn hd hD hJ n hi => (x D J hn hd hD hJ n hi).of_iso
    ((cubeFr J).cochainFunctor.mapIso (Functor.isoWhiskerLeft (attachTo D J) e))

lemma extension {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g)
    (x : Cofaces X A) (z : Cofaces Z A) :
    Cofaces Y A := by
  intro D J hn hd hD hJ n hi
  have s' : IsSES (Functor.whiskerLeft (attachTo D J) f)
      (Functor.whiskerLeft (attachTo D J) g) :=
    IsSES.of_app (fun i => s.app _)
  have s'' : IsSES ((cubeFr J).cochainMap _) ((cubeFr J).cochainMap _) :=
    s'.map (cubeFr J).cochainFunctor
  exact s''.les.exactAt₂ n (x D J hn hd hD hJ n hi) (z D J hn hd hD hJ n hi)

variable {J K : Finset I} {z : I}

theorem one (x : Cofaces X A)
    (s : CubeFr.Slice J K z) (h : ↑J ⊆ A) (n : ℤ) (hn : n < K.card) :
    ((cubeFr K).cochain (DropFace.insertVertex K z ⋙ X)).ExactAt n := by
  rw [← attachTo_singleton]
  exact x _ _ (Finset.singleton_nonempty z) (Finset.disjoint_singleton_left.mpr s.notMem)
    ((Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr s.mem)).trans h)
    ((Finset.coe_subset.mpr s.subset).trans h) _ hn

/-- For an omission, the kernel of restriction has
cohomology concentrated at the top. -/
theorem drop (x : Cofaces X A)
    (s : CubeFr.Slice J K z) (h : ↑J ⊆ A) (n : ℤ) (hn : n ≠ J.card) :
    (DropFace.ker 0 X J z).ExactAt n := by
  have nK : K.card + 1 = J.card := by
    rw [← s.erase_eq]
    exact Finset.card_erase_add_one s.mem
  have e : ((cubeFr K).cochain (DropFace.insertVertex K z ⋙ X)).ExactAt (n - 1) := by
    rcases lt_or_gt_of_ne hn with hl | hg
    · exact x.one s h _ (by omega)
    · have := CubeFr.isStrictlyLE K (DropFace.insertVertex K z ⋙ X)
      exact CochainComplex.exactAt_of_isLE _ K.card _ (by omega)
  rw [exactAt_iff_isZero_homology]
  exact e.isZero_homology.of_iso (DropFace.homology s 0 X (n - 1) n (by omega)).symm

/-- Below top degree on K, restriction from J preserves cohomology. -/
theorem range (x : Cofaces X A) (l : K ⊆ J) (h : ↑J ⊆ A) (n : ℤ) (hn : n < K.card) :
    QuasiIsoAt ((faceRes 0 l).app X) n := by
  obtain ⟨m, e⟩ := DropFace.bounds 0 X l n fun _ _ _ k s _ =>
    x.one s ((Finset.coe_subset.mpr k).trans h)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := m (by omega)
  have := e (by omega)
  exact isIso_of_mono_of_epi _

end Cofaces
end BSD.P4.Sharp

end OAI.NumberTheory.BirchSwinnertonDyer
