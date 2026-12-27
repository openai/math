module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Core
import OAI.NumberTheory.BirchSwinnertonDyer.LatticeClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthInf.FiniteMetric

/-!
# PP in finite length

Countable joins/meets suffice, and PP systems are gap-closed when the
underlying lattices are complete. Here we use the finite part of a
`LengthInf` category, with subobjects kept in the ambient category.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat
open scoped ENNReal ERankMetric

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C] {X : C}

namespace BSD.SharedCat.LengthInf

variable [SubobjectComplete C]

omit [SubobjectComplete C] in
private lemma score (hX : elen X ≠ ∞) :
    StrictMono (fun S : Subobject X ↦ (esize S).toReal) := by
  have hs (S : Subobject X) := ne_top_of_le_ne_top hX (esize_le_elen S)
  intro S T h
  exact (ENNReal.toReal_lt_toReal (hs S) (hs T)).mpr
    (lt_of_not_ge fun h' ↦ h.ne (eq_of_le_of_esize_le h.le h' (hs S)))

lemma exists_countable_iSup_eq (hX : elen X ≠ ∞) {ι : Type*} (f : ι → Subobject X) :
    ∃ s : Set ι, s.Countable ∧ (⨆ i ∈ s, f i) = ⨆ i, f i :=
  (score hX).exists_countable_iSup_eq f

lemma exists_countable_iInf_eq (hX : elen X ≠ ∞) {ι : Type*} (f : ι → Subobject X) :
    ∃ s : Set ι, s.Countable ∧ (⨅ i ∈ s, f i) = ⨅ i, f i :=
  (score hX).exists_countable_iInf_eq f

lemma isClosed (hX : elen X ≠ ∞) [CompleteSpace (Subobject X)]
    (s : Set (Subobject X))
    (hs : ∀ f : ℕ → Subobject X, (∀ n, f n ∈ s) → (⨆ n, f n) ∈ s)
    (hi : ∀ f : ℕ → Subobject X, (∀ n, f n ∈ s) → (⨅ n, f n) ∈ s) :
    IsClosed s := by
  let Y : Fin C := ⟨X, hX⟩
  let e : Subobject Y ≃ᵢ Subobject X := ambientIsometryEquiv Y
  let o : Subobject Y ≃o Subobject X := Subobject.ambientOrderIso Y
  have : CompleteSpace (Subobject Y) := e.completeSpace_iff.mpr inferInstance
  let : CompleteLattice (Subobject Y) := LengthLattice.completeLattice
  apply e.toHomeomorph.isClosed_preimage.mp
  change IsClosed (o ⁻¹' s)
  apply LengthLattice.isClosed
  · intro f hf
    rw [Set.mem_preimage, o.map_iSup]
    exact hs _ hf
  · intro f hf
    rw [Set.mem_preimage, o.map_iInf]
    exact hi _ hf

end BSD.SharedCat.LengthInf

namespace BSD.P3.Support

lemma finite_power (hX : elen X ≠ ∞) (I : Type) [Finite I] :
    elen (Power X I) ≠ ∞ := by
  let := Fintype.ofFinite I
  rw [Power, elen_biproduct]
  exact ENNReal.sum_ne_top.mpr (fun _ _ ↦ hX)

lemma continuous_graphMap : Continuous (graphMap (X := X)) := by
  have h (f : X ⟶ X) : graphMap f =
      biproduct.ι (fun _ ↦ X) false + f ≫ biproduct.ι (fun _ ↦ X) true := by
    apply biproduct.hom_ext
    rintro (_|_) <;> simp
  simp_rw [show graphMap (X := X) = _ from funext h]
  exact continuous_const.add (ERankMetric.lipschitzWith_post _).continuous

lemma continuous_graphRel : Continuous (graphRel (X := X)) :=
  ERankMetric.continuous_imageSubobject.comp continuous_graphMap

namespace PPSystem
variable [SubobjectComplete C]

lemma isClosed_good (P : PPSystem X) (hX : elen X ≠ ∞) (I : Type) [Finite I]
    [CompleteSpace (Subobject (Power X I))] :
    IsClosed {R : Subobject (Power X I) | P.Good R} :=
  LengthInf.isClosed (finite_power hX I) _ (fun _ ↦ good_iSup) (fun _ ↦ good_iInf)

lemma isClosed_maps (P : PPSystem X) (hX : elen X ≠ ∞)
    [CompleteSpace (Subobject (Power X Bool))] :
    IsClosed (P.maps : Set (End X)) :=
  (P.isClosed_good hX Bool).preimage continuous_graphRel

/-- A countably directed join adds no new relations. -/
lemma iSup_good (hX : elen X ≠ ∞) {A : Type*} {P : A → PPSystem X}
    (hd : ∀ s : Set A, s.Countable → ∃ b, ∀ a ∈ s, P a ≤ P b)
    {I : Type} [Finite I] {R : Subobject (Power X I)} :
    (⨆ a, P a).Good R ↔ ∃ a, (P a).Good R := by
  have mat {I J : Type} [Finite I] [Finite J]
      (f : Power X I ⟶ Power X J)
      (hf : ∀ i j, ∃ a, (P a).Good (graphRel (biproduct.components f i j))) (b : A) :
      ∃ c, P b ≤ P c ∧
        ∀ i j, (P c).Good (graphRel (biproduct.components f i j)) := by
    choose a ha using fun ij : I × J ↦ hf ij.1 ij.2
    obtain ⟨c,hc⟩ := hd _ ((Set.countable_range a).insert b)
    exact ⟨c, hc b (Set.mem_insert _ _), fun i j ↦
      (ha (i,j)).mono (hc _ (Set.mem_insert_of_mem _ (Set.mem_range_self _)))⟩
  have collect {I : Type} [Finite I] (s : Set (Subobject (Power X I)))
      (h : ∀ R ∈ s, ∃ a, (P a).Good R) {t : Set s} (ht : t.Countable) :
      ∃ b, ∀ R ∈ t, (P b).Good R.val := by
    choose a ha using fun r : s ↦ h r.val r.property
    obtain ⟨b,hb⟩ := hd _ (ht.image a)
    exact ⟨b, fun r hr ↦ (ha r).mono (hb _ (Set.mem_image_of_mem _ hr))⟩
  obtain ⟨a,_⟩ := hd ∅ Set.countable_empty
  let Q : PPSystem X := {
    Good R := ∃ a, (P a).Good R
    zero' := ⟨a,(P a).zero'⟩
    id' := ⟨a,(P a).id'⟩
    neg' := ⟨a,(P a).neg'⟩
    sInf' {I} _ {s} h := by
      obtain ⟨_, ht, he⟩ := LengthInf.exists_countable_iInf_eq
        (finite_power hX I) (fun r : s ↦ r.val)
      obtain ⟨b,hb⟩ := collect _ h ht
      rw [sInf_eq_iInf', ← he]
      exact ⟨b, good_iInf fun r ↦ good_iInf (hb r)⟩
    sSup' {I} _ {s} h := by
      obtain ⟨_, ht, he⟩ := LengthInf.exists_countable_iSup_eq
        (finite_power hX I) (fun r : s ↦ r.val)
      obtain ⟨b,hb⟩ := collect _ h ht
      rw [sSup_eq_iSup', ← he]
      exact ⟨b, good_iSup fun r ↦ good_iSup (hb r)⟩
    push' f hf := by
      rintro R ⟨b,hb⟩
      obtain ⟨c,hbc,hc⟩ := mat f hf b
      exact ⟨c, (P c).push' f hc (hb.mono hbc)⟩
    pull' f hf := by
      rintro R ⟨b,hb⟩
      obtain ⟨c,hbc,hc⟩ := mat f hf b
      exact ⟨c, (P c).pull' f hc (hb.mono hbc)⟩
  }
  have le : (⨆ a, P a) ≤ Q := iSup_le fun a _ _ _ h ↦ ⟨a,h⟩
  exact ⟨fun h ↦ le h, by rintro ⟨a,h⟩; exact h.mono (le_iSup P a)⟩

end PPSystem
end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
