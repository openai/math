module

public import OAI.NumberTheory.Langlands.BZ.SupportTheory
public import OAI.NumberTheory.Langlands.BZ.WhTheory

/-!
# Unique generic irreducible per support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

class GenericTheory (K : Type) [NontriviallyNormedField K] : Prop
    extends SupportTheory K, WhTheory K where
  generic_ext [LocalFld K] [IsUltrametricDist K] {x y : Irr K} (hx : x.Generic) (hy : y.Generic)
      (he : x.support = y.support) :
    x = y
  generic_of_cuspidal [LocalFld K] [IsUltrametricDist K] {x : Irr K} (hx : Cuspidal x.rep) :
    x.Generic
  generic_ofSupport [LocalFld K] [IsUltrametricDist K] (m : Multiset (Letter K)) :
    (Irr.ofSupport m).Generic
  support_ofSupport [LocalFld K] [IsUltrametricDist K] (m : Multiset (Letter K)) :
    (Irr.ofSupport m).support = m
  occurs_induce_iff_of_generic [LocalFld K] [IsUltrametricDist K] {x : Irr K} (hx : x.Generic)
      (l : List (Irr K)) :
    x.Occurs (induce l) ↔ (∀ y ∈ l, y.Generic) ∧ x.support = (l.map Irr.support).sum
  occurs_prodAt_iff_of_generic [LocalFld K] [IsUltrametricDist K] {a b n : ℕ} (h : a + b = n)
      {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} (hπ : π.Irred) (hτ : τ.Irred)
      {x : Irr K} (hx : x.Generic) :
    x.Occurs (prodAt h π τ) ↔
      (Irr.ofRep π).Generic ∧ (Irr.ofRep τ).Generic ∧
      x.support = (Irr.ofRep π).support + (Irr.ofRep τ).support
  generic_st [LocalFld K] [IsUltrametricDist K] (s : Seg K) :
    s.st.Generic
  support_st [LocalFld K] [IsUltrametricDist K] (s : Seg K) :
    s.st.support = ↑s.letters

abbrev AllGenericTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], GenericTheory K

namespace Irr

export GenericTheory (
  generic_ext
  generic_of_cuspidal
  generic_ofSupport
  support_ofSupport
  occurs_induce_iff_of_generic
  occurs_prodAt_iff_of_generic)

end Irr

namespace Seg

export GenericTheory (
  generic_st
  support_st)

end Seg

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [GenericTheory K]

namespace Irr

lemma eq_ofSupport_iff (x : Irr K) (m : Multiset (Letter K)) :
    x = ofSupport m ↔ x.Generic ∧ x.support = m := by
  constructor
  · rintro rfl; exact ⟨generic_ofSupport m, support_ofSupport m⟩
  · rintro ⟨h, rfl⟩; exact generic_ext h (generic_ofSupport _) (support_ofSupport _).symm

lemma ofSupport_support {x : Irr K} (hx : x.Generic) :
    ofSupport x.support = x :=
  ((eq_ofSupport_iff _ _).mpr ⟨hx, rfl⟩).symm

lemma occurs_ofSupport_induce {l : List (Irr K)} (hl : ∀ x ∈ l, x.Generic) :
    (ofSupport (l.map support).sum).Occurs (induce l) :=
  (occurs_induce_iff_of_generic (generic_ofSupport _) l).mpr ⟨hl, support_ofSupport _⟩

lemma occurs_ofSupport_prodAt {a b n : ℕ} (h : a + b = n)
    {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} (hπ : π.Irred) (hτ : τ.Irred)
    (gπ : (ofRep π).Generic) (gτ : (ofRep τ).Generic) :
    (ofSupport ((ofRep π).support + (ofRep τ).support)).Occurs (prodAt h π τ) :=
  (occurs_prodAt_iff_of_generic h hπ hτ (generic_ofSupport _)).mpr ⟨gπ, gτ, support_ofSupport _⟩

end Irr

lemma UPCusp.generic (x : UPCusp K) : x.toIrr.Generic := Irr.generic_of_cuspidal x.cuspidal

lemma Seg.st_eq_ofSupport (s : Seg K) :
    s.st = .ofSupport (↑s.letters) :=
  (Irr.eq_ofSupport_iff _ _).mpr ⟨s.generic_st, s.support_st⟩

end OAI.NumberTheory.Langlands.BZ
