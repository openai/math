module

public import OAI.NumberTheory.Langlands.BZ.LengthTheory
public import OAI.NumberTheory.Langlands.BZ.Blocks
public import OAI.NumberTheory.Langlands.BZ.HermDual

/-!
# Cuspidal support theory

Includes permutation invariance of induction up to semisimplification
and properties of cuspidal support.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

class SupportTheory (K : Type) [NontriviallyNormedField K] : Prop
    extends LengthTheory K where
  constituents_induce_perm [LocalFld K] [IsUltrametricDist K]
      {l l' : List (Irr K)} (h : l.Perm l') :
    constituents (induce l) = constituents (induce l')
  occurs_induce_letters_iff [LocalFld K] [IsUltrametricDist K] (x : Irr K) (l : List (Letter K)) :
    x.Occurs (induce (l.map Letter.toIrr)) ↔ x.support = ↑l
  embeds_induce_support [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    ∃ l : List (Letter K), ↑l = x.support ∧ x.Embeds (induce (l.map Letter.toIrr))
  support_prodAt [LocalFld K] [IsUltrametricDist K] {a b n : ℕ} {h : a + b = n}
      {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} {x : Irr K}
      (hx : x.Occurs (prodAt h π τ)) (hπ : π.Irred) (hτ : τ.Irred) :
    x.support = (Irr.ofRep π).support + (Irr.ofRep τ).support
  support_induce [LocalFld K] [IsUltrametricDist K] {l : List (Irr K)} {x : Irr K}
      (hx : x.Occurs (induce l)) :
    x.support = (l.map Irr.support).sum
  central_eq_support [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    x.central = (x.support.map (fun y => y.toIrr.central)).prod
  support_dual [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    x.dual.support = x.support.map Letter.dual
  support_conjugate [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    x.conjugate.support = x.support.map Letter.conjugate
  support_hermDual [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    x.hermDual.support = x.support.map Letter.hermDual
  support_twist [LocalFld K] [IsUltrametricDist K] (x : Irr K) (χ : LocalChar K) :
    (x.twist χ).support = x.support.map (fun y => y.twist χ)
  support_toIrr [LocalFld K] [IsUltrametricDist K] (y : Letter K) :
    y.toIrr.support = {y}

abbrev AllSupportTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], SupportTheory K

export SupportTheory (constituents_induce_perm)

namespace Irr

export SupportTheory (
  occurs_induce_letters_iff
  embeds_induce_support
  central_eq_support
  support_dual
  support_conjugate
  support_hermDual
  support_twist)

namespace Occurs

export SupportTheory (support_prodAt support_induce)

end Occurs
end Irr

namespace Letter

export SupportTheory (support_toIrr)

end Letter

namespace Irr

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [SupportTheory K]

lemma hasSupport (x : Irr K) : x.HasSupport x.support := by
  obtain ⟨l, e, h⟩ := x.embeds_induce_support
  exact ⟨l, e, h.occurs⟩

lemma hasSupport_iff (x : Irr K) (m : Multiset (Letter K)) :
    x.HasSupport m ↔ x.support = m := by
  constructor
  · rintro ⟨l, rfl, h⟩
    exact (x.occurs_induce_letters_iff l).mp h
  · rintro rfl
    exact x.hasSupport

lemma sum_support_rank (x : Irr K) :
    (x.support.map Letter.rank).sum = x.rank := by
  obtain ⟨l, e, h⟩ := x.hasSupport
  rw [← e, h.rank, totalRank_eq_sum]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  rfl

lemma Occurs.support_prod {y z x : Irr K}
    (hx : x.Occurs (prod y.rep z.rep)) :
    x.support = y.support + z.support := by
  rw [hx.support_prodAt y.irred z.irred, ofRep_rep, ofRep_rep]

end Irr

end OAI.NumberTheory.Langlands.BZ
