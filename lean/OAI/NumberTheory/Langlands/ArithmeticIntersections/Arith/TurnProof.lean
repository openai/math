module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Turn.TurnPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Turn.TurnArc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSlope

/-!
# Reversal of actual returns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Turn Filter Cardinal

variable [ConjugationAPI]
  {R S R' S' : Arith} {κ : Cardinal.{0}}

theorem Conjugation.returned [IsDense R'] [Trimmed R']
    {r : Reversal R R'} {s : Reversal S S'}
    {m : Map R S} {m' : Map R' S'}
    (c : Conjugation r s m.toTMap m'.toTMap)
    (F : ReturnFilter m κ) (hu : ℵ₀ < κ) :
    Nonempty (ReturnFilter m' κ) := by
  have := CardinalInterFilter.toCountableInterFilter F.l hu
  choose n hn using fun i : Return m => ConjugationAPI.conjugate s r i.toMap
  apply pack (l := F.l) (n := n) m'
    (fun i => (ConjugationAPI.strong_iff (m := i.toMap) (n := n i) (hn i).some).mp i.strong)
  exact reflectC r (a := fun i : Return m => m.seq i.toMap) (fun i => m'.seq (n i))
    (fun i => c.seq (hn i).some) (initial F)

variable [ReversalAPI]

theorem Reversal.ec (r : Reversal R R') (h : R.EC κ) (k : R'.SizeLE κ) : R'.EC κ := by
  have := h.full
  have := h.trimmed
  have := r.full
  have := r.trimmed
  refine ⟨r.full,r.trimmed,k,h.large,?_⟩
  intro S' _ m' hm' t' size
  obtain ⟨S,⟨s⟩,small⟩ := ReversalAPI.exists_reversal S'
  have := s.full
  obtain ⟨m,⟨c⟩⟩ := ConjugationAPI.conjugate r.symm s m'
  have hm := (ConjugationAPI.strong_iff (m := m') (n := m) c).mp hm'
  obtain ⟨F⟩ := h.returns m hm s.trimmed
    (small κ (aleph0_lt_continuum.trans h.large.continuum_lt).le size)
  exact Conjugation.returned c.symm F (aleph0_lt_continuum.trans h.large.cof_gt)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
