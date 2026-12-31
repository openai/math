module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Aperture.EmitterRad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReversePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalWindowCut

/-!
# Emitter lens pair via reversal and jet
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open GaloisReciprocity.Fwd
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
  {p : Nat.Primes} {B C : Box L} {w a b : ℝ}

namespace Aperture

variable {S : Arith} {r : Arith.Reversal R S} {Q : PrimePlaces S}
  {c d : ℝ}

private lemma cut_range (Q : PrimePlaces S) (z : r.Reflects (P.place p) (Q.place p))
    (t : ETape P L) (l : a + d = 0) (k : b + c = 0) (B w) :
    z.windowCut l k (t.T w) (t.evR p B w a b).range = ((t.rev r Q).evR p B w c d).ker := by
  rw [← Mor.push_top]
  exact (z.windowCut_push l k (t.S B w) (t.T w) ⊤ (t.ev B w)).trans (by
    rw [z.windowCut_top, Mor.pull_bot]; rfl)

lemma pair [JetInput] [S.Ambient]
    (h : t.Valid) (z : r.Reflects (P.place p) (Q.place p))
    (ht : t.Turns r Q)
    (fit : B.mass + C.mass ≤ w)
    (off : Off p B.band C.band) (hab : a ≤ b) :
    Disjoint (P.sp p a b (t.T w) (t.evG B w).range)
      (P.sp p a b (t.T w) (t.evG C w).range) := by
  rw [← ev_range h p _ _ ((lt_add_of_pos_right B.mass C.mass_pos).trans_le fit),
    ← ev_range h p _ _ ((lt_add_of_pos_left C.mass B.mass_pos).trans_le fit)]
  apply disjoint_iff.mpr
  apply z.windowCut_injective (add_neg_cancel a) (add_neg_cancel b) (t.T w)
  rw [z.windowCut_inf,z.windowCut_bot,cut_range,cut_range]
  exact primal ht.valid ht.full rfl fit off (neg_le_neg hab)

variable [JetInput] [Arith.HaveTiltTrick] [Arith.ReversalAPI] [HaveReversePlaces]
  [ReversalAPI] [RankAPI]

lemma rich [R.Full] (h : t.Valid) (hw : 0 < w) (U) : (t.slotScalar w).Rich P U where
  toValid := slot_valid h h.rankLaws hw U
  short := by
    simpa [logPrime] using h.lt_logPrime ⟨2,Nat.prime_two⟩
  local_pair {p B C _} _ part off hab := by
    obtain ⟨S,⟨r⟩⟩ := Arith.exists_reversal R
    obtain ⟨Q,z,v⟩ := P.exists_reverse r
    have q : Q.Valid := v h.places
    let e := Infinite.natEmbedding Nat.Primes
    have := r.full
    have := Arith.HaveTiltTrick.ambient (fun i => Q.place (e i))
      (fun _ _ ne => q.coprime (Set.mem_univ _) (Set.mem_univ _) (e.injective.ne ne))
    exact pair h (z p) (h.turns q z) part.2.le off hab.le

lemma richAPI : SlotRichAPI where
  valid h _ hw U := (rich h hw U).toValid
  rich h _ hw U := rich h hw U

end Aperture

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
