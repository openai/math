module
import OAI.NumberTheory.Langlands.LovaszConcave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets.SimultaneousAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.PairingLaw
import OAI.NumberTheory.Langlands.Grid.CogridCriterion
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.Score.Bounds

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets

noncomputable section

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {p : ScorePair L M} {S : Set (Score L)}

lemma linear (h : Flat p S) {x y z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    (x+y).pair z = x.pair z + y.pair z :=
  Grid.Realizes.add_pair (h.joint.realizes ⟨x,hx⟩)
    (h.joint.realizes ⟨y,hy⟩) (h.joint.realizes ⟨z,hz⟩)
    (p.bounded_left (h.mates hx).choose_spec).l2
    (p.bounded_left (h.mates hy).choose_spec).l2
    (p.bounded_left (h.mates hz).choose_spec).l2


lemma blends (h : Flat p S) {x y a b}
    (hx : x ∈ S) (hy : y ∈ S) (m : p.rel x a) (n : p.rel y b) :
    p.rel (x+y) (a+b) := by
  obtain ⟨c,z⟩ := h.mates (h.add hx hy)
  suffices a+b = c by rwa [this]
  have i := m.bounded.2.l2
  have j := n.bounded.2.l2
  have k := z.bounded.2.l2
  apply Score.eq_of_d2_eq_zero (i.add j) k
  have le : c.pair c ≤ (a+b).pair c := by
    apply le_trans _ (Score.pair_add_le i j k)
    rw [z.pair z,m.pair z,n.pair z,linear h hx hy (h.add hx hy),mul_add]
  have eq : (a+b).pair (a+b) = c.pair c := by
    rw [Score.add_pair_self i j,z.pair z,m.pair m,n.pair n,m.pair n,
      Score.add_pair_self m.bounded.1.l2 n.bounded.1.l2]
    ring
  nlinarith [Score.d2_sq (i.add j) k]

lemma twin (h : Flat p S) : OnRight p S where
  add hx hy m n := blends h hx hy m n
  joint {ι} _ x y m := by
    let A := {z : Score L × Score M // z.1 ∈ S ∧ p.rel z.1 z.2}
    let : Add A := ⟨fun z w => ⟨z.1 + w.1, h.add z.2.1 w.2.1,
      blends h z.2.1 w.2.1 z.2.2 w.2.2⟩⟩
    let f (z : A) : Score2 M := ⟨z.1.2, z.2.2.bounded.2.l2⟩
    refine Grid.Cogrid.of_flat f (fun _ _ => rfl) ?_ (fun i => ⟨(x i,y i),m i⟩)
    intro z w v
    simp only [Score2.pairing_eq]
    change (z+w).1.2.pair v.1.2 = z.1.2.pair v.1.2 + w.1.2.pair v.1.2
    rw [(z+w).2.2.pair v.2.2, z.2.2.pair v.2.2, w.2.2.pair v.2.2,
      ← mul_add, ← linear h z.2.1 w.2.1 v.2.1]
    rfl

public theorem verified : Theorem :=
  theorem_of_flat (fun h => twin h)
    (fun d _ _ hx hy => Degree.lovasz_superadd d hx hy)

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets
