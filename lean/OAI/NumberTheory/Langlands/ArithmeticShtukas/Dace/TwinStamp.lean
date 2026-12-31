module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.MatchMaker
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.StampWord
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp

/-!
# Twin stamp arithmetic

Across disjoint slots the two marker words concatenate *literally*
to the combined word. The auxiliary denomination needn't literally
coincide; its normalized relative rate tends to 1.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Supply PIT Filter


open scoped Topology

variable {I : Type} {U : UFrame I} {S : Theme I}
    (s : S.Scenery) (x : S.Records) {F G : Face}

theorem stamp_deg (d : Disjoint F.slots G.slots) (i : I) :
    deg ((s.stamp x (F ∪ G)).text i) =
      deg ((s.stamp x F).text i) + deg ((s.stamp x G).text i) := by
  let l := (x.roster i).last.lane
  change deg ((l.last _).word) = _
  rw [last_union l d, deg_union (last_disjoint l d)]
  rfl

private theorem unit (d : Disjoint F.slots G.slots) (i : I) :
    (x.scale i).unit (x.mark (F ∪ G) i) =
      (x.scale i).unit (x.mark F i) * (x.scale i).unit (x.mark G i) := by
  let l := (x.roster i).last.lane
  change (x.scale i).unit (l.last _) = _
  rw [Scale.unit, last_union l d, Finset.prod_union (last_disjoint l d)]
  rfl

private theorem ratio {l : Filter I} {a b u : I → ℝ}
    (ha : Tendsto (fun i => a i * u i) l (𝓝 1))
    (hb : Tendsto (fun i => b i * u i) l (𝓝 1)) :
    ∃ r : I → ℝ, Tendsto r l (𝓝 1) ∧ ∀ᶠ i in l, a i = r i * b i := by
  have q := ha.div hb one_ne_zero
  rw [div_one] at q
  refine ⟨_, q, ?_⟩
  filter_upwards [hb.eventually_ne one_ne_zero] with i hi
  dsimp
  rw [mul_comm _ (b i), ← mul_div_assoc, eq_div_iff hi]
  ac_rfl

abbrev fee (F : Face) (i : I) := (s.bench i).rank ((s.stamp x F).aux i)

theorem stamp_ratio (h : s.Valid U) (d : Disjoint F.slots G.slots)
    {a b c : Deck U} (df : x.decks a F) (dg : x.decks b G)
    (dc : x.decks c (F ∪ G)) :
    ∃ r : I → ℝ, Tendsto r U.f (𝓝 1) ∧
      ∀ᶠ i in U.f, fee s x F i * fee s x G i = r i * fee s x (F ∪ G) i := by
  refine ratio (a := fun i => fee s x F i * fee s x G i) ?_ (h.payment dc)
  have t := (h.payment df).mul (h.payment dg)
  rw [one_mul] at t
  refine t.congr (fun i => ?_)
  rw [unit x d, mul_mul_mul_comm]
  rfl

open scoped Pointwise

lemma stamp_grades (F : Face) (i : I) :
    grades (s.stamp x F).batch i = {deg ((s.stamp x F).text i)} := by
  ext
  constructor
  · rintro ⟨_,rfl⟩
    exact Set.mem_singleton_iff.mpr rfl
  · intro e
    exact ⟨(), (Set.mem_singleton_iff.mp e).symm⟩

theorem twin_match (h : s.Valid U) (d : Disjoint F.slots G.slots)
    {a b c : Deck U} (df : x.decks a F) (dg : x.decks b G)
    (dc : x.decks c (F ∪ G)) :
    ∃ f : Tape (s.machine x) (s.stamp x (F ∪ G)).batch
          ((s.stamp x F).batch.mul (s.stamp x G).batch),
      Match U f ∧ f.Uses U s.regionTest := by
  refine make_match (stamp_grades s x _) ?_ h.regionTest ?_
  · intro i
    rw [grades_mul, stamp_grades, stamp_grades, Set.singleton_add_singleton, stamp_deg s x d]
  · obtain ⟨r,hr,hw⟩ := stamp_ratio s x h d df dg dc
    refine ⟨_, hr, ?_⟩
    filter_upwards [hw] with i hi
    simp only [weight_mul, Stamp.batch, weight_word]
    exact hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
