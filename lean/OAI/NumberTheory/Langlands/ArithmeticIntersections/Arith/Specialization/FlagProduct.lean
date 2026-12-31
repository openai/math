module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatSimilarity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor
public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.PrismWide
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Flag product for specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith}

open Set Filter _root_.Topology

-- Variant of map_le_of_gap
open scoped RankMetric in
private theorem similarity_le {X Y : Type*}
    [Lattice X] [Ranked X] [RankCC X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
    {f : X → Y} {c : ℝ} (k : BT.Similarity f c)
    {s : Set X} (hs : s.Nonempty) {x : X} (hx : IsLUB s x)
    {y : Y} (h : ∀ a ∈ s, f a ≤ y) : f x ≤ y := by
  let := Ranked.metricSpace X
  let := Ranked.metricSpace Y
  have hf : LipschitzWith ⟨c,k.nonneg⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change gap _ _ + gap _ _ ≤ c * (gap _ _ + gap _ _)
    rw [k.gap, k.gap, mul_add]
  let t : Set X := {a | a ≤ x ∧ f a ≤ y}
  have sub : s ⊆ t := fun a ha => ⟨hx.1 ha, h a ha⟩
  have : Nonempty t := (hs.mono sub).to_subtype
  have : IsDirectedOrder t :=
    ⟨fun a b => ⟨⟨a.val ⊔ b.val, sup_le a.2.1 b.2.1, by rw [k.sup]; exact sup_le a.2.2 b.2.2⟩,
      show _ ≤ _ ⊔ _ from le_sup_left, show _ ≤ _ ⊔ _ from le_sup_right⟩⟩
  have lim : Tendsto (fun a : t => a.val) atTop (𝓝 x) := by
    refine tendsto_atTop_isLUB (fun _ _ h => h) ?_
    rw [Subtype.range_val]
    exact ⟨fun _ ha => ha.1, fun _ h => hx.2 fun _ ha => h (sub ha)⟩
  exact le_of_tendsto ((hf.continuous.tendsto _).comp lim) (.of_forall fun a => a.2.2)

open Place

variable [LengthComplete R.G] [Complete R] {v : R.Place}
  (s : Specialization v) [s.Good]
  (A B : R.Bundle)

theorem rk_send {F : Score A.Cut} (hf : F.Bounded) :
    rk ((s.prism A).send F) = F.mean := by
  simpa only [Lat.rank_zero, sub_zero] using ((s.prism A).sends_bounded hf).rk_sub

/-- Specialization of bounded scores respects external product. This gives
the flag product condition of P1 `amb:ambient`, from the star product axiom. -/
theorem flagProduct {F : Score A.Cut} {G : Score B.Cut}
    (hf : F.Bounded) (hg : G.Bounded) :
    ((s.prism A).send F).tensor ((s.prism B).send G) =
    (s.prism (A.tensor B)).send (F.tensor G) := by
  obtain ⟨a,ha,ra⟩ := hf.exists_inRange
  obtain ⟨b,hb,rb⟩ := hg.exists_inRange
  have h : (F.tensor G).InRange (-a + -b) (a+b) := ra.tensor _ rb
  apply eq_of_le_of_rk_ge
  · let w := 2 * (a+b)
    have wp : 0 ≤ w := by dsimp [w]; positivity
    have lub1 := ((s.prism A).sends_bounded hf).wide ra (by linarith)
      (show _ ≤ w by dsimp [w]; linarith)
    have lub2 := ((s.prism B).sends_bounded hg).wide rb (by linarith)
      (show _ ≤ w by dsimp [w]; linarith)
    refine similarity_le (Lat.tensor_similarity_left _) ((nonempty_Icc.mpr
      (by linarith)).image _) lub1 ?_
    rintro _ ⟨t,⟨-,ht⟩,rfl⟩
    refine similarity_le (Lat.tensor_similarity_right _) ((nonempty_Icc.mpr
      (by linarith)).image _) lub2 ?_
    rintro _ ⟨u,⟨-,hu⟩,rfl⟩
    dsimp only
    rw [strip_prism _ _ (sub_le_self _ wp), strip_prism _ _ (sub_le_self _ wp)]
    refine (s.strip_tensor_strip t u w A B (F.ge t) (G.ge u)).trans ?_
    rw [← strip_prism _ _ (sub_le_self _ wp)]
    have snd := (s.prism (A.tensor B)).sends_bounded h.bounded
    apply snd.strip_le_of_lower
    · exact (shift_mono le_rfl (show t+u-w ≤ -a + -b by dsimp [w]; linarith)).trans
        (snd.bounds h).1
    · rw [← Sb.rect_eq_tensor]
      exact IndepPair.rect_le_ge_tensor ..
  · rw [Lat.rank_tensor, rk_send _ _ hf, rk_send _ _ hg, rk_send _ _ h.bounded]
    rw [Score.tensor, IndepPair.mean_tensor _ hf.l2.l1 hg.l2.l1,
      Sb.rk_top, Sb.rk_top, add_comm, mul_comm F.mean]
    exact le_rfl

/-- Description of the `send` appearing above: it is the join of strip lattices
as in the manuscript (for finite flags, terms between scores do not add). -/
theorem flag_strips {F : Score A.Cut} {a b : ℝ}
    (hf : F.InRange a b) (hab : a ≤ b) :
    IsLUB ((fun t => s.strip a t A (F.ge t)) '' Icc a b) ((s.prism A).send F) := by
  have h := (s.prism A).sends_bounded hf.bounded
  have k := h a
  rw [sup_eq_left.mpr (h.bounds hf).1] at k
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    simpa only [s.strip_prism A ht.1] using k.1 (mem_range_self t)
  · intro z hz
    have le (t) (ht : t ∈ Icc a b) :
        (s.prism A).strip a t (F.ge t) ≤ z := by
      rw [s.strip_prism A ht.1]
      exact hz ⟨t,ht,rfl⟩
    have low := le a ⟨le_rfl,hab⟩
    rw [Prism.strip_le_case _ le_rfl] at low
    apply k.2
    rintro _ ⟨t,rfl⟩
    dsimp only
    rcases le_total t a with ht|ht
    · rw [Prism.strip_le_case _ ht]; exact low
    rcases le_or_gt t b with hu|hu
    · exact le t ⟨ht,hu⟩
    rw [hf.ge_eq_bot hu, Prism.strip_bot]
    exact low

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
