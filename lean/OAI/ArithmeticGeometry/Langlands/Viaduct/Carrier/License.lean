module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Tickets
import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.RoundPair

/-!
# Licensing a score
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open scoped Ac
open _root_.MeasureTheory

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} {X : W} {k : ℕ}
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
  (J : Joint H L Ω) {i : B.Emb H} (m : Measure Ω)

def table : CrossRead H L where
  spot x y := ∫ ω, rk (J.left ω x ⊓ J.right ω y) ∂m

lemma table_swap : (table J m).swap = table J.swap m := by
  unfold table CrossRead.swap Joint.swap
  simp only [inf_comm]

lemma common [IsProbabilityMeasure m] {j : B.Emb L} (h : J.Agree i j) (x : B.pred X) :
    (table J m).spot (i x) (j x) = rk x := by
  simp [table, h _ x, WireSys.Emb.rk_app]

variable [H.Complete]

lemma ticket_iff {f : Stair (H.pred X) k} :
    Ticket i f ↔ Thin i f.score (k/2) := by
  simp only [Ticket, Thin, Stair.test_eq, i.rk_app, sub_nonpos]

lemma Stows.ticket {f : Stair (H.pred X) k} {a r t} {F}
    (h : Stows a r f F t) (hF : Thin i F t) : Ticket i f :=
  fun x => h.nonpos (by rw [i.rk_app]; exact hF x)

lemma Stacks.sums [H.Independent] (h : Stacks i) : Sums i := by
  intro X Y F G t u hF hG hf hg x
  rw [← i.rk_app x]
  refine bill_tensor _ _ hF hG ?_
  intro n f g _ a b
  exact h n f g (a.ticket hf) (b.ticket hg) x

variable [L.Complete] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure m]

lemma stair_mean (f : Stair (H.pred X) k) (y : L.pred X) :
    ∑ j ∈ Finset.range k, (table J m).spot (f.rung (j+1)) y =
      ∫ ω, J.pair ω f.score (.ind y) ∂m := by
  simp only [table]
  rw [← integral_finsetSum]
  swap
  · intro j _
    simpa only [Joint.pair_ind_ind] using
      J.integrable_pair (μ := m) (Score.bounded_ind (f.rung (j+1))).l2 (Score.bounded_ind y).l2
  congr 1
  funext ω
  rw [Joint.pair, ← f.score_map, RankHom.mapScore_ind, Stair.pair_ind]
  rfl

lemma stows_mean {f : Stair (H.pred X) k} {a t} {F} (h : Stows a 1 f F t) (y : L.pred X) :
    a * ((∫ ω, J.pair ω F (.ind y) ∂m) - t * rk y) ≤
      (∫ ω, J.pair ω f.score (.ind y) ∂m) - (k / 2 : ℝ) * rk y + rk y := by
  have iF := J.integrable_pair (μ := m) h.bounded.l2 (Score.bounded_ind y).l2
  have if' := J.integrable_pair (μ := m) f.bounded.l2 (Score.bounded_ind y).l2
  suffices (∫ ω, a * (J.pair ω F (.ind y) - t * rk y) ∂m) ≤
      ∫ ω, J.pair ω f.score (.ind y) - (k / 2 : ℝ) * rk y + rk y ∂m by
    rw [integral_const_mul, integral_sub iF (integrable_const _),
        integral_add (if'.sub' (integrable_const _)) (integrable_const _),
        integral_sub if' (integrable_const _)] at this
    simpa using this
  apply integral_mono ((iF.sub (integrable_const _)).const_mul _)
    ((if'.sub (integrable_const _)).add (integrable_const _))
  intro ω
  simp only [Joint.pair, RankHom.mapScore_ind, ← f.score_map]
  simpa only [Stair.test_eq, (J.right ω).rk_app, one_mul] using!
    (h.map ((J.left ω).rankHom X)).lower (J.right ω y)

lemma admit_test : Admits i (table J m) ↔ J.Test i m := by
  constructor
  · intro q X F t hF hf y
    apply sandwich (z := rk y)
    intro a ha
    obtain ⟨k, f, h⟩ := (Stows.eventually_exists ha hF t).exists
    apply (stows_mean J m h y).trans
    rw [← stair_mean]
    exact add_le_of_nonpos_left (sub_nonpos.mpr (q f (h.ticket hf) y))
  · intro q X k f hf y
    rw [stair_mean]
    exact q f.bounded (ticket_iff.mp hf) y

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
