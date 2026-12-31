module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Cost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Broad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
Stock purchase, reflection and generic transfer to route sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

/-- Legitimate basket addition built from programs. -/
structure Prepared (w : A.World) (S : A.Basket) : Prop where
  legal : ∀ᶠ n in A.U, (w.k n).Legal (S n)
  program : ∀ᶠ n in A.U, ∀ i, Program (A.scene n i) (w.k n) (S n)

lemma Afford.mono (h : w.Afford S a) (k : a ≤ b) : w.Afford S b :=
  fun _ hz => h _ (k.trans_lt hz)

lemma Afford.extend (h : u.Afford S a) (k : u ≤ v) : v.Afford S a := by
  intro z hz
  filter_upwards [h z hz, sub k, v.good] with _ h hs hg i
  exact (h i).extend hs hg

lemma Afford.reflect (k : u.Cost v a) (hp : u.Prepared S)
    (h : v.Afford S b) :
    u.Afford S (a+b) := by
  intro z hz
  obtain ⟨c, ha, hc⟩ := exists_between (show a < z-b by linarith)
  filter_upwards [k _ ha, u.safe, hp.legal, hp.program, h (z-c) (by linarith)]
    with _ k hB hl hp h i
  obtain ⟨_, k⟩ := k
  exact (Buy.reflect (k i) hB (hp i) hl (h i)).mono (by linarith)

lemma Afford.buy (h : w.Afford S a) :
    ∃ v, w.Cost v a ∧ ∀ᶠ n in A.U, S n ⊆ (v.k n).stock := by
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
  let v : A.World :=
    { k n := (w.k n).add (S n)
      good := (h _ (lt_add_one a)).mono fun n h => Band.target (h (r n))
      safe := w.safe }
  refine ⟨v, fun z hz => ?_, .of_forall fun _ => Set.subset_union_right⟩
  filter_upwards [h z hz] with _ h
  exact ⟨0, by rw [zero_add]; exact h⟩

lemma affording {P : A.World → Prop} (hp : w.Prepared S)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v, w.Cost v ε ∧ P v)
    (k : ∀ v, w ≤ v → P v → v.Has S) :
    w.Has S := by
  intro z hz
  obtain ⟨v, hv, f⟩ := h _ (half_pos hz)
  exact Afford.reflect hv hp (k v hv.le f) z (by linarith)

lemma Afford.of_free (h : v.Afford S a) (hp : u.Prepared S) (hu : u.Free v) :
    u.Afford S a :=
  (h.reflect hu hp).mono (by simp)

lemma Has.future (h : w.Has S) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Has S := by
  refine future_iff.mpr fun u hu => ?_
  obtain ⟨v, hv, k⟩ := (Afford.extend h hu.le).buy
  exact ⟨v, hv, fun z hz r =>
    Vertical.World.Afford.extend (Vertical.World.Afford.of_stock k) (via_le hz.le r)⟩

lemma afford_of_via [Process] [Helpers] (hp : w.Prepared S)
    (h : ∀ r, (w.via r).Afford S a) : w.Afford S a := by
  intro z hz
  apply Family.uniform
  intro r
  filter_upwards [h r z hz, hp.program] with _ h hp
  exact Buy.of_charge h (hp _)

lemma diag_afford_of_gt {u : ℕ → A.World} {S : ℕ → A.Basket}
    (h : ∀ c, a < c → ∀ᶠ i in atTop, (u i).Afford (S i) c) :
    ∀ᶠ g in A.diagonal, (diag g u).Afford (splice g S) a := by
  refine Vertical.World.eventually_gt
    (fun _ _ _ k h => h.mono fun _ h i => (h i).mono k) ?_
  intro z hz
  obtain ⟨c, ha, hc⟩ := exists_between hz
  filter_upwards [diag_k u, eventually_slow ((h _ ha).mono fun _ h => h _ hc)]
    with _ hu h
  rw [hu]; exact h

lemma diag_has {u : ℕ → A.World} {S : ℕ → A.Basket}
    (h : ∀ᶠ i in atTop, (u i).Has (S i)) :
    ∀ᶠ g in A.diagonal, (diag g u).Has (splice g S) :=
  diag_afford_of_gt fun _ k => h.mono fun _ h => Afford.mono h k.le

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
