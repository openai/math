module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Solo

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open Flow (Test)
open Filter
open scoped Topology

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B D : Type}

open Wind
variable {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι} {f : α → A} {g : α → B}
variable {b : Booth C α} {u v w : Config S K α} {c d : ℝ}

/-- Recovering an auxiliary test from the background. If charging c,
may use the entire test arbitrarily often in subsequent steps. -/
structure Offer (b : Booth C α) (u v : Config S K α) (c : ℝ) : Prop where
  good : v.Good
  le {z} : (u + z).Good → b.q (u + z + v) ≤ b.q (u + z) + c

namespace Offer

lemma weaken (h : Offer b u v c) (le : c ≤ d) : Offer b u v d :=
  ⟨h.good, fun {_} hz => (h.le hz).trans (by gcongr)⟩

lemma zero : Offer b u 0 0 := ⟨good_zero, by simp⟩

lemma shift (h : Offer b u v c) : Offer b (u+w) v c :=
  ⟨h.good, fun {_} hz => by rw [add_assoc u w] at hz ⊢; exact h.le hz⟩

lemma step (h : Offer b u v c) (g : Offer b (u+v) w d) : Offer b u (v+w) (c+d) := by
  refine ⟨h.good.add g.good, fun {_} hz => ?_⟩
  have hzv := hz.add h.good
  rw [add_right_comm] at hzv
  have t := g.le hzv
  rw [add_right_comm u v] at t
  rw [← add_assoc, ← add_assoc]
  exact t.trans (by gcongr; exact h.le hz)

lemma add (h : Offer b u v c) (g : Offer b u w d) : Offer b u (v+w) (c+d) :=
  h.step g.shift

lemma then_offer (h : Offer b u v c) (g : Offer b (u+v) w d) : Offer b u w (c+d) := by
  refine ⟨g.good, fun {_} hz => le_trans ?_ ((h.step g).le hz)⟩
  rw [add_comm v w, ← add_assoc]
  exact b.mono (hz.add g.good) h.good

lemma sum {i : Type*} (s : Finset i) (v : i → Config S K α) (c : i → ℝ)
    (h : ∀ j ∈ s, Offer b u (v j) (c j)) : Offer b u (∑ j ∈ s, v j) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | insert j s js ih =>
    rw [Finset.sum_insert js,Finset.sum_insert js]
    exact (h j (Finset.mem_insert_self ..)).add (ih (fun _ m => h _ (Finset.mem_insert_of_mem m)))

lemma cost (h : Offer b u v c) (hu : u.Good) : b.q (u+v) ≤ b.q u + c := by
  simpa using h.le (z := 0) (by simpa)

lemma of_le_all (h : ∀ d > c, Offer b u v d) : Offer b u v c := by
  refine ⟨(h _ (lt_add_of_pos_right _ one_pos)).good, fun {_} hz =>
    sub_le_iff_le_add'.mp (le_of_forall_gt_imp_ge_of_dense (fun d hd =>
      sub_le_iff_le_add'.mpr ((h d hd).le hz)))⟩

lemma read {p : S.Site} (h : u.Holds p f) : Offer b u (record p f) 0 :=
  ⟨good_record, fun {_} hz => by rw [b.free hz (.inl h.add),add_zero]⟩

lemma base : Offer b u (tap a f 0) 0 :=
  ⟨good_record, fun {_} hz => by
    rw [tap, b.free hz (.inr (by simp [here])),add_zero]⟩

lemma fetch {p : S.Site} (h : Offer b u v c) (j : v.Holds p f) :
    Offer b u (record p f) c :=
  (h.then_offer (read j.add_left)).weaken (by simp)

lemma by_eq {p : S.Site} (h : Offer b u (record p f) c)
    (j : ∀ x y, f x = f y → g x = g y) : Offer b u (record p g) c :=
  h.fetch fun x y k => j x y (holds_record k)

lemma fetch₂ {p : S.Site} (h : Offer b u (record p f) c)
    (j : Offer b u (record p g) d) {k : α → D}
    (r : ∀ x y, f x = f y → g x = g y → k x = k y) :
    Offer b u (record p k) (c+d) :=
  (h.add j).fetch fun x y s => r x y (holds_record.add s) (holds_record.add_left s)

lemma copy (h : Offer b u (tap a f p) c) (q) :
    Offer b u (tap a f q) (c + solo b.x a f (q-p)) := by
  refine ⟨good_record, fun {_} hz => ?_⟩
  have k := b.recede a f hz p (q-p)
  rw [add_sub_cancel] at k
  rw [← add_assoc]
  exact k.trans (by gcongr; exact h.le hz)

end Offer

abbrev Knows (b : Booth C α) (u : Config S K α) (a : Chart S ι) (f : α → A) (p : Face ι) :=
  Offer b u (tap a f p) 0

end OAI.NumberTheory.EllipticRank.ANG
