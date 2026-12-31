module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Caps
public import OAI.NumberTheory.Langlands.BlochKato.Price.Product
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Coordinates
import OAI.NumberTheory.Langlands.BlochKato.Price.SoftTags

/-!
# Upper bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}
variable {s s' : Set I}

/-- The powered ink tuple is a pullback of the deck, times a common
factor (for zero-padding). -/
lemma power_deck (C : Pre (o k) k s) [Finite s] (n) (f : ℕ → ℕ) :
    ∃ (g : ℕ → Jobs n) (a : C.Doc ℕ), ∀ P : Pencil k I,
      C.note (fun j => C.ink (P.power n) (f j)) =
        a * pullback C g (deck C P n) := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ _ => 0, C.note (fun j => C.ink .one (f j)), ?_⟩
    simp [Pencil.power, deck]
  | succ n ih =>
    let l j := (f j).unpair.1
    let r j := (f j).unpair.2
    obtain ⟨g, a, h⟩ := ih l
    refine ⟨fun j => Fin.cons (r j) (g j), a, fun P => ?_⟩
    have e := C.note_ink_mul (P.power n) P l r
    simp only [l, r, Nat.pair_unpair] at e
    rw [Pencil.power, e, h P, mul_assoc, mul_comm (pullback C g _)]
    have z : C.ink P = col C P := funext (C.ink_eq P)
    unfold deck
    rw [Fin.prod_univ_succ]
    simp [z, pullback_note, r]

lemma power_deal (C : Pre (o k) k s) [Finite s] (t : Test k I) (n x y)
    (h : Match C t n (C.bill x) (C.bill y)) :
    C.Deal (t.Q.power n) x (t.P.power n) y := by
  obtain ⟨g, a, eq⟩ := power_deck C n (fun j => j)
  have e := pullback_mono g h
  rw [map_mul, map_mul, pullback_fan, pullback_fan, fan_bill, fan_bill] at e
  rw [C.deal_iff, C.note_column, C.note_column, eq, eq, mul_assoc, mul_assoc]
  exact mul_le_mul_right e a

omit [IsUltrametricDist k] in
lemma include_on {t : Test k I} (ht : t.On s) (i : s ⊆ s') : t.On s' :=
  ⟨fun _ hm _ hx => i (ht.1 _ hm hx), fun _ hm _ hx => i (ht.2 _ hm hx)⟩

lemma honors {C : Room k s} {D : Room k s'} (h : C.Pass D) : C.Honors D := by
  intro t ht x y d
  obtain ⟨u, v, x', y', d'⟩ := h.deals _ _ ht.2 ht.1 x y d
  rw [← x', ← y']
  exact D.deal_profile (include_on ht h.incl) d'

lemma hom_honors {C : Room k s} {D : Room k s'} (h : C.Hom D) : C.Honors D :=
  honors h.pass

variable {C : Room k (p : Set I)} {D : Room k s} {t : Test k I}

lemma spend_floor (W : Wallet C.toPre) (ht : t.On p)
    (i : (p : Set I) ⊆ s) (h : C.Honors D) :
    Floor C W t (D.profile t) := by
  intro n x y _ _ m
  obtain ⟨x, rfl⟩ := C.toPre.bill_surjective x
  obtain ⟨y, rfl⟩ := C.toPre.bill_surjective y
  unfold value
  rw [← D.profile_power (include_on ht i), Charge.ofBill_bill, Charge.ofBill_bill]
  exact h _ (ht.power n) _ _ (power_deal C.toPre t n x y m)

/-! ### One-copy coordinate selector, including width-zero sharpness -/

abbrev Slots (t : Test k I) (u : Mark I → Coeff k →ₗ[k] k) :=
  Coordinates t.Q.support t.Q u

lemma slots (t : Test k I) : ∃ u, Slots t u := by
  refine coordinates ?_ _ _
  intro x ne
  obtain ⟨i, h⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h; exact ne (Finsupp.ext h)
  exact ⟨Finsupp.lapply i, h⟩

def slotFee (t : Test k I) (u : Mark I → Coeff k →ₗ[k] k) (w : ℝ) :=
  softs w (fun a : t.rect => ‖u a.val.2 (t.P a.val.1)‖)

namespace Slots

variable {u : Mark I → Coeff k →ₗ[k] k} (slots : Slots t u)
include slots

omit [IsUltrametricDist k] in
lemma expands : t.Expands (fun i => u i.2 (t.P i.1)) := by
  let A := ∑ j ∈ t.Q.support, (u j).smulRight (t.Q j)
  have h : t.Q.space ≤ LinearMap.eqLocus A .id := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    change A (t.Q m) = _
    by_cases z : t.Q m = 0
    · simp [z]
    simpa [A] using slots.expand m (Finsupp.mem_support_iff.mpr z)
  intro i _
  have e : A (t.P i) = t.P i := h (t.spans (t.P.mem_space i))
  simpa [A] using e.symm

lemma cash (C : Room k (p : Set I)) (W : Wallet C.toPre)
    (hp : p.Nonempty) (ht : t.On p) :
    slotFee t u (C.width p) ∈ spend C W t 1 := by
  obtain ⟨n, inj⟩ := index_exists t.rect
  have d := slots.expands.selector C.toPre (p := p) subset_rfl ht n inj
  refine ⟨_, _, ?_, ?_, (match_bill _ _ _ _ _).mpr ((delivery_one _ _ _ _).mpr d), ?_, ?_⟩
  · rw [Pre.diag, C.toPre.bill_sum_tag (p := p) rfl _ n inj]
    exact W.sum (fun _ => W.coin _) _
  · rw [Pre.bill_u]; exact W.one
  · simp [value]
  rw [Pre.bill_u, map_one, div_one]
  unfold value
  rw [Charge.ofBill_bill]
  change _ = C.h _
  rw [Pre.diag, C.h_sum_tag_on (p := p) ⟨hp, subset_rfl⟩ _ n inj _
    (fun _ _ => C.toPre.lives_full _)]
  simp [slotFee, C.h_smul]

lemma upper (a : Active s p) (ht : t.On p) :
    D.profile t ≤ slotFee t u (D.width p) := by
  let f := D.restrictHom a.2
  rw [f.width (p := p) subset_rfl]
  have h := spend_floor (Wallet.all _) ht a.2 (hom_honors f)
  simpa using (floor_iff _).mp h 1 one_pos _ (slots.cash _ _ a.1 ht)

lemma zero_slot (hp : p.Nonempty) (w : C.width p = 0) (ht : t.On p)
    (i j) (hj : j ∈ t.Q.support) :
    ‖u j (t.P i)‖ ≤ C.profile t := by
  let z n := u j (.single n 1) • C.u
  have cost (x : Coeff k) : C.h (plug z x) = ‖u j x‖ := by
    have e : plug z = (u j).smulRight C.u := by
      ext n
      simp [plug, z]
    simp [e, C.h_smul]
  have q : C.h (C.toPre.eval t.Q z) ≤ 1 := by
    rw [C.toPre.eval_eq]
    refine (C.h_sum_le_softs_on (p := p) ⟨hp, subset_rfl⟩ _ _
      (fun _ _ => C.toPre.lives_full _)).trans ?_
    rw [w, softs_zero_le zero_le_one]
    intro l
    rw [C.h_bill_eq (C.toPre.bill_label _ _), cost]
    exact slots.bounded _ hj _ l.property
  rw [← cost]
  exact (C.eval_entry_le ht.1 i z).trans
    ((C.eval_le_profile ht z).trans (mul_le_of_le_one_right (C.profile_nn _) q))

/-- Width-zero profile formula with coordinate functionals. -/
lemma zero (a : Active s p) (w : D.width p = 0) (ht : t.On p) :
    D.profile t = slotFee t u 0 := by
  refine (w ▸ slots.upper a ht : D.profile t ≤ slotFee t u 0).antisymm ?_
  let f := D.restrictHom a.2
  rw [slotFee, softs_zero_le (D.profile_nn _)]
  intro i
  exact (slots.zero_slot a.1 ((f.width (p := p) subset_rfl).symm.trans w) ht
    _ _ (Finset.mem_product.mp i.property).2).trans (f.pass.dominates t)

end Slots

lemma zero_same {E : Room k s'}
    (a : Active s p) (a' : Active s' p) (w : D.width p = 0) (w' : E.width p = 0)
    (ht : t.On p) : D.profile t = E.profile t := by
  obtain ⟨u, sl⟩ := slots t
  rw [sl.zero a w ht, sl.zero a' w' ht]

variable (C) (W : Wallet C.toPre)

lemma open_counter (hp : p.Nonempty) (ht : t.On p) : OpenCounter C W t := by
  obtain ⟨u, sl⟩ := slots t
  exact ⟨_, sl.cash C W hp ht⟩

lemma rates (hp : p.Nonempty) (ht : t.On p) (pos : t.P ≠ 0) :
    Rates (spend C W t) (C.width p) := by
  apply (open_counter C W hp ht).rates (C.profile_pos ht pos)
    (spend_floor W ht subset_rfl (honors (.refl C)))
  intro w
  obtain ⟨u, sl⟩ := slots t
  rw [sl.zero ⟨hp, subset_rfl⟩ w ht, ← w]
  exact sl.cash C W hp ht

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
