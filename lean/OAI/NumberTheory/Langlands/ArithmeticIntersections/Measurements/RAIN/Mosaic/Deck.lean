module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Available

/-!
# Mosaic: many trays at once

Paid stamps may be combined, and we also need to pay an explicit price
for restoring the scores after combining a finite family.
`attach` pairs all trays with an existing stamp; its layout is chosen for
application after bus interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic

open OC Oscillator Literal

set_option autoImplicit false

open Vertical

variable {p : ℕ} [Fact p.Prime] {N L J : Type} {s : Scale}

def stack [Fintype J] (A : J → Tray s p L) (x : J → Book N) : Stamp s p N L :=
  ⟨Tags.pi fun j => ((A j).stamp (x j)).tag,
   fun l u i => ∏ j, (A j).val (u j) l i,
   .nil⟩

variable [Fintype J]

lemma stack_empty [IsEmpty J] (A : J → Tray s p L) (x : J → Book N) :
    (stack A x).Same .one := by
  let e : ((j : J) → (A j).I) ≃ Unit := .ofUnique _ _
  refine ⟨.refl _, e, fun _ _ _ =>
      ⟨fun _ => trivial, fun _ j => isEmptyElim j⟩,
    fun u => ?_, fun l u => ?_⟩
  · change ∑ᶠ j, (A j).score (u j) = 0
    simp [finsum_eq_sum_of_fintype]
  · funext i
    change ∏ j, (A j).val (u j) l i = 1
    simp

lemma stack_split [DecidableEq J] (j : J) (A : J → Tray s p L) (x : J → Book N) :
    (stack A x).Same
      (((A j).stamp (x j)).pair (stack (fun k : {k // k ≠ j} => A k.1) (fun k => x k.1))) := by
  let e := Equiv.piSplitAt j (fun k => (A k).I)
  refine ⟨.refl _, e, fun _ _ _ => ⟨fun h => ⟨h j, fun k => h k⟩, ?_⟩,
    fun u => ?_, fun l u => ?_⟩
  · intro h k
    by_cases hk : k = j
    · subst k; exact h.1
    · exact h.2 ⟨k, hk⟩
  · change ∑ᶠ k, (A k).score (u k) = (A j).score (u j) +
      ∑ᶠ k : {k // k ≠ j}, (A k).score (u k)
    simp only [finsum_eq_sum_of_fintype]
    rw [Fintype.sum_eq_add_sum_compl j, Finset.sum_subtype (p := (· ≠ j)) _ (by simp)]
  · funext i
    change ∏ k, (A k).val (u k) l i = _
    rw [Fintype.prod_eq_mul_prod_compl j, Finset.prod_subtype (p := (· ≠ j)) _ (by simp)]
    rfl

def attach (T : Stamp s p N L) (A : J → Tray s p L) (x : J → Book N) :
    Stamp s p N L where
  tag := T.tag ⊗ₜₛ (stack A x).tag
  rack := T.rack
  val l u i := T.val l u.1 i * (stack A x).val l u.2 i

variable [Finite L] [Process] [Helpers]
    {c : LocalScene p N} {K : Kit c.s p N L} {P : Probe c.D.data L}

private lemma replace {T U : Stamp c.s p N L} (he : T.Same U) (h : Paid c P K U) :
    Paid c P K T :=
  h.thin (he.legal_le h.legal) he.symm.thin

lemma stack_paid (hK : K.Good) {A : J → Tray c.s p L} {x : J → Book N}
    (h : ∀ j, Paid c P K ((A j).stamp (x j))) :
    Paid c P K (stack A x) := by
  classical
  induction he : Fintype.card J using Nat.strong_induction_on generalizing J with
  | h n ih =>
    rcases isEmpty_or_nonempty J with _ | ⟨⟨j⟩⟩
    · exact replace (stack_empty A x) (.one hK)
    · have hn : Fintype.card {k // k ≠ j} < n := by
        rw [← he]
        exact Fintype.card_subtype_lt (x := j) (fun u => u rfl)
      exact replace (stack_split j A x) ((h j).pair (ih _ hn (fun k => h k) rfl))

/-- Restore a per-tray discount on consuming paid trays. -/
theorem attach_bill (hK : K.Good) {T : Stamp c.s p N L} (ht : T.Legal K.osc)
    (A : J → Tray c.s p L) (x : J → Book N) (r : ℝ)
    (h : ∀ j, ReadyTray c 1 K (x j) ((A j).shift (-r))) :
    (attach T A x).Legal K.osc ∧
      bill c K (attach T A x) ≤ (bill c K T).shift ↑((Fintype.card J : ℝ) * r) := by
  let B j := (A j).shift (-r)
  have hp : Paid c 1 K (stack B x) := stack_paid hK fun j => (h j).paid
  have hl : (attach T A x).Legal K.osc :=
    ⟨ht.1, fun l u => (ht.2 l u.1).mul (hp.legal.2 l u.2)⟩
  have le : bill c K ((stack B x).pair T) ≤ bill c K T := by
    simpa only [total, one_mul] using hp.le ht
  refine ⟨hl, (bill_thin hK (hp.legal.pair ht) hl ?_).trans (Probe.shift_mono le le_rfl)⟩
  refine .equiv (.refl _) (.prodComm ..) (fun _ _ _ he => ⟨he.2, he.1⟩)
    ?_ (fun _ _ => .of_forall fun _ => mul_comm ..)
  rintro ⟨u, v⟩
  change T.tag.score v + (∑ᶠ j, (A j).score (u j)) ≤
    ((∑ᶠ j, ((A j).score (u j) + -r)) + T.tag.score v) + _
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic
