module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story

/-!
# Story word counts and slot fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison


open Meters Filter
open Real (log)

/-- Bounded above by a quadratic. -/
def Growth (l : Filter ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ s in l, f s ≤ C * scale s ^ 2

namespace Growth

variable {l : Filter ℕ} {f g : ℕ → ℝ}

theorem mono (h : Growth l f) (g : ℕ → ℝ) (hle : ∀ᶠ s in l, g s ≤ f s) : Growth l g := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, (hle.and hC).mono fun _ hs => hs.1.trans hs.2⟩

theorem congr (h : Growth l f) (he : ∀ s, g s = f s) : Growth l g :=
  h.mono g (.of_forall fun _ => (he _).le)

theorem add (h : Growth l f) (k : Growth l g) : Growth l (fun s => f s + g s) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := k
  refine ⟨C+D, ?_⟩
  filter_upwards [hC, hD] with s hc hd
  rw [add_mul]
  exact add_le_add hc hd

theorem finsum {ι : Type} [Finite ι] {f : ι → ℕ → ℝ} (h : ∀ i, Growth l (f i)) :
    Growth l (fun s => ∑ᶠ i, f i s) := by
  choose C hC using h
  refine ⟨∑ᶠ i, C i, ?_⟩
  filter_upwards [eventually_all.mpr hC] with s hc
  rw [finsum_mul]
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun _ _ => hc _

theorem of_tendsto {x : ℝ}
    (h : Tendsto (fun s => f s / (2 * scale s ^ 2)) l (nhds x)) : Growth l f := by
  refine ⟨(x+1)*2, ?_⟩
  filter_upwards [h.eventually_le_const (lt_add_one x)] with s hs
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos two_pos (sq_pos_of_pos (scale_pos _)))).mp hs

theorem copies {p : Story.Copies} {w : ℝ} (h : p.Rate l w) (c : ℝ) :
    Growth l (fun s => Nat.card (p.index s) * c) := by
  apply of_tendsto (x := w * c)
  exact (h.mul_const c).congr fun _ => div_mul_eq_mul_div ..

end Growth

variable {x : Story} {s : ℕ}

def bySlot {T : Type} (p : x.P → T) (q : ∀ i : x.O, Fin (x.box i).J → T) (r : x.H → T) :
    x.Slot s → T
  | .inl i => p i.1
  | .inr (.inl i) => q i.1 i.2.1
  | .inr (.inr i) => r i

lemma sum_slot {T : Type} [AddCommMonoid T] (f : x.Slot s → T) :
    (∑ᶠ i, f i) = (∑ᶠ i, ∑ᶠ k, f (.inl ⟨i, k⟩)) +
      (∑ᶠ i, ∑ᶠ j, ∑ᶠ k, f (.inr (.inl ⟨i, j, k⟩))) + ∑ᶠ i, f (.inr (.inr i)) := by
  let := Fintype.ofFinite x.P
  let := Fintype.ofFinite x.O
  let := Fintype.ofFinite x.H
  let := fun c : Story.Copies => Fintype.ofFinite (c.index s)
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_sigma, add_assoc]

lemma sum_bySlot (p : x.P → ℝ) (q : ∀ i : x.O, Fin (x.box i).J → ℝ) (r : x.H → ℝ) :
    (∑ᶠ i : x.Slot s, bySlot p q r i) =
      (∑ᶠ i, Nat.card ((x.phys i).copies.index s) * p i) +
      (∑ᶠ i, ∑ᶠ j, Nat.card (((x.box i).copies j).index s) * q i j) +
      ∑ᶠ i, r i := by
  have cs (ι : Type) [Finite ι] (c : ℝ) : (∑ᶠ _ : ι, c) = Nat.card ι * c := by
    let := Fintype.ofFinite ι
    simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  rw [sum_slot]
  simp only [bySlot, cs]

variable {S : Story.Schedule} {E : Finset Nat.Primes} {l : Filter ℕ} {e : ℝ}

lemma slot_growth (h : x.Valid S E l e)
    (p : x.P → ℝ) (q : ∀ i : x.O, Fin (x.box i).J → ℝ)
    (r : x.H → ℕ → ℝ) (hr : ∀ i, Growth l (r i)) :
    Growth l (fun s => ∑ᶠ i : x.Slot s, bySlot p q (fun i => r i s) i) := by
  simp_rw [sum_bySlot]
  exact .add (.add
    (.finsum fun i => .copies (h.phys i).rate _)
    (.finsum fun i => .finsum fun j => .copies ((h.box i).rate j) _))
    (.finsum hr)

lemma log_card_word (x : Story) (s : ℕ) :
    log (Nat.card (x.Word s)) = ∑ᶠ i : x.Slot s, log (Nat.card (x.lab i)) := by

  let := Fintype.ofFinite (x.Slot s)
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod, finsum_eq_sum_of_fintype]
  exact fun i _ => Nat.cast_ne_zero.mpr (Nat.card_pos (α := x.lab i)).ne'

lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story.Valid.growth (h : x.Valid S E l e) :
    ∃ C : ℝ, ∀ᶠ s in l, log (Nat.card (x.Word s)) ≤ C * scale s ^ 2 := by
  change Growth l _
  apply (slot_growth h
    (fun i => log (Nat.card (x.phys i).r.lab))
    (fun i _ => log (Nat.card (x.box i).c.lab))
    _ (fun i => (h.heat i).growth)).congr
  intro s
  rw [log_card_word]
  exact finsum_congr (by rintro (i | (i | i)) <;> rfl)

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
