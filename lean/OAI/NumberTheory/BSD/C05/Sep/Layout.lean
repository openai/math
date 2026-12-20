module
public import OAI.NumberTheory.BSD.C05.Sep.Packing
public import OAI.NumberTheory.BSD.C05.Sep.Strata
public import OAI.NumberTheory.BSD.C05.Sep.Bits
public import OAI.NumberTheory.BSD.C02.Slot

/-!
# Register layout

Besides position, sector and sample sizes, code alphabet and routing,
this file constructs the family of masks for the third matrix test:
parity of selected bits of the label recording the code symbols on
sampled positions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Sep

open ShaFiniteness.Stage.Obj (Bits)
open C02 (Slot)
open Fintype (card)
open scoped Classical

abbrev Digit (m : ℕ) := Fin (8 * m)

lemma card_alphabet (m : ℕ) : card (Bits (Digit m)) = 2 ^ (8*m) := by
  simp [Bits, Digit]

structure Layout (n h : ℕ) where
  m : ℕ
  meq : m = n / 4096
  hmin : 10 ≤ h
  hle : h ≤ m
  D : Slot
  P : Slot
  G : Slot
  H : Slot
  strata : G × H ≃ P
  card_H : card H = h
  card_D : card D = 2 ^ (m * card P)
  route : Routing D P (Bits (Digit m))

namespace Layout

variable {n h : ℕ}

theorem exists_large (hmin : 10 ≤ h) (hn : h ≤ n / 4096) (minRows : ℕ) :
    ∃ ℓ : Layout n h, minRows ≤ card ℓ.D := by
  let m := n / 4096
  let q := Bits (Digit m)
  have mp : 1 ≤ m := by omega
  let : NeZero h := ⟨by omega⟩
  let G := Fin (minRows + 1) × q
  let P := G × Fin h
  let r := card P
  let D := Bits (Fin (m * r))
  have d : card D = 2 ^ (m * card P) := by simp [D, Bits, r]
  let e : P ≃ (Fin (minRows + 1) × Fin h) × q :=
    ((Equiv.prodAssoc ..).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))).trans
      (Equiv.prodAssoc ..).symm
  obtain ⟨route⟩ := exists_routing mp d (card_alphabet m) e
  refine ⟨{
    m := m
    meq := rfl
    hmin := hmin
    hle := hn
    D := .of D
    P := .of P
    G := .of G
    H := .of (Fin h)
    strata := Equiv.refl _
    card_H := Fintype.card_fin _
    card_D := d
    route := route
  }, ?_⟩
  calc
    _ ≤ card P := by
      simp only [P, G, Fintype.card_prod, Fintype.card_fin, mul_assoc]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _
        (Nat.mul_pos Fintype.card_pos (by omega)))
    _ ≤ m * card P := Nat.le_mul_of_pos_left _ mp
    _ ≤ _ := d.symm ▸ Nat.lt_two_pow_self.le

variable (ℓ : Layout n h)
include ℓ

lemma m_min : 10 ≤ ℓ.m := ℓ.hmin.trans ℓ.hle

lemma n_pos : 0 < n := by have := ℓ.m_min; have := ℓ.meq; omega

lemma rows_pos : 0 < ℓ.m * card ℓ.P :=
  Nat.mul_pos (lt_of_lt_of_le (by decide) ℓ.m_min) Fintype.card_pos

lemma scale_le : n ≤ 8192 * ℓ.m := by
  have := ℓ.m_min
  have := ℓ.meq
  omega

lemma scatter_le : 4 * (16 * ℓ.m + 5) ≤ n := by
  have := ℓ.m_min
  have := ℓ.meq
  omega

lemma large : 2 ≤ card ℓ.D := by
  rw [ℓ.card_D]
  exact le_self_pow₀ (by decide) ℓ.rows_pos.ne'

lemma power : ∃ a : ℕ, card ℓ.D = 2 ^ a := ⟨_, ℓ.card_D⟩

lemma card_P : card ℓ.P = card ℓ.G * h := by
  rw [← Fintype.card_congr ℓ.strata, Fintype.card_prod, ℓ.card_H]

lemma register_size :
    card (Bits (ℓ.P ⊕ ℓ.P)) = 2 ^ (2 * card ℓ.P) := by
  simp [Bits, two_mul]

lemma register_fits :
    card (Bits (ℓ.P ⊕ ℓ.P)) ≤ card ℓ.D := by
  rw [ℓ.register_size, ℓ.card_D]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (le_trans (by decide) ℓ.m_min))

abbrev Sample := ℓ.G → ℓ.H
abbrev Cell := ℓ.G × Digit ℓ.m
abbrev Label := Bits ℓ.Cell
abbrev Pane := ℓ.Sample × ℓ.Label

lemma pane_size :
    card ℓ.Pane ≤ 2 ^ (9 * ℓ.m * card ℓ.G) := by
  have labels : card ℓ.Label = 2 ^ (card ℓ.G * (8 * ℓ.m)) := by
    simp [Label, Cell, Digit, Bits]
  calc
    _ = h ^ card ℓ.G * card ℓ.Label := by simp [Pane, Sample, ℓ.card_H]
    _ ≤ (2 ^ ℓ.m) ^ card ℓ.G * card ℓ.Label :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (ℓ.hle.trans Nat.lt_two_pow_self.le) _)
    _ = _ := by
      rw [labels, ← pow_mul, ← pow_add]
      congr 1; ring

lemma pane_fits : card ℓ.Pane ≤ card ℓ.D := by
  rw [ℓ.card_D, ℓ.card_P]
  refine ℓ.pane_size.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_assoc, ← mul_assoc ℓ.m, mul_comm _ h]
  exact Nat.mul_le_mul_right _ (le_trans (by decide) ℓ.hmin)

def label (ω : ℓ.Sample) (s : ℓ.D) : ℓ.Label :=
  fun c => ℓ.route.symbol s (Strata.pick ℓ.strata ω c.1) c.2

/-- Every exchange event for a sampled position factors through the label. -/
lemma read (ω : ℓ.Sample) {i : ℓ.P} (hi : i ∈ Strata.sample ℓ.strata ω) :
    ∃ f : ℓ.Label → ℓ.P, ∀ s, f (ℓ.label ω s) = ℓ.route.σ s i := by
  obtain ⟨g, rfl⟩ := (Strata.mem_sample ..).mp hi
  exact ⟨fun v => ℓ.route.decode (ℓ.strata (g, ω g)) (fun d => v (g,d)),
    fun s => ℓ.route.read s _⟩

def mask (ω : ℓ.Sample) (a : ℓ.Label) : Set ℓ.D :=
  {s | (∑ c, a c * ℓ.label ω s c) = 1}

open scoped symmDiff

lemma mask_symmetry (ω : ℓ.Sample) (a : ℓ.Label) :
    ∃ e : Equiv.Perm ℓ.Label, ∀ b, ℓ.mask ω (e b) = ℓ.mask ω a ∆ ℓ.mask ω b := by
  have xor (x y : ZMod 2) : x + y = 1 ↔ x = 1 ∧ y ≠ 1 ∨ y = 1 ∧ x ≠ 1 := by
    revert x y; decide
  refine ⟨Equiv.addLeft a, fun b => ?_⟩
  ext
  simp only [Equiv.coe_addLeft, mask, Set.mem_ofPred_eq, Set.mem_symmDiff,
    Pi.add_apply, add_mul, Finset.sum_add_distrib, xor]

lemma mask_separates (ω : ℓ.Sample) (s t : ℓ.D)
    (h : ∀ a, s ∈ ℓ.mask ω a ↔ t ∈ ℓ.mask ω a) :
    ℓ.label ω s = ℓ.label ω t := by
  have bit (x y : ZMod 2) : (x = 1 ↔ y = 1) → x = y := by
    revert x y; decide
  funext c
  apply bit
  simpa [mask] using h (fun d => if d = c then 1 else 0)

end Layout
end OAI.NumberTheory.BSD.Sep
