module

public import OAI.Geometry.Langlands.EF.Currency.Provision
public import OAI.Geometry.Langlands.EF.Currency.Settlement
public import OAI.Geometry.Langlands.EF.CurrencyAPI
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
Tuning the API constants.

Base bins and events finite for fixed catalog, so can fix injection tags.
There is also a fixed T bounding wire widths linearly. Choose the API's
height constant to cover the resulting gate heights plus term counts,
and to cover the singleton budget.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template Spokes Filter

variable {k Z : ℕ} {p : Plan k Z} {c : Catalog p}

structure Tuning (c : Catalog p) where
  T : ℕ
  base (b : c.Base) (n) : total (scale n b.widths) ≤ T*n
  event (h) (e : Event c h) (n) : total (e.size n) ≤ T*n
  B : ℕ
  tag : c.Base ↪ BitVec B
  code (h) : Event c h ↪ BitVec B
  M : ℕ
  height : 5 + T ≤ M
  cover : p.bill 1 ≤ M/2

private lemma bounds {I R : Type} [Finite I] [Finite R] (f : I → ℕ) (g : R → ℕ) :
    ∃ b, (∀ i, f i ≤ b) ∧ (∀ i, g i ≤ b) := by
  obtain ⟨b,h⟩ := (Set.finite_range (Sum.elim f g)).bddAbove
  exact ⟨b, fun i => h ⟨.inl i, rfl⟩, fun i => h ⟨.inr i, rfl⟩⟩

private lemma encode (I : Type) [Finite I] {B : ℕ} (h : Nat.card I ≤ B) :
    Nonempty (I ↪ BitVec B) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (BitVec B)
  apply Function.Embedding.nonempty_of_card_le
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Bits.card (BitVec B), width_bitVec]
  exact h.trans Nat.lt_two_pow_self.le

lemma tune (c : Catalog p) : Nonempty (Tuning c) := by
  obtain ⟨T, base, event⟩ := bounds (fun b : c.Base => total b.widths)
    (fun e : Σ h, Event c h => total (e.2.size 1))
  obtain ⟨B, baseB, eventB⟩ := bounds (fun _ : Unit => Nat.card c.Base)
    (fun h => Nat.card (Event c h))
  obtain ⟨M, hM⟩ := exists_nat_gt (max ((5+T : ℕ):ℝ) (2 * p.bill 1))
  rw [max_lt_iff] at hM
  refine ⟨⟨T, ?_, ?_, B, (encode _ (baseB ())).some, (fun h => (encode _ (eventB h)).some),
    M, Nat.cast_le.mp hM.1.le, by linarith only [hM.2]⟩⟩
  · intro b n
    rw [mul_comm T]
    simpa only [total, scale, FS.mul_sum] using Nat.mul_le_mul_left n (base b)
  · intro h e n
    rw [mul_comm T]
    refine le_trans ?_ (Nat.mul_le_mul_left n (event ⟨h,e⟩))
    rw [total, total, FS.mul_sum]
    apply le_of_eq
    apply finsum_congr
    rintro ((_|_)|_) <;>
      change n * _ = n * (1 * _) <;> rw [one_mul]

variable (t : Tuning c)

def Tuning.param : Param k Z where
  A := p.A
  H := p.H
  B := t.B
  b := t.T+1
  M := t.M
  δ := p.delta
  A_pos := p.A_pos
  H_gt := p.H_gt
  δ_pos := p.delta_pos

structure Window (P K v : ℕ) where
  n : ℕ
  pos : 0 < v
  lo : n * p.D ≤ v
  year : Year c (p.R / P) n v (K + v.log2) (K * pace v)
  offset : K + v.log2 ≤ 2*v
  tags : t.B + (p.H+1) * t.param.b ≤ v

lemma windows (avail : c.Available) (P : ℕ) (hP : 0 < P) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ v in atTop, Nonempty (Window t P K v) := by
  obtain ⟨K, hk, ev⟩ := avail (p.R / P) (div_pos p.R_pos (Nat.cast_pos.mpr hP))
  refine ⟨K, hk, ?_⟩
  filter_upwards [ev, eventually_ge_atTop K,
    eventually_ge_atTop (t.B + (p.H+1) * t.param.b)] with v he hv small
  obtain ⟨n, lo, ⟨y⟩⟩ := he
  have pos : 0 < v := by omega
  have := (Nat.log2_lt pos.ne').mpr Nat.lt_two_pow_self
  exact ⟨⟨n, pos, lo, y, by omega, small⟩⟩

namespace Window

variable {t} {P K v : ℕ} (w : Window t P K v) {h : Span p}

lemma le : w.n ≤ v := (Nat.le_mul_of_pos_right _ p.D_pos).trans w.lo

lemma event_width (e : Event c h) : total (e.size w.n) ≤ t.T*v :=
  (t.event _ _ _).trans (Nat.mul_le_mul_left _ w.le)

lemma base_width (b : c.Base) : total (scale w.n b.widths) ≤ t.T*v :=
  (t.base _ _).trans (Nat.mul_le_mul_left _ w.le)

lemma dues_lt (e : Event c h) (i) : e.dues w.n v i < 2^t.param.b :=
  lt_of_le_of_lt (block_le _ _ (w.event_width e) _) (Nat.lt_two_pow_self (n := t.T+1))

include w

lemma tag_small : t.B ≤ v :=
  (Nat.le_add_right ..).trans w.tags

lemma tags_small (h : Span p) : t.B + (h.val+1) * t.param.b ≤ v :=
  (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right h.le _)) _).trans w.tags

lemma tok_small : width (t.param.Tok K v) ≤ 5*v := by
  rw [width_prod, width_prod, width_bitVec, width_bitVec]
  have := w.offset
  have : t.param.B ≤ v := w.tag_small
  omega

lemma job_small (h : Span p) : width (t.param.Job K v h.val) ≤ 5*v := by
  rw [width_prod, width_prod, width_prod, width_fun, Nat.card_fin,
    width_bitVec, width_bitVec, width_bitVec]
  have := w.offset
  have : t.param.B + (h.val+1) * t.param.b ≤ v := w.tags_small _
  omega

end Window

end OAI.Geometry.Langlands.EF.Currency
