module

public import OAI.ArithmeticGeometry.Langlands.Pack.Tokens

/-!
# Prime window and counting facts

Purely elementary (no PNT). We only need polynomial upper bounds
and lower bounds obtained from transfer.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open NumberTheory.Langlands

open Finset Real

abbrev stamp (p : Nat.Primes) := PNT.primes.L p

theorem stamp_half (p : Nat.Primes) : 1/2 ≤ stamp p := by
  have h : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  apply le_trans _ (log_le_log (by norm_num) h)
  have g := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at g
  linarith

theorem stamp_pos (p : Nat.Primes) : 0 < stamp p := by linarith [stamp_half p]

theorem exp_stamp (p : Nat.Primes) : exp (stamp p) = p.val :=
  exp_log (by exact_mod_cast p.prop.pos)

def weight (p : Nat.Primes) := stamp p / p.val

theorem weight_pos (p : Nat.Primes) : 0 < weight p :=
  div_pos (stamp_pos p) (by exact_mod_cast p.prop.pos)

theorem mass_eq (s) : mass s = ∑ p ∈ s, weight p := rfl

@[simp] theorem mass_empty : mass ∅ = 0 := by simp [mass_eq]

theorem mass_pos {s} : 0 < mass s ↔ s.Nonempty := by
  constructor
  · intro h
    by_contra hs; rw [not_nonempty_iff_eq_empty.mp hs, mass_empty] at h; exact lt_irrefl _ h
  · intro h
    exact sum_pos (fun p _ ↦ weight_pos p) h

theorem mass_nonneg (s) : 0 ≤ mass s := sum_nonneg (fun _ _ ↦ (weight_pos _).le)

theorem mass_mono {s t} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ (weight_pos _).le)

theorem mass_union (s t : Finset Nat.Primes) :
    mass (s ∪ t) ≤ mass s + mass t :=
  (le_add_of_nonneg_right (mass_nonneg (s ∩ t))).trans_eq (show _ from Finset.sum_union_inter ..)

theorem mass_biUnion {ι : Type} (s : Finset ι) (t : ι → Finset Nat.Primes) :
    mass (s.biUnion t) ≤ ∑ i ∈ s, mass (t i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (mass_union ..).trans (add_le_add le_rfl ih)

theorem mass_cover {ι : Type} {s : Finset ι} {r : Finset Nat.Primes}
    {t : ι → Finset Nat.Primes}
    (h : ∀ p ∈ r, ∃ i ∈ s, p ∈ t i) :
    mass r ≤ ∑ i ∈ s, mass (t i) :=
  le_trans (mass_mono fun p hp ↦ mem_biUnion.mpr (h p hp)) (mass_biUnion s t)

theorem mass_pair {r s t} (h : ∀ p ∈ r, p ∈ s ∨ p ∈ t) :
    mass r ≤ mass s + mass t :=
  le_trans (mass_mono fun p hp ↦ mem_union.mpr (h p hp)) (mass_union s t)

theorem band_bounds {p : Nat.Primes} {a b : ℝ} (h : p ∈ band a b) :
    a ≤ stamp p ∧ stamp p ≤ b := mem_band.mp h

theorem band_mono {a b c d : ℝ} (h : c ≤ a) (j : b ≤ d) : band a b ⊆ band c d :=
  fun _ hp ↦ mem_band.mpr ⟨h.trans (band_bounds hp).1,(band_bounds hp).2.trans j⟩

theorem band_card (a b : ℝ) : ((band a b).card : ℝ) ≤ exp b := by
  have h : (band a b).card ≤ (Ioc 0 ⌊exp b⌋₊).card := by
    apply card_le_card_of_injOn (fun p ↦ p.val) _ (fun _ _ _ _ e ↦ Subtype.ext e)
    intro p hp
    have hb := (band_bounds hp).2
    exact mem_Ioc.mpr ⟨p.prop.pos, Nat.le_floor ((exp_stamp p).ge.trans (exp_le_exp.mpr hb))⟩
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  exact le_trans (by exact_mod_cast h) (Nat.floor_le (exp_pos _).le)

theorem band_mass {a b : ℝ} (hb : 0 ≤ b) :
    mass (band a b) ≤ exp (b-a) * b := by
  calc
    _ ≤ ∑ _ ∈ band a b, b / exp a := sum_le_sum fun p hp ↦ by
      obtain ⟨lo,hi⟩ := band_bounds hp
      exact div_le_div₀ hb hi (exp_pos _) ((exp_le_exp.mpr lo).trans (exp_stamp p).le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,exp_sub,div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (band_card ..) (by positivity)

/-- A partition by narrow sub-bands, allowing overlaps. -/
theorem band_grid {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    ∃ grid : Finset ℝ, (grid.card : ℝ) ≤ max 0 ((b-a)/w+1) ∧
      (∀ x ∈ grid, a ≤ x ∧ x ≤ b) ∧
      ∀ p ∈ band a b, ∃ x ∈ grid, p ∈ band x (x+w) := by
  rcases lt_or_ge b a with h|h
  · refine ⟨∅,by simp,by simp,fun p hp ↦ ?_⟩
    obtain ⟨lo,hi⟩ := band_bounds hp
    exact (h.not_ge (lo.trans hi)).elim
  let left (i : ℕ) := a + i*w
  let n (x) := ⌊(x-a)/w⌋₊
  have low {x} (hx : a ≤ x) : (n x : ℝ) ≤ (x-a)/w :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) hw.le)
  refine ⟨(range (n b+1)).image left,?_,?_,?_⟩
  · apply le_trans _ (le_max_right ..)
    apply le_trans (Nat.cast_le.mpr card_image_le)
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add (low h) le_rfl
  · intro _ hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have ib := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have ib' := (Nat.cast_le.mpr ib).trans (low h)
    exact ⟨le_add_of_nonneg_right (by positivity),by unfold left; linarith [(le_div_iff₀ hw).mp ib']⟩
  · intro p hp
    obtain ⟨lo,hi⟩ := band_bounds hp
    have nle : n (stamp p) ≤ n b := by unfold n; gcongr
    refine ⟨_,mem_image_of_mem left (mem_range.mpr (Nat.lt_succ_iff.mpr nle)),mem_band.mpr ?_⟩

    have up : stamp p-a < (n (stamp p)+1:ℝ)*w :=
      (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
    constructor
    · unfold left
      linarith [(le_div_iff₀ hw).mp (low lo)]
    · unfold left
      linarith

namespace Tokens

variable {Λ : Type}

open Classical in
def hits (s : Finset Nat.Primes) (y : Nat.Primes → Tokens Λ) (x : Λ) :=
  s.filter fun p ↦ x ∈ (y p).support

open Classical in
theorem mem_hits {s y} {x : Λ} {p} :
    p ∈ hits s y x ↔ p ∈ s ∧ x ∈ (y p).support :=
  mem_filter

/-- Incidence bound for an arbitrary finite list. -/
theorem hit_sum (s : Finset Nat.Primes) (y : Nat.Primes → Tokens Λ)
    (H : ℝ) (h : ∀ p ∈ s, ((y p).support.card : ℝ) ≤ H)
    (t : Finset Λ) :
    ∑ x ∈ t, mass (hits s y x) ≤ H * mass s := by
  classical
  simp only [hits,mass_eq,sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card
    (fun _ hx ↦ (mem_filter.mp hx).2))).trans (h p hp)) (weight_pos _).le

theorem realized {ι : Type} {s : Finset ι} {y : ι → Tokens Λ}
    {x : Λ} (hx : x ∈ (s.sup y).support) :
    ∃ p ∈ s, (s.sup y) x = y p x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [Finsupp.mem_support_iff,tokens_sup_apply] at hx
    exact (hx rfl).elim
  rw [tokens_sup_apply]
  exact Finset.exists_mem_eq_sup _ hs _

theorem portion {ι : Type} {r : Tariff Λ} {s : Finset ι} {y : ι → Tokens Λ}
    {H : ℝ} (h : ∀ p ∈ s, r.cost (y p) ≤ H)
    {d : Tokens Λ} (hd : d ≤ s.sup y) :
    r.cost d ≤ d.support.card * H := by
  rw [Tariff.cost_eq, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨p,hp,e⟩ := realized (Finsupp.support_mono hd hx)
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((hd x).trans e.le))
    (r.pos x).le) ((r.cost_part ..).trans (h p hp))

end Tokens
end OAI.ArithmeticGeometry.Langlands.Pack
