module

public import OAI.NumberTheory.Beal.Calibration.TreeValidity
public import OAI.NumberTheory.Beal.Calibration.TreeClose
import OAI.NumberTheory.Beal.Packet.Laws

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

namespace Run

section Estimates

variable {i j k : ℤ} {x y : ℝ}

private lemma r_mul (hx : x ≤ g.r i) (hy : y ≤ g.r j)
    (h : 0 ≤ y := by positivity) : x * y ≤ g.r (i+j) :=
  (mul_le_mul hx hy h (g.r_pos _).le).trans_eq (g.r_add ..).symm

private lemma r_two : 2 ≤ g.r 1 :=
  (show (2:ℝ) ≤ 10^30 by norm_num).trans g.big.le

private lemma grow (hx : x ≤ g.r i) (h : i ≤ k := by decide) : x ≤ g.r k :=
  hx.trans (g.r_strictMono.monotone h)

private lemma r_add (hx : x ≤ g.r i) (hy : y ≤ g.r j)
    (hi : i < k := by decide) (hj : j < k := by decide) : x + y ≤ g.r k :=
  (add_le_add hx hy).trans (step_sum hi hj).le

private lemma level_r (hl : l ≤ g.n 10000) : (l:ℝ) ≤ g.r 10000 :=
  (Nat.cast_le.mpr hl).trans_eq (g.cast_n _)

private lemma depth (hl : l ≤ g.n 10000) (h : |x - g.r 11000| ≤ l * g.r 1) :
    x ∈ Set.Icc (g.r 6000) (g.r 12000) := by
  have he := r_mul (level_r hl) (le_refl (g.r 1))
  obtain ⟨hx,hy⟩ := abs_sub_le_iff.mp (h.trans he)
  constructor
  · exact le_of_add_le_add_right
      ((step_sum (by decide) (by decide)).le.trans (sub_le_iff_le_add'.mp hy))
  · exact (sub_le_iff_le_add.mp hx).trans (step_sum (by decide) (by decide)).le

private lemma length (hl : l ≤ g.n 10000) (h : |x - 2*y| ≤ l * g.r 1)
    (hy : y ∈ Set.Icc (g.r 490000) (g.r 510000)) :
    x ∈ Set.Icc 0 (g.r 600000) := by
  have he := r_mul (level_r hl) (le_refl (g.r 1))
  obtain ⟨hx,hx'⟩ := abs_sub_le_iff.mp (h.trans he)
  have hp := (g.r_pos _).le.trans hy.1
  constructor
  · have hlow : g.r (10000+1) ≤ y := (g.r_strictMono.monotone (by decide)).trans hy.1
    linear_combination hx' + hlow + hp
  · exact (sub_le_iff_le_add.mp hx).trans (r_add le_rfl (r_mul r_two hy.2))

variable (r : Run s C D g ε)

private lemma width_bounds {n : ℕ} (hl : l ≤ g.n 10000)
    (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)) :
    (r.fam.leaf n).width ∈ Set.Icc (g.r 490000) (g.r 510000) := by
  rw [r.good.width_eq]
  constructor
  · have hn' : g.r 500000 ≤ n := (g.cast_n 500000).symm.trans_le (Nat.cast_le.mpr hn.1)
    apply le_add_of_nonneg_of_le (Leaf.width_nonneg _)
    exact ((g.r_strictMono.monotone (by decide)).trans hn').trans
      (le_mul_of_one_le_right (by positivity) r.log_one)
  · have hn' : (n:ℝ) ≤ g.r 501000 := by
      refine (Nat.cast_le.mpr hn.2).trans ?_
      rw [Nat.cast_add, g.cast_n, Nat.cast_mul, Nat.cast_ofNat]
      exact r_add le_rfl (r_mul r_two (level_r hl))
    exact r_add r.good.width_zero (r_mul hn' r.bounds.step (zero_le_one.trans r.log_one))

private lemma log_lo :
    log (band s g l).lo = (g.r 10000 - l) * g.r 50000 + log s.band.lo := by
  change log (freq g l * s.band.lo) = _
  rw [freq, log_mul (exp_pos _).ne' s.band.pos.ne', log_exp]

private lemma log_hi :
    log (band s g l).hi = (g.r 10000 - l) * g.r 50000 + log s.band.hi := by
  change log (freq g l * s.band.hi) = _
  rw [freq, log_mul (exp_pos _).ne' s.band.hi_pos.ne', log_exp]

include r

private lemma band_lo (hl : l ≤ g.n 10000) :
    exp (-g.r 70000) ≤ (band s g l).lo := by
  rw [← le_log_iff_exp_le (band s g l).pos, log_lo]
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (sub_nonneg.mpr (level_r hl)) (g.r_pos _).le
  · exact (abs_le.mp (grow r.bounds.band_lo)).1

private lemma band_hi : (band s g l).hi ≤ exp (g.r 70000) := by
  rw [← log_le_iff_le_exp (band s g l).hi_pos, log_hi]
  exact r_add (r_mul (sub_le_self _ (by positivity)) le_rfl) (abs_le.mp r.bounds.band_hi).2

omit r in
private lemma separation {t : ℕ} (ht : t < l) :
    (g.r 10000 - l) * g.r 50000 + g.r 50000 ≤ (g.r 10000 - t) * g.r 50000 := by
  have h : (t:ℝ) + 1 ≤ l := by exact_mod_cast ht
  linear_combination (g.r 50000) * h

private lemma band_apart {t : ℕ} (ht : t < l) :
    (band s g l).hi ≤ (band s g t).lo := by
  rw [← log_le_log_iff (band s g l).hi_pos (band s g t).pos, log_hi, log_lo]
  have h : s.band.len ≤ g.r 50000 := grow r.bounds.band_len
  rw [s.band.len_eq] at h
  linear_combination h + separation (g := g) ht

private lemma freq_bounds {t : ℕ} (ht : t < l) (hl : l ≤ g.n 10000) :
    (band s g t).lo / freq g l ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000)) := by
  constructor
  · rw [freq, le_div_iff₀ (exp_pos _), ← exp_add,
      ← le_log_iff_exp_le (band s g t).pos, log_lo]
    have h := step_sum (g := g) (by decide : (49000:ℤ) < 50000) (by decide : (1:ℤ) < 50000)
    linear_combination separation (g := g) ht + h.le + (abs_le.mp r.bounds.band_lo).1
  · have hp : 1 ≤ freq g l :=
      one_le_exp (mul_nonneg (sub_nonneg.mpr (level_r hl)) (g.r_pos _).le)
    exact (div_le_self (band s g t).pos.le hp).trans ((band s g t).lt.le.trans (r.band_hi))

end Estimates

variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A] [Fintype J] [IsGalois ℚ K]

private lemma Valid.count (hx : r.Valid l x) : Fintype.card J ≤ g.n 12000 := by
  obtain ⟨tag,h,hi⟩ := hx.tags
  let f : J → Fin l × Gal(K/ℚ) := fun j => (⟨tag j, (h j).1⟩, (x.f.reb j).slot.σ)
  have hf : Function.Injective f := fun _ _ e =>
    hi (congrArg (fun p : Fin l × Gal(K/ℚ) => ((p.1:ℕ),p.2)) e)
  apply (Fintype.card_le_of_injective f hf).trans
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul, g.cast_n]
  exact grow (r_mul (level_r hx.level) r.bounds.degree)

variable [Nonempty A]

/-- Sweep hypotheses. -/
private theorem Valid.data_valid (hx : r.Valid l x) : (r.data x).Valid g where
  q_pos := r.q_pos
  angle := r.good.eta_eq
  tame i := r.good.tame _
  width i := r.width_bounds hx.level (hx.ix i)
  base := by
    change (𝔼 i, x.f.h i) - g.r 6000 ∈ _
    constructor
    · exact sub_nonneg.mpr (Finset.le_expect Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).1))
    · exact (sub_le_self _ (g.r_pos _).le).trans (Finset.expect_le Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).2))
  depth i := (depth hx.level (hx.h i)).2
  top := rfl
  slots _ := rfl
  rebate := hx.sound.rebate
  freq_lo j := by
    obtain ⟨t,ht,h⟩ := hx.band_of_label j
    simp only [data, h]
    exact r.band_lo (ht.le.trans hx.level)
  freq_hi j := by
    obtain ⟨t,_,h⟩ := hx.band_of_label j
    simp only [data, h]
    exact r.band_hi
  apart j k hjk := by
    obtain ⟨tag,h,hi⟩ := hx.tags
    simp only [data, (h j).2, (h k).2]
    rcases lt_trichotomy (tag j) (tag k) with h | h | h
    · exact .inr (.inr (r.band_apart h))
    · exact .inl ⟨congrArg _ h, fun e => hjk (hi (Prod.ext h e))⟩
    · exact .inr (.inl (r.band_apart h))
  count := hx.count
  diag := hx.sound.diag
  tri := hx.sound.tri
  norm_sq σ i := by
    simp only [data, Width.Family.packet_leaf, ← hx.scale]
    exact hx.sound.norm_sq σ i
  total σ := by
    simp only [data, Width.Family.packet_leaf, ← hx.scale]
    exact hx.sound.total σ
  len σ i := length hx.level (hx.len σ i)
    (r.width_bounds hx.level ⟨le_rfl, Nat.le_add_right _ _⟩)
  mean := by simp [data]
  tail := mgf_tail (level_r hx.level) hx.moment

private theorem Valid.gap_le (hx : r.Valid l x) : r.gap x ≤ g.r 7500 := by
  rw [gap, sub_le_iff_le_add', price, denom, mul_comm r.fam.angle.ω]
  exact r.sweep _ hx.data_valid

omit [Nonempty A] in
private theorem Chosen.regular (hx : r.Chosen l x) : (r.snap l x).Regular g ε where
  d_bounds i := by
    have ⟨h,h'⟩ := depth hx.level (hx.h i)
    exact ⟨(g.r_pos _).le.trans h,h'⟩
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := (r.width_bounds hx.room (ix_step (hx.ix i.1) i.2)).2
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := (x.f.card_slots_le i).trans hx.toValid.count
  len i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    exact hx.toValid.band_len j
  freq i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    obtain ⟨t,ht,h⟩ := hx.toValid.band_of_label j
    rw [h]
    exact r.freq_bounds ht hx.level

private theorem Chosen.sharp (hx : r.Chosen l x) :
    Sharp (r.snap l x) C D g ε (r.refPrice x) where
  toRegular := hx.regular
  dvd_pow := r.good.dvd_pow
  lower := by
    refine le_trans ?_ (r.idle_lower x l hx.sound (fun i => grow (depth hx.level (hx.h i)).2))
    exact sub_le_sub_left (grow (r_mul r.bounds.letters (r_mul r_two le_rfl))) _
  upper a ha := by
    refine (upper_exact a hx (hx.toValid.child hx.room ha)).trans ?_
    exact add_le_add le_rfl (grow (r_mul r.bounds.letters le_rfl))
  bare a ha hm := by
    have hy := hx.toValid.child hx.room ha
    refine (bare_exact a hx hm hy hy.erase
      (fun j i => (depth hy.level (hy.rebate j i)).2)).trans ?_
    have hh : (r.snap l x).h ≤ g.r 12000 :=
      Finset.expect_le Finset.univ_nonempty
        (fun i _ => (Nat.cast_le.mpr (hx.regular.count i)).trans_eq (g.cast_n _))
    have hh0 : 0 ≤ (r.snap l x).h := Finset.expect_nonneg (fun _ _ => Nat.cast_nonneg _)
    exact add_le_add le_rfl (r_add (r_mul r.bounds.letters le_rfl)
      (r_mul (r_mul (r_mul r_two r.bounds.band_len s.band.len_pos.le) le_rfl)
        (r_add (k := 13000) (r_mul r.bounds.letters hh) r.bounds.degree)))

private theorem bottleneck (s : ℕ → Set ℝ) (b τ : ℝ) (n : ℕ)
    (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : ∀ x ∈ s n, x < b + n * τ) :
    ∃ l < n, ∃ x ∈ s l, ∀ y ∈ s (l+1), y ≤ x + τ := by
  by_contra! h
  have go (l : ℕ) (hl : l ≤ n) : ∃ x ∈ s l, b + l * τ ≤ x := by
    induction l with
    | zero => simpa using h₀
    | succ l ih =>
      obtain ⟨x,hx,hx'⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨y,hy,hy'⟩ := h l hl x hx
      refine ⟨y,hy,le_trans ?_ hy'.le⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact add_le_add hx' le_rfl
  obtain ⟨x,hx,hx'⟩ := go n le_rfl
  exact (hn x hx).not_ge hx'

private theorem exists_sharp (r : Run s C D g ε) :
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base := by
  have h₀ : ∃ y ∈ r.heights 0, -g.r (-10000) ≤ y :=
    ⟨r.gap r.root, ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,
      r.valid_root,rfl⟩, r.root_gap⟩
  have hn : ∀ y ∈ r.heights (g.n 10000),
      y < -g.r (-10000) + g.n 10000 * g.r (-2000) := by
    rintro _ ⟨A,J,f,d,ne,fj,x,hx,rfl⟩
    refine hx.gap_le.trans_lt ?_
    rw [g.cast_n, ← g.r_add, neg_add_eq_sub, lt_sub_iff_add_lt]
    exact step_sum (by decide) (by decide)
  obtain ⟨l,hl,_,⟨A,J,f,d,ne,fj,x,hx,rfl⟩,h⟩ := bottleneck _ _ _ _ h₀ hn
  have hc : r.Chosen l x := ⟨hx,hl,h⟩
  exact ⟨_,A,f,ne,_,_,hc.sharp⟩

end Run

open Filter

private theorem eventual_bounds (s : Input K) (D : ℕ) : ∀ᶠ g in atTop, Bounds s D g := by
  filter_upwards [Rate.big_r (Fintype.card (Letter s.m)), Rate.big_r (finrank ℚ K),
    Rate.big_r |log s.band.lo|, Rate.big_r |log s.band.hi|,
    Rate.big_r s.band.len, Rate.big_r (log D)] with g a b c d e f
  exact ⟨a,b,c,d,e,f⟩

theorem selection [IsGalois ℚ K] (s : Input K)
    (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost) :
    Selection s C := by
  intro D hD hL ε hε
  filter_upwards [eventual_bounds s D, sweep, width.eventual D hD ε hε]
    with g b sw f
  obtain ⟨F,hF⟩ := f
  exact Run.exists_sharp ⟨F,hF,hD,hL,b,width,sw⟩

/-- Combining all five component results via selection. -/
theorem calibrate [IsGalois ℚ K] (s : Input K) (C : TestPrice K)
    (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost)
    (moves : MovesAPI s)
    (polar : Polar s C)
    (taper : Taper s C.cost) :
    Calibrated s C :=
  calibration_of_selection (selection s width sweep) moves polar taper

end OAI.NumberTheory.Beal.Calibration.Tree
