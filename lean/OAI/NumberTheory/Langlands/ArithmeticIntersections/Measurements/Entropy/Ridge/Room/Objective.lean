module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Model

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open Real (log exp)

structure Room where
  d : ℝ
  C : ℝ
  hd : 1 ≤ d
  hC : 1 ≤ C
  S : Model d C
  l : ℝ
  h : ℝ
  u : ℝ
  hl : 1 ≤ l
  hh : l < h
  hu : 0 < u

namespace Room

variable (R : Room)

def freq (m : ℕ) (x : ℝ) : ℝ := m * R.u * exp x

def packet (m : ℕ) (x y : ℝ) : ℕ → Report → Prop :=
  R.S.pack R.l R.h m (R.freq m x) (R.freq m y)

def p (x y : ℝ) : ℝ := (exp (-x) - exp (-y)) / R.d

def D (m : ℕ) (x y : ℝ) (N : ℕ) (Y : Report) : ℝ :=
  R.d * log N - m * (y-x) - Y.entropy

def F (m : ℕ) (x y : ℝ) (N : ℕ) (Y : Report) (s : ℝ) : ℝ :=
  R.u * Y.height - R.p x y * Y.entropy + s * R.D m x y N Y

def B (m : ℕ) (x y : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  sInf {v | ∃ Y, R.packet m x y N Y ∧ R.F m x y N Y s = v}

variable {m N : ℕ} {x y s : ℝ}


theorem dp : 0 < R.d := lt_of_lt_of_le zero_lt_one R.hd
theorem Cp : 0 < R.C := lt_of_lt_of_le zero_lt_one R.hC

theorem freq_pos (hm : 0 < m) (x : ℝ) : 0 < R.freq m x :=
  mul_pos (mul_pos (Nat.cast_pos.mpr hm) R.hu) (Real.exp_pos _)

theorem freq_mono (hm : 0 < m) : StrictMono (R.freq m) :=
  fun _ _ h => mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h)
    (mul_pos (Nat.cast_pos.mpr hm) R.hu)

theorem log_freq (hm : 0 < m) (x y : ℝ) :
    log (R.freq m y / R.freq m x) = y-x := by
  rw [freq, freq, mul_div_mul_left _ _ (mul_pos (Nat.cast_pos.mpr hm) R.hu).ne',
    ← Real.exp_sub, Real.log_exp]

theorem diff_freq (hm : 0 < m) (x y : ℝ) :
    m * R.u * (1 / R.freq m x - 1 / R.freq m y) = R.p x y * R.d := by
  rw [p, div_mul_cancel₀ _ R.dp.ne', Real.exp_neg, Real.exp_neg, freq, freq]
  have h := R.hu
  field_simp

theorem valid (hm : 0 < m) (h : x < y) (hn : 0 < N) :
    Valid R.l R.h m (R.freq m x) (R.freq m y) N :=
  ⟨R.hl, R.hh, hm, R.freq_pos hm x, R.freq_mono hm h, hn⟩

theorem p_nonneg (h : x < y) : 0 ≤ R.p x y :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h.le))) R.dp.le


theorem p_mono {x' y' : ℝ} (ha : x' ≤ x) (hb : y ≤ y') : R.p x y ≤ R.p x' y' :=
  div_le_div_of_nonneg_right
    (sub_le_sub (Real.exp_le_exp.mpr (neg_le_neg ha)) (Real.exp_le_exp.mpr (neg_le_neg hb)))
    R.dp.le

variable (hm : 0 < m) (hxy : x < y) (hn : 0 < N)
include hm hxy hn

theorem packet_zero : R.packet m x y N ⟨0, 0⟩ := R.S.zero (R.valid hm hxy hn)

theorem ent_le {Y} (hy : R.packet m x y N Y) :
    Y.entropy ≤ R.d * log N :=
  R.S.ent_le (R.valid hm hxy hn) hy

theorem harvest {Y} (hy : R.packet m x y N Y) :
    R.p x y * Y.entropy ≤ R.u * Y.height := by
  have := (div_le_iff₀ R.dp).mp (R.S.harvest (R.valid hm hxy hn) hy)
  apply le_of_mul_le_mul_right _ R.dp
  rw [mul_right_comm, ← R.diff_freq hm x y]
  have hu := R.hu
  linear_combination R.u * this

theorem F_lower (hs : 0 ≤ s) {Y} (hy : R.packet m x y N Y) :
    -(s * m * (y-x)) ≤ R.F m x y N Y s := by
  unfold F D
  linear_combination R.harvest hm hxy hn hy + s * R.ent_le hm hxy hn hy

theorem B_le (hs : 0 ≤ s) {Y} (hy : R.packet m x y N Y) :
    R.B m x y N s ≤ R.F m x y N Y s :=
  csInf_le ⟨_, by rintro _ ⟨Z,hz,rfl⟩; exact R.F_lower hm hxy hn hs hz⟩ ⟨Y,hy,rfl⟩


theorem le_B {v : ℝ} (h : ∀ Y, R.packet m x y N Y → v ≤ R.F m x y N Y s) :
    v ≤ R.B m x y N s :=
  le_csInf ⟨_,_,R.packet_zero hm hxy hn,rfl⟩ (by rintro _ ⟨Y,hy,rfl⟩; exact h _ hy)

theorem near_B (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, R.packet m x y N Y ∧ R.F m x y N Y s ≤ R.B m x y N s + ε := by
  by_contra! h
  exact (lt_add_of_pos_right (R.B m x y N s) hε).not_ge
    (R.le_B hm hxy hn (fun Y hy => (h Y hy).le))

theorem B_zero_le (hs : 0 ≤ s) :
    R.B m x y N s ≤ s * (R.d * log N - m * (y-x)) := by
  simpa [F,D] using R.B_le hm hxy hn hs (R.packet_zero hm hxy hn)

theorem lower_le_B (hs : 0 ≤ s) :
    -(s * m * (y-x)) ≤ R.B m x y N s :=
  R.le_B hm hxy hn (fun _ hy => R.F_lower hm hxy hn hs hy)

theorem B_sub_le {a b} (ha : a ≤ x) (hb : y ≤ b) (hs : 0 ≤ s) :
    R.B m x y N s - R.B m a b N s ≤
      (R.p a b - R.p x y) * R.d * log N + s * m * ((b-a) - (y-x)) := by
  rw [sub_le_comm]
  have hab := ha.trans_lt (hxy.trans_le hb)
  apply R.le_B hm hab hn
  intro Y hy

  have hw : R.packet m x y N Y :=
    R.S.weaken (R.valid hm hab hn) hy hm le_rfl ((R.freq_mono hm).monotone ha)
      (R.freq_mono hm hxy) ((R.freq_mono hm).monotone hb)
  have bnd := R.B_le hm hxy hn hs hw
  have pp := R.p_mono ha hb
  unfold F D at bnd ⊢
  linear_combination bnd + (R.p a b - R.p x y) * R.ent_le hm hab hn hy

variable {P : ℕ} (hP : P = 2 ∨ P = 3) (ht : y-x ≤ log P) (hd : P^m ∣ N)
include hP ht hd

theorem D_nonneg {Y} (hy : R.packet m x y N Y) :
    0 ≤ R.D m x y N Y := by
  have := R.S.exact_ent (R.valid hm hxy hn) hy hP
  rw [R.log_freq hm] at this
  exact sub_nonneg.mpr (this ht hd)

theorem B_nonneg (hs : 0 ≤ s) : 0 ≤ R.B m x y N s :=
  R.le_B hm hxy hn (fun _ hy =>
    add_nonneg (sub_nonneg.mpr (R.harvest hm hxy hn hy))
      (mul_nonneg hs (R.D_nonneg hm hxy hn hP ht hd hy)))

theorem B_mono {t} (hs : 0 ≤ s) (hst : s ≤ t) :
    R.B m x y N s ≤ R.B m x y N t :=
  R.le_B hm hxy hn (fun _ hy => (R.B_le hm hxy hn hs hy).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hst (R.D_nonneg hm hxy hn hP ht hd hy))))

end Room
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room

open Filter
open Real (log)
open scoped Topology

private theorem cancel_tail {f : ℕ → ℝ} {c : ℝ} {g : ℕ → ℝ} {d b : ℝ} {σ : ℕ → ℕ}
    (hf : ∀ n, 0 < n → d ≤ f n)
    (hg : Tendsto g atTop (𝓝 b))
    (hσ : ∀ n, n ≤ σ n)
    (h : ∀ n, 0 < n → c + f (σ n) ≤ g n + f n) :
    c ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hg.eventually
    (gt_mem_nhds (lt_add_of_pos_right b hε)))
  let I := Set.Ioi N
  apply le_of_add_le_add_right (a := sInf (f '' I))
  rw [← sub_le_iff_le_add']
  refine le_csInf ((show I.Nonempty from ⟨_, Nat.lt_succ_self N⟩).image _) ?_
  rintro _ ⟨n,hn,rfl⟩
  change N < n at hn
  have lb : sInf (f '' I) ≤ f (σ n) :=
    csInf_le (by
      refine ⟨d,?_⟩
      rintro _ ⟨m,hm,rfl⟩
      exact hf m ((Nat.zero_le N).trans_lt hm)) ⟨_, hn.trans_le (hσ _), rfl⟩
  linarith [h n ((Nat.zero_le _).trans_lt hn), hN n hn.le]

variable (R : Room) {m : ℕ} (hm : 0 < m) {x y : ℝ} (hxy : x < y)
include hm hxy




/-- Reduction of width, by passing a donor through the shrinking inequality. -/
theorem width {K N Q : ℕ} (hk : 0 < K) (hn : 0 < N) (h : N ≤ K * Q)
    {s : ℝ} (hs : 0 ≤ s) :
    R.B m x y K s ≤ R.B m x y N s + s * R.d * (log K + log Q - log N) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  have hu := R.hu
  have hq : Tendsto (fun n : ℕ => log (Q + (N:ℝ) / n)) atTop (𝓝 (log Q)) := by
    have : Tendsto (fun n : ℕ => (N:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (this.const_add (Q:ℝ)).log (by positivity)
  rw [← sub_le_iff_le_add]
  apply R.le_B hm hxy hn
  intro Y hy
  rw [sub_le_iff_le_add]
  refine cancel_tail (fun n hn => R.lower_le_B hm hxy hn hs)
    ((((hq.const_add _).sub_const _).const_mul _).const_add _)
    (σ := fun n => N + Q*n) (fun n => (Nat.le_mul_of_pos_left n hQ).trans
      (Nat.le_add_left _ _)) ?_
  intro n hn'
  have log_eq : log (Q + (N:ℝ) / n) = log (N + Q*(n:ℝ)) - log n := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring

  rw [log_eq, ← sub_le_iff_le_add']
  apply R.le_B hm hxy hn'
  intro Z hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Y',Z',hy',hz',he,hg⟩ :=
    R.S.shrink (R.valid hm hxy hn) hn' h hy hz (div_pos hε hu)
  rw [← sub_le_iff_le_add', le_div_iff₀ hu] at hg
  have h₁ := R.B_le hm hxy hk hs hy'
  have h₂ := R.B_le hm hxy (by omega) hs hz'
  have pp := R.p_nonneg hxy
  unfold F D at h₁ h₂ ⊢
  push_cast at h₂
  linear_combination h₁ + h₂ + hg + (R.p x y + s) * he

theorem width_dvd {K N : ℕ} (hk : 0 < K) (hn : 0 < N) (h : K ∣ N)
    {s : ℝ} (hs : 0 ≤ s) :
    R.B m x y K s ≤ R.B m x y N s := by
  obtain ⟨Q, rfl⟩ := h
  have hc := (mul_pos_iff_of_pos_left hk).mp hn
  simpa [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hk.ne' : (K:ℝ) ≠ 0)
    (Nat.cast_ne_zero.mpr hc.ne')] using R.width hm hxy hk hn le_rfl hs


theorem width_le {K N : ℕ} (hk : 0 < K) (hn : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) :
    R.B m x y K s ≤ R.B m x y N s + s * R.d * (K / (N:ℝ)) := by
  let Q := N / K + 1
  have h : N ≤ K * Q := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)).le
  have h' : (K:ℝ) * Q ≤ N + K := by
    exact_mod_cast show K * Q ≤ N + K by
      rw [show Q = N / K + 1 from rfl, mul_add, mul_one, mul_comm K]
      gcongr; exact Nat.div_mul_le_self ..
  refine (R.width hm hxy hk hn h hs).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs R.dp.le)))
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_div (by positivity)
    (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room
