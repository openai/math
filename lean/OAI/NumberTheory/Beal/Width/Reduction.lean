module
public import OAI.NumberTheory.Beal.Width.Gradient
import OAI.NumberTheory.Beal.Angle.Small

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open Real Filter NumberField Module

variable {g : Rate}

/-- We can absorb the two losses by deducting this absolute amount from
the output height in all price lower bounds. -/
private def ρ (g : Rate) := g.r (-2000000)

private theorem loss_bound {a : Angle} (ha : a.η = g.r (-1000000000)) {H : ℝ}
    (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {u : ℝ} (lo : g.r 10000000 ≤ u)
    (hi : u ≤ g.r 200000000) :
    H * loss a u ≤ u * ρ g := by
  have u0 := (g.r_pos _).trans_le lo
  have e : a.η ≤ g.r (-5000000) := by
    rw [ha]
    exact g.r_strictMono.monotone (by decide)
  have eu : a.η * u ≤ g.r (-5000000) :=
    (mul_le_mul_of_nonneg_left hi a.pos.le).trans (by
      rw [ha, ← g.r_add]
      exact g.r_strictMono.monotone (by decide))
  have s : √u ≤ g.r (-5000000) * u := by
    rw [g.r_neg, le_inv_mul_iff₀ (g.r_pos _)]
    have h : g.r 5000000 ≤ √u := by
      rw [le_sqrt (by positivity) u0.le, g.r_pow]
      exact lo
    exact (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)).trans_eq (mul_self_sqrt u0.le)
  have b : loss a u ≤ 28 * g.r (-5000000) * u := by
    calc
      _ ≤ (22 * g.r (-5000000) + 4 * g.r (-5000000)) * u + 2 * (g.r (-5000000) * u) := by
        unfold loss
        gcongr
      _ = _ := by ring
  have c : 28 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  refine (mul_le_mul_of_nonneg_left b hH).trans ?_
  rw [← mul_assoc, mul_comm u]
  apply mul_le_mul_of_nonneg_right _ u0.le
  calc
    _ ≤ g.r 500000 * (g.r 1 * g.r (-5000000)) := by gcongr
    _ ≤ ρ g := by
      rw [← g.r_add, ← g.r_add]
      exact g.r_strictMono.monotone (by decide)

private theorem gain_bound {a : Angle} (ha : a.η = g.r (-1000000000)) {H : ℝ}
    (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 10000000 ≤ 2 * n)
    (hi : 2 * n ≤ g.r 200000000) (F : Type) [Finite F] [Nonempty F] :
    a.ω * log (Nat.card F) * (2 * n * (H - ρ g)) ≤ gain a n H (log (Nat.card F)) := by
  have h := mul_nonneg a.omega_pos.le
    (log_nonneg (show (1 : ℝ) ≤ Nat.card F by exact_mod_cast Nat.card_pos))
  rw [gain_eq, mul_sub (2 * _)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (loss_bound ha hH hh lo hi) _) h

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {c : Cost K}

local notation "eK" => finrank ℚ K

private theorem start_eq (P : Setup K D) :
    2 * eK * (P.leaf 0).width = log (Nat.card (Res P.aux)) := by
  have he : 0 < eK := Module.finrank_pos
  rw [P.leaf_zero, P.S.width P.pos, start, mul_div_cancel₀ _ (by positivity),
    Nat.card_eq_fintype_card]

section
variable (P : Setup K D) {ε : ℝ} (hs : P.Static g ε)
include hs

private theorem q_lo : g.r 10000000 ≤ P.q :=
  (g.cast_n 10000000).symm.le.trans (Nat.cast_le.mpr hs.q_lo)

private theorem q_hi : (P.q : ℝ) ≤ g.r 100000000 :=
  (Nat.cast_le.mpr hs.q_hi).trans_eq (g.cast_n 100000000)

private theorem N_lo (i) : g.r 10000000 ≤ 2 * P.N i := by
  refine (q_lo P hs).trans ?_
  exact_mod_cast (show P.q ≤ 2 * P.N i from
    (Nat.le_mul_of_pos_left _ (P.L.pos i)).trans (Nat.le_mul_of_pos_left _ two_pos))

private theorem N_hi (i) : 2 * P.N i ≤ g.r 200000000 := by
  rw [Setup.N, Low.len, Nat.cast_mul]
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  have hm : (P.L.m i : ℝ) ≤ g.r 1 := (Nat.cast_le.mpr (hs.m_le i)).trans_eq (g.cast_n 1)
  have hq := q_hi P hs
  calc
    _ ≤ g.r 1 * (g.r 1 * g.r 100000000) := by gcongr
    _ ≤ _ := by
      rw [← g.r_add, ← g.r_add]
      exact g.r_strictMono.monotone (by decide)

omit hs in
private theorem absorb (t w : ℝ) (hw : 2 * eK * w ≤ g.r 600000) :
    t * 2 * eK * w - g.r (-10000) ≤ 2 * eK * w * (t - ρ g) := by
  rw [mul_sub, show t * 2 * (eK : ℝ) * w = 2 * eK * w * t by ring]
  refine sub_le_sub_left ?_ _
  exact (mul_le_mul_of_nonneg_right hw (g.r_pos _).le).trans (by
    rw [← g.r_add]
    exact g.r_strictMono.monotone (by decide))

private theorem step_absorb : 2 * eK * log D ≤ g.r 2 := by
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs.step_log two_pos.le).trans <|
    (mul_le_mul_of_nonneg_right h2 (g.r_pos _).le).trans_eq (g.r_add 1 1).symm

private theorem launch_absorb (n) (hn : n ≤ g.n 510000) :
    2 * eK * (P.leaf n).width ≤ g.r 600000 := by
  have h2 : 2 ≤ g.r 1 := le_trans (by norm_num) g.big.le
  have hn' : (n : ℝ) ≤ g.r 510000 := (Nat.cast_le.mpr hn).trans_eq (g.cast_n _)
  rw [P.width, ← P.S.width P.pos, ← P.leaf_zero, mul_add, start_eq, mul_left_comm _ (n : ℝ)]
  calc
    _ ≤ g.r 1 + n * g.r 2 := add_le_add hs.launch_log
      (mul_le_mul_of_nonneg_left (step_absorb P hs) (Nat.cast_nonneg _))
    _ ≤ g.r 510002 + g.r 510000 * g.r 2 :=
      add_le_add (g.r_strictMono.monotone (by decide))
        (mul_le_mul_of_nonneg_right hn' (g.r_pos _).le)
    _ ≤ _ := by
      rw [← g.r_add]
      change g.r 510002 + g.r 510002 ≤ _
      rw [← two_mul]
      refine (mul_le_mul_of_nonneg_right h2 (g.r_pos _).le).trans ?_
      rw [← g.r_add]
      exact g.r_strictMono.monotone (by decide)

variable (ha : P.angle.η = g.r (-1000000000))
include ha

private theorem total {H : ℝ} (hH : 0 ≤ H) (hh : H ≤ g.r 500000) :
    P.angle.ω * P.q * (2 * eK * log D * (H - ρ g)) ≤ P.totalGain H := by
  rw [mul_assoc (2 : ℝ) (eK : ℝ), ← P.L.log_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (gain_bound ha hH hh (N_lo P hs i) (N_hi P hs i) (P.L.k i))
  rw [Setup.N, Low.len, Nat.cast_mul]
  exact le_of_eq (by ring)

end

section
variable (hp : Pricing c) (P : Setup K D)
include hp

private def solo (n : ℕ) (t : ℝ) :=
  (P.packet (fun _ : Unit => P.leaf n)).taps 1 (fun _ => t)

/-- At full exact-tap depth the reserve is free, so we get
a gain step for solo taps themselves. -/
private theorem solo_gain (n) {t} (ht : 0 ≤ t) :
    c (solo P n t) + P.totalGain t ≤ c (solo P (n + 1) t) := by
  let r : Run P Unit :=
    ⟨t, ht, fun _ => P.leaf n, 1, isUnit_one, fun _ => t, fun _ => le_rfl,
      fun _ => 0, t, le_rfl⟩
  have hD : D ≠ 0 := (one_pos.trans P.L.gt).ne'
  have h₂ : c (r.core + r.reserve) ≤ c r.core := by
    simpa [r, Run.core, Run.reserve] using hp.reserve r.large
      (r.large.markers r.s r.top) r.B r.h r.H r.depth_le (D ^ 2) (pow_ne_zero _ hD)
  have h := (hp.step r).trans h₂
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h
  have m {q : ℕ} (p : Packet K q Unit) : p.markers r.s r.top = 0 :=
    Finset.sum_eq_zero (fun _ _ => by simp [r])
  rw [Run.base, Run.core, m, zero_add, m, zero_add] at h
  exact h

variable {ε : ℝ} (hs : P.Static g ε) (ha : P.angle.η = g.r (-1000000000))
include hs ha

private theorem solo_bound (t) (ht : 0 ≤ t) (hh : t ≤ g.r 500000) (n) :
    P.angle.ω * P.q * (2 * eK * (P.leaf n).width * (t - ρ g)) ≤ c (solo P n t) := by
  induction n with
  | zero =>
    have hlog : 0 ≤ log (Nat.card (Res P.aux)) :=
      log_nonneg (by exact_mod_cast Nat.card_pos)
    refine le_trans ?_ ((gain_le_seg _ _ ht hlog).trans (hp.launch P t ht))
    have hd : (2 : ℝ) * P.S.d = P.q := by exact_mod_cast P.S.len.symm
    refine le_trans ?_ (gain_bound ha ht hh (by rw [hd]; exact q_lo P hs)
      (by rw [hd]; exact (q_hi P hs).trans (g.r_strictMono.monotone (by decide))) _)
    rw [hd, start_eq]
    exact le_of_eq (by ring)
  | succ n ih =>
    refine le_trans ?_ ((add_le_add ih (total P hs ha ht hh)).trans (solo_gain hp P n ht))
    rw [P.leaf_succ, P.width_expand, ← mul_add, ← add_mul, ← mul_add]

private theorem good : P.family.Good c g D ε := by
  have hω := mul_nonneg P.angle.omega_pos.le (Nat.cast_nonneg P.q)
  exact {
    q_lo := hs.q_lo
    q_hi := hs.q_hi
    eta_eq := ha
    dvd_pow := P.L.dvd_delta_pow
    width_zero := hs.width_zero
    width_eq := fun n => (P.width n).trans (by
      rw [Setup.family]; dsimp; rw [P.leaf_zero, P.S.width P.pos])
    shaped := hs.shaped
    tame := hs.tame
    launch := fun n hn t ht hh =>
      (mul_le_mul_of_nonneg_left (absorb t _ (launch_absorb P hs n hn)) hω).trans
        (solo_bound hp P hs ha t ht (hh.trans (g.r_strictMono.monotone (by decide))) n)
    step := by
      intro A _ _ n B hB s top htop h hh _ _ H
      let r : Run P A := ⟨H, (g.r_pos _).le, fun a => P.leaf (n a), B, hB, h, hh, s, top, htop⟩
      refine (add_le_add le_rfl ?_).trans (hp.step r)
      rw [mul_comm _ (Fintype.card A : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (absorb H _ ((step_absorb P hs).trans
            (g.r_strictMono.monotone (by decide)))) hω).trans (total P hs ha r.nonneg le_rfl)
  }

end

public theorem Pricing.eventual (hp : Pricing c) (D : ℕ) (hD : 1 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∃ F : Family K, F.Good c g D ε := by
  filter_upwards [exists_setup (K := K) hD hε, Rate.small (by norm_num : (0:ℝ) < 1/10)]
    with g h hs
  obtain ⟨a, ha⟩ := Angle.exists_angle (g.r_pos (-1000000000))
    ((g.r_strictMono.monotone (by decide)).trans hs)
  obtain ⟨P, rfl, hP⟩ := h a
  exact ⟨_, good hp P hP ha⟩

end OAI.NumberTheory.Beal.Width
