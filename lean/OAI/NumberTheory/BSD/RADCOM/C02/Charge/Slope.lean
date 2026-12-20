module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Counters

/-! # Secant bound: convexity under a change of scores at a single site -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.RankCircuits Bose Aero
open Real Matrix


variable {S : Type} {t : ℝ} (u : Arch S t)
variable {p : S} {X : Type} [Finite X] {L : Layout S X} {f : X → ℝ}

lemma split_slope (ht : 0 < t) (hf : L.At p f) (T : X → ℂ)
    {r : ℝ} (hr : 1 ≤ r)
    (h : u.val L (fun x => glow t (r * f x) * T x) ≤ u.val L T)
    {s : Finset S} (hs : s.Nonempty) (hl : L.supp ⊆ s) :
    u.val L (fun x => glow t (f x) * T x) ≤
      u.val L T + (u.width s * log 2 : ℝ) := by
  let U x := glow t (r * f x) * T x
  let neg x := if f x ≤ 0 then glow t (f x) else 0
  let pos x := if f x ≤ 0 then 0 else glow t ((1-r) * f x)
  have e : (fun x => glow t (f x) * T x) = T * neg + U * pos := by
    ext x
    by_cases hx : f x ≤ 0
    · simp [neg, pos, hx, mul_comm]
    · simp [neg, pos, hx, U]
      rw [mul_right_comm, ← glow_add]
      ring_nf
  rw [e]
  refine (u.val_add_le hs hl ..).trans (add_le_add (max_le ?_ ?_) le_rfl)
  · refine u.val_le_of_pull_mul (g := neg) (by exact fun _ _ _ h => h)
      Function.injective_id (Layout.At.pure (s := p) ?_) ?_ (fun _ => rfl)
    · intro x y h; unfold neg; rw [hf x y h]
    · intro x; change ‖neg x‖ ≤ 1
      unfold neg
      split
      · rw [glow_norm, exp_le_one_iff]; exact mul_nonpos_of_nonneg_of_nonpos ht.le ‹_›
      · simp
  · refine le_trans (u.val_le_of_pull_mul (g := pos) (by exact fun _ _ _ h => h)
      Function.injective_id (Layout.At.pure (s := p) ?_) ?_ (fun _ => rfl)) h
    · intro x y h; unfold pos; rw [hf x y h]
    · intro x; change ‖pos x‖ ≤ 1
      unfold pos
      split
      · simp
      · rw [glow_norm, exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos ht.le
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (by linarith))

lemma pump {a b : WithBot ℝ} {c : ℝ} (h : ∀ n : ℕ, n • a ≤ n • b + c) : a ≤ b := by
  cases a
  · exact bot_le
  cases b
  · simpa using h 1
  rename_i a b
  rw [WithBot.coe_le_coe]
  by_contra! hba
  obtain ⟨n,hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (sub_pos.mpr hba)] at hn
  specialize h n
  rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add,
    WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at h
  linarith

lemma val_slope (ht : 0 < t) (hf : L.At p f) (T : X → ℂ)
    {r : ℝ} (hr : 1 ≤ r)
    (h : u.val L (fun x => glow t (r * f x) * T x) ≤ u.val L T) :
    u.val L (fun x => glow t (f x) * T x) ≤ u.val L T := by
  classical
  let s := insert p L.finite_supp.toFinset
  have hl : L.supp ⊆ s := fun x hx => by simp [s, hx]
  apply pump (c := u.width s * log 2)
  intro n
  let g (x : Fin n → X) := ∑ i, f (x i)
  have hg : (L.pow n).At p g := fun _ _ e =>
    Finset.sum_congr rfl (fun i _ => hf _ _ (e i))
  have E (a : ℝ) : u.val (L.pow n) (fun x => glow t (a * g x) * tpow T n x) =
      n • u.val L (fun x => glow t (a * f x) * T x) := by
    rw [← u.val_tpow]
    congr 1; ext
    simp [tpow, tpi, glow, g, Finset.mul_sum, exp_sum, Finset.prod_mul_distrib]
  have one := E 1
  simp only [one_mul] at one
  rw [← one, ← u.val_tpow]
  refine split_slope u ht hg _ hr ?_ (by simp [s]) ((L.supp_pow n).trans hl)
  rw [E, u.val_tpow]
  exact nsmul_le_nsmul_right h n

variable [Nonempty X] {α : Type}

lemma post_slope (ht : 0 < t) (hf : L.At p f) (T : X → α → ℂ)
    {r : ℝ} (hr : 1 ≤ r)
    (h : post (plain u) L (fun x => glow t (r * f x) • T x) ≤ post (plain u) L T) :
    post (plain u) L (fun x => glow t (f x) • T x) ≤ post (plain u) L T := by
  refine asset_le fun R => ?_
  have E (g : X → α → ℂ) :
      run R (post (plain u) L g) = Blunt.value u (Device.read R (baseDev L g)) :=
    run_mint ..
  rcases finite_or_infinite R.X with _|_
  swap
  · rw [E, Blunt.infinite]; exact bot_le
  have hh := run_le_run R h
  simp only [E, Blunt.value_read, map_smul, smul_eq_mul,
    (EReal.addLECancellable_coe _).add_le_add_iff_right,
    ScoreSector.embedBot_le] at hh ⊢
  exact val_slope u ht (L := R.loc.prod L) (p := p) (f := fun x => f x.2)
    (fun _ _ e => hf _ _ e.2) _ hr hh

lemma slip_slope (ht : 0 < t) {I J : Type} [Finite I] [Finite J] [Nonempty I] [Nonempty J]
    (p q : S) (F : α → Matrix J I ℂ) (a f : I → ℝ) (b : J → ℝ)
    {r c : ℝ} (hr : 1 ≤ r)
    (h : Inc ((window u ht).slip p q F a b)
      ((window u ht).slip p q F (fun i => a i + r * f i) b) (r * c)) :
    Inc ((window u ht).slip p q F a b)
      ((window u ht).slip p q F (fun i => a i + f i) b) c := by
  let L := (Layout.atom p I).prod (Layout.atom q J)
  let T (x : I × J) (k : α) := glow t (a x.1 + b x.2) * F k x.2 x.1
  let g (x : I × J) := f x.1 - c
  have hg : L.At p g := by intro x y e; unfold g; rw [e.1 rfl]
  have iff (s : ℝ) :
      Inc ((window u ht).slip p q F a b)
          ((window u ht).slip p q F (fun i => a i + s * f i) b) (s * c) ↔
      post (plain u) L (fun x => glow t (s * g x) • T x) ≤ post (plain u) L T := by
    unfold Inc
    rw [← neg_neg (s*c), ← coin_move]
    change post (plain u) L
      (fun x k => glow t (a x.1 + s * f x.1 + b x.2) * F k x.2 x.1) +
        coin (-(s * c)) ≤ post (plain u) L T ↔ _
    rw [post_coin u ht]
    apply iff_of_eq; congr 2
    ext x k
    simp only [T, Pi.smul_apply, smul_eq_mul, g]
    rw [← mul_assoc, ← mul_assoc (glow t (s * _)), ← glow_add, ← glow_add]
    ring_nf
  have one := iff 1
  simp only [one_mul] at one
  exact one.mpr (post_slope u ht hg T hr ((iff r).mp h))

end OAI.NumberTheory.BSD.RADCOM.Charge
