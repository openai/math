module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot.Lot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Series

/-!
# Comparing lattices, II

Taking the volume and delta calculations as inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot
open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)

variable {p : Primes} {u : ℕ}

open Filter Delta

local notation "λZ" => algebraMap (Z p) (Sky p)
local notation "ζ" => Dial.«ζ» (dial p)

/-- Finite-level estimates on the logarithm image L and kernel. -/
structure Launch (p : Primes) (u : ℕ)
    (L : ℕ → Submodule (Z p) (Sky p)) (ker : ℕ → ℕ) : Prop where
  pos : 0 < u
  mono : Monotone L
  deep_le (n) : deep p n ≤ L n
  volume (n) :
    p.val * ker n * co (L n) (deep p n) = u * co (ball p n) (deep p n)
  finite (n) : co (ball p n) (deep p n) ≠ 0
  pull (i : ℕ) (c d : Z p) (hc : (u : Z p) ∣ i - c) (n : ℕ) :
    let f := algebraMap (Z p) (Sky p)
    let z := (dial p).«ζ»
    ∃ w : ℕ → Sky p, w 0 = 0 ∧ w n ∈ L n ∧
      ∀ m ≤ n, p.val * w m - (p.val + 1 - u : Sky p) * w (m-1) + w (m-2) =
        p.val * (pulse i (f c) (z m) - f d * pulse i (f c) (z (m-1)))

variable {L : ℕ → Submodule (Z p) (Sky p)} {ker : ℕ → ℕ}
variable (q : Cut p u)

private theorem p_ne : (p.val : Sky p) ≠ 0 :=
  Nat.cast_ne_zero.mpr p.property.ne_zero

/-- Membership via recurrence on the second factor (only in ordinary case is a
factor removed). -/
private theorem pull_cut (l : Launch p u L ker) (i : ℕ) (c : Z p)
    (hc : (u : Z p) ∣ i - c) (n : ℕ) (x : ℕ → Sky p) (hz : x 0 = 0)
    (recX : ∀ m ≤ n, p.val * x m - λZ q.r * x (m-1) - λZ q.s * x (m-2) =
      p.val * pulse i (λZ c) (ζ m)) :
    x n ∈ L n := by
  obtain ⟨w,wz,wn,recW⟩ := l.pull i c q.d hc n
  suffices ∀ m ≤ n, x m = w m by rwa [this n le_rfl]
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hn
    · exact hz.trans wz.symm
    apply mul_left_cancel₀ p_ne
    have wrec := recW m hm
    rw [← ih (m-1) (by omega) (by omega), ← ih (m-2) (by omega) (by omega)] at wrec
    have old := recX (m-1) (by omega)
    rw [Nat.sub_sub, Nat.sub_sub] at old
    norm_num only [Nat.reduceAdd] at old
    have h1 := congrArg λZ q.linear
    have h2 := congrArg λZ q.quad
    have h3 := congrArg λZ q.cubic
    simp only [map_add, map_mul, map_natCast, map_sub, map_one, map_zero] at h1 h2 h3
    linear_combination recX m hm - λZ q.d * old - wrec +
      x (m-1) * h1 - x (m-2) * h2 - x (m-3) * h3

private theorem shift_act {b n : ℕ} {g : A p} (hb : spin p g (ζ n) = ζ n ^ b)
    {m : ℕ} (hm : m ≤ n) (k : ℕ) :
    spin p g (ζ (m-k)) = ζ m ^ (p.val^k*b) := by
  rw [pow_mul, ζ_pow_pow, show m-k = n-(n-(m-k)) from by omega, ← ζ_pow_pow, map_pow, hb, pow_right_comm]

namespace Cut

def v (g : A p) (m : ℕ) : Sky p := q.D g m - q.D 1 0

theorem v_zero (g : A p) : q.v g 0 = 0 := by rw [v, D_zero q g, sub_self]

theorem v_rec (g : A p) (m : ℕ) :
    p.val * q.v g m - λZ q.r * q.v g (m-1) - λZ q.s * q.v g (m-2) =
      p.val * (spin p g (ζ m) - 1) := by
  have base := q.D_base 1
  rw [Algebra.smul_def, map_sub, map_sub, map_natCast] at base
  have step := q.D_rec g m
  rw [nsmul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Algebra.smul_def] at step
  unfold v
  linear_combination step - base

theorem v_one (g : A p) : q.v g 1 = spin p g (ζ 1) - 1 := by
  apply mul_left_cancel₀ p_ne
  simpa [v_zero] using q.v_rec g 1

variable (l : Launch p u L ker)
include l

theorem v_mem (n k b : ℕ) (g : A p) (hb : spin p g (ζ n) = ζ n ^ b)
    (c : Z p) (hc : (u : Z p) ∣ (p.val^k*b : ℕ) - c) :
    q.v g (n-k) - c • q.v 1 n ∈ L n := by
  rw [Algebra.smul_def]
  refine pull_cut q l (p.val^k*b) c hc n
    (fun m => q.v g (m-k) - λZ c * q.v 1 m) (by simp [v_zero]) (fun m hm => ?_)
  have sh := q.v_rec g (m-k)
  rw [shift_act hb hm, show m-k-1 = m-1-k from by omega, show m-k-2 = m-2-k from by omega] at sh
  have r := q.v_rec 1 m
  rw [map_one,AlgEquiv.one_apply] at r
  unfold pulse
  linear_combination sh - λZ c * r

theorem v_union (g : A p) (m : ℕ) : q.v g m ∈ ⨆ n, L n := by
  obtain ⟨k,hk⟩ := dvd_power (Nat.cast_ne_zero (R := Z p) |>.mpr l.pos.ne')
  have h := q.v_mem l (m+k) k _ g (act_zeta _ g) 0 (by
    rw [sub_zero, Nat.cast_mul, Nat.cast_pow]
    exact dvd_mul_of_dvd_left hk _)
  rw [Nat.add_sub_cancel,zero_smul, sub_zero] at h
  exact le_iSup L _ h

theorem D_start : q.D 1 0 ∈ ⨆ n, L n := by
  rw [q.D_zero_mem]
  have : ∑ b : Deck p 1, ((dial p).seat 1 b⁻¹ (ζ 1) - 1) ∈ ⨆ n, L n :=
    sum_mem (fun b _ => (q.v_one _).symm ▸ q.v_union l (up 1 b⁻¹) 1)
  rw [Finset.sum_sub_distrib, fiber_ζ_one, Finset.sum_const, Finset.card_univ, deck_size p 0, pow_zero,
    one_mul,nsmul_one, Nat.cast_sub p.property.pos, Nat.cast_one] at this
  convert neg_mem this using 1
  ring

theorem pile_union : pile q.r q.s ≤ ⨆ n, L n := by
  rw [pile_le_iff]
  intro n g
  change q.D g n ∈ ⨆ m, L m
  rw [← sub_add_cancel (q.D g n) (q.D 1 0)]
  exact add_mem (q.v_union l g n) (q.D_start l)

theorem cyclic_bound (n : ℕ) (h : q.D 1 0 ∈ L n) : co (q.R n) (L n) ∣ u := by
  refine cyclic _ _ (q.v 1 n) _ l.pos.ne' ?_ (q.R_le (fun m hm g => ?_))
  · have t := q.v_mem l n 0 1 1 (by simp) (1-u) (by simp)
    simpa [sub_smul,Nat.cast_smul_eq_nsmul] using t
  · let b := (reduce p n g).val.val
    let k := n-m
    let c : Z p := (p.val^k*b : ℕ)
    have t := q.v_mem l n k b g (act_zeta ..) c (by rw [sub_self]; exact dvd_zero _)
    rw [show n-k=m from by dsimp [k]; omega] at t
    refine Submodule.mem_sup.mpr ⟨_,add_mem t h,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,?_⟩
    unfold v; abel

theorem bound :
    ∀ᶠ n in atTop, co (L n) (pile q.r q.s) * ker n ∣ u^2 := by
  obtain ⟨m,hm⟩ := (Submodule.mem_iSup_of_directed L l.mono.directed_le).mp (q.D_start l)
  filter_upwards [eventually_ge_atTop m] with n hn
  have dvd : co (L n) (pile q.r q.s) ∣ co (L n) (q.R n) :=
    AddSubgroup.relIndex_dvd_of_le_left _ (q.R_pile n)
  exact (mul_dvd_mul_right dvd _).trans (chase _ _ _ _ (l.deep_le n) (q.deep_R n)
    (l.volume n) (l.finite n) (q.thick n) (q.cyclic_bound l n (l.mono hn hm)))

include q in
theorem bound_ker : ∀ᶠ n in atTop, ker n ∣ u^2 :=
  (q.bound l).mono (fun _ h => (dvd_mul_left ..).trans h)

theorem bound_co : ∀ᶠ n in atTop, co (L n) (pile q.r q.s) ∣ u^2 :=
  (q.bound l).mono (fun _ h => (dvd_mul_right ..).trans h)

theorem earns (t : Basin p) (he : t.floor = ⨆ n, L n) : Earns q.r q.s t := by
  rw [Earns, he]
  exact ⟨q.pile_union l,union_bound _ L l.mono _ (pow_ne_zero _ l.pos.ne') (q.bound_co l)⟩

theorem eq_union (h : IsUnit (u : Z p)) : pile q.r q.s = ⨆ n, L n := by
  refine le_antisymm (q.pile_union l) (iSup_le (fun m => ?_))
  obtain ⟨n,hn,b⟩ := ((eventually_ge_atTop m).and (q.bound_co l)).exists
  apply (l.mono hn).trans
  apply unit_bound
  have un : IsUnit ((u^2 : ℕ) : Z p) := by rw [Nat.cast_pow]; exact h.pow _
  rw [isUnit_iff_dvd_one] at un ⊢
  exact (Nat.cast_dvd_cast b).trans un

end Cut

theorem Launch.bound_ker (l : Launch p u L ker) : ∀ᶠ n in atTop, ker n ∣ u^2 := by
  let a : ℤ := p.val + 1 - u
  by_cases h : (p.val : ℤ) ∣ a
  · exact (supers rfl h).bound_ker l
  · obtain ⟨α,hα⟩ := unitRoot_exists h
    exact (ord rfl hα).bound_ker l

theorem Launch.learn (l : Launch p u L ker) (t : Basin p) (he : t.floor = ⨆ n, L n)
    {a : ℤ} (hu : a = p.val + 1 - (u : ℤ)) :
    (∀ α : Z p, UnitRoot a α → Earns (α : K p) 0 t) ∧
    ((p.val : ℤ) ∣ a → pile (a : K p) (-1) = t.floor) := by
  constructor
  · intro α h
    simpa [ord] using (ord hu h).earns l t he
  · intro h
    rw [he]
    simpa [supers] using (supers hu h).eq_union l (supers_unit hu h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot
