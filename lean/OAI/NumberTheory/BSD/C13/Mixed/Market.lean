module

public import OAI.NumberTheory.BSD.C13.Mixed.Difference
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C13.Mixed

open Filter Topology

/-! ## Scalar interfaces -/

@[expose] public section

/-- Squared marker, mixed and squared unrestricted blocks are `m,b,u`. -/
structure Blocks (V : Type*) [AddCommGroup V] [Module ℚ V] where
  m : V →ₗ[ℚ] V
  b : V →ₗ[ℚ] V
  u : V →ₗ[ℚ] V
  split (x : V) : m x + b x + u x = x
  mm (x : V) : m (m x) = m x
  mu (x : V) : m (u x) = 0
  um (x : V) : u (m x) = 0
  uu (x : V) : u (u x) = u x
  ub (x : V) : u (b x) = 0
  bm (x : V) : b (m x) = 0
  bu (x : V) : b (u x) = 0
  bb (x : V) : b (b x) = b x
  mb (x : V) : m (b x) = 0

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Scaling of unrestricted variables. -/
def Blocks.scale (S : Blocks V) (t : ℚ) : V →ₗ[ℚ] V :=
  S.m + t • S.b + t^2 • S.u

/-- Geometry of the width space and its square directions. -/
structure Space (V : Type*) [AddCommGroup V] [Module ℚ V] extends Blocks V where
  Step : V → Prop
  Up : V → Prop
  m_step {x} : Step x → Step (m x)
  u_step {x} : Step x → Step (u x)
  scale_step (t : ℚ) {x} : Step x → Step (toBlocks.scale t x)
  smul_step {t : ℚ} {x} : 0 ≤ t → Step x → Step (t • x)
  up {x} : Step x → Up x
  scale_up (t : ℚ) {x} : Up x → Up (toBlocks.scale t x)
  smul_up {t : ℚ} {x} : 0 ≤ t → Up x → Up (t • x)
  complete (x : V) : ∃ p, Up p ∧ b x = b p
  gen : Generates (fun x => ∃ p, Step p ∧ b x = b p)

/-- Open region defined by marker constraints; closed under positive steps. -/
structure Region (S : Space V) where
  ok : V → Prop
  along {x y} : ok x → S.m y = S.m x → ok y
  step {x p} : ok x → S.Step p → ok (x + p)
  small {x} : ok x → ∀ p : V, ∀ᶠ t : ℚ in 𝓝 0, ok (x + t • p)

def Space.charge (S : Space V) (d : V → ℝ) (x p : V) : ℝ :=
  d (S.m x + S.u p) - d (S.m x)

/-- The price data of a cut (or subquotient) of degree `d`.
Call here uses additive rank reward t, i.e. strike −t. -/
structure Market (S : Space V) (d : V → ℝ) where
  r : V → ℝ
  call : ℝ → V → ℝ
  rank {x y} : S.m x = S.m y → r x = r y
  le (t : ℝ) (x : V) : d x + t * r x ≤ call t x
  tendsto (x : V) : Tendsto (fun t => call t x - t * r x) atTop (𝓝 (d x))
  mono (t : ℝ) {x y} : S.Up (y - x) → call t x ≤ call t y
  put (t : ℝ) {x y} : S.Up (y - x) → r x = r y → call t y - call t x ≤ d y - d x
  twist (x p : V) (t : ℚ) : d (x + t • S.u p) = d x + t * S.charge d x p

/-- Additional price laws for a cut: convexity (in the swap inequality)
and the existence of a complement restoring convex degree and rank. -/
structure Sound {S : Space V} (D : Region S) {d : V → ℝ} (Q : Market S d) : Prop where
  swap (t : ℝ) (x : V) {p} : S.Step p →
    Swap (Q.call t) x p ((8 : ℚ) • S.m p) ((8 : ℚ) • S.u p)
  complement : ∃ e : V → ℝ, ∃ R : Market S e,
    (∀ ⦃x p⦄, D.ok x → S.Step p → 0 ≤ diff (d + e) p p x) ∧
    ∀ ⦃x p⦄, D.ok x → S.Step p → 0 ≤ diff (Q.r + R.r) p p x

/-- Convexity of degree along squares, available for flat cuts. -/
def Region.DConvex {S : Space V} (D : Region S) (d : V → ℝ) : Prop :=
  ∀ ⦃x p⦄, D.ok x → S.Step p → 0 ≤ diff d p p x

/-- Leading coefficient candidate. -/
def Space.lead (S : Space V) (d : V → ℝ) (x : V) : ℝ :=
  (d x + d (S.scale (-1) x))/2 - d (S.m x)

end

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {S : Space V} {D : Region S} {d : V → ℝ} {Q : Market S d}

attribute [local simp]
  Blocks.mm Blocks.mu Blocks.mb Blocks.um Blocks.uu Blocks.ub Blocks.bm Blocks.bu Blocks.bb

theorem scale_def (S : Space V) (t : ℚ) (x : V) :
    S.scale t x = S.m x + t • S.b x + t^2 • S.u x := rfl

theorem charge_congr {x y p : V} (h : S.m x = S.m y) :
    S.charge d x p = S.charge d y p := by unfold Space.charge; rw [h]

theorem Market.call_twist (Q : Market S d) (t : ℝ) (x : V) {p} (hp : S.Step p) {a : ℚ} (ha : 0 ≤ a) :
    Q.call t (x + a • S.u p) ≤ Q.call t x + a * S.charge d x p := by
  have h := Q.put t (x := x) (y := x + a • S.u p)
    (by simpa using S.up (S.smul_step ha (S.u_step hp))) (Q.rank (by simp))
  rw [Q.twist] at h
  linear_combination h

theorem Market.lower0 (Q : Market S d) (x : V) : d x ≤ Q.call 0 x := by simpa using Q.le 0 x

theorem coeff_nonneg (x c : ℝ) (h : ∀ t : ℚ, 0 ≤ t → 0 ≤ c + t * x) : 0 ≤ x := by
  by_contra! hx
  obtain ⟨n, hn⟩ := exists_nat_gt (c / -x)
  replace hn := (div_lt_iff₀ (neg_pos.mpr hx)).mp hn
  have k := h n (Nat.cast_nonneg n)
  rw [Rat.cast_natCast] at k
  exact (lt_irrefl (0 : ℝ)) (by linear_combination hn + k)

theorem coeff_zero (x c : ℝ) (h : ∀ t : ℚ, 0 ≤ c + t * x) : x = 0 := by
  refine le_antisymm ?_ (coeff_nonneg _ _ fun t _ => h t)
  apply neg_nonneg.mp
  exact coeff_nonneg (-x) c fun t _ => by simpa using h (-t)

/-! ## Expansion at a marker endpoint -/

theorem Sound.convex (H : Sound D Q) (t : ℝ) (x : V) {p} (hp : S.Step p) :
    0 ≤ diff (Q.call t) p p x := by
  have h := (H.swap t (x+p+p) hp).1
  rw [d2, add_sub_cancel_right, add_sub_cancel_right] at h
  unfold diff
  linear_combination h

theorem Sound.charge_convex (H : Sound D Q) {p q} (hp : S.Step p) (hq : S.Step q) (x : V) :
    0 ≤ diff (fun y => S.charge d y q) p p x := by
  apply coeff_nonneg _ (Q.call 0 (x+p+p) + Q.call 0 x - 2 * d (x+p))
  intro t ht
  have h := H.convex 0 (x + t • S.u q) hp
  rw [diff, add_right_comm x _ p, add_right_comm (x+p) _ p] at h
  have k := Q.lower0 (x+p+t • S.u q)
  rw [Q.twist] at k
  dsimp only [diff]
  linear_combination h + 2*k + Q.call_twist 0 x hq ht + Q.call_twist 0 (x+p+p) hq ht

theorem Region.shape {f : V → ℝ} (hc : D.DConvex f)
    {x p} (hx : D.ok x) (hp : S.Step p) :
    Dyadic.Shape (fun t => f (x + t • p)) := by
  refine ⟨fun t => D.ok (x + t • p), (fun _ ht => D.step hx (S.smul_step ht hp)), ?_, ?_⟩
  · have h := Dyadic.h_lim.neg
    rw [neg_zero] at h
    exact h.eventually (D.small hx p)
  · intro t s ht hs
    dsimp only [diff]
    rw [add_smul, add_smul, ← add_assoc, ← add_assoc]
    exact hc ht (S.smul_step hs.le hp)

open BSD.C13.Mixed.Dyadic in
theorem Region.tends_zero {f : V → ℝ} (hc : D.DConvex f) {x p} (hx : D.ok x) (hp : S.Step p)
    {a : ℚ} (ha : a = 0 ∨ ∃ k : ℕ, a = 2^k) (v : ℕ → ℝ)
    (hv : Tendsto (fun n => (h n : ℝ) * v n) atTop (𝓝 0)) :
    Tendsto (fun n => v n * (f (x - (a * h n) • p) - f x)) atTop (𝓝 0) := by
  simpa only [sub_eq_add_neg, neg_smul, zero_smul, add_zero]
    using Dyadic.small (shape hc hx hp) ha v hv

open BSD.C13.Mixed.Dyadic

/-- Call expansion between two *fixed endpoint* prices, on adding
a marker and an unrestricted twist simultaneously. No continuity
uniform in the twists is assumed. -/
theorem Sound.base_expansion (H : Sound D Q) {x p q} (hx : D.ok x) (hp : S.Step p) (hq : S.Step q)
    {a : ℚ} (ha : a = 0 ∨ ∃ k : ℕ, a = 2^k)
    (k : ℕ → ℚ) (hk : ∀ n, 0 ≤ k n) :
    let y n := x - (a * h n) • p
    Tendsto (fun n => Q.call (u n) (y n + k n • S.u q)
      - u n * Q.r x - k n * S.charge d (y n) q) atTop (𝓝 (d x)) := by
  intro y
  obtain ⟨e, R, hd, hr⟩ := H.complement
  have ltd : Tendsto (fun n => (d + e) (y n)) atTop (𝓝 ((d + e) x)) := by
    have aux := Region.tends_zero (D := D) (f := d + e) hd
      hx hp ha (fun _ => 1) (by simpa using hcast_lim)
    rw [← zero_add ((d + e) x)]
    simpa using aux.add_const ((d + e) x)
  have ltr := Region.tends_zero (D := D) (f := Q.r + R.r) hr
      hx hp ha u hu_lim
  have up (n : ℕ) : S.Up (x - y n) := by
    have : 0 ≤ a := ha.elim (fun h => h.ge) (by rintro ⟨_,rfl⟩; positivity)
    rw [show x - y n = _ from sub_sub_cancel _ _]
    exact S.up (S.smul_step (mul_nonneg this (h_pos n).le) hp)
  have lower := (ltd.add ltr).sub ((R.tendsto x).comp u_lim)
  rw [add_zero, show (d + e) x - e x = d x from add_sub_cancel_right ..] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower ((Q.tendsto x).comp u_lim) ?_ ?_
  · intro n
    have h₀ := Q.le (u n) (y n + k n • S.u q)
    rw [Q.twist, Q.rank (x := y n + _) (y := y n) (by simp)] at h₀
    have h₁ := (R.le (u n) (y n)).trans (R.mono (u n) (up n))
    dsimp only [Pi.add_apply, Function.comp_apply]
    linear_combination h₀ + h₁
  · intro n
    dsimp only [Function.comp_apply]
    linear_combination Q.call_twist (u n) (y n) hq (hk n) + Q.mono (u n) (up n)

def Space.fee (S : Space V) (d : V → ℝ) (p x : V) : ℚ → ℝ :=
  fun t => S.charge d (x + t • S.m p) p

theorem Sound.fee_shape (H : Sound D Q) {x p} (hx : D.ok x) (hp : S.Step p) :
    Shape (S.fee d p x) :=
  Region.shape (f := fun y => S.charge d y p)
    (fun _ _ _ h => H.charge_convex h hp _) hx (S.m_step hp)

theorem fee_congr {x y p} (h : S.m x = S.m y) :
    S.fee d p x = S.fee d p y := by
  funext t
  exact charge_congr (by rw [map_add, map_add, h])

/-- Rigidity in a decomposable direction. We test the mixed row
at dyadic scale `h`, growing strike in tandem so that rank errors vanish. -/
theorem Sound.cross (H : Sound D Q) {x p} (hx : D.ok x) (hp : S.Step p) :
    diff d (S.b p) (S.b p) x = -2 * der (S.fee d p x) := by
  apply stencil (fun n => Q.call (u n))
    (fun n => h n • S.m p) (fun n => (2^n : ℚ) • S.u p) (S.b p) x
    (fun n => u n * Q.r x) (fun n => 2^n * S.charge d x p)
  · intro a b c ha hc
    let y := x + b • S.b p
    have hm : S.m y = S.m x := by simp [y]
    rw [← fee_congr hm, ← Q.rank hm, ← charge_congr (d := d) (p := p) hm]
    have hy := D.along hx hm
    have lo := H.base_expansion hy (S.m_step hp) hp ha (fun n => c * 2^n) (by intro n; positivity)
    rw [mul_comm (a : ℝ) c, mul_assoc]
    apply (lo.sub ((expand (H.fee_shape hy hp) ha).const_mul (c : ℝ))).congr
    intro n
    simp only [Space.fee, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, smul_smul]
    push_cast
    dsimp [y]
    ring
  · filter_upwards with n
    have hz : S.Step (h n • S.m p + S.b p + (2^n : ℚ) • S.u p) := by
      have hm : h n * 2^n = 1 := by unfold h; rw [← mul_pow]; norm_num
      have hk : h n * (2^n)^2 = 2^n := by rw [sq, ← mul_assoc, hm, one_mul]
      have hs := S.smul_step (h_pos n).le (S.scale_step (2^n) hp)
      simpa only [scale_def, smul_add, smul_smul, hm, hk, one_smul] using hs
    simpa using H.swap (u n) _ hz

/-! ## Quadratic dependence -/

def slice (S : Space V) (d : V → ℝ) (x : V) : V → ℝ :=
  fun y => -d (S.m x + S.b y)

theorem Market.twist_one (Q : Market S d) (x p : V) :
    d (x + S.u p) = d x + S.charge d x p := by simpa using Q.twist x p 1

theorem Market.lb (Q : Market S d) (x : V) : QuadLower (slice S d x) := by
  intro a y
  obtain ⟨p, hp, be⟩ := S.complete a
  refine ⟨S.charge d x p, fun t ht => ?_⟩
  let z := S.m x + S.b y + t⁻¹ • S.m p
  refine ⟨-Q.call 0 z, fun n => ?_⟩
  let w := S.m x + S.b (y + n • a)
  let w' := w + (-t*n^2 : ℚ) • S.u p
  have e : z - w' = t⁻¹ • S.scale (-t*n) p := by
    dsimp only [z,w',w]
    rw [map_add, map_zsmul, be, scale_def, smul_add, smul_add, smul_smul, smul_smul]
    have h₁ : t⁻¹ * (-t*n) = -n := by
      linear_combination -(n : ℚ) * inv_mul_cancel₀ ht.ne'
    have h₂ : t⁻¹ * (-t*n)^2 = t*n^2 := by
      linear_combination t * (n : ℚ)^2 * inv_mul_cancel₀ ht.ne'
    rw [h₁, h₂, ← Int.cast_smul_eq_zsmul ℚ]
    module
  have k : d w' ≤ Q.call 0 z :=
    (Q.lower0 _).trans (Q.mono 0 (by
      rw [e]; exact S.smul_up (by positivity) (S.scale_up _ hp)))
  rw [Q.twist, charge_congr (x := w) (y := x) (by simp [w])] at k
  push_cast at k
  change _ ≤ -d w + _
  linear_combination k

def Region.Rigid (D : Region S) (d : V → ℝ) : Prop :=
  ∀ ⦃x p⦄, D.ok x → S.Step p → ∀ y z : V,
    diff d (S.b p) (S.b p) (S.m x + S.b y) = diff d (S.b p) (S.b p) (S.m x + S.b z)

theorem Sound.rigid (H : Sound D Q) : D.Rigid d := by
  intro x p hx hp y z
  have k (y) : S.m (S.m x + S.b y) = S.m x := by simp
  rw [H.cross (D.along hx (k y)) hp, H.cross (D.along hx (k z)) hp,
    fee_congr (k y), fee_congr (k z)]

theorem Region.Rigid.sub {e} (hd : D.Rigid d) (he : D.Rigid e) : D.Rigid (d-e) := by
  intro x p hx hp y z
  have a := hd hx hp y z
  have b := he hx hp y z
  dsimp only [diff, Pi.sub_apply] at *
  linear_combination a - b

theorem diff_slice (S : Space V) (d : V → ℝ) (x a y : V) :
    diff (slice S d x) a a y = -diff d (S.b a) (S.b a) (S.m x + S.b y) := by
  simp only [diff, slice, map_add, ← add_assoc]
  ring

/-- Dependence on an arbitrary mixed direction: quadratic with
nonpositive second difference, whose value depends only on the marker block. -/
theorem Market.path (Q : Market S d) (R : D.Rigid d)
    {x} (hx : D.ok x) (p : V) :
    ∃ c : ℝ, c ≤ 0 ∧
      diff d (S.b p) (S.b p) (S.m x) = 2 * c ∧
      ∀ y : V, S.m y = S.m x →
        ∃ a : ℝ, ∀ t : ℚ, d (y + t • S.b p) = d y + t * a + (t : ℝ)^2 * c := by
  obtain ⟨l, B, _sym, nn, cf, val⟩ :=
    linear_quadratic _ (Q.lb x) S.gen (by
      rintro a ⟨q,hq,e⟩ y z
      rw [diff_slice, diff_slice, e, R hx hq y z])
  refine ⟨-B p p, neg_nonpos.mpr (nn p), ?_, ?_⟩
  · have h := cf p p 0
    rw [diff_slice, map_zero, add_zero] at h
    linear_combination -h
  · intro y hm
    refine ⟨-(l p + B p y + B y p), fun t => ?_⟩
    have k : y = S.m x + S.b y + S.u y := by rw [← hm, S.split]
    have j : y + t • S.b p = S.m x + S.b (y + t • p) + S.u y := by
      rw [map_add, map_smul, ← add_assoc, add_right_comm _ _ (S.u y), ← k]
    have ch : S.charge d (S.m x + S.b (y + t • p)) y =
        S.charge d (S.m x + S.b y) y := charge_congr (by simp)
    rw [j, congrArg d k, Q.twist_one, Q.twist_one, ch]
    have h := val (y + t • p)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def] at h
    have g := val y
    dsimp only [slice] at h g
    linear_combination g - h

theorem Market.path_scale (Q : Market S d) (R : D.Rigid d)
    {x} (hx : D.ok x) (p : V) :
    ∃ c : ℝ, c ≤ S.charge d x p ∧
      diff d (S.b p) (S.b p) (S.m x) = 2 * (c - S.charge d x p) ∧
      ∀ y : V, S.m y = S.m x →
        ∃ a : ℝ, ∀ t : ℚ,
          d (y + (S.scale t p - S.m p)) = d y + t * a + (t : ℝ)^2 * c := by
  obtain ⟨c, hc, e, h⟩ := Q.path R hx p
  refine ⟨c + S.charge d x p, add_le_of_nonpos_left hc, by rw [add_sub_cancel_right, e], ?_⟩
  intro y hm
  obtain ⟨a, ha⟩ := h y hm
  refine ⟨a, fun t => ?_⟩
  have ch : S.m (y + t • S.b p) = S.m x := by simp [hm]
  rw [scale_def, add_assoc, add_sub_cancel_left, ← add_assoc, Q.twist, charge_congr ch, ha,
    Rat.cast_pow, mul_add]
  ring

theorem Market.lead_path (Q : Market S d) (R : D.Rigid d) {p} (hp : D.ok p) :
    S.lead d p ≤ S.charge d p p ∧
      ∀ x : V, S.m x = S.m p →
        ∃ a : ℝ, ∀ t : ℚ,
          d (x + (S.scale t p - S.m p)) = d x + t * a + (t : ℝ)^2 * S.lead d p := by
  obtain ⟨c, hc, _, h⟩ := Q.path_scale R hp p
  have : S.lead d p = c := by
    obtain ⟨a, ha⟩ := h _ (S.mm p)
    simp only [add_sub_cancel] at ha
    have k := ha 1
    rw [scale_def, one_smul, one_pow, one_smul, S.split] at k
    unfold Space.lead
    rw [k, ha]
    push_cast
    ring
  rw [this]
  exact ⟨hc, h⟩

/-! ## Stronger rigidity for flat families -/

theorem diff_twist (Q : Market S d) (x p q : V) (t : ℚ) :
    diff d p p (x + t • S.u q) =
      diff d p p x + t * diff (fun y => S.charge d y q) p p x := by
  dsimp only [diff]
  rw [add_right_comm x _ p, add_right_comm (x+p), Q.twist, Q.twist, Q.twist]
  ring

theorem charge_affine (Q : Market S d) (F : D.DConvex d)
    {x p} (hx : D.ok x) (hp : S.Step p) (q : V) :
    diff (fun y => S.charge d y q) p p x = 0 := by
  apply coeff_zero _ (diff d p p x)
  intro t
  rw [← diff_twist Q]
  exact F (D.along hx (by simp)) hp

theorem charge_marker (x p : V) : S.charge d (x + S.m p) p = S.charge d (x+p) p :=
  charge_congr (by simp)

theorem cross_flat (H : Sound D Q) (F : D.DConvex d)
    {x p} (hx : D.ok x) (hp : S.Step p) :
    diff d (S.b p) (S.b p) x = -2 * (S.charge d (x+p) p - S.charge d x p) := by
  rw [H.cross hx hp, der_aff (H.fee_shape hx hp)]
  · simp [Space.fee, charge_marker]
  refine Region.shape (f := fun y => -S.charge d y p) ?_ hx (S.m_step hp)
  intro y q hy hq
  have e := charge_affine Q F hy hq p
  dsimp only [diff] at *
  linear_combination e

omit [Module ℚ V] in
theorem diff_swap (f : V → ℝ) (a b x : V) :
    diff (diff f a a) b b x = diff (diff f b b) a a x := by
  simp only [diff]
  rw [add_right_comm (x+b) b a, add_right_comm (x+b+a) b a,
      add_right_comm x b a, add_right_comm (x+a) b a]
  ring

theorem cross_affine (H : Sound D Q) (F : D.DConvex d)
    {x p q} (hx : D.ok x) (hp : S.Step p) (hq : S.Step q) :
    diff (diff d p p) (S.b q) (S.b q) x = 0 := by
  rw [diff_swap, diff, cross_flat H F (D.step (D.step hx hp) hp) hq,
    cross_flat H F (D.step hx hp) hq, cross_flat H F hx hq,
    add_right_comm (x+p) p q, add_right_comm x p q]
  have a := charge_affine Q F (D.step hx hq) hp q
  have b := charge_affine Q F hx hp q
  dsimp only [diff] at a b
  linear_combination -2*a + 2*b

/-- Varying cross blocks, the second difference is nonnegative
and affine along generators, hence constant. -/
theorem diff_marker (H : Sound D Q) (F : D.DConvex d)
    {x p} (hx : D.ok x) (hp : S.Step p) :
    diff d p p x = diff d p p (S.m x) := by
  let f (y : V) := diff d p p (S.m x + S.b y)
  have ok (y) : D.ok (S.m x + S.b y) := D.along hx (by simp)
  have fc : f x = f 0 := by
    apply const_of_gen _ S.gen
    rintro a ⟨q,hq,e⟩
    apply shift_eq_of_concave _ _ 0 (fun y => F (ok y) hp)
    intro y
    rw [diff]
    simp only [map_add, ← add_assoc, e]
    exact (cross_affine H F (ok y) hp hq).le
  have h := diff_twist Q (S.m x + S.b x) p x 1
  rw [one_smul, S.split, charge_affine Q F (ok x) hp x, mul_zero, add_zero] at h
  exact h.trans (by simpa [f] using fc)

theorem step_path (H : Sound D Q) (F : D.DConvex d)
    {x p} (hx : D.ok x) (hp : S.Step p) :
    ∃ a : ℝ, ∀ t : ℚ, d (x + S.scale t p) =
      d (x + S.m p) + t * a + (t : ℝ)^2 * S.charge d x p := by
  obtain ⟨c, _, hc, k⟩ := Q.path_scale H.rigid (D.step hx hp) p
  have he := charge_affine Q F hx hp p
  rw [cross_flat H F (D.along (D.step hx hp) (S.mm _)) hp,
    charge_congr (x := S.m (x+p) + p) (y := x+p+p)
      (by rw [map_add, S.mm, ← map_add]), charge_congr (S.mm (x+p))] at hc
  dsimp only [diff] at he
  have e : c = S.charge d x p := by linear_combination -hc/2 - he
  rw [← e]
  obtain ⟨a,ha⟩ := k (x + S.m p) (by simp)
  exact ⟨a, fun t => by rw [← ha, add_assoc, add_sub_cancel]⟩

theorem charge_double (Q : Market S d) (x p : V) :
    S.charge d x (p+p) = 2 * S.charge d x p := by
  have h := Q.twist x p 2
  rw [two_smul, ← map_add, Q.twist_one, Rat.cast_ofNat] at h
  exact add_left_cancel h

theorem step_marker (H : Sound D Q) (F : D.DConvex d)
    {x p} (hx : D.ok x) (hp : S.Step p) :
    diff d p p x = diff d (S.m p) (S.m p) x := by
  obtain ⟨a, ha⟩ := step_path H F hx hp
  have hpp := S.smul_step (t := 2) (by decide) hp
  rw [two_smul] at hpp
  obtain ⟨b, hb⟩ := step_path H F hx hpp
  have k (t : ℚ) : diff d (S.m p) (S.m p) x + t * (b - 2*a) =
      diff d (S.scale t p) (S.scale t p) x := by
    conv_rhs => rw [diff, add_assoc, ← map_add, hb, ha, charge_double Q, map_add, ← add_assoc]
    rw [diff]
    ring
  have e := coeff_zero (b-2*a) (diff d (S.m p) (S.m p) x) fun t => by
    rw [k]; exact F hx (S.scale_step t hp)
  simpa [e, scale_def, S.split] using (k 1).symm

/-! ## Results -/

public theorem Sound.leading_scale_shift (H : Sound D Q)
    {x w} (hw : D.ok w) (h : S.m x = S.m w) :
    ∃ a : ℝ, ∀ t : ℚ, d (x + (S.scale t w - S.m w)) =
      d x + t * a + (t : ℝ)^2 * S.lead d w :=
  (Q.lead_path H.rigid hw).2 x h

public theorem Sound.leading_le (H : Sound D Q) {x} (hx : D.ok x) :
    S.lead d x ≤ S.charge d x x :=
  (Q.lead_path H.rigid hx).1

/-- Leading parts of the negative degree, mixed block only, compare
in PSD order for nested cuts: we just need a market for the difference. -/
public theorem Sound.leading_compare (H : Sound D Q)
    {e} {P : Market S e} (G : Sound D P) (M : Market S (d-e))
    {x} (hx : D.ok x) (hu : S.u x = 0) : S.lead d x ≤ S.lead e x := by
  have k := (M.lead_path (H.rigid.sub G.rigid) hx).1
  rw [Space.charge, hu, add_zero, sub_self] at k
  dsimp only [Space.lead, Pi.sub_apply] at *
  linear_combination k

public theorem Sound.second (H : Sound D Q) (F : D.DConvex d)
    {x p} (hx : D.ok x) (hp : S.Step p) :
    diff d p p x = diff d (S.m p) (S.m p) (S.m x) :=
  (step_marker H F hx hp).trans (diff_marker H F hx (S.m_step hp))

public theorem Sound.affine (H : Sound D Q) (F : D.DConvex d)
    {x p} (hx : D.ok x) (hp : S.Step p) :
    diff (S.lead d) p p x = 0 := by
  have a := H.second F hx hp
  have m (x : V) : S.m (S.scale (-1) x) = S.m x := by simp [scale_def]
  have b := H.second F (D.along hx (m x)) (S.scale_step (-1) hp)
  rw [m, m] at b
  simp only [diff, Space.lead, map_add] at *
  linear_combination (a+b)/2

end OAI.NumberTheory.BSD.C13.Mixed
