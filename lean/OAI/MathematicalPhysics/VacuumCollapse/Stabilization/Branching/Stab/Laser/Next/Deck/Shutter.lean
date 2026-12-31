module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Screen
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Heat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

open scoped Names

open_stabilization_methods

/-!
# Setting the WKB window

Provides `Deck.ScreenAPI`. Use smooth masks tied to ray label radius
and age, and splice the phase into an ordinary smooth field on the collar.
Our retarded solvers are exact on young rays. We can afford many powers of
the moderate exponential weight (`w`), which dominates the jet costs from
`Fare`, while still enjoying strong exponential decay of amplitude on old
rays.

Proof trail for this API:
* `Lane`: transported label framework;
* `Return`: raw lane solver and identities;
* `Long.Jet`: scale-explicit jet estimates and Duhamel;
* `Fare`: solver estimates conditional on kernel tests;
* `Heat`: kernel tests for the amplitude potential, comparing to the
  half-density propagator.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace Shutter
open scoped SmoothBranching.Ultra.Grow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Window, masks and weights -/

section
variable (d : Deck) (q : ℕ) (K : ℝ)

def span := Long q * Real.log K

/-- Masks for both tasks; vanish locally off the open lane. -/
def mask (T : ℝ) : Scalar := fun x =>
  Real.smoothTransition (13 - 2 * d.beam.ρ x) *
  Real.smoothTransition (T - d.beam.age x)

def ret (T : ℝ) (B : Sp → E →L[ℝ] E) : (Pad → E) →ₗ[ℝ] (Pad → E) where
  toFun f z := mask d T z.1 • d.pass B f z
  map_add' f g := by funext; simp only [map_add, Pi.add_apply, smul_add]
  map_smul' c f := by funext; simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_comm c]

def lift : Scalar →ₗ[ℝ] (Pad → ℝ) where
  toFun f z := f z.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def limit : (Pad → ℝ) →ₗ[ℝ] Scalar where
  toFun f x := f (x, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def band := {x ∈ d.lane | d.beam.age x ≤ 3 * span q K}

open Classical in
def clock : Scalar := fun x => if x ∈ band d q K then d.wait x else 0

def flange : Scalar := fun x =>
  if d.rate ≤ 0 then 1 else Real.smoothTransition (5 - 2 * d.h x)

def length := 3 * span q K

def window : Screen where
  age := 0
  ρ x := if d.beam.ρ x ≤ 1 ∧ d.beam.age x ≤ span q K then 0
    else if d.beam.ρ x < 6 ∧ d.beam.age x < 2 * span q K then 3 else 10
  φ x := flange d x * d.beam.φ x +
    (1 - flange d x) * (mask d (length q K) x * d.beam.φ x)
  amp := ret d (span q K) d.lamp
  phase := limit.comp ((ret d (length q K) 0).comp lift)
  w x := Real.exp (fareRate q 12 * clock d q K x)
  H x := Real.exp (clock d q K x / 2)

end

variable {d : Deck} {q b : ℕ}

section
variable {K : ℝ} {x : Sp}

local notation "M" => span q K
local notation "s" => window d q K

structure High (d : Deck) (q : ℕ) (K : ℝ) : Prop where
  pos : 0 < K
  log : 0 < Real.log K
  hours : 2 ≤ span q K
  anchor : |d.anchor| ≤ span q K / 4

section
variable (hd : d.Firm q b)
include hd

theorem thousand : (1000 : ℝ) ≤ q :=
  Nat.ofNat_le_cast.mpr (le_trans (by decide) hd.large)

theorem high (ω : Scale) : Ev (High d q ω.K) := by
  have big := ω.huge.log (2+4*|d.anchor|) (.const _)
  filter_upwards [ω.K_pos, ω.log_pos, big] with i hp hl hi
  have hh : 2+4*|d.anchor| ≤ span q ω.K :=
    hi.le.trans (le_mul_of_one_le_left hl.le
      (by unfold Long; linarith only [thousand hd]))
  exact ⟨hp, hl, by linarith only [hh, abs_nonneg d.anchor], by linarith only [hh]⟩

theorem rate_small : (1000 * q : ℝ) * fareRate q 12 ≤ 1/2 ∧
    (1000 * q : ℝ) * fareRate q 12 * (4 * Long q) ≤ 1 ∧ fareRate q 12 ≤ 1/8 := by
  have h := thousand hd
  have hp : (0:ℝ) < q := by linarith
  have hb (n : ℕ) := pow_le_pow_left₀ (by norm_num) h n
  unfold fareRate Tiny Long
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · exact le_trans (by norm_num) (hb _)
  · exact le_trans (by norm_num) (hb _)
  · exact le_trans (by norm_num) (hb _)

omit hd in
theorem clock_eq (hx : x ∈ band d q K) : clock d q K x = d.wait x := ite_eq_left hx

theorem clock_nonneg : 0 ≤ clock d q K x := by
  unfold clock; split
  · rename_i h; exact (hd.wait_pos (d.lane_tube h.1)).le
  · exact le_rfl

theorem one_le : 1 ≤ (s).w x :=
  Real.one_le_exp_iff.mpr (mul_nonneg (hd.rate_pos _).le (clock_nonneg hd))

theorem size (g : High d q K) :
    1 ≤ (s).w x ∧ (s).w x ^ (1000*q) ≤ (s).H x ∧ (s).w x ^ (1000*q) ≤ K := by
  refine ⟨one_le hd, ?_⟩
  change Real.exp _ ^ _ ≤ Real.exp _ ∧ Real.exp _ ^ _ ≤ K
  rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  constructor
  · exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (rate_small hd).1
      (clock_nonneg hd)).trans_eq (by ring))
  apply (Real.le_log_iff_exp_le g.pos).mp
  have hc : clock d q K x ≤ (4 * Long q) * Real.log K := by
    rw [mul_assoc, ← span]
    unfold clock
    split
    · rename_i h
      unfold wait; linarith only [g.hours, h.2, (abs_le.mp g.anchor).2]
    · linarith only [g.hours]
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity) (hd.rate_pos _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left g.log.le (rate_small hd).2.1

end

/-! ## Phase agreement -/

theorem packet :
    (s).ρ x ≤ 1 ↔ d.beam.ρ x ≤ 1 ∧ d.beam.age x ≤ M := by
  simp only [window]
  split_ifs with h <;> norm_num [h]

theorem core (g : High d q K) :
    (s).ρ x < 6 ↔ d.beam.ρ x < 6 ∧ d.beam.age x < 2*M := by
  simp only [window]
  split
  · rename_i h
    exact iff_of_true (by norm_num) ⟨h.1.trans_lt (by norm_num), by linarith only [h.2, g.hours]⟩
  · split <;> [exact iff_of_true (by norm_num) ‹_›; exact iff_of_false (by norm_num) ‹_›]

theorem core_band (g : High d q K) : (s).core d.active ⊆ band d q K := by
  rintro y ⟨hy, hc⟩
  obtain ⟨hr, ha⟩ := (core g).mp hc
  exact ⟨⟨hy, hr.trans (by norm_num)⟩, by linarith only [ha, g.hours]⟩

theorem mask_one {T} (hr : d.beam.ρ x ≤ 6) (ha : d.beam.age x ≤ T-1) :
    mask d T x = 1 := by
  rw [mask, Real.smoothTransition.one_of_one_le (by linarith only [hr]),
    Real.smoothTransition.one_of_one_le (by linarith only [ha]), one_mul]

theorem φ_flange (hx : flange d x = 1) : (s).φ x = d.beam.φ x := by
  simp only [window, hx, one_mul, sub_self, zero_mul, add_zero]

section
variable (hd : d.Firm q b)
include hd

theorem per_mask (T) : Function.Periodic (mask d T) d.jump := fun x => by
  unfold mask
  rw [hd.road.collar.per_ρ, hd.road.collar.per_age]

theorem per_flange : Function.Periodic (flange d) d.jump := fun x => by
  unfold flange; rw [hd.echo]

theorem near_mask {T} (hx : x ∈ d.lane) (hr : d.beam.ρ x < 6) (ha : d.beam.age x < T-1) :
    ∀ᶠ y in 𝓝 x, mask d T y = 1 := by
  have p := hd.paved (d.lane_tube hx)
  filter_upwards [p.cd_ρ.continuousAt.eventually (ge_mem_nhds hr),
    p.cd_age.continuousAt.eventually (ge_mem_nhds ha)] with y hr' ha'
  exact mask_one hr' ha'

variable (g : High d q K)
include g

theorem near_core (hx : x ∈ (s).core d.active) :
    ∀ᶠ y in 𝓝 x, mask d (length q K) y = 1 := by
  obtain ⟨r, a⟩ := (core g).mp hx.2
  exact near_mask hd (core_band g hx).1 r (by unfold length; linarith only [a, g.hours])

theorem near_young (hx : x ∈ (s).young d q K) :
    ∀ᶠ y in 𝓝 x, mask d M y = 1 := by
  refine near_mask hd (core_band g hx.1).1 ((core g).mp hx.1.2).1 ?_
  unfold span; linarith only [hx.2, show 2 ≤ Long q * Real.log K from g.hours]

theorem germ (hx : x ∈ (s).core d.active) : (s).φ =ᶠ[𝓝 x] d.beam.φ := by
  filter_upwards [near_core hd g hx] with y hy
  simp only [window, hy]; ring

theorem aligned : Screen.Matches d q K s where
  periodic x := by
    simp only [window, per_mask hd _ x, per_flange hd x, hd.road.collar.per_φ x]
  packet _ _ := packet
  core _ _ := by rw [core g, mul_assoc]; rfl
  agrees _ hx := (germ hd g hx).eq_of_nhds
  collar _ hx := φ_flange (by
    unfold flange; split
    · rfl
    · exact Real.smoothTransition.one_of_one_le (by linarith only [hx.2]))
  west h _ _ := φ_flange (ite_eq_left h)

omit hd in
theorem late (hx : x ∈ (s).core d.active) (hy : x ∉ (s).young d q K) :
    K ^ (2*q) ≤ (s).H x := by
  have a : M/2 ≤ d.beam.age x := by
    rw [span, mul_div_right_comm]; exact le_of_not_gt fun h => hy ⟨hx, h⟩
  change _ ≤ Real.exp _
  rw [← Real.log_le_iff_le_exp (pow_pos g.pos _), Real.log_pow, Nat.cast_mul,
    Nat.cast_ofNat, clock_eq (core_band g hx), wait]
  have b := (abs_le.mp g.anchor).1
  unfold span Long at a b
  linarith only [a, b, mul_nonneg (Nat.cast_nonneg (α := ℝ) q) g.log.le]

end

/-! ## Costs at the edge -/

theorem mask_off {T} (hx : ¬ (d.beam.ρ x ≤ 6.5 ∧ d.beam.age x ≤ T)) :
    mask d T x = 0 := by
  unfold mask
  rcases le_or_gt (d.beam.ρ x) 6.5 with hr | hr
  · have : T < d.beam.age x := lt_of_not_ge fun h => hx ⟨hr, h⟩
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr this.le), mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hr]), zero_mul]

theorem lane_of_mask {T} (hx : x ∈ d.active) (hm : mask d T x ≠ 0) : x ∈ d.lane := by
  have h := not_not.mp (mt mask_off hm)
  exact ⟨hx, h.1.trans_lt (by norm_num)⟩

theorem near_off (hd : d.Firm q b) {T} (hT : T ≤ length q K)
    (hx : x ∈ d.active) (hn : x ∉ band d q K) :
    ∀ᶠ y in 𝓝 x, mask d T y = 0 := by
  have p : x ∈ {y | y ∈ closure d.active ∧ d.beam.ρ y ≤ 6.5 ∧ d.beam.age y ≤ T}ᶜ :=
    fun h => hn ⟨⟨hx, h.2.1.trans_lt (by norm_num)⟩, h.2.2.trans hT⟩
  filter_upwards [hd.open_active.mem_nhds hx,
    (hd.road.closed 6.5 (by norm_num) T).isOpen_compl.mem_nhds p] with y hy hp
  exact mask_off fun h => hp ⟨subset_closure hy, h⟩

end

section
variable {K : Hy ℝ}

local notation "M" => span q K
local notation "s" => window d q K

theorem step_cost (n : ℕ) (u : Hy ℝ) :
    JetAt .base n 1 Real.smoothTransition u := by
  have p : Ev (u < 0 ∨ 1 < u ∨ u ∈ Icc 0 1) := .of_forall (by
    intro; exact or_iff_not_imp_left.mpr fun h =>
      or_iff_not_imp_left.mpr fun h' => ⟨le_of_not_gt h, le_of_not_gt h'⟩)
  simp only [ev_or] at p
  rcases p with a|a|a
  · exact JetAt.zero.congr (a.mono fun h =>
      (eventually_le_nhds h).mono fun _ t => Real.smoothTransition.zero_of_nonpos t)
  · exact (JetAt.const (.const ‖(1:ℝ)‖)).congr (a.mono fun h =>
      (eventually_ge_nhds h).mono fun _ t => Real.smoothTransition.one_of_one_le t)
  · exact JetAt.of_compact isCompact_Icc (fun _ _ =>
      Real.smoothTransition.contDiff.contDiffAt) a

section
variable (hd : d.Firm q b) {x : Hy Sp}
include hd

theorem cost_mask (hx : Ev (x ∈ d.tube)) (T : Hy ℝ) :
    JetAt .base q (d.fare q x 2) (mask d T) x := by
  have p := hd.ladder hx
  have aux (f : Hy Scalar) (u : Hy ℝ) (hf : JetAt .base q (d.fare q x 0) f x) :
      JetAt .base q (d.fare q x 1) (fun y => Real.smoothTransition (u - f y)) x := by
    refine (JetAt.comp_large_centered (f := fun y => u-f y)
      ?_ (step_cost q _) (p.one 0)).mono (by simpa using p.pow 0 le_rfl)
    exact hf.minus_base.neg.congr (.of_forall (Eventually.of_forall fun _ => by ring))
  refine ((aux (fun y => 2*d.beam.ρ y) 13 ?_).mul
    (aux _ T (hd.cost_age hx)) (.const q)).mono (p.mul 1)
  simpa only [one_mul, smul_eq_mul] using (hd.cost_ρ hx).const_smul (.const 2)

theorem plus_folds : Folds (closure d.plusCollar) d.jump := by
  refine hd.folds (closure_mono (fun _ h => h.1)) isClosed_closure ?_
  let e := Homeomorph.addRight d.jump
  have hp : e ⁻¹' d.plusCollar = d.plusCollar := by
    ext y
    change (y+d.jump ∈ d.active ∧ d.h (y+d.jump) < _) ↔ _
    rw [hd.jump_active, hd.echo]; rfl
  intro y
  change y ∈ e ⁻¹' closure d.plusCollar ↔ _
  rw [e.preimage_closure, hp]

theorem cost_flange : JB d.active q 1 (flange d) := by
  refine JB.restrict ?_ subset_closure
  refine hd.folds_active.bound (per_flange hd) ?_
  intro y hy
  unfold flange
  by_cases r : d.rate ≤ 0
  · simpa only [ite_eq_left r] using (contDiffAt_const (c := (1:ℝ)))
  · simp only [ite_eq_right r]
    exact Real.smoothTransition.contDiff.contDiffAt.comp y (contDiffAt_const.sub
      (contDiffAt_const.mul (hd.cd_height.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))))

theorem cost_near (hx : Ev (x ∈ d.active)) :
    JetAt .base q 1 (fun y => flange d y * d.beam.φ y) x := by
  suffices h : JetAt .base q 1 d.beam.φ x ∨ Ev (flange d =ᶠ[𝓝 x] 0) by
    rcases h with h | h
    · simpa only [mul_one] using (cost_flange hd x hx).mul h (.const q)
    exact JetAt.zero.congr (h.mono fun hh => hh.mono fun _ he => by
      simp only [he, Pi.zero_apply, zero_mul])
  by_cases r : d.rate ≤ 0
  · exact .inl (hd.folds_active.bound hd.road.collar.per_φ (hd.west_valid r).cd_φ x
      (hx.mono fun hx => subset_closure hx))
  by_cases hc : Ev (d.h x < 3)
  · exact .inl ((plus_folds hd).bound hd.road.collar.per_φ hd.road.collar.cd_φ x
      ((hx.and hc).mono fun hx => subset_closure hx))
  right
  filter_upwards [ev_not.mpr hc] with i hi
  have ht : 2.5 < d.h x := lt_of_lt_of_le (by norm_num) (le_of_not_gt hi)
  filter_upwards [hd.cd_height.continuous.continuousAt.eventually (lt_mem_nhds ht)] with y hy
  rw [flange, ite_eq_right r]
  exact Real.smoothTransition.zero_of_nonpos (by linarith only [hy])

omit hd in
theorem pays (hx : Ev (x ∈ band d q K)) :
    d.fare q x 12 ≲[.base] (s).w x :=
  .of_ev_eq (hx.mono fun hx => by simp only [fare, window, clock_eq hx])

theorem credit : 1 ≲[.base] (s).w x :=
  .of_le (.of_forall zero_le_one) (.of_forall (one_le hd))

theorem cost_middle (hx : Ev (x ∈ d.active)) :
    JetAt .base q ((s).w x) (fun y => mask d (length q K) y * d.beam.φ y) x := by
  by_cases hm : Ev (x ∈ band d q K)
  · have ht := hm.mono fun hx => d.lane_tube hx.1
    have p := hd.ladder ht
    exact ((cost_mask hd ht _).mul ((hd.cost_φ ht).mono (p.mono (j := 2) (by decide)))
      (.const q)).mono ((p.mul 2).trans ((p.mono (by decide)).trans (pays hm)))
  apply JetAt.zero.congr
  filter_upwards [hx, ev_not.mpr hm] with i hx hm
  filter_upwards [near_off hd le_rfl hx hm] with y hy
  rw [hy, zero_mul]

theorem cost_phase : WJB d.active q (s).w 1 (s).φ := by
  intro x hx
  have c : JetAt .base q 1 (fun y => 1 - flange d y) x :=
    (JetAt.const (.const _)).sub (cost_flange hd x hx)
  exact ((cost_near hd hx).mono (by simpa only [one_mul] using credit hd)).add
    (c.mul (cost_middle hd hx) (.const q))

omit hd in
theorem mild {U : Set Sp} (hf : Folds (closure U) d.jump)
    (hv : d.beam.Valid U d.baseA d.P q) (hx : Ev (x ∈ U)) :
    (s).H x ≲ 1 := by
  obtain ⟨c, hc⟩ := (hf.image hv.per_age
    (fun y hy => (hv.cd_age y hy).continuousAt.continuousWithinAt)).bddAbove
  refine ⟨Real.exp (max 0 (c + d.anchor) / 2), Real.exp_pos _, ?_⟩
  filter_upwards [hx] with i hx
  change |Real.exp _| ≤ _
  rw [abs_of_pos (Real.exp_pos _), abs_one, mul_one]
  apply Real.exp_le_exp.mpr; gcongr
  unfold clock
  split
  · exact le_sup_of_le_right (add_le_add_left (hc (mem_image_of_mem _ (subset_closure hx))) _)
  · exact le_max_left ..

end

end

/-! ## Masked solvers -/

section
variable {K : ℝ}

local notation "s" => window d q K

/-- A price pair absorbs a step along a ray as well as modest weight loss. -/
structure Prices (d : Deck) (q : ℕ) (K α : ℝ) (i o : Pad → ℝ) : Prop where
  step (x y : Sp) (t r : ℝ) (drop : clock d q K y = clock d q K x - t) (ht : 0 ≤ t) :
    |i (y, r)| ≤ Real.exp (α*t) * |i (x, r)|
  pays (z : Pad) : (window d q K).w z.1 * |i z| ≤ |o z|

variable (hd : d.Firm q b)
include hd

theorem phase_price : Prices d q K 0 (lift (s).pw') (lift (s).pw) where
  step x y t r drop ht := by
    change |Real.exp _ ^ 2| ≤ _ * |Real.exp _ ^ 2|
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), zero_mul,
      Real.exp_zero, one_mul, drop]
    have := (hd.rate_pos 12).le
    gcongr; exact sub_le_self _ ht
  pays z := by
    change _ * |(s).w z.1 ^ 2| ≤ |(s).w z.1 ^ 4|
    rw [abs_of_nonneg (sq_nonneg _), ← pow_succ']
    exact (pow_le_pow_right₀ (one_le hd) (by decide : 2+1 ≤ 4)).trans (le_abs_self _)

theorem amp_price : Prices d q K 1 (s).aw' (s).aw where
  step x y t r drop ht := by
    simp only [Screen.aw', Screen.aw, window, ← Real.exp_neg, ← Real.exp_nat_mul,
      ← Real.exp_sub, abs_of_pos (Real.exp_pos _), ← Real.exp_add,
      Real.exp_le_exp, drop, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right (rate_small hd).2.2 ht]
  pays z := by
    have o : 1 ≤ (s).w z.1 := one_le hd
    have p := one_pos.trans_le o
    rw [Screen.aw', abs_div, abs_of_pos (pow_pos p _), ← mul_div_assoc,
      div_le_iff₀ (pow_pos p _), mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ o (show 1 ≤ 4 by decide))
      (abs_nonneg _)

end

def Response (d : Deck) (T : ℝ) (B : Sp → E →L[ℝ] E) (f u : Pad → E) :=
  EqOn u 0 (padded d.row) ∧
  (Shifts (padded d.active) (d.jump, 0) f → Shifts (padded d.active) (d.jump, 0) u) ∧
  ∀ z ∈ padded d.lane, (∀ᶠ y in 𝓝 z.1, mask d T y = 1) →
    fderiv ℝ u z (d.ray z.1, 0) + B z.1 (u z) = f z

variable [CompleteSpace E] {B : Sp → E →L[ℝ] E} {k : ℕ}

omit [CompleteSpace E] in
theorem ret_def (T : ℝ) (f : Pad → E) (z : Pad) :
    ret d T B f z = mask d T z.1 • d.pass B f z := rfl

theorem responds (hd : d.Firm q b) (h : d.Fair B k) (T : ℝ)
    {f : Pad → E} (hf : d.RaySource 1 f)
    (cd : ∀ z ∈ padded d.active, DifferentiableAt ℝ (ret d T B f) z) :
    Response d T B f (ret d T B f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [ret_def, Pi.zero_apply]
    by_cases hm : mask d T z.1 = 0
    · rw [hm, zero_smul]
    rw [h.row_zero hf (lane_of_mask hz.1 hm) hz.2, smul_zero]
  · intro per z hz
    rw [ret_def, ret_def, Prod.fst_add, per_mask hd]
    by_cases hm : mask d T z.1 = 0
    · rw [hm, zero_smul, zero_smul]
    rw [h.echo hf per _ (lane_of_mask hz hm)]
  · intro z hz hm
    have e : ret d T B f =ᶠ[𝓝 z] d.pass B f := by
      filter_upwards [continuousAt_fst.eventually hm] with y hy
      rw [ret_def, hy, one_smul]
    rw [e.fderiv_eq, e.eq_of_nhds]
    exact h.solves hf hz ((cd z hz.1).congr_of_eventuallyEq e.symm)

omit [CompleteSpace E] in
theorem cell_cd {j : ℕ} {i : Hy (Pad → ℝ)} {a : Hy ℝ} {f : Hy (Pad → E)}
    (hf : WJB (padded d.active) j i a f) :
    Ev (∀ z ∈ padded d.active, ContDiffAt ℝ j f z) :=
  ev_forall.mpr fun z => ev_imp.mpr fun hz => (hf z hz).cd

theorem ret_good (hd : d.Firm q b) {α : ℝ} (h : d.Chilly q k B α)
    {i o : Hy (Pad → ℝ)} {K T : Hy ℝ} (hp : Ev (Prices d q K α i o))
    (hT : Ev (T ≤ length q K)) {j : ℕ} (pos : 0 < j) (room : j ≤ k)
    {a : Hy ℝ} {f : Hy (Pad → E)} (hf : WJB (padded d.active) j i a f)
    (dark : Ev (EqOn f 0 (padded d.row))) :
    WJB (padded d.active) j o a (ret d T B f) ∧ Ev (Response d T B f (ret d T B f)) := by
  have src : Ev (d.RaySource j f) := by
    filter_upwards [cell_cd hf, dark] with n c d using ⟨c, d⟩
  suffices hu : WJB (padded d.active) j o a (ret d T B f) by
    refine ⟨hu, ?_⟩
    filter_upwards [src, cell_cd hu] with n src c
    exact responds hd h.toFair T (src.low pos) (fun z hz =>
      (c z hz).differentiableAt (by exact_mod_cast pos.ne'))
  intro z hz
  by_cases hm : Ev (z.1 ∈ band d q K)
  · have hx := hm.left
    have ht := hx.mono fun hx => d.lane_tube hx
    have p := hd.ladder ht
    have kjet : JetAt .base j ((a * i z) * d.fare q z.1 10) (d.pass B f) z := by
      refine h.cost_pass hd room src hx ?_ pos
      intro t ht he
      refine (hf _ ?_).mono (.of_abs_le ?_)
      · filter_upwards [hx, ht] with n hx ht using (h.lane hx ht).1
      · filter_upwards [hp, hm, ht, he] with n hp hm ht he
        let y := (d.past B z.1 t).1
        have age : d.beam.age y = d.beam.age z.1 - t := h.age hm.1 ht he.le
        have hy : y ∈ band d q K := ⟨h.lane hm.1 ht, age.trans_le ((sub_le_self _ ht).trans hm.2)⟩
        have drop : clock d q K y = clock d q K z.1 - t := by
          rw [clock_eq hy, clock_eq hm, wait, wait, age]; ring
        rw [mul_left_comm, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hp.step _ _ _ _ drop ht) (abs_nonneg a)
    have maskjet := (cost_mask hd ht T).of_le (ev_const.mpr (room.trans h.room.le))
    have pj : JetAt .base j (d.fare q z.1 10) (fun w => mask d T w.1) z :=
      (maskjet.comp_centered (f := Prod.fst) JetAt.id_minus_base.fst (.const j)).mono
        (p.mono (by decide))
    refine (pj.smul kjet (.const j)).mono ?_
    have pay : (window d q K).w z.1 * i z ≲[.base] o z := by
      refine .of_abs_le ?_
      filter_upwards [hp] with n hp
      rw [abs_mul, abs_of_pos (one_pos.trans_le (one_le hd))]
      exact hp.pays z
    ugrow [(p.mul 10).trans (p.mono (j:=12) (by decide)), pays hm, pay]
  · refine JetAt.zero.congr ?_
    filter_upwards [hT, hz, ev_not.mpr hm] with n hT hz hm
    filter_upwards [continuousAt_fst.eventually (near_off hd hT hz hm)] with y hy
    rw [ret_def, hy, zero_smul]

section
variable {K : ℝ}
local notation "s" => window d q K

theorem shape (h : d.Fair d.lamp k) {f : Carrier} (hf : d.RaySource 1 f)
    (sh : Next.Shape (s).toBeam d.active f) : Next.Shape (s).toBeam d.active ((s).amp f) where
  periodic x hx t := by
    change mask d (span q K) x • d.pass d.lamp f _ = mask d (span q K) x • d.pass d.lamp f _
    by_cases hm : mask d (span q K) x = 0
    · rw [hm, zero_smul, zero_smul]
    exact congrArg (_ • ·) (h.angle_period hf sh.periodic (lane_of_mask hx hm) t)
  support x hx hr t := by
    change mask d (span q K) x • d.pass d.lamp f (x, t) = 0
    by_cases hm : mask d (span q K) x = 0
    · rw [hm, zero_smul]
    have l := lane_of_mask hx hm
    rw [h.pass_zero hf (z := (x, t)) l, smul_zero]
    intro u hu
    apply sh.support _ (h.lane l hu).1
    rw [← not_le, packet, h.lock (d.lane_tube l) hu]
    exact fun hy => hr.not_ge (packet.mpr ⟨hy.1, (not_not.mp (mt mask_off hm)).2⟩)

variable (hd : d.Firm q b) (g : High d q K)
include hd g

theorem aligned_ray {x} (hx : x ∈ (s).core d.active) : (s).ray d x = d.ray x := by
  rw [Screen.ray, Beam.vec, grad_congr (germ hd g hx)]; rfl

theorem amp_law {f u : Carrier} (r : Response d (span q K) d.lamp f u)
    (z : Pad) (hz : z ∈ padded ((s).young d q K)) :
    fderiv ℝ u z ((s).ray d z.1, 0) + (s).potential d z.1 (u z) = f z := by
  rw [aligned_ray hd g hz.1, Screen.potential, jCov_congr (germ hd g hz.1)]
  exact r.2.2 _ (core_band g hz.1).1 (near_young hd g hz)

theorem phase_law {f : Scalar} {u : Pad → ℝ}
    (r : Response d (length q K) 0 (lift f) u)
    (c : ∀ z ∈ padded d.active, DifferentiableAt ℝ u z) :
    EqOn (limit u) 0 d.row ∧
      (Shifts d.active d.jump f → Shifts d.active d.jump (limit u)) ∧
      ∀ x ∈ (s).core d.active, fderiv ℝ (limit u) x ((s).ray d x) = f x := by
  refine ⟨fun {x} hx => r.1 (show (x, 0) ∈ padded d.row from hx), ?_, ?_⟩
  · intro h x hx
    have e := r.2.1 (fun z hz => h z.1 hz) (x, 0) hx
    rw [Prod.mk_add_mk, add_zero] at e; exact e
  · intro x hx
    rw [aligned_ray hd g hx]
    have t := r.2.2 (x, 0) (core_band g hx).1 (near_core hd g hx)
    rw [Pi.zero_apply, zero_apply, add_zero] at t
    have df := (c (x, 0) hx.1).hasFDerivAt.comp (f := fun y => (y, 0)) x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x))
    exact (DFunLike.congr_fun df.fderiv _).trans t

end

/-! ## Provider -/

theorem good (ω : Scale) (hd : d.Firm q b)
    (cold : d.Chilly q (q-4) d.lamp 1) :
    Screen.Good d q ω (window d q ω.K) where
  matches' := (high hd ω).mono (aligned hd)
  phase_cost := cost_phase hd
  size := (high hd ω).mono fun g _ _ => size hd g
  late := (high hd ω).mono fun g _ => late g
  mild x hx := mild (plus_folds hd) hd.road.collar (hx.mono fun hx =>
    ⟨hx.1, hx.2.trans (by norm_num)⟩)
  west r _ := mild hd.folds_active (hd.west_valid r)
  amp {j a f} pos room hf sh dark := by
    have high' := high hd ω
    have ⟨p, r⟩ := ret_good hd cold (K := ω.K) (.of_forall (amp_price hd))
      (T := span q ω.K) (high'.mono (fun g => by unfold length; linarith only [g.hours]))
      pos (by omega) hf dark
    refine ⟨p, ?_⟩
    filter_upwards [high', r, cell_cd hf, sh, dark] with n g r c sh dark
    have src : d.RaySource j f := ⟨c, dark⟩
    exact ⟨shape cold.toFair (src.low pos) sh, r.1, r.2.1, amp_law hd g r⟩
  phase {j a f} pos room hf dark := by
    have chilled : d.Chilly q (q-4) (0 : Sp → ℝ →L[ℝ] ℝ) 0 :=
      hd.chilly_zero cold.room cold.pos
    have liftQuote : WJB (padded d.active) j (lift (window d q ω.K).pw') a (lift f) :=
      fun z hz => (hf z.1 hz).comp_centered (f := Prod.fst) JetAt.id_minus_base.fst (.const j)
    have ⟨p, r⟩ := ret_good hd chilled (K := ω.K) (.of_forall (phase_price hd))
      (T := length q ω.K) (.of_forall le_rfl) pos (by omega) liftQuote
      (dark.mono fun e _ hz => e hz)
    refine ⟨fun x hx => (p (x, 0) hx).partial_left, ?_⟩
    filter_upwards [high hd ω, r, cell_cd p] with n g r c
    exact phase_law hd g r (fun z hz => (c z hz).differentiableAt (by exact_mod_cast pos.ne'))

end Shutter

public theorem makeScreen : ScreenAPI where
  setup ω hd per cd := ⟨_, Shutter.good ω hd (hd.chilly_lamp per cd)⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.Deck.makeScreen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
