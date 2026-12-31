module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Correction tickets

Implementation of `Ticket`, from `LocalDivision`.

* Differentiate the vertex correction along a pair trajectory.
* Pay the leakage of the generators (tiny).
* Pay the full correction. For each damped path, estimate an integral
  at time t on a clock with speed decaying exponentially as you go
  backwards from t, gaining the inverse output frequency.
* Specialize to trajectory estimates without open parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Pricing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra Set
open scoped FastInstances
open Freq (N)

section
open scoped FilterAll Ultra.Grow

variable {I : Type} {X : Indices}

/-! ## Internal normal form on a trajectory -/

-- Product rule, as in Micro.Linear.Mean; here entries differentiate
-- everywhere, the argument just on T.

theorem vertexDeriv {J : Type} {S : Set I} {T : Set ℝ}
    {C C' : ℝ → Op I J} {x x' : ℝ → Arr I}
    (h : EntryDerivOn univ C C') (hs : S.Finite)
    (ha : ∀ r, InSupp S (C r)) (hb : ∀ r, InSupp S (C' r))
    (g : PathDerivOn T x x') :
    PathDerivOn T (fun r => C r (x r)) (fun r => C' r (x r) + C r (x' r)) := by
  let := hs.fintype
  intro j r hr
  dsimp only
  rw [Pi.add_apply, apply_eq_sum (.inl (hb _)), apply_eq_sum (.inl (ha _)),
    ← Finset.sum_add_distrib]
  simp only [apply_eq_sum (.inl (ha _))]
  exact HasDerivWithinAt.fun_sum fun _ _ =>
    ((h _ _ _ (mem_univ _)).mono (subset_univ T)).mul (g _ _ hr)

theorem sumDeriv {J : Type} [Fintype J] {x x' : J → ℝ → Arr I} {T : Set ℝ}
    (h : ∀ j, PathDerivOn T (x j) (x' j)) :
    PathDerivOn T (fun r => ∑ j, x j r) (fun r => ∑ j, x' j r) := by
  intro i r hr
  simp only [Finset.sum_apply]
  exact HasDerivWithinAt.fun_sum fun _ _ => h _ i r hr

theorem sumSupported {J : Type} [Fintype J] {x : J → Arr I} {S : Set I}
    (h : ∀ j, Supported S (x j)) : Supported S (∑ j, x j) := by
  intro i hi
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => h _ i hi

theorem widen {p : ℝ} (hp : 1 ≤ p) : ann (I := I) 256 p ⊆ ann 2048 p :=
  ann_mono (by norm_num) (by norm_num) (zero_le_one.trans hp)

abbrev Pair (I : Type) := Arr (Port I × Port I)

section

variable (s : Sys I X) (M p q o τ : ℝ) (d : DivisionData I X)
  (x dx : ℝ → Pair I)

structure Damped (z : ℝ → X.Damp → FSeq 3 I) : Prop where
  zero : z 0 = 0
  deriv (j) : PathDerivOn (Icc 0 τ) (z · j)
    (fun t => (d.brake j).gen (z t j) + d.R j t (x t))

def spill (t : ℝ) (x : Pair I) : Pair I :=
  onFst _ (s.lin M t - s.localGen M p t) x +
    onSnd _ (s.lin M t - s.localGen M q t) x

def patch (t : ℝ) (x : Pair I) (z : X.Damp → FSeq 3 I) : FSeq 3 I :=
  d.n t x + ∑ j, d.B j t (z j)

def err (t : ℝ) (x dx : Pair I) (z : X.Damp → FSeq 3 I) : FSeq 3 I :=
  d.E t x - d.n t dx - d.n t (spill s M p q t x) -
    ∑ j, d.defect s M o j t (z j)

variable {s M p q o τ d x dx} {v : ℝ → FVertex I I I} [Fintype I]

theorem damped (h : LocalIdentity s M p q o v d)
    (hx : PairMotion s M τ x dx) (hτ : 0 ≤ τ) :
    ∃ z, Damped τ d x z := by
  have hc (j : X.Damp) : ContinuousOn (fun t => d.R j t (x t)) (Icc 0 τ) :=
    continuousOn_apply_of_inSupp ((finite_ann ..).prod (finite_ann ..))
      (fun _ _ => (h.box_R j _).inp)
      (fun _ _ => (h.cont_R j _ _).mono (subset_univ _))
      (PathDerivOn.continuousOn hx)
  let A (j : X.Damp) (k : Port I) : ℂ →L[ℝ] ℂ :=
    (↑(-(d.brake j).drag k) : ℂ) • ContinuousLinearMap.id ℝ ℂ
  choose y y0 hy using fun j k => exists_linear_ode isPreconnected_Icc
    (continuousOn_const (c := A j k))
    (continuousOn_pi.mp (hc j) k) (left_mem_Icc.mpr hτ) 0
  exact ⟨fun t j k => y j k t, funext fun j => funext (y0 j), hy⟩

theorem correction (h : LocalIdentity s M p q o v d)
    (hx : PairMotion s M τ x dx) {z} (hz : Damped τ d x z) (ho : 1 ≤ o) :
    Correction s M o τ (fun t => v t (x t))
      (fun t => patch d t (x t) (z t))
      (fun t => err s M p q o d t (x t) (dx t) (z t)) where
  supp _ := ((h.box_n _).out.write _).add (sumSupported fun j => (h.box_B j _).out.write _)
  supp_err _ := by
    have bn (t u) := ((h.box_n t).out.write u).mono (widen ho)
    exact ((((h.box_E _).out.write _).sub (bn _ _)).sub (bn _ _)).sub
      (sumSupported fun j => (h.box_defect ho j _).out.write _)
  deriv := by
    have a := vertexDeriv h.deriv_n ((finite_ann ..).prod (finite_ann ..))
      (fun _ => (h.box_n _).inp) (fun _ => (h.box_n' _).inp) hx
    have b := sumDeriv fun j => vertexDeriv (h.deriv_B j) (finite_ann ..)
      (fun _ => (h.box_B j _).inp) (fun _ => (h.box_B' j _).inp) (hz.deriv j)
    refine (a.add b).congr_deriv fun t _ => ?_
    simp only [Pi.add_apply, patch, h.eqn, err, spill, DivisionData.defect,
      LinearMap.sum_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_add, map_sub, map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel

end

/-! ## Leakage from the global generator in a pair motion -/

variable [Freq]

theorem inside {p : Hy ℝ} (hp : Ev (1 ≤ p)) (h : p ≲ₛ N) :
    Ev (ann (I := I) 2048 p ⊆ cap N) := by
  have cut : Ev (2048 * p ≤ 3 * N ^ 2) := by fgrow [hp, h, Freq.large, Freq.huge.pos]
  exact cut.mono fun g => (ann_subset_fball ..).trans (fun _ hx => le_trans hx g)

theorem inside' {p : Hy ℝ} (hp : Ev (1 ≤ p)) (h : p ≲ₛ N) :
    Ev (ann (I := I) 256 p ⊆ cap N) :=
  filter_all _ => (widen ¡hp).trans ¡(inside (I := I) hp h)

section

variable [Fintype I] {s : Hy (Sys I X)} {p q o : Hy ℝ}

-- On two polynomial balls, entrywise tiny implies ℓ² tiny.

theorem pairDust {S : Hy (Set (Port I × Port I))} {x : Hy (Pair I)}
    (hs : Ev (S ⊆ cap N ×ˢ cap N))
    (h : ∀ i : Hy (Port I × Port I), Ev (i ∈ S) → ‖x i‖ ≺₀[poly] 1) :
    RBall poly.Little 1 (projOp S x) 1 := by
  let c : Hy (Finset (Port I)) := (finite_cap N).toFinset
  have hc : ↑c.card ≲[poly] 1 := card_fball_poly
    (Freq.huge.one_lt.mono (fun g =>
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ g.le)))
    (by fgrow [Freq.tame.1])
  refine RBall.coord_fin (s := c ×ˢ c) ?_ ?_ ?_
  · filter_upwards [hs] with _ g
    simp only [c, Finset.coe_product, Finite.coe_toFinset]
    exact (outSupp_projOp.write _).mono g
  · simpa only [Finset.card_product, Nat.cast_mul, mul_one] using hc.mul hc
  intro i _
  simp only [Wt.one_apply, one_mul]
  by_cases hi : Ev (i ∈ S)
  · exact GRel.pre (.of_ev_eq (hi.mono fun g => congrArg norm (projOp_eqOn g))) (h i hi)
  · exact .inl ((ev_not.mpr hi).mono fun g =>
      norm_eq_zero.mpr (outSupp_projOp.write _ _ g))

variable [Later]

-- Leakage on an input slice.

theorem slice (hs : Raw s) (t : Hy ℝ)
    (hp : Ev (1 ≤ p)) (hi : 1 ≺ₛ p) (up : p ≲ₛ N)
    {x : Hy (FSeq 3 I)} (hx : ModArr x)
    {i : Hy (Port I)} (hk : Ev (i ∈ ann 256 p)) :
    ‖(s.lin N t - s.localGen N p t) x i‖ ≺₀[poly] 1 := by
  have a : OBall poly 1 (projOp (cap N) x) 1 := by
    refine Shelled.from_entries (.of_cap (.of_forall (outSupp_projOp.write _))) fun k => ?_
    refine GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) (hx k)
    intro _
    by_cases g : k ∈ cap N
    · rw [projOp_eqOn g]
    · rw [outSupp_projOp.write x k g, norm_zero]
      exact norm_nonneg _
  have b := ((hs.leak_left_tiny t hp hi).ap a).coord i
  simp only [Wt.one_apply, one_mul, LinearMap.comp_apply] at b
  refine GRel.pre (.of_ev_eq ?_) b
  filter_upwards [hp, hk, Freq.huge.one_lt, inside (I := I) hp up] with _ h k hn w
  have hd := (s.inSupp_lin hn.le t).sub ((s.box_localGen N h t).inp.mono w)
  rw [projOp_eqOn k, hd.read projOp_eqOn]

theorem spill_small (hs : Raw s) (t : Hy ℝ) (hr : DivRegion p q o)
    {x : Hy (Pair I)} (hx : ModArr x)
    {v : Hy (FVertex I I I)} (hv : Ev (VertexAnn 256 p q o v))
    (hf : OBd poly 1 1 v 1) : v (spill s N p q t x) ≋ 0 := by
  let S : Hy (Set (Port I × Port I)) := ann 256 p ×ˢ ann 256 q
  have cut : Ev (S ⊆ cap N ×ˢ cap N) := by
    filter_upwards [inside' (I := I) hr.one_le_p hr.up_p, inside' (I := I) hr.one_le_q hr.up_q]
      with _ a b using prod_mono a b
  have h : RBall poly.Little 1 (projOp S (spill s N p q t x)) 1 := by
    simp only [spill, map_add]
    refine RBall.add (pairDust cut fun i g => ?_) (pairDust cut fun i g => ?_)
    · simp only [onFst_apply]
      exact slice hs t hr.one_le_p hr.high_p hr.up_p (fun j => hx (j,i.2)) (g.mono fun k => k.1)
    · simp only [onSnd_apply]
      exact slice hs t hr.one_le_q hr.high_q hr.up_q (fun j => hx (i.1,j)) (g.mono fun k => k.2)
  have h' := hf.ap_right h
  simp only [one_mul] at h'
  exact (h'.congr (hv.mono fun g => g.inp.read projOp_eqOn)).to_fuzz

end

section

variable {p q o : Hy ℝ}

theorem tame_scale (hp : Ev (1 ≤ p)) (h : p ≲ₛ N) : Tame p :=
  ⟨(h.mono subpow_le_poly).trans Freq.tame.1, .of_le (.of_forall zero_le_one) hp⟩

theorem tame_congr (hp : Tame p) (e : Ev (q = p)) : Tame q :=
  ⟨.trans (.of_ev_eq e) hp.1, hp.2.trans (.of_ev_eq (e.mono Eq.symm))⟩

theorem tame_choice (hp : Tame p) (hq : Tame q) (e : Ev (o = p ∨ o = q)) : Tame o :=
  (ev_or.mp e).elim (tame_congr hp) (tame_congr hq)

theorem tame_min (hp : Tame p) (hq : Tame q) : Tame (min p q) :=
  tame_choice hp hq (.of_forall (min_choice ..))

theorem tame_max (hp : Tame p) (hq : Tame q) : Tame (max p q) :=
  tame_choice hp hq (.of_forall (max_choice ..))

theorem tame_divCost (hp : Tame p) (hq : Tame q) (ho : Tame o) : Tame (divCost p q o) :=
  (((tame_max hp hq).pow 2).div (hp.mul hq)).div (tame_min (tame_min hp hq) ho)

theorem crude [Later] (hr : DivRegion p q o)
    {v : Hy (FVertex I I I)} (hf : Fee sharp p q o v (divCost p q o)) :
    OBd poly 1 1 v 1 := by
  have hp := tame_scale hr.one_le_p hr.up_p
  have hq := tame_scale hr.one_le_q hr.up_q
  have ho := tame_scale hr.one_le_o hr.up_o
  have hm : Ev (0 < min p q) :=
    filter_all _ => zero_lt_one.trans_le (le_min ¡(hr.one_le_p) ¡(hr.one_le_q))
  exact (hf.mask.fwd.mono (sharp_le.trans subpow_le_poly)).trans
    ((tame_divCost hp hq ho).mul ((tame_min hp hq).rpow_posBase hm _)).1

end

/-! ## Using an account -/

section

variable {P : Hy Type} {paid : Family (P → FSeq 3 I) → Prop}
  (a : Account paid) {x y : Family (P → FSeq 3 I)}
include a

theorem payZero : paid 0 :=
  a.free (.of_forall (fun _ _ _ => rfl)) fun _ => .refl _

theorem paySub (hx : paid x) (hy : paid y) : paid (x - y) := by
  simp only [sub_eq_add_neg]
  exact a.add hx (a.map hy (Pass.id.obd sharp 1).neg)

theorem paySum {J : Type} [Fintype J] {x : Family (J → P → FSeq 3 I)}
    (h : ∀ j : J, paid (x j)) :
    paid (fun i => ∑ j, x j i) := by
  classical
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact payZero a
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact a.add (h j) ih

theorem payDown {μ : Hy ℝ} (hm : Ev (1 ≤ μ)) (hx : paid (μ • x)) : paid x := by
  have b := (Pass.id.obd (I := I) sharp 1).rsmul
    (show μ⁻¹ ≲[sharp] 1 by ugrow [hm])
  simp only [mul_one] at b
  refine a.congr (a.map hx b) (hm.mono fun g => funext fun i => ?_)
  exact inv_smul_smul₀ (zero_lt_one.trans_le g).ne' _

end

/-! ## The clock paying for a damped path -/

section

-- Internal definitions; suppress the unused `Freq`.

omit [Freq]

def clock (b c t : ℝ) : ℝ := Real.exp ((t-b)*c)

theorem clock_end (b c : ℝ) : clock b c b = 1 := by
  rw [clock, sub_self, zero_mul, Real.exp_zero]

theorem clock_deriv (b c t : ℝ) : HasDerivAt (clock b c) (clock b c t * c) t := by
  unfold clock
  simpa only [one_mul] using (((hasDerivAt_id' t).sub_const b).mul_const c).exp

theorem clock_le {b c t : ℝ} (ht : t ≤ b) (hc : 0 ≤ c) : clock b c t ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hc)

theorem clock_length {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |clock b c b - clock b c 0| ≤ 1 := by
  rw [clock_end, abs_of_nonneg (sub_nonneg.mpr (clock_le hb hc))]
  exact sub_le_self _ (Real.exp_pos _).le

def ticker (r : Brake I) (b c t : ℝ) : FOp 3 I I :=
  diagOp fun k => ↑(clock b (max 0 (r.drag k - c)) t)

def track (μ : ℝ) (r : Brake I) (b t : ℝ) (z : FSeq 3 I) : FSeq 3 I :=
  fun k => clock b (r.drag k) t • (μ • z k)

theorem cut_deriv {T : Set ℝ} {t d : ℝ} {z : ℝ → ℂ} {f : ℂ}
    (h : HasDerivWithinAt z ((-d) • z t + f) T t) (μ b : ℝ) :
    HasDerivWithinAt (fun t => clock b d t • (μ • z t))
      (clock b d t • (μ • f)) T t := by
  refine ((clock_deriv b d t).hasDerivWithinAt.smul (h.const_smul μ)).congr_deriv ?_
  rw [Pi.smul_apply]
  module

theorem cut_speed (μ b t d c : ℝ) (f : ℂ) (hc : 0 < c) (h : c ≤ d ∨ f = 0) :
    clock b d t • (μ • f) = (clock b c t * c) •
      (clock b (max 0 (d - c)) t • (μ • (c⁻¹ • f))) := by
  rcases h with g|rfl
  · rw [max_eq_right (sub_nonneg.mpr g)]
    simp only [smul_smul]
    congr 1
    rw [show clock b d t = clock b c t * clock b (d - c) t by
      rw [clock, clock, clock, ← Real.exp_add, ← mul_add, add_sub_cancel]]
    field_simp
  · simp only [smul_zero]

theorem track_deriv {T : Set ℝ} {r : Brake I}
    {z f : ℝ → FSeq 3 I} (h : PathDerivOn T z (fun t => r.gen (z t) + f t))
    (μ b o c : ℝ) (hc : 0 < c) (hr : ∀ k ∈ ann 256 o, c ≤ r.drag k)
    (hs : ∀ t, Supported (ann 256 o) (f t)) :
    PathDerivOn T (fun t => track μ r b t (z t))
      (fun t => (clock b c t * c) • ticker r b c t (μ • (c⁻¹ • f t))) := by
  intro k t ht
  refine (cut_deriv (z := fun t => z t k) (f := f t k)
    (d := r.drag k) ?_ μ b).congr_deriv ?_
  · rw [Complex.real_smul]
    exact h k t ht
  · refine cut_speed _ _ _ _ _ _ hc ?_
    by_cases hk : k ∈ ann 256 o
    · exact .inl (hr k hk)
    · exact .inr (hs t k hk)

end

omit [Freq] in
theorem ticker_bd {r : Hy (Brake I)} {b c t : Hy ℝ} (ht : Ev (t ≤ b)) :
    OBd sharp 1 1 (ticker (I := I) r b c t) 1 := by
  refine rBd_diagOp fun i => ?_
  simp only [Wt.one_apply, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine .of_le (.of_forall (abs_nonneg _)) ?_
  filter_upwards [ht] with _ h
  rw [abs_of_pos (show 0 < clock .. from Real.exp_pos _)]
  exact clock_le h (le_max_left ..)

section

variable {s : Hy (Sys I X)} {d : Hy (DivisionData I X)}
  {v : Hy (ℝ → FVertex I I I)} {P : Hy Type}
  (paid : Family (P → FSeq 3 I) → Prop) (p q o τ μ : Hy ℝ)
  (x dx : Family (ℝ → P → Pair I))

/-- Testing against improved fees suffices. -/
def Tests : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ) → ∀ u : Hy (FVertex I I I),
    Ev (VertexAnn 2048 p q o u) → Fee sharp p q o u (divCost p q o) →
      paid (fun i => μ • u (x t i)) ∧ paid (fun i => u (dx t i))

variable {paid p q o τ μ x dx}

theorem wider {u : Hy (FVertex I I I)} (hr : DivRegion p q o)
    (hu : Ev (VertexAnn 256 p q o u)) :
    Ev (VertexAnn 2048 p q o u) := by
  filter_upwards [hu, hr.one_le_p, hr.one_le_q, hr.one_le_o] with _ h hp hq ho
  exact h.mono (prod_mono (widen hp) (widen hq)) (widen ho)

variable [Engine] [Later] [Fintype I]
  (hs : Good s) (hr : DivRegion p q o) (hd : Division s p q o v d)
include hr hd

-- Extract the inverse-output gain.

omit [Engine] [Fintype I] in
theorem clockFee (j : X.Damp) (t : Hy ℝ) :
    Fee sharp p q o (((d.brake j).rate * (o/256))⁻¹ • d.R j t) (divCost p q o) := by
  obtain ⟨hj, gj⟩ := (hd.damping j).1
  have lo : Ev (1 ≤ min (min p q) o) :=
    filter_all _ => le_min (le_min ¡(hr.one_le_p) ¡(hr.one_le_q)) ¡(hr.one_le_o)
  have hi : Ev (min (min p q) o ≤ o) := .of_forall (min_le_right ..)
  have hc : ((d.brake j).rate * (o/256))⁻¹ ≲[sharp] (min (min p q) o)⁻¹ := by
    ugrow [hj, gj.2, lo, hi, hr.one_le_o]
  exact ((hd.fee_R j t).rsmul sharp_le hc).trans sharp_le
    (.of_ev_eq (.of_forall (div_eq_inv_mul ..).symm))

variable (a : Account paid) (test : Tests paid p q o τ μ x dx)
  {z : Family (ℝ → P → X.Damp → FSeq 3 I)}
  (hz : Ev (∀ i, Damped τ d (x · i) (z · i)))
include a test hz

omit [Engine] [Fintype I] in
theorem payDamped (j : X.Damp) (b : Hy ℝ) (hb : Ev (b ∈ Icc 0 τ)) :
    paid (fun i => μ • z b i j) := by
  have hj := (hd.damping j).1.1
  let c : Hy ℝ := (d.brake j).rate * (o / 256)
  have hc : Ev (0 < c) := filter_all _ =>
    mul_pos ¡hj (div_pos (zero_lt_one.trans_le ¡(hr.one_le_o)) (by norm_num))
  let u : Family (ℝ → P → FSeq 3 I) :=
    fun t i => track μ (d.brake j) b t (z t i j)
  let y : Family (ℝ → P → FSeq 3 I) :=
    fun t i => ticker (d.brake j) b c t (μ • (c⁻¹ • d.R j t (x t i)))
  suffices paid (u b) from a.congr this (.of_forall <| by
    intro _
    funext i k
    simp only [u, track, clock_end, one_smul, Pi.smul_apply])
  refine a.clock (c := clock b c) (r := fun t => clock b c t * c)
    (y := y) (hb.mono And.left)
    (filter_all _ => clock_length (¡hb).1 (¡hc).le)
    (hc.mono fun h _ _ => mul_pos (Real.exp_pos _) h)
    (.of_forall (fun _ _ => (clock_deriv ..).hasDerivWithinAt)) ?_ ?_ ?_
  · filter_upwards [hz, hb, hd.id, hc, (hd.damping j).2] with _ g hb hi hc gap
    intro i
    exact track_deriv (((g i).deriv j).mono (Icc_subset_Icc_right hb.2))
      μ b o c hc gap (fun _ => (hi.box_R j _).out.write _)
  · filter_upwards [hz] with _ g
    funext i k
    simp only [u, track, (g i).zero, Pi.zero_apply, smul_zero]
  · intro t ht
    have ht' : Ev (t ∈ Icc 0 τ) := filter_all _ => ⟨(¡ht).1, (¡ht).2.trans (¡hb).2⟩
    have box : Ev (VertexAnn 256 p q o (c⁻¹ • d.R j t)) := by
      filter_upwards [hd.id] with _ g
      exact (g.box_R j _).smul (Complex.ofReal c⁻¹)
    exact a.map (test t ht' _ (wider hr box) (clockFee hr hd j t)).1
      (ticker_bd (ht.mono And.right))

include hs

theorem payPatch [RawAPI] (hm : Ev (1 ≤ μ))
    (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 τ)) (mx : ∀ i : Family P, ModArr (x t i)) :
    paid (fun i => μ • patch d t (x t i) (z t i)) ∧
    paid (fun i => err s N p q o d t (x t i) (dx t i) (z t i)) := by
  have pz (j : X.Damp) := payDamped hr hd a test hz j t ht
  have box := hd.id.mono fun g => g.box_n t
  have n := test t ht _ (wider hr box) (hd.fee_n t)
  have e := test t ht _ (hd.id.mono fun g => g.box_E t) (hd.fee_E t)
  constructor
  · have pb := paySum a (x := fun j i => d.B j t (μ • z t i j))
      fun j => a.map (pz j) (hd.bd_B j t)
    refine a.congr (a.add n.1 pb) (.of_forall ?_)
    intro _
    funext i
    simp only [Pi.add_apply, patch, LinearMap.map_smul_of_tower, smul_add, Finset.smul_sum]
  · have pe : paid (fun i => d.E t (x t i)) := payDown a hm e.1
    have pl : paid (fun i => d.n t (spill s N p q t (x t i))) := by
      refine a.free ?_ fun i => spill_small hs.raw t hr (mx i) box (crude hr (hd.fee_n t))
      filter_upwards [box, inside' (I := I) hr.one_le_o hr.up_o] with _ b h
        using fun _ => (b.out.write _).mono h
    have pd := paySum a (x := fun j i => d.defect s N o j t (z t i j)) fun j =>
      a.map (payDown a hm (x := fun i => z t i j) (pz j)) (hd.bd_defect j t)
    exact paySub a (paySub a (paySub a pe n.2) pl) pd

omit hd hz

theorem ticket [RawAPI] [LocalDivision]
    {A B C : Hy (FOp 3 I I)} (hA : Band 16 p A) (hB : Band 16 q B) (hC : Band 16 o C)
    (hτ : Ev (τ ∈ Icc 0 1)) (hx : Ev (∀ i, PairMotion s N τ (x · i) (dx · i)))
    (mx : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ) → ∀ i : Family P, ModArr (x t i)) (hm : Ev (1 ≤ μ)) :
    ∃ w e : Family (ℝ → P → FSeq 3 I),
      Ev (∀ i, Correction s N o τ (fun t => s.vertex N t A B C (x t i)) (w · i) (e · i)) ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ) → paid (μ • w t) ∧ paid (e t) := by
  obtain ⟨d, hd⟩ := hs.division hr hA hB hC
  let z : Family (ℝ → P → X.Damp → FSeq 3 I) :=
    fun t i => Classical.epsilon (Damped τ d (x · i)) t
  have hz : Ev (∀ i, Damped τ d (x · i) (z · i)) := by
    filter_upwards [hd.id, hτ, hx] with _ g hτ hx
    exact fun i => Classical.epsilon_spec (damped g (hx i) hτ.1)
  refine ⟨fun t i => patch d t (x t i) (z t i),
    fun t i => err s N p q o d t (x t i) (dx t i) (z t i), ?_, fun t ht =>
    payPatch hs hr hd a test hz hm t ht (mx t ht)⟩
  filter_upwards [hd.id, hx, hz, hr.one_le_o] with _ g hx hz ho
  exact fun i => correction g (hx i) (hz i) ho

end

/-! ## Single-trajectory ℓ² prices form an account -/

variable {b : Budget} {cost : Hy ℝ}

theorem account [Fintype I] (hb : sharp ≤ b) (hc : 1 ≲[poly] cost) :
    Account (P := Unit) (I := I) (fun x => OBall b 1 (x ()) cost) where
  add := RBall.add
  congr h e := h.congr (e.mono fun g => congrFun g ())
  free hx h := by
    obtain ⟨d, hd, hz | hz⟩ := (h ()).dust_l2 (.of_cap (hx.mono fun g => g ()))
    · exact ⟨_, hd, .trans (.of_ev_eq hz) .zero⟩
    · have t : d ≺[poly] cost := fun g => hz (hc.trans g)
      exact ⟨_, hd, b.of_bound t.strict.bound⟩
  map h k := by simpa only [one_mul] using (k.mono hb).ap h
  clock {t c r x y} ht hc hr hd hx h0 h := by
    have m := RBall.meanClock (c := cost) (u := c) (u' := r)
      (hx.mono fun g => g ()) (.of_forall isPreconnected_Icc)
      (ht.mono left_mem_Icc.mpr) (ht.mono right_mem_Icc.mpr)
      (filter_all _ => ⟨¡hd, fun t ht => ((¡hr) t ht).le⟩)
      (fun s hs => ((h s hs).rsmul (.refl (r s))).trans (.of_ev_eq (.of_forall (mul_comm ..))))
    refine (m.congr (h0.mono fun g => by rw [g]; exact sub_zero _)).trans ?_
    simpa only [mul_one] using (Budget.Bound.refl cost).mul
      (Budget.Bound.of_le (b := b) (.of_forall (abs_nonneg _)) hc)

/-! ## Response bounds by propagation of the energy estimate -/

variable [Engine] [Later] [Fintype I] [GalAPI] [EnergyAPI]
  {s : Hy (Sys I X)} {τ t : Hy ℝ} {j : ℝ}

omit [Later] [EnergyAPI] in
theorem generator (hs : Good s) :
    Ev (FGenOn (Icc 0 τ) (cap N) (s.lin N)) := by
  filter_upwards [hs.galData, Freq.huge.one_lt] with _ g hn
  exact (g.genBase hn.le).lin_fgen hn.le isPreconnected_Icc

section

variable {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]

theorem flow (hb : sharp ≤ b) (hs : Good s)
    (hτ : Ev (τ ∈ Icc 0 1)) {x f : Hy (ℝ → FSeq 3 I)}
    (hd : Ev (PathDerivOn (Icc 0 τ) x (fun r => s.lin N r (x r) + f r)))
    (h0 : RBall R (vsob j) (x 0) cost)
    (hf : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 τ) → RBall R (vsob j) (f r) cost)
    (ht : Ev (t ∈ Icc 0 τ)) :
    RBall R (vsob j) (x t) cost := by
  have ht' : Ev (t ∈ Icc 0 1) := filter_all _ => ⟨(¡ht).1, (¡ht).2.trans (¡hτ).2⟩
  let U : Hy (ℝ → FOp 3 I I) := prop (s.lin N) t
  have h : Ev (PathDerivOn (Icc 0 t) (fun r => U r (x r)) (fun r => U r (f r))) := by
    filter_upwards [generator (τ := τ) hs, hd, ht] with _ g d h
    refine ((g.transport_deriv h d).mono (Icc_subset_Icc_right h.2)).congr_deriv fun _ _ => ?_
    simp only [U, add_sub_cancel_left]
  have ap {r : Hy ℝ} (hr : Ev (r ∈ Icc 0 t)) {y : Hy (FSeq 3 I)}
      (hy : RBall R (vsob j) y cost) : RBall R (vsob j) (U r y) cost :=
    ((((EnergyAPI.prop_lin hs ht' hr).sob j).mono hb).ap_right hy).trans
      (.of_ev_eq (.of_forall (one_mul _)))
  have hz := ht.mono fun g => left_mem_Icc.mpr g.1
  have m := RBall.mean h (.of_forall isPreconnected_Icc) hz
    (ht.mono fun g => right_mem_Icc.mpr g.1) fun r hr =>
    ap hr (hf r (filter_all _ => ⟨(¡hr).1, (¡hr).2.trans (¡ht).2⟩))
  have c : cost * |t - 0| ≲[b] cost := by
    have e : |t - 0| ≲[b] 1 := .of_le (.of_forall (abs_nonneg _)) (ht'.mono fun g => by
      rw [sub_zero, abs_of_nonneg g.1]
      exact g.2)
    simpa only [mul_one] using (Budget.Bound.refl cost).mul e
  simpa only [sub_add_cancel, U, prop_self, LinearMap.id_apply] using
    (m.trans c).add (ap hz h0)

theorem response (hb : sharp ≤ b) (hs : Good s)
    (hτ : Ev (τ ∈ Icc 0 1)) {f : Hy (ℝ → FSeq 3 I)}
    (hc : Ev (ContinuousOn f (Icc 0 τ)))
    (hf : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 τ) → RBall R (vsob j) (f r) cost)
    (ht : Ev (t ∈ Icc 0 τ)) :
    RBall R (vsob j) (respond (s.lin N) 0 f t) cost := by
  refine flow hb hs hτ ?_ ?_ hf ht
  · filter_upwards [generator (τ := τ) hs, hτ, hc] with _ g h c
    exact g.respond_deriv (left_mem_Icc.mpr h.1) c
  · simp only [respond_self]
    exact .zero

end

variable [RawAPI] {o : Hy ℝ}

theorem paid_response (hb : sharp ≤ b) (hs : Good s) (ho : Ev (1 ≤ o))
    (hτ : Ev (τ ∈ Icc 0 1)) {f w e : Hy (ℝ → FSeq 3 I)}
    (hc : Ev (ContinuousOn f (Icc 0 τ)))
    (hd : Ev (Correction s N o τ f w e))
    (hf : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 τ) → OBall b 1 (w r) cost ∧ OBall b 1 (e r) cost)
    (ht : Ev (t ∈ Icc 0 τ)) (j : ℝ) :
    OBall b (vsob j) (respond (s.lin N) 0 f t) (o ^ j * cost) := by
  have sw {r : Hy ℝ} (hr : Ev (r ∈ Icc 0 τ)) : Ev (Supported (ann 256 o) (w r)) :=
    filter_all _ => (¡hd).supp ¡hr
  have bw {r : Hy ℝ} (hr : Ev (r ∈ Icc 0 τ)) :=
    (hf _ hr).1.ann_up (by norm_num) (sw hr) j
  suffices m : OBall b (vsob j) (respond (s.lin N) 0 f t - w t) (o ^ j * cost) by
    simpa only [sub_add_cancel] using m.add (bw ht)
  refine flow hb hs hτ (x := respond (s.lin N) 0 f - w)
    (f := fun r => e r + (s.lin N r - s.localGen N o r) (w r)) ?_ ?_ ?_ ht
  · filter_upwards [generator (τ := τ) hs, hτ, hc, hd] with _ g h c d
    refine ((g.respond_deriv (left_mem_Icc.mpr h.1) c).sub d.deriv).congr_deriv fun _ _ => ?_
    simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply]
    abel
  · simp only [Pi.sub_apply, respond_self, zero_sub]
    exact (bw (hτ.mono fun g => left_mem_Icc.mpr g.1)).neg
  · intro r hr
    have se : Ev (Supported (ann 2048 o) (e r)) :=
      filter_all _ => (¡hd).supp_err ¡hr
    have g := ((hs.raw.leak r ho j j).mono hb).ap (hf r hr).1
    refine ((hf r hr).2.ann_up (by norm_num) se j).add (g.congr ((sw hr).mono fun h => ?_))
    rw [LinearMap.comp_apply, h.proj]

end

theorem provides_ticket [Engine] [GalAPI] [RawAPI] [LocalDivision] [EnergyAPI] : Ticket where
  ticket := by
    intro I _ X _ _ s hs p q o hr A B C hA hB hC τ hτ P x dx hx mx μ hm paid a test
    exact ticket hs hr a test hA hB hC hτ hx mx hm
  ticket_response := by
    intro I _ X _ _ s hs p q o hr A B C hA hB hC τ hτ x dx hx mx b hb cost hcost test t ht j
    obtain ⟨w, e, hd, hf⟩ := ticket hs hr (account hb hcost) (μ := 1)
      (x := fun r _ => x r) (dx := fun r _ => dx r)
      (fun r h u g k => by simpa only [one_smul] using test r h u g k)
      hA hB hC hτ (hx.mono fun g _ => g) (fun r h _ => mx r h) (.of_forall le_rfl)
    refine paid_response hb hs hr.one_le_o hτ ?_ (hd.mono fun g => g ()) ?_ ht j
    · filter_upwards [hs.galData, Freq.huge.one_lt, hx, hA.pass.continuous,
        hB.pass.continuous, hC.pass.continuous] with _ g hn h ca cb cc
      exact (g.genBase hn.le).vertex_on hn.le ca cb cc continuousOn_id (PathDerivOn.continuousOn h)
    · intro r h
      simpa only [one_smul] using hf r h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Pricing.provides_ticket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Pricing
