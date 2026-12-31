module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Tac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Atom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.TaylorProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLP
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Estimates at packet costs

Complete the symbol estimates of V.D1.1 (`SymbolAPI`) and two
applications in the absolute slice calculus (`SliceFeeAPI`).

* The atomic kernel of a ball symbol controls actions on packets,
  both on fields (or slice by slice, through translations) in
  arbitrary tariffs and at a point via nearby input values.
  This implies operator bounds, and even peak bounds by reducing
  via LP to a polynomial-width input after normalizing.
* Mollify to produce smooth domain cutoffs. To get the most out of
  symbolic hypotheses with no loss to the field or slice cost,
  cut off a symbol identically on active frequencies and vanishing
  outside a region of good jets. This uses separation of a countable
  union from the complement of a countable intersection with a halo.
  Combined with Taylor (for reordering to left quantization) we get
  localization where activity depends on input spectra.
* Vanishing around a position gives vanishing of every Taylor term
  there; use again for reordering.
* Some public helpers on saturation for use in support propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Localize

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix Ultra.Plateau.Tac

open Set Ultra Micro Atom
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local instance] makePacketAPI makeHardAPI

variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J] {b : Budget}
variable {p q A B : Hy ℝ}

local notation "K" => capFreq

/-! ## Ball symbol -/

section

variable [Freq]
variable {a : Hy (MSym n I J)} {R D P : Hy ℝ}

/-- Prepare parameters once. -/
structure Setup (b : Budget) (p q A : Hy ℝ) (a : Hy (MSym n I J)) (R D P : Hy ℝ) : Prop
    extends BoxKit p q A R D a where
  sharp : Kit b p q A R D a
  vol : (R/p)^n ≲[b] 1
  size : P ≲ₛ D/p
  acts {f : Hy (V n → I → ℂ)} (hf : TReg f) :
    act K 0 a f ≋ kernel D a (freqBall n P) f

theorem setup (ha : BallSym b p q A a)
    (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow) :
    ∃ R D P : Hy ℝ, Setup b p q A a R D P := by
  obtain ⟨R, hr, hpr, hs⟩ := ha.radius hp.pos
  have hR : Tame R := hp.tame.of_same ⟨hr.2.mono hb, hr.1.mono hb⟩
  obtain ⟨D, hD, hd⟩ := vast
  have hpar : Ev (Param p R D) :=
    hp.pos.and (hpr.and (under_vast hD hd (by fgrow [hR])))
  have hh : BoxKit p q A R D a :=
    ⟨⟨(ha.mono_budget hb).good, hs, hpar, hq.tame.nz⟩, ha.per, hp, hq, hR, hA⟩
  obtain ⟨P, _, hP, hc⟩ := hh.short_cut hp.tame hR hA
  have hv : R/p ≲[b] 1 := by fgrow [hr]
  refine ⟨_, _, _, hh, ⟨ha.good, hs, hpar, hq.tame.nz⟩, by simpa using hv.pow n, hP.1,
    fun hf => hh.action hc hf (.inl (small_of_gap (hr.1.mono hb) hp.cap le_rfl)) ?_⟩
  exact fun k hk => under_vast (hD.mono fun h => half_pos h) (by fgrow [hd]) (hk.freq_poly hf)

theorem left_point {f : Hy (V n → I → ℂ)} (ha : BallSym b p q A a)
    (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow)
    (hf : TReg f) (hB : Tame B) {x : Hy (V n)}
    (hv : ∀ y : Hy (V n), ‖y - x‖ * p ≲ₛ 1 → ‖f y‖ ≲[b] B) :
    ‖act K 0 a f x‖ ≲[b] A * B := by
  obtain ⟨R, D, P, H⟩ := setup ha hp hq hA hb
  refine norm_near_upper ?_ (b.of_bound (((H.acts hf).norm_sub x).rel (hA.mul hB)).strict.bound)
  refine (H.sharp.point fun k hk => hv _ ?_).trans (by fgrow [H.vol])
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hk : ‖freq k‖ ≲ₛ P := .of_le (.of_forall (norm_nonneg _))
    (hk.mono fun h => mem_freqBall.mp h)
  fgrow [hk.trans H.size]

namespace Setup

theorem l1 (H : Setup b p q A a R D P) (B : Hy ℝ) :
    ∑ k ∈ freqBall n P, |(atomWeight p R D (n+1) k * A) * B| ≲[b] A*B := by
  simp only [mul_assoc]
  exact .trans (b.of_bound (Atom.l1 H.param ..)) (by fgrow [H.vol])

theorem nz_w (H : Setup b p q A a R D P) (k : Hy (Λ n)) :
    Ev (atomWeight p R D (n+1) k * A ≠ 0) :=
  (H.param.and H.tA.nz).mono fun h => mul_ne_zero (h.1.weight _ _).ne' h.2

theorem continuous (H : Setup b p q A a R D P) (k : Hy (Λ n)) :
    Ev (Continuous (atom D a k)) :=
  ((H.sharp.atom_nice (n+1) k).cd H.nz 0).mono fun h => h.continuous

theorem entry (H : Setup b p q A a R D P) (k : Hy (Λ n)) (x : Hy (V n)) (j i) :
    ‖atom D a k x j i‖ ≲[b] atomWeight p R D (n+1) k * A :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (Matrix.norm_entry_le_entrywise_sup_norm ..)))
    ((H.sharp.atom_nice _ k).val x)

end Setup

variable {X : Hy Type} [Testable X] {t : Tariff b X}

theorem left_field {f : Family (X → V n → I → ℂ)}
    (ha : BallSym b p q A a)
    (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow)
    (hf : ∀ i : Family X, TReg (f i))
    (hB : Tame B) (h : t.FieldCost f B) :
    t.FieldCost (fun i => act K 0 a (f i)) (A * B) := by
  obtain ⟨R, D, P, H⟩ := setup ha hp hq hA hb
  refine Tariff.FieldCost.fuzz
    (f := fun i => kernel D a (freqBall n P) (f i)) ?_ (hA.mul hB)
    (fun i => H.kernel_reg (hf i) _) (fun i => H.reg.act_reg hq 0 (hf i))
    (fun i => (H.acts (hf i)).symm)
  refine (Tariff.FieldCost.hsum (f := fun k i x =>
    atom D a k x *ᵥ f i (D⁻¹ • freq k + x)) (hA.mul hB).nz (H.l1 B) ?_).congr (.of_forall ?_)
  · intro k _
    exact (h.shift hf _).vmul (H.nz_w k) (fun i => ((hf i).shift _).cont)
      (H.continuous k) (H.entry k)
  · intro; funext i x
    simp only [kernel_apply, Finset.sum_apply, add_comm]

theorem left_slice {a : Hy (MSym (n+1) I J)} {f : Family (X → V (n+1) → I → ℂ)}
    (ha : BallSym b p q A a)
    (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow)
    (hf : ∀ i : Family X, TReg (f i))
    (hB : Tame B) (h : t.SliceCost f B) :
    t.SliceCost (fun i => act K 0 a (f i)) (A * B) := by
  obtain ⟨R, D, P, H⟩ := setup ha hp hq hA hb
  refine Tariff.SliceCost.fuzz
    (f := fun i => kernel D a (freqBall (n+1) P) (f i)) ?_ (hA.mul hB)
    (fun i => H.kernel_reg (hf i) _) (fun i => H.reg.act_reg hq 0 (hf i))
    (fun i => (H.acts (hf i)).symm)
  refine (Tariff.SliceCost.hsum (f := fun k i x =>
    atom D a k x *ᵥ f i (D⁻¹ • freq k + x)) (hA.mul hB).nz (H.l1 B) ?_).congr (.of_forall ?_)
  · intro k _
    exact (h.shift hf _).vmul (H.nz_w k) (fun i => ((hf i).shift _).cont)
      (H.continuous k) (H.entry k)
  · intro; funext i x
    simp only [kernel_apply, Finset.sum_apply, add_comm]

theorem left_op (ha : BallSym b p q A a)
    (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow) :
    OBd b 1 1 (op K 0 a) A := by
  refine RBd.of_unit_ball fun u hu => ?_
  let v : Hy (FSeq n I) := projOp (portBox K) u
  have hv : OBall b 1 v 1 := (oBd_projOp ..).ap_one (.of_ball hu)
  have hs : VSoft v := VSoft.of_cap (.of_forall (supported_projOp _ _))
    (hv.mono (hb.trans subpow_le_poly))
  have hc : (Tariff.basic b Unit).FieldCost (fun _ => vsynth v) 1 :=
    Tariff.fieldCost_basic.mpr
      ⟨Tame.one.nz, fun _ => hv.congr (hs.vanalyze_vsynth.mono Eq.symm)⟩
  have ho := left_field ha hp hq hA hb (f := fun _ => vsynth v)
    (fun _ => hs.reg_vsynth) Tame.one hc
  have ho' := (Tariff.fieldCost_basic.mp ho).2 ()
  simp only [vanalyze_act, mul_one] at ho'
  refine ho'.congr ?_
  filter_upwards [hs.vanalyze_vsynth] with _ he
  rw [he]
  exact (box_op ..).inp.read fun _ h => projOp_mem _ h

end

section

def UnitPeak (v : FSeq n I) : Prop :=
  FinSupp v ∧ ∀ x, ‖vsynth v x‖ ≤ 1

theorem normed {u : FSeq n I} {A : ℝ} (hu : FinSupp u) (hA : 0 ≤ A)
    (h : ∀ x i, ‖vsynth u x i‖ ≤ A) :
    ∃ v, UnitPeak v ∧ A • v = u := by
  have he (x) : ‖vsynth u x‖ ≤ A := (pi_norm_le_iff_of_nonneg hA).mpr (h _)
  obtain rfl|hp := hA.eq_or_lt
  · refine ⟨u, ⟨hu, fun x => (he x).trans zero_le_one⟩, ?_⟩
    have hz : vsynth u = 0 := funext fun x => norm_le_zero_iff.mp (he x)
    rw [zero_smul, ← vanalyze_vsynth' hu.summable, hz, map_zero]
  refine ⟨A⁻¹ • u, ⟨hu.smul _, fun x => ?_⟩, smul_inv_smul₀ hp.ne' _⟩
  rw [LinearMap.map_smul_of_tower, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one]
  exact he x

variable [Freq]

theorem peak_cut {u : Hy (FSeq n I)} (hu : Ev (UnitPeak u)) :
    ∃ v : Hy (FSeq n I), VSoft v ∧
      Ev (EqOn v u (portBox K)) ∧ (∀ x : Hy (V n), ‖vsynth v x‖ ≲ 1) := by
  let M : Hy ℝ := 1+n*K
  let v : Hy (FSeq n I) := lpLow M u
  have hm : Ev (0 < M) := capFreq_pos.mono fun h => by unfold M; positivity
  have hb : OBall poly 1 u 1 := by
    refine RBall.of_pr (w := 1) fun i => .of_ball (hu.mono fun h => ?_)
    have s := (h.1.pr i).summable
    rw [← analyze_synth s]
    exact ball_analyze (continuous_synth s)
      fun x => (norm_le_pi_norm (vsynth u x) i).trans (h.2 x)
  have hs : Ev (Supported (portBox (2*M)) v) := hm.mono fun hm k hk => by
    have hk : 2*M ≤ ‖freq k.1‖ := le_of_not_ge hk
    dsimp only [v]
    rw [lpLow_apply, lpLowSym_eq_zero hm (hk.trans (norm_le_eucl _))]
    simp
  refine ⟨v, VSoft.of_box hs (by unfold M; fgrow [capFreq_tame])
    ((RBd.of_ball (.of_forall (lpLow_bd ..))).ap_one hb), hm.mono fun hm k hk => ?_, ?_⟩
  · have h : eucl (freq k.1) ≤ M := by
      refine (eucl_le_brk _).trans ((brk_le _).trans ?_)
      rw [Fintype.card_fin]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))
    dsimp only [v]
    rw [lpLow_apply, lpLowSym_eq_one hm h, Complex.ofReal_one, one_mul]
  · exact fun x => .trans (.of_le (.of_forall (norm_nonneg _))
      ((hu.and hm).mono fun h => norm_vsynth_lpLow (fun i => (h.1.1.pr i).summable)
        h.2 h.1.2 x)) (.const _)

theorem left_peak {a : Hy (MSym n I J)} (ha : BallSym b p q A a)
    (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow) :
    PeakBd b (op K 0 a) A := by
  intro u B hu
  obtain ⟨R, hr, hr', he⟩ := hu.out
  obtain ⟨u', hu'⟩ := ev_exists.mp
    ((hu.fin.and (hr'.and he)).mono fun h => normed h.1 h.2.1 h.2.2)
  obtain ⟨v, hv, heg, hs⟩ := peak_cut (hu'.mono And.left)
  refine ⟨.of_forall (((box_op ..).out.write u).finSupp (portBox_finite _)), fun x i => ?_⟩
  have he : Ev (vsynth (op K 0 a u) = R • act K 0 a (vsynth v)) := by
    filter_upwards [hv.vanalyze_vsynth, heg, hu'.mono And.right] with _ hv heg he
    rw [act_apply, hv, ← he, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
      (box_op ..).inp.read heg]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ _))) ?_
  refine .trans (.of_ev_eq (he.mono fun h => by rw [h, Pi.smul_apply, norm_smul])) ?_
  have hb := left_point ha hp hq hA hb hv.reg_vsynth Tame.one (x := x)
    (fun y _ => b.of_bound (hs y))
  simp only [Real.norm_eq_abs]
  fgrow [hr, hb]

end

/-! ## Cutoffs -/

section
open MeasureTheory Metric Filter
open scoped Convolution ContDiff

def indicator (S : Set (V n)) : V n → ℝ :=
  (thickening (1/2) S).indicator (fun _ => 1)

theorem local_int (S : Set (V n)) : LocallyIntegrable (indicator S) volume :=
  continuous_const.locallyIntegrable.indicator isOpen_thickening.measurableSet

theorem conv_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] ℝ →L[ℝ] F)
    {f : V n → E} (hc : HasCompactSupport f) (hf : Continuous f)
    (S : Hy (Set (V n))) (x : Hy (V n)) :
    ‖(f ⋆[L, volume] indicator S) x‖ ≲[Budget.base] 1 := by
  classical
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
    (.const (∫ t, ‖L‖ * ‖f t‖))
  intro
  rw [convolution_def]
  refine norm_integral_le_of_norm_le ((hf.integrable_of_hasCompactSupport hc).norm.const_mul _)
    (.of_forall fun t => (L.le_opNorm₂ ..).trans ?_)
  exact mul_le_of_le_one_right (by positivity)
    (by simp only [indicator, Set.indicator]; split <;> simp)

theorem conv_jet {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] ℝ →L[ℝ] F)
    {f : V n → E} (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (S : Hy (Set (V n))) (x : Hy (V n)) :
    AllJetAt .base 1 (f ⋆[L, volume] indicator S) x := by
  intro k
  induction k generalizing E F with
  | zero =>
    refine .of_order_zero (.of_forall ?_) (conv_bound L hc hf.continuous S x)
    intro
    simpa using (hc.contDiff_convolution_left (n := 0) L
      (hf.of_le (by simp)) (local_int S)).contDiffAt (x := x)
  | succ k ih =>
    exact .of_hasFDerivAt (ih _ (hc.fderiv ℝ) (hf.fderiv_right (by simp)))
      (conv_bound L hc hf.continuous S x)
      (.of_forall (.of_forall (hc.hasFDerivAt_convolution_left L
        (hf.of_le (by simp)) (local_int S))))

def bump : ContDiffBump (0 : V n) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

def cut (S : Set (V n)) :=
  bump.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] indicator S

theorem cut_eq {S : Set (V n)} {x : V n} {c : ℝ}
    (h : ∀ y ∈ ball x (1/2), indicator S y = c) :
    cut S x = c :=
  have hx := h x (mem_ball_self (by norm_num))
  (ContDiffBump.normed_convolution_eq_right
    (fun y hy => (h y hy).trans hx.symm)).trans hx

theorem cut_one {S : Set (V n)} {x : V n} (hx : x ∈ S) : cut S x = 1 :=
  cut_eq fun _ hy => indicator_of_mem (mem_thickening_iff.mpr ⟨x, hx, hy⟩) _

theorem cut_support {S : Set (V n)} {x : V n} (h : cut S x ≠ 0) :
    x ∈ thickening 1 S := by
  by_contra hn
  refine h (cut_eq fun y hy => indicator_of_notMem (fun hy' => ?_) _)
  obtain ⟨z, hz, hd⟩ := mem_thickening_iff.mp hy'
  exact hn (mem_thickening_iff.mpr ⟨z, hz, (dist_triangle x y z).trans_lt (by
    rw [dist_comm x]; linarith [mem_ball.mp hy])⟩)

theorem cut_period {S : Set (V n)} {v} (h : ∀ x, x + v ∈ S ↔ x ∈ S)
    (x : V n) : cut S (x + v) = cut S x := by
  have hi (y : V n) : indicator S (y + v) = indicator S y := by
    have e : y + v ∈ thickening (1/2) S ↔ y ∈ thickening (1/2) S := by
      rw [mem_thickening_iff, (add_right_surjective v).exists, mem_thickening_iff]
      simp only [h, dist_add_right]
    simp only [indicator, Set.indicator]
    classical
    exact if_congr e rfl rfl
  simp only [cut, convolution_def, add_sub_right_comm x v, hi]

theorem neighborhood (S : Hy (Set (V n))) {R : Hy ℝ} (hR : Ev (0 < R)) :
    ∃ χ : Hy (V n → ℝ), Nice .base R⁻¹ 1 χ ∧
      Ev (∀ x, (x ∈ S → χ x = 1) ∧ (χ x ≠ 0 → ∃ y ∈ S, ‖x - y‖ < R)) ∧
      Ev (∀ v, (∀ x, x + v ∈ S ↔ x ∈ S) → ∀ x, χ (x + v) = χ x) := by
  let T : Hy (Set (V n)) := {x | R • x ∈ S}
  refine ⟨fun x => cut T (R⁻¹ • x), fun x => ?_, ?_, ?_⟩
  · have h : AllJetAt .base 1 (fun y => cut T (R⁻¹ • x + y)) 0 :=
      .comp_add_left _ (conv_jet _
        bump.hasCompactSupport_normed bump.contDiff_normed T _)
    refine h.congr ?_
    filter_upwards [hR] with _ hR
    exact .of_forall fun y => by
      dsimp only
      rw [inv_inv, smul_add, inv_smul_smul₀ hR.ne']
  · filter_upwards [hR] with _ hR x
    refine ⟨fun hx => cut_one ?_, fun h => ?_⟩
    · simpa only [T, mem_ofPred_eq, smul_inv_smul₀ hR.ne']
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp (cut_support h)
    refine ⟨_, hy, ?_⟩
    have he := mul_lt_mul_of_pos_left hd hR
    rw [dist_eq_norm, mul_one] at he
    rw [← smul_inv_smul₀ hR.ne' x, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact he
  · filter_upwards [hR] with _ hR v h x
    rw [smul_add, cut_period]
    intro y
    simp only [T, mem_ofPred_eq, smul_add, smul_inv_smul₀ hR.ne', h]

end

/-! ## Saturating external separation properties -/

public section

theorem separate {X : Type*} {P Q : Hy X → Prop}
    (hp : Plateau fun x : Hy X => ¬ P @x) (hq : Plateau Q)
    (h : ∀ x : Hy X, P @x → Q @x) :
    ∃ S : Hy (Set X), (∀ x : Hy X, P @x → Ev (x ∈ S)) ∧
      (∀ x : Hy X, Ev (x ∈ S) → Q @x) := by
  let f (x : Hy X) (b : Hy Bool) :=
    (P @x → Ev (b = true)) ∧ (Ev (b = true) → Q @x)
  obtain ⟨g, hg⟩ := Plateau.select (p := f) (.and
    (.imp (hp.pull Prod.fst) (.ev fun z : X × Bool => z.2 = true))
    (.imp (by plateau) (hq.pull Prod.fst)))
  have he (x : Hy X) : f x (g x) := by
    refine hg x ?_
    by_cases hx : P x
    · exact ⟨true, fun _ => .of_forall rfl, fun _ => h x hx⟩
    · exact ⟨false, fun h => (hx h).elim, fun h => by cases (show false = true from ev_const.mp h)⟩
  exact ⟨{x | g x = true}, fun x => (he x).1, fun x => (he x).2⟩

variable {Z : Type*} [Freq]

theorem plat_tiny (f : Hy (Z → ℝ)) :
    Plateau fun z : Hy Z => Tiny (f z) := by
  simp only [tiny_iff]; plateau

theorem plat_bound (f g : Hy (Z → ℝ)) :
    Plateau fun z : Hy Z => f z ≲ₛ g z := by
  simp only [bound_subpow_iff]; plateau

theorem plat_jet {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Hy (Z → ℝ)) (f : Hy (Z → X → E)) (x : Hy (Z → X)) :
    Plateau fun z : Hy Z => AllJetAt subpow (b z) (f z) (x z) := by
  plateau [plat_bound]

theorem plat_spect (f : Hy (Z → V n → I → ℂ)) (k : Hy (Z → Λ n)) :
    Plateau fun z : Hy Z => ¬ Spect (f z) (k z) := by
  simp only [spect_vector]
  plateau [plat_tiny]

theorem radius {R : Hy ℝ → Prop}
    (hr : Plateau R) (hp : Ev (0 < p))
    (h : ∀ r : Hy ℝ, r ≺ₛ p → R @r) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≐ₛ p ∧ R @r := by
  obtain ⟨S, hs, hs'⟩ := separate (P := fun r => r ≺ₛ p)
    (by plateau [plat_bound]) hr h
  obtain ⟨C, hC, hc, he⟩ := subpow.uniform (fun r => r ∉ S) (fun _ => p) id
    (fun r hr' => by_contra fun hn => ev_not.mp hr' (hs r hn))
  have hd : Ev (0 < p/(1+C)) := by
    filter_upwards [hp, hc] with _ hp hc
    positivity
  refine ⟨_, hd, ?_, hs' _ ?_⟩
  · have hc' := subpow.bound_one.mpr hC
    fgrow [hc, hc']
  · filter_upwards [hp, hc, hd, he] with _ hp hc hd he
    by_contra hn
    have he := he _ hn
    dsimp only [id_eq] at he
    rw [abs_of_pos hp, abs_of_pos hd, ← mul_div_assoc] at he
    have hpos : 0 < 1+C := by positivity
    linarith [(le_div_iff₀ hpos).mp he]

end

section

variable [Freq]

open Metric

omit [Freq] in
theorem tsupport_close {χ : V n → ℝ} {S : Set (V n)} {r : ℝ} (hr : 0 < r)
    (h : ∀ y, χ y ≠ 0 → ∃ z ∈ S, ‖y-z‖ < r/2) {x : V n}
    (hx : x ∈ tsupport χ) : ∃ z ∈ S, ‖x-z‖ < r := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx _ (half_pos hr)
  obtain ⟨z, hz, he⟩ := h y hy
  refine ⟨z, hz, ?_⟩
  rw [← dist_eq_norm] at he ⊢
  linarith [dist_triangle x y z]

public theorem period_cut {P Q : Hy (V n) → Prop}
    (hP : Plateau fun x : Hy (V n) => ¬ P @x) (hQ : Plateau Q)
    (hp : Ev (0 < p))
    (h : ∀ x : Hy (V n), P @x → ∀ y : Hy (V n), ‖y-x‖ ≺ₛ p → Q @y)
    (g : Λ n →+ V n)
    (hg : ∀ (x : Hy (V n)) (k : Hy (Λ n)), P @x → P (x + g k)) :
    ∃ χ : Hy (V n → ℝ), Nice subpow p⁻¹ 1 χ ∧
      Ev (∀ x k, χ (x + g k) = χ x) ∧
      (∀ x : Hy (V n), P @x → Ev (χ x = 1)) ∧
      ∀ x : Hy (V n), Ev (x ∈ tsupport χ) → Q @x := by
  obtain ⟨S, hS, he⟩ := separate hP (Plateau.all (Plateau.imp
    (by plateau [plat_bound]) (hQ.pull Prod.snd))) h
  let P' (r : Hy ℝ) := ∀ x y : Hy (V n), Ev (x ∈ S ∧ ‖y-x‖ < r) → Q @y
  have hp' : Plateau P' := .all (.all (.imp (by plateau) (hQ.pull Prod.snd)))
  obtain ⟨r, hr, hsize, hr'⟩ := radius hp' hp (fun r hrs x y hxy =>
    he x hxy.left y (small_of_gap
      (.of_le (.of_forall (norm_nonneg _)) (hxy.right.mono fun e => e.le)) hrs le_rfl))
  let T : Hy (Set (V n)) := {x | ∀ k, x + g k ∈ S}
  obtain ⟨χ, hc, hcut, hper⟩ := neighborhood T (hr.mono fun h => half_pos h)
  refine ⟨χ, (hc.mono_budget (Budget.base_le subpow)).mono_freq
    (by fgrow [hr]) (by fgrow [hsize]), ?_, ?_, ?_⟩
  · filter_upwards [hper] with _ hper x k
    apply hper
    intro y
    simp only [T, mem_ofPred_eq, add_assoc, ← map_add]
    symm
    exact (add_left_surjective k).forall
  · intro x hx
    have ht : Ev (x ∈ T) := ev_forall.mpr fun k => hS _ (hg x k hx)
    filter_upwards [hcut, ht] with _ hcut hs using (hcut x).1 hs
  · intro y hy
    obtain ⟨x, hx⟩ := ev_exists.mp ((hr.and (hcut.and hy)).mono fun h =>
      tsupport_close h.1 (fun x => (h.2.1 x).2) h.2.2)
    refine hr' x y (hx.mono fun h => ⟨?_, h.2⟩)
    simpa using h.1 0

public theorem halo_cut {P Q : Hy (V n) → Prop}
    (hP : Plateau fun x : Hy (V n) => ¬ P @x) (hQ : Plateau Q)
    (hp : Ev (0 < p))
    (h : ∀ x : Hy (V n), P @x → ∀ y : Hy (V n), ‖y-x‖ ≺ₛ p → Q @y) :
    ∃ χ : Hy (V n → ℝ), Nice subpow p⁻¹ 1 χ ∧
      (∀ x : Hy (V n), P @x → Ev (χ x = 1)) ∧
      ∀ x : Hy (V n), Ev (x ∈ tsupport χ) → Q @x := by
  obtain ⟨χ, hc, -, hχ⟩ := period_cut hP hQ hp h 0 (by simp)
  exact ⟨χ, hc, hχ⟩

variable {χ : Hy (V n → ℝ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Hy (PS n → E)} {x ξ : Hy (V n)}

theorem good_local (hc : Nice subpow p⁻¹ 1 χ)
    (ha : Ev (ξ ∈ tsupport χ) → GoodAt subpow p q A a x ξ) :
    GoodAt subpow p q A (fun z => χ z.2 • a z) x ξ := by
  by_cases h : Ev (ξ ∈ tsupport χ)
  · exact ((GoodAt.of_ξ (hc ξ)).smul (ha h)).mono (by fgrow [])
  · refine GoodAt.zero.congr ?_
    filter_upwards [ev_not.mpr h] with _ h
    filter_upwards [continuous_snd.continuousAt (x := (x, ξ))
      (notMem_tsupport_iff_eventuallyEq.mp h)] with z hz
    rw [show χ z.2 = 0 from hz, zero_smul]

theorem agree_local (hc : Nice subpow p⁻¹ 1 χ)
    (ha : ¬ Tiny ‖a (x, ξ)‖ → Ev (χ ξ = 1)) :
    Tiny ‖a (x, ξ) - χ ξ • a (x, ξ)‖ := by
  by_cases h : Tiny ‖a (x, ξ)‖
  · refine (h.add ?_).of_bound (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_sub_le ..)))
    simp only [norm_smul]
    exact h.mul_left ((hc.val ξ).mono subpow_le_poly)
  · exact .of_zero ((ha h).mono fun he => by simp [he])

omit [Freq] in
theorem tsupp {v : Hy E} (h : Ev (χ ξ • v ≠ 0)) : Ev (ξ ∈ tsupport χ) :=
  h.mono fun h => subset_tsupport _ (show χ ξ ≠ 0 from fun hz => h (by rw [hz, zero_smul]))

theorem trim (ha : Band p q A a) (hp : Gap p q) (hc : Concentrated p a) :
    ∃ a' : Hy (PS n → E), CompactBand p q A a' ∧
      ∀ x ξ : Hy (V n), ‖ξ‖ ≲ K → Tiny ‖a (x, ξ) - a' (x, ξ)‖ := by
  obtain ⟨χ, hχ, h1, hs⟩ := halo_cut
    (P := fun ξ => Ev (‖ξ‖ ≤ K) ∧ ∃ x : Hy (V n), ¬ Tiny ‖a (x, ξ)‖)
    (Q := fun ξ => ‖ξ‖ ≐ₛ p)
    (by plateau [plat_tiny]) (by plateau [plat_bound]) hp.freq.pos
    (fun ξ ⟨hξ, x, hx⟩ _ he => norm_of_gap
      (hc x _ (.of_le (.of_forall (norm_nonneg _)) hξ) hx) he)
  refine ⟨fun z => χ z.2 • a z, ⟨?_, fun x ξ =>
    good_local hχ (fun h => ha.good _ _ (hs _ h)), fun x ξ h => hs _ (tsupp h)⟩,
    fun x ξ hξ => agree_local hχ fun hv => h1 ξ ⟨?_, x, hv⟩⟩
  · exact ha.reg.per.mono fun h ξ x k => congrArg (χ ξ • ·) (h ξ x k)
  · have h : ‖ξ‖ ≺ₛ K := small_of_gap (hc x ξ hξ hv).1 hp.freq.cap le_rfl
    filter_upwards [h.strict.lt, capFreq_pos] with _ h hk
    rw [abs_norm, abs_of_pos hk] at h
    exact h.le

end

section
variable [Freq]
variable {a : Hy (MSym n I J)}

/-- Concentrated symbols: reorder, trim; trimming costs dust. -/
theorem op_bd (ha : Band p q A a) (hp : Gap p q) (hA : Tame A)
    (hc : Concentrated p a) (θ : ℝ) :
    OBd subpow 1 1 (op K θ a) A := by
  classical
  have hr := ha.reorder hp hA (0 - θ)
  obtain ⟨g, hg, he⟩ := trim hr hp (ha.reg.reorder_concentrated hp hc _)
  have hd := (hr.reg.sub (hg.ballSym.reg hp.freq hp.slow hA)).op_dust hp.slow 0 he
  simpa only [map_sub, op_reorder, sub_add_cancel] using
    (hd.pay hA).add (left_op hg.ballSym hp.freq hp.slow hA le_rfl)

theorem op_comp {L : Type} [Fintype L] {g : Hy (MSym n L I)}
    (ha : Band p q A a) (hg : Band p q B g)
    (hp : Gap p q) (hA : Tame A) (hB : Tame B)
    (hc : Concentrated p a ∨ Concentrated p g) (r t h : ℝ) (m : ℕ) :
    OBd subpow 1 1
      ((op K r a ∘ₗ op K t g) - op K h (mixTaylor (.comp r t h) m a g))
      (A * B * (q / p) ^ m) := by
  have he := (hA.mul hB).mul ((hp.slow.tame.div hp.freq.tame).pow m)
  simpa only [mixError, map_sub, sub_add_sub_cancel] using
    ((ha.reg.op_comp_dust hg.reg hp hc r t h).pay he).add
      (op_bd (ha.mixError hg hp hA hB (.comp r t h) m) hp he
        (ha.reg.mixError_concentrated hg.reg hp hc _ _) h)

/-! ## Frequencies active on an input -/

theorem active [DecidableEq I] {f : Hy (V n → I → ℂ)}
    (ha : SymReg q a) (hp : Gap p q) (hf : BandOn p q A a f)
    (θ : ℝ) {k : Hy (Λ n)} (hk : Spect f k)
    {x : Hy (V n)}
    (hv : ¬ Tiny ‖reorder K θ a (x, freq k)‖) :
    ‖freq k‖ ≲ₛ p ∧ BandNear p q A a (freq k) := by
  obtain ⟨y, η, -, he, hv⟩ := (HardProof.mixed_seen ha (g := fun _ => 1)
    (.const (.const _)) hp.slow (hf.safe.spect hk).strict.bound
    ⟨-θ, 0, 0, 0⟩ x hv).1
  refine hf.active hk ?_ hv
  conv_lhs => enter [i]; rw [norm_sub_rev]
  exact small_of_gap he hp.gap le_rfl

variable {X : Hy Type} [Testable X] {t : Tariff subpow X}

omit [Freq] in
public theorem in_range {Y : Type} (f : Family (X → Y)) (y : Hy Y)
    (h : Ev (y ∈ range f)) : ∃ x : Family X, Ev (f x = y) := by
  rcases Testable.cases' (ι := X) with hX|hX
  · exact ev_exists'.mp h
  · obtain ⟨_, he, x, -⟩ := (hX.and h).exists
    exact (he.false x).elim

theorem left_proxy {c : Hy (MSym n I J)} (hr : SymReg q c)
    (hp : Scale p) (hq : Scale q) (hA : Tame A)
    {f : Family (X → V n → I → ℂ)} (hf : ∀ i : Family X, TReg (f i))
    (ha : ∀ (i : Family X) (k : Hy (Λ n)), Spect (f i) k →
      ∀ x : Hy (V n), ¬ Tiny ‖c (x, freq k)‖ →
      ‖freq k‖ ≲ₛ p ∧ BandNear p q A c (freq k)) :
    ∃ g : Hy (MSym n I J), BallSym subpow p q A g ∧
      ∀ i : Family X, act K 0 c (f i) ≋ act K 0 g (f i) := by
  let S : Hy (Set (V n → I → ℂ)) := range f
  let P (ξ : Hy (V n)) := ∃ (f : Hy (V n → I → ℂ)) (k : Hy (Λ n)) (x : Hy (V n)),
    Ev (f ∈ S) ∧ Spect f k ∧ Ev (ξ = freq k) ∧ ¬ Tiny ‖c (x, freq k)‖
  let Q (η : Hy (V n)) := ‖η‖ ≲ₛ p ∧ ∀ y : Hy (V n), GoodAt subpow p q A c y η
  have hall (ξ : Hy (V n)) (h : P ξ) (η : Hy (V n)) (he : ‖η - ξ‖ ≺ₛ p) : Q η := by
    obtain ⟨u, k, x, hu, hk, hξ, hv⟩ := h
    obtain ⟨i, hi⟩ := in_range f u hu
    obtain ⟨hl, hn⟩ := ha i k (hk.congr (hi.mono Eq.symm)) x hv
    have hd : ‖η - freq k‖ ≺ₛ p :=
      small_of_gap (.of_ev_eq (hξ.mono fun e => by dsimp only at e; rw [e])) he le_rfl
    exact ⟨norm_near_upper hl hd.bound,
      fun _ => hn _ _ hd⟩
  obtain ⟨χ, hχ, hP, hQ⟩ := halo_cut (P := P) (Q := Q)
    (by unfold P; plateau [plat_spect, plat_tiny])
    (by unfold Q; plateau [plat_jet, plat_bound]) hp.pos hall
  have hg : BallSym subpow p q A (fun z => χ z.2 • c z) :=
    ⟨hr.per.mono (fun h ξ x k => congrArg (χ ξ • ·) (h ξ x k)),
      fun x ξ => good_local hχ (fun h => (hQ _ h).2 _),
      fun _ _ h => (hQ _ (tsupp h)).1⟩
  exact ⟨_, hg, fun i => hr.act_left_fuzz (hg.reg hp hq hA) hq (hf i)
    (fun k hk _ x => agree_local hχ fun hv =>
      hP _ ⟨f i, k, x, .of_forall (mem_range_self i), hk, .of_forall rfl, hv⟩)⟩

theorem family (ha : SymReg q a) (hp : Gap p q) (hA : Tame A) (θ : ℝ)
    {f : Family (X → V n → I → ℂ)} (hf : ∀ i : Family X, BandOn p q A a (f i)) :
    ∃ g : Hy (MSym n I J), BallSym subpow p q A g ∧
      ∀ i : Family X, act K θ a (f i) ≋ act K 0 g (f i) := by
  classical
  obtain ⟨g, hg, he⟩ := left_proxy (ha.reorder hp.slow (0 - θ)) hp.freq hp.slow hA
    (f := f) (fun i => (hf i).safe.reg)
    (fun i k hk x hv =>
      let ⟨hl, hn⟩ := active ha hp (hf i) _ hk hv
      ⟨hl, ha.reorder_near hp hA (hp.freq.norm_cap hl) hn _⟩)
  simp only [act_reorder] at he
  exact ⟨g, hg, he⟩

theorem act_point {f : Hy (V n → I → ℂ)}
    (ha : SymReg q a) (hp : Gap p q) (hA : Tame A)
    (hf : BandOn p q A a f) (θ : ℝ)
    (hB : Tame B) {x : Hy (V n)}
    (hv : ∀ y : Hy (V n), ‖y - x‖ * p ≲ₛ 1 → ‖f y‖ ≲ₛ B) :
    ‖act K θ a f x‖ ≲ₛ A * B := by
  obtain ⟨g, hg, he⟩ := family ha hp hA θ (X := Unit) (f := fun _ => f) (fun _ => hf)
  exact norm_near_upper (left_point hg hp.freq hp.slow hA le_rfl hf.safe.reg hB hv)
    (((he ()).norm_sub x).small (hA.mul hB))

theorem act_field {f : Family (X → V n → I → ℂ)}
    (ha : SymReg q a) (hp : Gap p q) (hA : Tame A)
    (hf : ∀ i : Family X, BandOn p q A a (f i)) (θ : ℝ)
    (hB : Tame B) (h : t.FieldCost f B) :
    t.FieldCost (fun i => act K θ a (f i)) (A * B) := by
  obtain ⟨g, hg, he⟩ := family ha hp hA θ hf
  have hf (i : Family X) := (hf i).safe.reg
  exact (left_field hg hp.freq hp.slow hA le_rfl hf hB h).fuzz (hA.mul hB)
    (fun i => (hg.reg hp.freq hp.slow hA).act_reg hp.slow 0 (hf i))
    (fun i => ha.act_reg hp.slow θ (hf i)) (fun i => (he i).symm)

theorem act_slice {a : Hy (MSym (n+1) I J)} {f : Family (X → V (n+1) → I → ℂ)}
    (ha : SymReg q a) (hp : Gap p q) (hA : Tame A)
    (hf : ∀ i : Family X, BandOn p q A a (f i)) (θ : ℝ)
    (hB : Tame B) (h : t.SliceCost f B) :
    t.SliceCost (fun i => act K θ a (f i)) (A * B) := by
  obtain ⟨g, hg, he⟩ := family ha hp hA θ hf
  have hf (i : Family X) := (hf i).safe.reg
  exact (left_slice hg hp.freq hp.slow hA le_rfl hf hB h).fuzz (hA.mul hB)
    (fun i => (hg.reg hp.freq hp.slow hA).act_reg hp.slow 0 (hf i))
    (fun i => ha.act_reg hp.slow θ (hf i)) (fun i => (he i).symm)

open HardProof

theorem reorder_tiny [DecidableEq I]
    (ha : SymReg q a) (hp : Gap p q) (hA : Tame A) (θ : ℝ) {x ξ : Hy (V n)}
    (hξ : ‖ξ‖ ≲ K) (hn : BandNear p q A a ξ)
    (hi : Invisible p a x ξ) :
    Tiny ‖reorder K θ a (x, ξ)‖ := by
  let σ : Mix := ⟨-θ, 0, 0, 0⟩
  have ht (m : ℕ) : Tiny ‖mixTaylor σ m a (fun _ => (1 : Matrix I I ℂ)) (x, ξ)‖ := by
    simp only [mixTaylor, Finset.sum_apply]
    induction m with
    | zero => simpa using Tiny.zero
    | succ m ih =>
      have hm := tiny_mixTerm (ha.mono_freq hp.slow.tame.nz hp.gap.bound)
        (g := fun _ => (1 : Matrix I I ℂ)) (.const (.const _)) hp.freq hξ (.inl hi) σ m
      simp only [Finset.sum_range_succ]
      exact (ih.add hm).of_bound (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_add_le ..)))
  refine tiny_of_decay hp.ratio hA.1 fun m => ?_
  refine norm_near_upper ((ht m).small (((hp.slow.tame.div hp.freq.tame).pow m).mul hA)) ?_
  have he := ha.mixError_near (g := fun _ => (1 : Matrix I I ℂ)) (.const (.const _))
    hp hA Tame.one hξ hn (fun _ _ _ => .const (.const _)) σ m
  exact (he.good hp.freq.tame.nz x).val.trans (by fgrow [])

theorem test_point {f : Hy (V n → I → ℂ)} (ha : SymReg q a) (hq : Scale q)
    (hf : Safe f) {x : Hy (V n)}
    (hx : ∀ k : Hy (Λ n), Spect f k → Tiny ‖a (x, freq k)‖) :
    Tiny ‖act K 0 a f x‖ := by
  let U : Hy ((V n → I → ℂ) →ₗ[ℂ] (Unit → J → ℂ)) :=
    { toFun := fun f _ => act K 0 a f x
      map_add' := fun f g => funext fun _ => congrFun ((act K 0 a).map_add f g) x
      map_smul' := fun c f => funext fun _ => congrFun ((act K 0 a).map_smul c f) x }
  have hU : Respects U :=
    fun _ hr ht _ => respects_act ha hq 0 hr ht x
  have he : U f ≋ 0 := by
    refine test hf hU (W := 0) (fun _ _ _ => .refl _) fun k hk v hv => ?_
    simp only [LinearMap.zero_apply, Fuzz.zero_iff]
    intro _
    have hb : Tiny ‖osc k x • (a (x, freq k) *ᵥ v)‖ := by
      simp only [norm_smul, norm_osc, one_mul]
      exact ((hx k hk).mul_right hv).of_bound (poly.of_bound (norm_mv ..))
    have he := (ha.act_left_mode hq (hf.spect hk) hv).norm_sub x
    exact (he.add hb).of_bound (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_norm_sub_add ..)))
  exact he.norm ()

theorem act_point_tiny {f : Hy (V n → I → ℂ)}
    (ha : SymReg q a) (hp : Gap p q) (hA : Tame A)
    (hf : BandOn p q A a f) (θ : ℝ) {x : Hy (V n)}
    (hv : ∀ k : Hy (Λ n), Spect f k →
      ∀ y ξ : Hy (V n), ‖y - x‖ * p ≲ₛ 1 → ‖ξ - freq k‖ ≲ₛ q → Tiny ‖a (y, ξ)‖) :
    Tiny ‖act K θ a f x‖ := by
  classical
  conv => enter [1, i]; rw [← act_reorder K θ 0]
  refine test_point (ha.reorder hp.slow _) hp.slow hf.safe fun k hk =>
    by_contra fun hn => hn ?_
  refine reorder_tiny ha hp hA _ (hf.safe.spect hk).strict.bound
    (active ha hp hf _ hk hn).2 ?_
  exact fun y ξ hy he => hv k hk y ξ hy.bound (he.bound.trans hp.slow.lower)

end

public theorem makeSymbolAPI : SymbolAPI where
  atom_nice := fun ha hs hr hq => Kit.atom_nice ⟨ha, hs, hr, hq⟩
  sum_atomWeight := Atom.sum_atomWeight
  atom_expand := fun ha hs hr hp hq hR hA hP _ hξ x =>
    Kit.cut ⟨ha, hs, hr.mono (fun h => ⟨h.1, h.2.1, h.2.2.1⟩), hq⟩ hp hR hA
      (hr.mono fun h => h.2.2.2) hP x _ hξ
  act_left_expand := by
    intro _ _ _ _ _ _ p q A R D P a f ha hper hs hr hp hq hR hA hP hf hc hd
    have h : BoxKit p q A R D a :=
      ⟨⟨ha, hs, hr.mono (fun h => ⟨h.1, h.2.1, h.2.2.1⟩), hq.tame.nz⟩, hper, hp, hq, hR, hA⟩
    have he := h.action (h.cut hp.tame hR hA (hr.mono fun h => h.2.2.2) hP) hf hc hd
    intro x
    simpa only [kernel_apply] using he x
  act_left_expand_short := by
    intro _ _ _ _ _ _ p q A R D a ha hper hs hr hp hq hR hA
    have h : BoxKit p q A R D a := ⟨⟨ha, hs, hr, hq.tame.nz⟩, hper, hp, hq, hR, hA⟩
    obtain ⟨P, hP, hl, hcut⟩ := h.short_cut hp.tame hR hA
    exact ⟨P, hP, hl, fun _ hf hc hd x => by
      simpa only [kernel_apply] using h.action hcut hf hc hd x⟩
  atom_sum_reg := by
    intro _ _ _ _ _ _ p q A R D a f ha hper hs hr hp hq hR hA hf s
    have h : BoxKit p q A R D a := ⟨⟨ha, hs, hr, hq.tame.nz⟩, hper, hp, hq, hR, hA⟩
    simp only [← kernel_apply]
    exact h.kernel_reg hf s
  left_op := left_op
  left_peak := left_peak
  left_point := left_point
  left_slice := left_slice
  act_point := act_point
  act_field := act_field
  act_slice := act_slice
  act_point_tiny := act_point_tiny
  op_bd := op_bd
  op_comp := op_comp
  neighborhood := neighborhood
  trim := fun ha hp _ => trim ha hp

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Localize.makeSymbolAPI
end

/-! ## Two slice consequences -/

section

variable [Freq] {X : Hy Type} [Testable X] {t : Tariff subpow X}
variable {f : Family (X → V (n+1) → I → ℂ)}

theorem sliceCost_pd
    (hf : t.SliceCost f A) (hA : Tame A) (hp : Scale p)
    (hl : ∀ i : Family X, Low p (f i)) (j : Fin (n+1)) :
    t.SliceCost (fun i => pd j (f i)) (p * A) := by
  classical
  let m : V (n+1) →L[ℝ] Matrix I I ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun ξ => (Complex.I * ξ j) • 1
      map_add' := by intros; simp [mul_add, add_smul]
      map_smul' := by intros; simp [← Complex.coe_smul, smul_smul, mul_left_comm] }
  have hr (i : Family X) := (hl i).reg
  obtain ⟨g, hg, he⟩ := left_proxy (SymReg.snd.map m) hp hp hp.tame hr (fun i _ hk _ _ =>
    ⟨(hl i).spect hk, fun _ _ h =>
      (GoodAt.snd (norm_near_upper ((hl i).spect hk) h.bound) (.refl _)).map m⟩)
  exact (left_slice hg hp hp hp.tame le_rfl hr hA hf).fuzz (hp.tame.mul hA)
    (fun i => (hg.reg hp hp hp.tame).act_reg hp _ (hr i)) (fun i => (hr i).pd j)
    (fun i => (he i).symm.trans (act_diff 0 ((hl i).safe hp) j))

theorem multiplier {m : Hy (V (n + 1) → ℂ)}
    (hf : t.SliceCost f A) (hA : Tame A) (hl : ∀ i : Family X, Low p (f i))
    (hB : Tame B) (hq : Scale q)
    (hm : Nice subpow q⁻¹ B m)
    (hs : ∀ ξ : Hy (V (n + 1)), Ev (m ξ ≠ 0) → ‖ξ‖ ≲ₛ q) :
    t.SliceCost (fun i => vsynth (diagOp (fun k => m (freq k.1)) (vanalyze (f i)))) (B * A) := by
  classical
  have ha : BallSym subpow q q B (fun z => m z.2 • (1 : Matrix I I ℂ)) :=
    ⟨.of_forall (fun [_] _ _ _ => rfl),
      fun _ _ => ((GoodAt.of_ξ (hm _)).smul (.const (.const _))).mono (by fgrow []),
      fun _ _ h => hs _ (h.mono fun hv hz => hv (by dsimp only; rw [hz, zero_smul]))⟩
  have he : Ev (∀ ξ, m ξ ≠ 0 → ‖ξ‖ ≤ K) := by
    refine ev_forall.mpr fun ξ => ev_imp.mpr fun hn => ?_
    have h : ‖ξ‖ ≺ₛ K := small_of_gap (hs _ hn) hq.cap le_rfl
    filter_upwards [h.strict.lt, capFreq_pos] with _ h hk
    rw [abs_norm, abs_of_pos hk] at h
    exact h.le
  refine (left_slice ha hq hq hB le_rfl (fun i => (hl i).reg) hA hf).congr ?_
  filter_upwards [he] with _ he
  simp only [act_apply, op_diag_of_supported _ he]

end

public section

theorem makeSliceFeeAPI : SliceFeeAPI where
  sliceCost_pd := sliceCost_pd
  multiplier := fun hf hA _ => multiplier hf hA

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Localize.makeSliceFeeAPI
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Localize
