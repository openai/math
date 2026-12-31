module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner.ProofWeighted
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPDOAPI

/-!
# Fourier reduction and extraction

We apply the weighted estimate to the periodic spatial
and temporal chart. First we explain how this will imply the desired
conclusion upon projecting the final localized solution to a low
frequency band.

Then we justify passage from the classical PDE to a paradifferential
equation with negligible defect after the weight. In the typed case
we exploit the slope advantage `δ_gain` to absorb arbitrary powers
lost in applying the weight. In the rough case a straightforward
estimate works by negligibility just below level m.

We compute exact Weyl symbols and verify agreement with the model. We conclude the High theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Filter Set
open scoped ContDiff Topology ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

open Ultra Micro
sb_fix_matrix

abbrev Test := X → ℂ
abbrev A : Test →ₗ[ℂ] Vec := analyze

section
variable {f g : Hy Test} {r : Hy ℝ} {k : ℕ}

theorem Periodic.nice (hf : Periodic f) : NicePer f :=
  ⟨hf.per, fun k => hf.smooth.mono fun h => h.of_le (natInf k)⟩

theorem Periodic.rapid (hf : Periodic f) : Rapid (A f) := hf.nice.analyze

variable [Lab] [Scene]

theorem Energy.big (hf : Energy f k r) : Big k (A f) r := by
  obtain ⟨u, hu, h⟩ := hf.bound
  apply GBound.tor_analyze
  refine ⟨(4+1)^k * u, ?_, by ugrow [h]⟩
  filter_upwards [hu, hf.nice.smooth k, hf.per] with n hu hc hp
  simpa only [Nat.cast_ofNat] using! torBall_of_jnorm_l2 hp hc hu.1 (by
    simpa only [Real.norm_eq_abs, sq_abs] using hu.lintegral_sq)

theorem Big.energy (h : Big k (A f) r) (hf : Periodic f) : Energy f k r := by
  obtain ⟨C, hC, hj⟩ := torBall_jnorm_l2 4 k ℂ
  obtain ⟨u, hu, h⟩ := h.tor_analyze hf.per hf.nice.continuous
  refine ⟨hf, C*u, ?_, by ugrow [h]⟩
  filter_upwards [hu, hf.nice.smooth k] with n hu hc
  have hi := hj hu hc
  exact ⟨mul_nonneg hC (TorBall.nonneg hu), _, integrable_tvol (hc.continuous_jnorm.pow 2),
    .of_forall fun x => by simp [Gauge.OneTwo.pow_two], hi⟩

theorem Peak.big (hf : Peak f k r) : Big k (A f) r :=
  (tor_gbound_of_jnorm hf.per (hf.nice.smooth k) hf.bound).tor_analyze

theorem Big.peak (h : Big (k+3) (A f) r) (hf : Periodic f) : Peak f k r :=
  ⟨hf, fun x => ((h.tor_analyze hf.per hf.nice.continuous).tor_jnorm
    (by norm_num) x).2⟩

omit [Lab] [Scene] in
theorem multiply (hf : Periodic f) (hg : Periodic g) : Ev (mulOp f (A g) = A (f*g)) :=
  filter_all _ => mulOp_analyze (memLp_tvol ¡(hf.nice.continuous) _) (memLp_tvol ¡(hg.nice.continuous) _)

omit [Lab] [Scene] in
theorem Q_pos (f : Test) : Q (fun z => f z.1) = mulOp f := by
  unfold Q weylC
  rw [qtC_eq, mulOp_eq, convOp_eq]

theorem Valid.mask {J : Hy (Set X)} {c : Hy (X → ℝ)} (hc : Valid J c) (hf : Periodic f) :
    Ev (Q (cx (hint c)) (A f) = A (pull c • f)) := by
  have he := multiply ((hc.peak 0).toPeriodic.clm Complex.ofRealCLM) hf
  refine he.mono fun e => ?_
  rw [show Q (cx (hint c)) = _ from Q_pos (Complex.ofReal ∘ pull c)]
  exact e

/-! ## Normalized Fourier unknown -/

def scale : Hy (Test →ₗ[ℂ] Vec) := h^M • A

def input : Hy (J → Vec) := fun i => scale (soln i)

theorem scale_apply [UIdx] (f : Test) : scale f = h^M • A f := rfl

theorem scale_multiply (hf : Periodic f) (hg : Periodic g) :
    Ev (mulOp f (scale g) = scale (f*g)) :=
  (multiply hf hg).mono fun e => by
    rw [scale_apply, scale_apply, LinearMap.map_smul_of_tower, e]

theorem soln_periodic (i : J) : Periodic (soln i) := (soln_energy i).toPeriodic

theorem input_rapid (i : J) : Rapid (input i) :=
  fun s => ((soln_periodic i).rapid s).mono fun h => h.rsmul _

theorem input_tiny (i : J) : Tiny m (input i) 1 :=
  Big.tiny ((soln_energy i).big.rsmul (a:=h^M) .rfl) (by unfold M; ugrow [hp, small_h])

theorem input_init (i : J) : Big m (Q stoop (input i)) (h^(M-q.P₀)) := by
  have h := (soln_porch i).big.rsmul (a:=h^M) .rfl
  refine (h.trans (by ugrow [hp])).congr ((porch_valid.mask (soln_periodic i)).mono fun e => ?_)
  rw [←e, input, scale_apply, LinearMap.map_smul_of_tower, stoop]

/-! ## Extracting the high-frequency tail -/

def keep : Hy (Set (Λ 4)) := {k | brk (freq k) ≤ h^(-finish)}
def lo [UIdx] (f : Test) : Test := synth (projOp keep (A f))

theorem lo_periodic (hf : Periodic f) : Periodic (lo f) :=
  ⟨filter_all _ => smooth_synth (fun s => (fits_analyze_smooth ¡(hf.per) ¡(hf.smooth) s).proj _),
    .of_forall (tper_synth _)⟩

theorem lo_A (hf : Periodic f) : Ev (A (lo f) = projOp keep (A f)) :=
  NiceArr.analyze_synth (fun s => (hf.rapid s).mono fun h => h.proj _)

theorem lo_big (hf : Periodic f) (hA : Big 0 (A f) r)
    (s : ℝ) (hs : 0 ≤ s) : Big s (A (lo f)) (h^(-finish*s)*r) := by
  classical
  refine RBall.congr ?_ ((lo_A hf).mono fun e => e.symm)
  refine hA.dom_mul fun k => ?_
  change brk (freq k)^s * _ ≲[b] h^(-finish*s) * (brk (freq k)^(0:ℝ) * _)
  simp only [Real.rpow_zero, one_mul]
  refine .of_le (.of_forall ?_) (hp.mono fun hp => ?_)
  · exact mul_nonneg (Real.rpow_pos_of_pos (brk_pos _) _).le (norm_nonneg _)
  rw [projOp_apply, Real.rpow_mul hp.le]
  split_ifs with hk
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (brk_pos _).le hk hs) (norm_nonneg _)
  · rw [norm_zero, mul_zero]; positivity

theorem lo_peak (hf : Energy f q.m (h^(-q.P))) (k : ℕ) :
    Peak (lo f) k (h^(-q.P - 9 - (1+q.ε)*k)) := by
  have hA := lo_big hf.toPeriodic (hf.big.order (by positivity)) (k+3) (by positivity)
  refine (hA.peak (lo_periodic hf.toPeriodic)).trans ?_
  have he : -q.P - 9 - (1+q.ε)*k ≤ -finish*(k+3)+ -q.P := by
    unfold finish; rarith [hq.ε.2]
  ugrow [hp, h_mono he]

theorem lo_faint (hf : Faint f) : Big m (A (lo f)) (h^(q.A+1)) := by
  have hb := hf (q.A+1+finish*m)
  have hm : 0 ≤ m := by rarith [m_big]
  have he := lo_big hb.toPeriodic (hb.big.order (by positivity)) m hm
  rw [neg_mul] at he
  exact he.trans (by ugrow [hp])

theorem high_one : Ev (∀ k : Λ 4, k ∉ keep → high (freq k) = 1) := by
  have hgap : 0 < finish-onset := by unfold finish onset; rarith [hq.ε.1]
  filter_upwards [Lhuge.const_lt (1/(finish-onset)), hpow_log (-finish), hpow (-finish)]
    with n hl he hp k hk
  have hk' := Real.log_le_log hp (le_of_not_ge hk)
  rw [he, Real.log_exp, neg_neg] at hk'
  rw [high, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
  rarith [hk', (div_lt_iff₀ hgap).mp hl]

theorem hi_big (hf : Periodic f) (hx : Big m (Q liftHigh (A f)) r) :
    Big m (A (f - lo f)) r := by
  classical
  refine (hx.proj keepᶜ).congr ?_
  filter_upwards [lo_A hf, high_one] with n hlo hhi
  rw [map_sub, hlo, show Q liftHigh = _ from qtC_freq _ high]
  funext k
  rw [projOp_apply, diagOp_apply, Pi.sub_apply, projOp_apply]
  by_cases hk : k ∈ keep
  · simp [hk]
  · simp [hk, hhi k hk]

theorem tuned_hi (hf : Energy f q.m (h^(-q.P))) (hr : Rough → Faint f)
    (hx : Big m (Q liftHigh (A f)) (h^(q.A+1))) : Tuned f := by
  have hd := hi_big hf.toPeriodic hx
  by_cases h : Rough
  · refine .of_energy (Big.energy ?_ hf.toPeriodic)
    simpa only [map_sub, sub_add_cancel] using! hd.add (lo_faint (hr h))
  · exact ⟨lo f, lo_peak hf, hd.energy (hf.toPeriodic.sub (lo_periodic hf.toPeriodic)),
      fun h' => (h h').elim⟩

theorem from_input [WeightTheory] [QTAPI]
    (hc : ∀ i : J, Capped (input i) 1) : Goal := by
  refine goal_of_components fun i =>
    tuned_hi (soln_centre i) (soln_centre_faint i) ?_
  refine ((((hc i).sky).rsmul (a:= h^(q.A+1)) .rfl).trans (by ugrow [])).congr ?_
  filter_upwards [centre_valid.mask (soln_periodic i), hp] with n hc hp
  rw [input, scale_apply, target, LinearMap.map_smul_of_tower, hc, sky, Q_real_apply,
    LinearMap.map_smul_of_tower, smul_smul, smul_smul, ←Real.rpow_add hp, ←Real.rpow_add hp]
  rw [show q.A+1+-T+M = 0 from by unfold T; rarith [], Real.rpow_zero, one_smul]

/-! ## Negligible defects -/

abbrev band : Test →ₗ[ℂ] Sym := bandSymbol δ

def Defect (x : Hy Vec) := Tiny (-1) (Q W x) 1

variable {x y : Hy Vec}

namespace Defect

theorem add (hx : Defect x) (hy : Defect y) : Defect (x+y) := by
  simp only [Defect, map_add]; exact RBall.add hx hy

theorem sub (hx : Defect x) (hy : Defect y) : Defect (x-y) := by
  simp only [Defect, map_sub]; exact RBall.sub hx hy

theorem sum {ι : Type} [Fintype ι] {x : Hy (ι → Vec)}
    (h : ∀ i : ι, Defect (x i)) : Defect (∑ i, x i) := by
  simp only [Defect, map_sum]; exact RBall.sum fun i _ => h i

theorem smul (hx : Defect x) (hr : r ≲[b] 1) : Defect (r • x) := by
  simp only [Defect, LinearMap.map_smul_of_tower]
  exact (RBall.rsmul hx hr).trans (by ugrow [])

theorem congr (hx : Defect x) (he : Ev (x = y)) : Defect y :=
  RBall.congr hx (he.mono fun e => congrArg (Q W) e)

theorem zero : Defect 0 := by simp only [Defect, map_zero]; exact RBall.zero

end Defect

theorem cast_m : ((q.m-1 : ℕ):ℝ) = m-1 := by
  rw [Nat.cast_sub (show 1 ≤ q.m from Nat.le_trans (by decide) Scene.level), Nat.cast_one]

theorem Faint.big (hf : Faint f) (N : ℝ) : Big (m-1) (A f) (h^N) := by
  rw [←cast_m]; exact (hf N).big

section

variable [WeightTheory] [QTAPI]

theorem low_defect (hx : ∀ N : ℝ, Big (m-1) x (h^N)) : Defect x := by
  obtain ⟨C, hC⟩ := W_shift
  have h := hC 0 le_rfl
  simp only [add_zero, mul_zero, sub_zero] at h
  exact Big.tiny (priced h (hx (C+1)) (by rarith [])) (by ugrow [hp, small_h])

/-- The slope gap makes arbitrary power gain available on symbols
converting regularity at slope-δ cost. -/
theorem slope_defect (D : ℝ) (hx : ∀ k : ℕ, Big (m-1+δ*k) x (h^(D-k))) : Defect x := by
  obtain ⟨C, hC⟩ := W_shift
  obtain ⟨k, hk⟩ := exists_nat_gt ((C-D)/(gW*δ-1))
  have e : 0 < -(C-gW*(δ*k)) + (D-k) := by
    rarith [(div_lt_iff₀ (sub_pos.mpr δ_gain)).mp hk]
  have h := hC (δ*k) (mul_nonneg qt_good.nonneg (Nat.cast_nonneg _))
  exact Big.tiny (priced h (hx k) (by rarith [])) (by ugrow [hp, hsmall e])

/-- A linear transformation with slope-δ output on high levels.
Used both directly and for paraproduct errors. -/
theorem Typed.slope {D : Hy (Test →ₗ[ℂ] Vec)}
    (hf : Typed f) (hs : ∀ (p : ℝ), 0 ≤ p → ∀ {g : Hy Test}, Periodic g →
      ∀ {r : Hy ℝ}, Big (m-1+p) (A g) r → Big (m-1+δ*p) (D g) r) :
    Defect (D f) := by

  obtain ⟨v, hv, hf⟩ := hf
  have hh : Defect (D v) := by
    refine slope_defect (-q.P-(m-1)) fun k => ?_
    refine hs k (Nat.cast_nonneg _) (hv 0).toPeriodic ?_
    rw [←cast_m, sub_sub]
    simp only [←Nat.cast_add]
    exact (hv _).big
  have he : Defect (D (f-v)) := by
    refine low_defect fun N => ?_
    have h := hs 0 le_rfl (hf 0).toPeriodic (r:=h^N)
    rw [mul_zero, add_zero] at h
    exact h (hf.big N)
  simpa only [←map_add, sub_add_cancel] using! he.add hh

theorem Typed.defect (hf : Typed f) : Defect (A f) :=
  hf.slope fun p hp _ _ _ h => h.order (by rarith [hp * qt_good.lt])

end

theorem Mpos : 0 < M := by unfold M; rarith [hq.P]

theorem scale_bounded : h^M ≲[b] 1 := (hsmall Mpos).bound

/-- Rough-case and general bounds on the input and its derivatives. -/
structure Feed (s : ℝ) (x : Hy Vec) : Prop where
  all : Big s x 1
  rough : Rough → ∀ N : ℝ, Big s x (h^N)

theorem input_feed (i : J) : Feed (m-1) (input i) where
  all := Big.order (input_tiny i).bound (by rarith [])
  rough hr N := ((soln_faint i hr).big N |>.rsmul scale_bounded).trans (by ugrow [])

theorem Feed.order {s t : ℝ} (hx : Feed s x) (h : t ≤ s) : Feed t x :=
  ⟨hx.all.order h, fun hr N => (hx.rough hr N).order h⟩

theorem Feed.diff {s : ℝ} (hx : Feed s x) (i : Fin 4) : Feed (s-1) (diffOp i x) :=
  let h := (OrdC.diff (b:=b) i).bd_in s
  ⟨h.ap₁ hx.all, fun hr N => h.ap₁ (hx.rough hr N)⟩

def cut (x : Vec) : Test →ₗ[ℂ] Vec :=
  (mulOp - Q.comp band).flip x

section
variable [ParaPDOAPI]

theorem cut_bound {p : ℝ} (hp : 0 ≤ p) (hf : Periodic f)
    (h : Big (m-1+p) (A f) r) {s : Hy ℝ} (hx : Big (m-3) x s) :
    Big (m-1+δ*p) (cut x f) (r*s) := by

  have ht := h.tor_analyze hf.per hf.nice.continuous
  have hc := bandSymbol_error_ultra δ_large qt_good.lt (by norm_num; rarith [m_big]) hp ht
  exact hc.ap (hx.order (by rarith []))

theorem Coef.cut_defect [WeightTheory] [QTAPI] (hf : Coef f) (hx : Feed (m-3) x) :
    Defect (cut x f) := by
  by_cases hr : Rough
  · refine low_defect fun N => ?_
    have h := cut_bound (x:=x) (show (0:ℝ) ≤ 0 from le_rfl) hf.low.toPeriodic (r:= h^(-q.P))
    rw [mul_zero, add_zero] at h
    have hf' := (hf.rough hr).big
    rw [cast_m] at hf'
    exact (h hf' (hx.rough hr (N+q.P))).trans (by ugrow [hp])
  · exact (hf.typed hr).slope fun _ hp _ hf _ h => (cut_bound hp hf h hx.all).trans (by ugrow [])

theorem Coef.band_good (hf : Coef f) : Strong 0 (band f) ∧
    RawSym b 1 0 (-1) 1 (fun z => band f z - f z.1) :=
  let ⟨h, hx, he⟩ := bandSymbol_symb δ_large qt_good.lt (by norm_num)
    (hf.low.big.tor_analyze hf.low.per hf.low.nice.continuous)
  ⟨⟨h, hx⟩, he⟩

end

/-! ## The para-equation -/

section
variable [UIdx] (F : Test → EndV)

def second (i : J) : Vec :=
  ∑ s, ∑ t, F (topC s t) (diffOp s (diffOp t (input i)))

def first (i j : J) : Vec :=
  R • F (botC i j) (input j) + ∑ s, F (midC i j s) (diffOp s (input j))

def face (i : J) : Vec :=
  (∑ j, first F i j) - R⁻¹ • second F i

end

omit [Lab] [Scene] in
theorem Periodic.pd_test (hf : Periodic f) (i : Fin 4) : Periodic (pd i f) :=
  ⟨hf.smooth.mono (fun h => h.pd i (by simp)), (hf.nice.pd i).per⟩

theorem scale_pd (hf : Periodic f) (i : Fin 4) : Ev (scale (pd i f) = diffOp i (scale f)) :=
  (hf.nice.analyze_pd i).mono fun h => by
    rw [scale_apply, scale_apply, LinearMap.map_smul_of_tower]
    exact congrArg (_ • ·) h

theorem physical_second (i : J) :
    Ev (second mulOp i = scale (∑ s, ∑ t, topC s t * pd s (pd t (soln i)))) := by
  have he : Ev (∀ s t,
      mulOp (topC s t) (diffOp s (diffOp t (input i))) =
        scale (topC s t * pd s (pd t (soln i)))) := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
    have hu := soln_periodic i
    have ht := hu.pd_test t
    filter_upwards [scale_multiply (coef_top s t).low.toPeriodic (ht.pd_test s),
      scale_pd ht s, scale_pd hu t] with n he h₁ h₂
    rw [←he, h₁, h₂]
    rfl
  exact he.mono fun e => by simp only [second, map_sum, e]

theorem physical_first (i j : J) :
    Ev (R • first mulOp i j =
      scale (R^2 • (botC i j * soln j) + R • ∑ s, midC i j s * pd s (soln j))) := by

  have hu := soln_periodic j
  have he : Ev (∀ s, mulOp (midC i j s) (diffOp s (input j)) = scale (midC i j s * pd s (soln j))) :=
    eventually_all.mpr fun s =>
      filter_all _ => by rw [input, ←¡(scale_pd hu s),
        ¡(scale_multiply (coef_mid i j s).low.toPeriodic (hu.pd_test s))]
  have hb : Ev (mulOp (botC i j) (input j) = scale (botC i j * soln j)) :=
    scale_multiply (coef_bot i j).low.toPeriodic hu
  filter_upwards [he, hb] with n he hb
  simp only [first, smul_add, smul_smul, hb, he, map_add, LinearMap.map_smul_of_tower, map_sum, sq]

theorem physical_face (i : J) : Ev (face mulOp i = (-R) • scale (rhs i)) := by
  have he : Ev (∀ j, R • first mulOp i j =
      scale (R^2 • (botC i j * soln j) + R • ∑ s, midC i j s * pd s (soln j))) :=
    eventually_all.mpr (physical_first i)
  filter_upwards [he, physical_second i, component_eq i, Rpos] with n he hs hc hr
  rw [face, hs, hc, map_add, map_sum, LinearMap.map_smul_of_tower]
  simp only [←he, ←Finset.smul_sum]
  rw [smul_add, inv_smul_smul₀ hr.ne', smul_smul, sq, inv_mul_cancel_left₀ hr.ne', neg_smul]
  abel

abbrev bandOp : Test → EndV := fun f => Q (band f)

variable [ParaPDOAPI] [QTAPI] [WeightTheory]

theorem second_cut (i : J) : Defect (second mulOp i - second bandOp i) := by
  simp only [second, ←Finset.sum_sub_distrib]
  exact .sum fun s => .sum fun t =>
    (coef_top s t).cut_defect ((((input_feed i).diff t).diff s).order (by rarith []))

theorem first_cut (i j : J) : Defect (first mulOp i j - first bandOp i j) := by
  simp only [first, add_sub_add_comm, ←Finset.sum_sub_distrib, ←smul_sub]
  exact ((coef_bot i j).cut_defect ((input_feed j).order (by rarith [])) |>.smul Rsub).add
    (.sum fun s => (coef_mid i j s).cut_defect (((input_feed j).diff s).order (by rarith [])))

theorem band_defect (i : J) : Defect (face bandOp i) := by
  have hu : Defect (face mulOp i) :=
    (((rhs_typed i).defect.smul scale_bounded).smul (r:= -R) (by ugrow [Rsub])).congr
      ((physical_face i).mono fun e => e.symm)
  have he : Defect (face mulOp i - face bandOp i) := by
    refine ((Defect.sum (first_cut i)).sub ((second_cut i).smul Rinv)).congr (.of_forall ?_)
    intro
    rw [face, face, Finset.sum_sub_distrib, smul_sub, sub_sub_sub_comm]
  simpa only [sub_sub_cancel] using! hu.sub he

theorem reduction_sheet (hw : Wins S) (d : Sheet) (hf : d.Fit)
    (he : ∀ i : J, Ev (face bandOp i = d.equation input i)) : Goal :=
  have hu : d.Wave input :=
    ⟨input_rapid, input_tiny, fun i => (band_defect i).congr (he i), input_init⟩
  from_input (hu.capped hw hf)

end

/-! ## Right multiplication with differentiation, exactly -/

def freqR (i : Fin 4) : RSym := fun z => z.2 i
def freqC (i : Fin 4) : Sym := cx (freqR i)

def freqProd (a : Sym) (s t : Fin 4) : Sym := a * (freqC s * freqC t)

def rightD (a : Sym) (s : Fin 4) : Sym :=
  Complex.I • (a * freqC s) - (1/2:ℂ) • px s a

/-- Lower terms in the symbol for minus the second derivative. -/
def correction (a : Sym) (s t : Fin 4) : Sym :=
  (Complex.I/2) • (px s a * freqC t + px t a * freqC s)
    - (1/4:ℂ) • px t (px s a)

def slice (a : Sym) (ξ : X) : Test := fun x => a (x, ξ)

theorem slice_px {a : Sym} (ha : Differentiable ℝ a) (s : Fin 4) (ξ : X) :
    slice (px s a) ξ = pd s (slice a ξ) := by
  funext x
  have h := (ha (x, ξ)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const ξ x))
  exact (DFunLike.congr_fun h.fderiv _).symm

theorem slice_rightD (a : Sym) (s : Fin 4) (ξ : X) :
    slice (rightD a s) ξ = (Complex.I * ξ s) • slice a ξ - (1/2:ℂ) • slice (px s a) ξ := by
  funext x
  change Complex.I * (a (x, ξ) * (ξ s : ℂ)) - _ = Complex.I * _ * _ - _
  rw [mul_comm (a _), mul_assoc]; rfl

theorem right_diff {a : Sym} (ha : ContDiff ℝ 1 a) (hp : ∀ ξ, TPer (slice a ξ)) (s : Fin 4) :
    Q a ∘ₗ diffOp s = Q (rightD a s) := by
  unfold Q weylC diffOp
  rw [qtC_eq, qtC_eq, scalarK_comp_diagOp]
  congr 1; funext k l
  let ξ := qtCenter (1/2) k l
  have hd : ContDiff ℝ 1 (slice a ξ) := ha.comp (contDiff_id.prodMk contDiff_const)
  change analyze (slice a ξ) (k-l) * _ = analyze (slice (rightD a s) ξ) (k-l)

  rw [slice_rightD, slice_px (ha.differentiable (by simp)), map_sub, map_smul, map_smul,
    analyze_pd (hp ξ) hd, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, diffOp, diagOp_apply]
  simp only [ξ, qtCenter, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem slice_diff {a : Sym} (ha : Differentiable ℝ a) (ξ : X) : Differentiable ℝ (slice a ξ) :=
  ha.comp (differentiable_id.prodMk (differentiable_const _))

theorem right_right (a : Sym) (s t : Fin 4)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ (px s a)) (hc : Differentiable ℝ (rightD a s)) :
    rightD (rightD a s) t = -(freqProd a s t + correction a s t) := by
  funext z; rcases z with ⟨x, ξ⟩
  have he := congrFun (slice_px hc t ξ) x
  rw [slice_rightD, pd_sub (((slice_diff ha ξ) x).const_smul _) (((slice_diff hb ξ) x).const_smul _)] at he
  have hpd (v : ℂ) (f : Test) : pd t (v • f) x = v * pd t f x := by
    rw [pd, pd, fderiv_const_smul_field]
    rfl
  rw [hpd, hpd, ←slice_px ha, ←slice_px hb] at he
  simp only [slice] at he
  rw [rightD, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.mul_apply, he]
  simp only [rightD, correction, freqProd, freqC, freqR, cx, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
    Pi.neg_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply]
  linear_combination a (x, ξ) * ξ s * ξ t * Complex.I_mul_I

variable [Lab] [Scene]

theorem freqR_std (s : Fin 4) : StdSym 1 (freqR s) :=
  (SymOn.frequency le_rfl).map (ContinuousLinearMap.proj s)

theorem freqC_strong (s : Fin 4) : Strong 1 (freqC s) :=
  (Strong.of_std (freqR_std s)).map Complex.ofRealCLM

section
variable {u : ℝ} {a : Hy Sym}

theorem G.right_diff (ha : G u a) (s : Fin 4) :
    Ev (∀ x, Q a (diffOp s x) = Q (rightD a s) x) :=
  filter_all _ => fun x =>
    DFunLike.congr_fun (Inner.right_diff ¡(ha.cd (j:=1) le_top) ¡(ha.per) s) x

theorem Strong.rightD_g (ha : Strong 0 a) (s : Fin 4) : G 1 (rightD a s) :=
  (((ha.g.mul (freqC_strong s).g).cong_order (zero_add _)).const_smul _).sub
    (((ha.x s).mono_order (by norm_num)).const_smul _)

theorem Strong.correction_g (ha : Strong 0 a) (s t : Fin 4) : G 1 (correction a s t) := by
  have h (i j : Fin 4) : G 1 (px i a * freqC j) :=
    ((ha.x i).mul (freqC_strong j).g).cong_order (zero_add _)
  exact (((h s t).add (h t s)).const_smul _).sub
    ((((ha.x s).px t).mono_order (by rarith [qt_good.lt])).const_smul _)

theorem Strong.right_second (ha : Strong 0 a) (s t : Fin 4) :
    Ev (∀ x, Q a (diffOp s (diffOp t x)) = - Q (freqProd a s t + correction a s t) x) := by
  have hc := ha.rightD_g s
  filter_upwards [ha.g.right_diff s, hc.right_diff t, ha.g.diff, (ha.x s).diff, hc.diff]
    with n h₁ h₂ ha hb hc x
  rw [h₁, h₂, right_right a s t ha hb hc, map_neg]; rfl

end

/-! ## Constructing the sheet -/

def hats : Hy (Fin 4 → Fin 4 → Sym) := fun s t => band (topC s t)

def realPart (a : Sym) : RSym := Complex.re ∘ a

def topForm (b' : Fin 4 → Fin 4 → RSym) : RSym :=
  ∑ s, ∑ t, b' s t * (freqR s * freqR t)

def hatsReal : Hy (Fin 4 → Fin 4 → RSym) := fun s t => realPart (hats s t)

def principal : Hy RSym := R⁻¹ • topForm hatsReal

def driftLow : Hy Sym := R⁻¹ • ∑ s, ∑ t, correction (hats s t) s t

def firstSym : Hy (J → J → Sym) :=
  fun i j => R • band (botC i j) + ∑ s, rightD (band (midC i j s)) s

def allLow : Hy (J → J → Sym) :=
  fun i j => (if i=j then driftLow else 0) + firstSym i j

theorem G.real_smul {r : Hy ℝ} {s : ℝ} {a : Hy Sym} (ha : G s a) (hr : r ≲[b] 1) :
    G s (r • a) :=
  ((SymOn.const_bound (w:=r) (by ugrow [hr])).smul ha).cong_order (zero_add _)

variable [ParaPDOAPI]

theorem hats_s (s t : Fin 4) : Strong 0 (hats s t) :=
  (coef_top s t).band_good.1

theorem hats_real_s (s t : Fin 4) : Strong 0 (hatsReal s t) :=
  (hats_s s t).map Complex.reCLM

theorem principal_s : Strong 2 principal := by
  have h : Strong 2 (topForm hatsReal) :=
    .sum fun s _ => .sum fun t _ =>
      ((hats_real_s s t).mul ((Strong.of_std (freqR_std s)).mul
        (Strong.of_std (freqR_std t)))).order (by norm_num)
  exact ((Strong.const_bound (u:= R⁻¹) (by ugrow [Rinv])).mul h).order (by norm_num)

theorem driftLow_g : G 1 driftLow :=
  G.real_smul (.sum fun s _ => .sum fun t _ => (hats_s s t).correction_g s t) Rinv

theorem firstSym_g (i j : J) : G 1 (firstSym i j) :=
  (((coef_bot i j).band_good.1.g.real_smul Rsub).mono_order (by norm_num)).add
    (.sum fun s _ => (coef_mid i j s).band_good.1.rightD_g s)

theorem allLow_g (i j : J) : G 1 (allLow i j) := by
  refine SymOn.add ?_ (firstSym_g i j)
  by_cases h : i=j
  · simp only [ite_eq_left h]; exact driftLow_g
  · simp only [ite_eq_right h]; exact .zero

def paper : Sheet := ⟨principal, allLow, principal_s, allLow_g⟩

theorem hats_real [UIdx] (s t : Fin 4) (z : PZ) :
    (hatsReal s t z : ℂ) = hats s t z := by
  have he : star (hats s t) = hats s t := by
    have ht : star (topC s t) = topC s t := funext fun _ => Complex.conj_ofReal _
    rw [hats, band, ←bandSymbol_star, ht]
  exact Complex.conj_eq_iff_re.mp (congrFun he z)

theorem paper_top [UIdx] :
    paper.pc = R⁻¹ • ∑ s, ∑ t, freqProd (hats s t) s t := by
  funext z
  change Complex.ofReal ((R⁻¹ • topForm hatsReal) z) = _
  simp only [topForm, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Complex.ofReal_mul,
    Pi.mul_apply, Complex.ofReal_sum, hats_real]
  rfl

theorem paper_second (i : J) :
    Ev (R⁻¹ • second bandOp i = -(Q paper.pc (input i) + Q driftLow (input i))) := by
  have he : Ev (∀ s t, bandOp (topC s t) (diffOp s (diffOp t (input i))) =
      - Q (freqProd (hats s t) s t + correction (hats s t) s t) (input i)) :=
    eventually_all.mpr fun s => eventually_all.mpr fun t =>
      ((hats_s s t).right_second s t).mono fun e => e _
  refine he.mono fun e => ?_
  simp only [second, paper_top, driftLow, e, map_add, map_sum, Q_real, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    smul_neg, smul_add]

theorem paper_first (i j : J) : Ev (first bandOp i j = Q (firstSym i j) (input j)) := by
  have he : Ev (∀ s, bandOp (midC i j s) (diffOp s (input j)) =
      Q (rightD (band (midC i j s)) s) (input j)) :=
    eventually_all.mpr fun s =>
      ((coef_mid i j s).band_good.1.g.right_diff s).mono fun e => e _
  refine he.mono fun e => ?_
  simp only [first, e, firstSym, map_add, map_sum, Q_real, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem paper_equation (i : J) : Ev (face bandOp i = paper.equation input i) := by
  have hf : Ev (∀ j, first bandOp i j = Q (firstSym i j) (input j)) :=
    eventually_all.mpr (paper_first i)
  filter_upwards [paper_second i, hf] with n hs hf
  rw [face, hs, Sheet.equation]
  have he (j) : Q (paper.low i j) (input j) =
      (if i=j then Q driftLow (input i) else 0) + first bandOp i j := by
    change Q (allLow i j) _ = _
    rw [hf, allLow, map_add, LinearMap.add_apply]
    split
    · subst j; rfl
    · rw [map_zero]; rfl
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  abel

/-! ## Comparing the sheet with the unregularized symbols -/

open scoped ENat

abbrev Row {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ∞) (s : ℝ) (a : Hy (PZ → F)) := RawSym b 1 δ s j a

def unc (f : Test) : Sym := fun z => f z.1

theorem Coef.err {f : Hy Test} (hf : Coef f) : Row 1 (-1) (band f - unc f) :=
  hf.band_good.2.weaken le_rfl qt_good.nonneg

/-- Unregularized principal symbol. -/
def plain : Hy RSym := fun z => R⁻¹ * quad (fieldA z.1) z.2

omit [ParaPDOAPI] in
theorem plain_top [UIdx] :
    plain = R⁻¹ • topForm (fun s t => realPart (unc (topC s t))) := by
  funext z
  simp only [plain, topForm, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, quad, dotProduct,
    Matrix.mulVec, Finset.mul_sum, smul_eq_mul]

  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [mul_left_comm (z.2 s)]
  rfl

omit [ParaPDOAPI] in
theorem row_freq (j : ℕ∞) (s : Fin 4) : Row j 1 (freqR s) :=
  (Strong.of_std (freqR_std s)).g.raw j

theorem principal_error : Row 1 1 (principal - plain) := by
  have he (s t : Fin 4) : Row 1 (-1) (hatsReal s t - realPart (unc (topC s t))) :=
    (coef_top s t).err.map Complex.reCLM
  simp only [plain_top, principal, topForm, ←smul_sub, ←Finset.sum_sub_distrib, ←sub_mul]
  exact SymOn.const_smul_of_bound
    (.sum fun s _ => .sum fun t _ =>
      ((he s t).mul ((row_freq 1 s).mul (row_freq 1 t))).cong_order (by norm_num))
    (by ugrow [Rinv])

def firstTerm (a : Sym) (s : Fin 4) : Sym := Complex.I • (a * freqC s)
def corrTerm (a : Sym) (s t : Fin 4) : Sym :=
  (Complex.I/2) • (px s a * freqC t + px t a * freqC s)

def driftSimple : Hy Sym :=
  R⁻¹ • ∑ s, ∑ t, corrTerm (unc (topC s t)) s t
def firstSimple : Hy (J → J → Sym) :=
  fun i j => ∑ s, firstTerm (unc (midC i j s)) s
def simple : Hy (J → J → Sym) :=
  fun i j => (if i=j then driftSimple else 0) + firstSimple i j

theorem Coef.first_error {f : Hy Test} (hf : Coef f) (s : Fin 4) :
    Row 0 0 (rightD (band f) s - firstTerm (unc f) s) := by
  simp only [firstTerm, rightD]
  refine ((((hf.err.mul ((freqC_strong s).g.raw _)).cong_order
    (neg_add_cancel _)).of_le (show (0:ℕ∞) ≤ 1 by simp)).const_smul Complex.I |>.sub
      (((hf.band_good.1.x s).raw 0).const_smul (1/2:ℂ))).congr (.of_forall ?_)
  intro
  change Complex.I • ((band f - unc f)*freqC s) - _ = Complex.I • (band f*freqC s) - _ - _
  rw [sub_mul, smul_sub, sub_right_comm]

theorem Coef.corr_error {f : Hy Test} (hf : Coef f) (s t : Fin 4) :
    Row 0 δ (correction (band f) s t - corrTerm (unc f) s t) := by
  have he (u v : Fin 4) :
      Row 0 δ ((px u (band f) - px u (unc f)) * freqC v) := by
    have h := hf.err.px_of_le (k':=0) u (by simp)
    refine ((h.congr (c:=px u (band f)-px u (unc f)) ?_).mul
      ((freqC_strong v).g.raw 0)).cong_order (by rarith [])
    filter_upwards [hf.band_good.1.g.diff, hf.low.smooth] with n hb hu
    have hd : Differentiable ℝ (unc f) := (hu.differentiable (by simp)).comp differentiable_fst
    funext z
    rw [px, fderiv_sub (hb z) (hd z)]; rfl

  have h₂ : Row 0 δ (px t (px s (band f))) :=
    (((hf.band_good.1.x s).px t).raw _).cong_order (zero_add _)
  refine ((((he s t).add (he t s)).const_smul (Complex.I/2)).sub
    (h₂.const_smul (1/4:ℂ))).congr (.of_forall ?_)
  intro
  dsimp only
  rw [correction, corrTerm, sub_mul, sub_mul, ←add_sub_add_comm, smul_sub, sub_right_comm]

theorem drift_error : Row 0 δ (driftLow - driftSimple) := by
  simp only [driftLow, driftSimple, ←smul_sub, ←Finset.sum_sub_distrib]
  exact SymOn.const_smul_of_bound
    (.sum fun s _ => .sum fun t _ => (coef_top s t).corr_error s t)
    (by ugrow [Rinv])

theorem simple_error (i j : J) : Row 0 δ (allLow i j - simple i j) := by
  have he : Row 0 0 (firstSym i j - firstSimple i j) := by
    simp only [firstSym, firstSimple, add_sub_assoc, ←Finset.sum_sub_distrib]
    exact (((coef_bot i j).band_good.1.g.real_smul Rsub).raw _).add
      (.sum fun s _ => (coef_mid i j s).first_error s)
  simp only [allLow, simple, add_sub_add_comm]
  refine SymOn.add ?_ (he.mono_order qt_good.nonneg)
  by_cases h : i=j
  · simp only [ite_eq_left h]; exact drift_error
  · simp only [ite_eq_right h, sub_self]; exact .zero

section
omit [ParaPDOAPI]

theorem field_diff : Ev (Differentiable ℝ fieldA) :=
  lowA.smooth.mono fun h => h.differentiable (by simp)

theorem top_px :
    Ev (∀ (s t i : Fin 4) (z : PZ),
      entry s t (fieldD z.1 i) = R⁻¹ • px i (unc (topC s t)) z) := by
  refine field_diff.mono fun h s t i z => ?_
  have he : fderiv ℝ (unc (topC s t)) z =
      (entry s t).comp ((fderiv ℝ fieldA z.1).comp (ContinuousLinearMap.fst ..)) :=
    ((entry s t).hasFDerivAt.comp z ((h z.1).hasFDerivAt.comp z hasFDerivAt_fst)).fderiv
  rw [fieldD, Pi.smul_apply, map_smul, px, he]; rfl

theorem simple_model (i j : J) :
    Ev (∀ z, fieldModel i j z.1 (nVec z) = (B z)⁻¹ • simple i j z) := by
  refine top_px.mono fun h z => ?_
  have hn (s : Fin 4) : (nVec z s : ℂ) = (B z)⁻¹ • freqC s z := by
    rw [nVec, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rfl
  have hm (s : Fin 4) : read₁ i j s (fieldB z.1) = unc (midC i j s) z := rfl
  rw [fieldModel, model, simple, Pi.add_apply, smul_add]
  refine congrArg₂ (·+·) ?_ ?_

  · split
    · simp only [driftSimple, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      simp only [h _ _ _ z, hn, corrTerm, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, Complex.real_smul,
        smul_eq_mul]
      ring
    · simp only [Pi.zero_apply, smul_zero]
  · rw [firstSimple, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hm, hn, firstTerm, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Complex.real_smul]
    ring

def quadMap (n : X) : Mat 4 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => n ⬝ᵥ Matrix.mulVec a n
    map_add' := fun _ _ => by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun _ _ => by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }

omit [Lab] [Scene] in
theorem quad_scale (a : Mat 4 4) (z : PZ) :
    quad a (nVec z) = (B z)⁻¹ * ((B z)⁻¹ * quad a z.2) := by
  rw [nVec, quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; rfl

theorem plain_diff : Ev (Differentiable ℝ plain) :=
  field_diff.mono fun h =>
    ((quad_cd.differentiable (by simp)).comp ((h.comp differentiable_fst).prodMk differentiable_snd)).const_mul _

omit [Lab] [Scene] in
private theorem derive_line {z d : PZ} {f : RSym} {p : ℝ → PZ} {r : ℝ}
    (hf : Differentiable ℝ f) (hp : HasDerivAt p d 0) (hz : p 0 = z)
    (h : HasDerivAt (fun t => f (p t)) r 0) :
    fderiv ℝ f z d = r := by
  rw [←hz]; exact ((hf _).hasFDerivAt.comp_hasDerivAt _ hp).unique h

omit [Lab] [Scene] in
private theorem line_deriv (x d : X) : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x)

theorem plain_x :
    Ev (∀ z i, px i plain z = quad (fieldD z.1 i) z.2) := by
  filter_upwards [plain_diff, field_diff] with n hp hf z i
  have hi := line_deriv z.1 (Pi.single i 1)
  refine derive_line hp (hi.prodMk (hasDerivAt_const 0 z.2)) (by simp) ?_
  change HasDerivAt _ ((quadMap z.2) (fieldD z.1 i)) _
  rw [fieldD, Pi.smul_apply, map_smul]
  have hj := (hf _).hasFDerivAt.comp_hasDerivAt _ hi
  simp only [zero_smul, add_zero] at hj
  exact ((quadMap z.2).hasFDerivAt.comp_hasDerivAt _ hj).const_mul _

theorem plain_ξ :
    Ev (∀ z i, pξ i plain z = R⁻¹ * rise (fieldA z.1) z.2 i) := by
  filter_upwards [plain_diff, fieldA_sym] with n hp hs z i
  have hi := line_deriv z.2 (Pi.single i 1)
  refine derive_line hp ((hasDerivAt_const 0 z.1).prodMk hi) (by simp) ?_
  let p := fun t : ℝ => z.2 + t • (Pi.single i 1 : X)
  have hj : HasDerivAt (fun t => Matrix.mulVec (fieldA z.1) (p t))
      (Matrix.mulVec (fieldA z.1) (Pi.single i 1)) 0 :=
    (Matrix.mulVecLin (fieldA z.1)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hi
  have h := (hi.dotProduct hj).const_mul R⁻¹
  have he := Matrix.vecMul_transpose (fieldA z.1) z.2
  rw [(hs _).eq] at he

  simp only [p, zero_smul, add_zero, single_dotProduct, one_mul] at h
  rw [Matrix.dotProduct_mulVec, he, dotProduct_single, mul_one] at h
  rw [rise, two_smul, Pi.add_apply]
  exact h

end

theorem principal_error_x :
    Row 0 (1+δ) (fun z i => px i principal z - px i plain z) :=
  SymOn.pi fun i =>
    (principal_error.px_of_le i (by simp)).congr (by
      filter_upwards [principal_s.g.diff, plain_diff] with n hp h
      funext z
      rw [px, fderiv_sub (hp z) (h z)]; rfl)

theorem principal_error_ξ :
    Row 0 0 (fun z i => pξ i principal z - pξ i plain z) :=
  SymOn.pi fun i =>
    ((principal_error.pξ_of_le i (by simp)).cong_order (by norm_num)).congr (by
      filter_upwards [principal_s.g.diff, plain_diff] with n hp h
      funext z
      rw [pξ, fderiv_sub (hp z) (h z)]; rfl)

section

variable {z : Hy PZ} (hl : 1 ≺[b] B z)
include hl

omit [ParaPDOAPI] in
theorem unit_small : nVec z ⬝ᵥ nVec z - 1 ≺[b] 1 := by
  have he : Ev (nVec z ⬝ᵥ nVec z - 1 = -((B z)⁻¹)^2) := by
    refine .of_forall ?_
    intro
    have hd : z.2 ⬝ᵥ z.2 = (B z)^2 - 1 := by
      simp only [B, brk_sq, ←sq, dotProduct, add_sub_cancel_left]
    rw [nVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hd]
    have : B z ≠ 0 := (brk_pos _).ne'
    field_simp; ring
  ugrow [hl, he]

theorem char_small (h : paper.waveRatio z ≺[b] 1) :
    quad (fieldA z.1) (nVec z) ≺[b] 1 := by
  have he : Ev (quad (fieldA z.1) (nVec z) =
      R * (paper.waveRatio z - B z ^ (-2:ℝ) * (principal z - plain z))) := by
    refine Rpos.mono fun hr => ?_
    rw [Sheet.waveRatio, show paper.p = principal from rfl, ←mul_sub, sub_sub_cancel,
      Real.rpow_neg (brk_pos _).le, Real.rpow_two, quad_scale, plain]
    field_simp
  have hd : ‖principal z - plain z‖ ≲[b] B z ^ (1:ℝ) := principal_error.val z
  ugrow [he, h, hd, Bpos z, hl, Rsub]

theorem vel_small :
    ‖paper.vel z - rise (fieldA z.1) (nVec z)‖ ≺[b] 1 := by
  let e : Hy X := fun i => pξ i principal z - pξ i plain z
  have hd : ‖e‖ ≲[b] B z ^ (0:ℝ) := principal_error_ξ.val z
  have he : Ev (paper.vel z - rise (fieldA z.1) (nVec z) = R • (B z)⁻¹ • e) := by
    filter_upwards [plain_ξ, Rpos] with n h hr
    funext i
    change R * ((B z)⁻¹ * pξ i principal z) - rise (fieldA z.1) (nVec z) i =
      R * ((B z)⁻¹ * (pξ i principal z - pξ i plain z))
    rw [h z i]
    simp only [rise, nVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
  have he' := he.mono (fun h => congrArg norm h)
  simp only [norm_smul, Real.norm_eq_abs] at he'
  ugrow [he', hd, Bpos z, hl, Rsub]

theorem force_small :
    ‖paper.force z + qGrad (fieldD z.1) (nVec z)‖ ≺[b] 1 := by
  let e : Hy X := fun i => px i principal z - px i plain z
  have hd : ‖e‖ ≲[b] B z ^ (1+δ) := principal_error_x.val z
  have he : Ev (paper.force z + qGrad (fieldD z.1) (nVec z) =
      (B z)⁻¹ • (B z)⁻¹ • -e) := by
    refine plain_x.mono fun h => ?_
    funext i
    change (B z)⁻¹ * ((B z)⁻¹ * -px i principal z) + quad (fieldD z.1 i) (nVec z) =
      (B z)⁻¹ * ((B z)⁻¹ * -(px i principal z - px i plain z))
    rw [h z i, quad_scale]; ring
  have he' := he.mono (fun h => congrArg norm h)
  simp only [norm_smul, norm_neg, Real.norm_eq_abs] at he'
  ugrow [he', hd, Bpos z, brk_pow_strict hl (show 1+δ < 2 by rarith [qt_good.lt])]

theorem lower_small (i j : J) :
    ‖paper.chargeLow z i j - fieldModel i j z.1 (nVec z)‖ ≺[b] 1 := by
  let e : Hy ℂ := allLow i j z - simple i j z
  have hd : ‖e‖ ≲[b] B z ^ δ := (simple_error i j).val z
  have he : Ev (‖paper.chargeLow z i j - fieldModel i j z.1 (nVec z)‖ = |(B z)⁻¹| * ‖e‖) :=
    (simple_model i j).mono fun h => by
      rw [Sheet.chargeLow, h z, ←smul_sub, norm_smul]
      rfl
  ugrow [he, hd, Bpos z, brk_pow_strict hl qt_good.lt]

end

theorem paper_fit : paper.Fit := fun _ hz hl hc =>
  ⟨hz, unit_small hl, char_small hl hc, vel_small hl, force_small hl, lower_small hl⟩

end

open Micro

theorem makeTheory [QTAPI] [ParaPDOAPI] [WeightTheory] : Theory :=
  reduction (rate_reduction fun hw => reduction_sheet hw paper paper_fit paper_equation)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.High.Inner.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner
