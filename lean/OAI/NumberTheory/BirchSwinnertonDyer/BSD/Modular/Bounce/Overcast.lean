module
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce.Bounce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Series

/-!
# Self-match via a unipotent symmetry

On the upper half-plane (and q-disk), use a fixed full-level modular
function as reference variable. If another function with integral expansion
shares a nontrivial lower unipotent symmetry, we get a match on the disk
and finite fibers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce

open Set Filter UpperHalfPlane Honda Metric
open scoped Topology MatrixGroups

def q (z : ℍ) := Function.Periodic.qParam 1 z

section
variable {f : ℍ → ℂ} {a : ℕ → ℂ} {w : ℝ}
open PowerSeries

lemma disk_analytic (ha : QSeries w f a) (hw : 0 < w) :
    AnalyticOnNhd ℂ (cuspFunction w f) (ball 0 1) :=
  (differentiableOn_cuspFunction_ball hw (ha.period hw.ne').periodic
    (ha.holo hw) (ha.bounded hw)).analyticOnNhd isOpen_ball

lemma disk_coeff (ha : QSeries w f a) (hw : 0 < w) (n) :
    coeff n (jet (cuspFunction w f)) = a n := by
  rw [←ha.qcoef_eq hw, qcoef, qExpansion_coeff, coeff_jet]
  ring

lemma disk_q (ha : QSeries 1 f a) (z : ℍ) :
    cuspFunction 1 f (q z) = f z :=
  eq_cuspFunction _ one_ne_zero (ha.period one_ne_zero).periodic

end

open ModularForm EisensteinSeries

section
open PowerSeries

variable {k : ℕ} (hk : 3 ≤ k) (he : Even k)

private lemma qs :
    QSeries 1 (E hk) (fun n => coeff n (qExpansion 1 (E hk))) :=
  UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
    (ModularFormClass.holo (E hk)) (ModularFormClass.bdd_at_infty (E hk))

include he in
private lemma eisen (j : ℤ) (h : coeff 1 (qExpansion 1 (E hk)) = (j:ℂ)) :
    Whole (cuspFunction 1 (E hk)) ∧ cuspFunction 1 (E hk) 0 = 1 ∧
    deriv (cuspFunction 1 (E hk)) 0 = j := by
  have ha := disk_analytic (qs hk) one_pos
  have hc := disk_coeff (qs hk) one_pos
  have hz : cuspFunction 1 (E hk) 0 = 1 := by
    simpa [E_qExpansion_coeff hk he] using hc 0
  refine ⟨⟨ha _ (mem_ball_self one_pos), fun z hz => (ha z hz).meromorphicAt,
    mem_swarm.mpr fun n => ?_⟩,hz,by rw [← coeff_one_jet, hc, h]⟩
  rw [hc, E_qExpansion_coeff hk he]
  simp [E_qExpansion_coeff hk he] at h
  split
  · exact one_mem _
  · rw [h]
    exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

end

lemma Whole.pow {f : ℂ → ℂ} (hf : Whole f) (n : ℕ) :
    Whole (fun z => f z ^ n) where
  analytic := hf.analytic.pow _
  mer z hz := (hf.mer z hz).pow _
  swarm := by rw [jet_pow hf.analytic]; exact pow_mem hf.swarm n

open PowerSeries in
lemma Whole.div {f g : ℂ → ℂ} (hf : Whole f) (hg : Whole g) (hz : g 0 = 1) :
    Whole (fun z => f z / g z) := by
  have ne : g 0 ≠ 0 := by rw [hz]; exact one_ne_zero
  have ha := hf.analytic.fun_div hg.analytic ne
  refine ⟨ha, fun z h => (hf.mer z h).div (hg.mer z h), ?_⟩
  obtain ⟨y,hy⟩ := hg.swarm
  change map ints.subtype y = _ at hy
  have c : constantCoeff y = 1 := by
    have := congrArg constantCoeff hy
    apply Subtype.ext
    rw [constant_jet, hz, ←coeff_zero_eq_constantCoeff, coeff_map,
      coeff_zero_eq_constantCoeff] at this
    exact this
  obtain ⟨w,hw⟩ := (isUnit_iff_constantCoeff.mpr (c.symm ▸ isUnit_one) : IsUnit y).exists_right_inv
  have he : jet (fun z => f z / g z) * jet g = jet f := by
    rw [← jet_mul ha hg.analytic]
    exact jet_congr ((hg.analytic.continuousAt.eventually_ne ne).mono
      fun _ hn => div_mul_cancel₀ _ hn)
  have e := congrArg (fun y => PowerSeries.map ints.subtype y) hw
  rw [map_mul, hy, map_one] at e
  rw [←mul_one (jet _), ← e, ← mul_assoc, he]
  exact mul_mem hf.swarm ⟨_,rfl⟩

def pendulum (z : ℂ) := (cuspFunction 1 E₆ z)^2 / (cuspFunction 1 E₄ z)^3

lemma whole_pendulum : Whole pendulum ∧ deriv pendulum 0 = -1728 := by
  obtain ⟨h4,z4,d4⟩ := eisen (k:=4) (by decide) ⟨2,rfl⟩ 240
    (by exact_mod_cast E₄_qExpansion_coeff_one)
  obtain ⟨h6,z6,d6⟩ := eisen (k:=6) (by decide) ⟨3,rfl⟩ (-504)
    (by exact_mod_cast E₆_qExpansion_coeff_one)
  refine ⟨(h6.pow 2).div (h4.pow 3) (by simp [z4]), ?_⟩
  have := ((h6.analytic.differentiableAt.hasDerivAt.pow 2).div
    (h4.analytic.differentiableAt.hasDerivAt.pow 3) (by simp [z4])).deriv
  convert! this using 1
  norm_num [z4,z6,d4,d6]

lemma pendulum_nonconst (a : ℂ) : ¬ ∀ᶠ z in 𝓝[≠] 0, pendulum z = a := by
  intro h
  have e : pendulum =ᶠ[𝓝 0] fun _ => a := whole_pendulum.1.analytic.frequently_eq_iff_eventually_eq analyticAt_const
    |>.mp h.frequently
  have d := whole_pendulum.2
  rw [e.deriv_eq, deriv_const] at d
  norm_num at d

lemma pendulum_q (z) : pendulum (q z) = (E₆ z)^2 / (E₄ z)^3 :=
  congrArg₂ (fun x y => x^2 / y^3) (disk_q (qs _) z) (disk_q (qs _) z)

lemma pendulum_invariant (g : SL(2, ℤ)) (z : ℍ) :
    pendulum (q (g • z)) = pendulum (q z) := by
  rw [pendulum_q,pendulum_q]
  let G := g.mapGL ℝ
  have eq (k : ℤ) (f : ModularForm _ k) :
      f (g • z) = denom G z ^ k * f z :=
    SlashInvariantForm.slash_action_eqn' f (show G ∈ (Matrix.SpecialLinearGroup.mapGL ℝ).range
      from ⟨g,rfl⟩) z
  rw [eq,eq,mul_pow,mul_pow]
  simp only [zpow_ofNat]
  rw [←pow_mul, ←pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero G z))

def low (M : ℕ) : SL(2,ℤ) := ⟨!![1,0;M,1], by simp [Matrix.det_fin_two]⟩

private lemma imag_low (M : ℕ) [NeZero M] (z : ℍ) (hz : 1 ≤ z.im) :
    (low M • z).im ≤ 1 := by
  let g := (low M).mapGL ℝ
  have i : (denom g z).im = M * z.im := by simp [denom,g,low]
  have m : (1:ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have h : z.im ≤ ‖denom g z‖ :=
    (le_mul_of_one_le_left z.im_pos.le m).trans (i ▸ Complex.im_le_norm _)
  have le : z.im ≤ Complex.normSq (denom g z) := by
    rw [Complex.normSq_eq_norm_sq]
    exact h.trans (le_self_pow₀ (hz.trans h) (by decide))
  change (g • z).im ≤ 1
  rw [im_smul_eq_div_normSq, div_le_one (z.im_pos.trans_le le)]
  simpa [g]

open scoped Real

lemma q_ball (z : ℍ) : q z ∈ ball 0 1 := mem_ball_zero_iff.mpr
  (Function.Periodic.norm_qParam_lt_one one_pos z.im_pos)

lemma map_q (z : ℍ) : map q (𝓝 z) = 𝓝 (q z) := by
  let c : ℂ := 2 * π * Complex.I
  have h : q = (fun w => Complex.exp (c*w)) ∘ UpperHalfPlane.coe := by
    funext z; simp [q, Function.Periodic.qParam,c]
  rw [h, ← map_map, isOpenEmbedding_coe.map_nhds_eq]
  exact ((hasStrictDerivAt_id _).const_mul c).cexp.map_nhds_eq
    (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero Complex.two_pi_I_ne_zero one_ne_zero))

theorem low_match (M : ℕ) [NeZero M] (u : ℂ → ℂ)
    (h : ∀ z : ℍ, u (q (low M • z)) = u (q z)) :
    Match pendulum u := by
  intro δ hd
  have t : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  obtain ⟨z,hz,hq⟩ := (show ∀ᶠ z in atImInfty, 1 < z.im ∧ ‖q z‖ < δ * Real.exp (-2*π) from
    (tendsto_comap.eventually (eventually_gt_atTop 1)).and
      (t.norm.eventually (gt_mem_nhds (by simpa using mul_pos hd (Real.exp_pos _))))).exists
  refine ⟨q (low M • z), norm_pos_iff.mpr (Complex.exp_ne_zero _),
    mem_ball_zero_iff.mp (q_ball _), ?_⟩
  have m : map (fun x => low M • x) (𝓝 z) = 𝓝 (low M • z) :=
    (Homeomorph.smul ((low M).mapGL ℝ)).map_nhds_eq z
  rw [←map_q, ←m, eventually_map, eventually_map]
  have tc : Tendsto q (𝓝 z) (𝓝 (q z)) := (map_q _).le
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hz),
    tc.norm.eventually (gt_mem_nhds hq)] with w hw hwq
  refine ⟨q w, hwq.le.trans (mul_le_mul_of_nonneg_left ?_ hd.le), pendulum_invariant _ _, h _⟩
  rw [q, Function.Periodic.norm_qParam, Real.exp_le_exp,div_one]
  change _ ≤ -2 * π * (low M • w).im
  nlinarith only [imag_low M w hw.le, Real.pi_pos]

lemma simultaneous {P : ℂ → Prop} (h : ∀ᶠ z in codiscreteWithin (ball 0 1), P z)
    (gs : ℕ → SL(2,ℤ)) :
    ∃ z : ℍ, ∀ n, P (q (gs n • z)) := by
  let f (n : ℕ) (z : ℍ) := q (gs n • z)
  have m (n z) : map (f n) (𝓝 z) = 𝓝 (f n z) := by
    change map (q ∘ Homeomorph.smul ((gs n).mapGL ℝ)) _ = _
    rw [←map_map, Homeomorph.map_nhds_eq, map_q]
    rfl
  have hloc (n z) : ∀ᶠ y in 𝓝[≠] (f n z), P y := by
    have hz := q_ball (gs n • z)
    filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp h _ hz,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with y hy hy'
    exact hy.resolve_right (not_not.mpr hy')
  let S (n) := {z | P (f n z)}
  have op (n) : IsOpen (S n) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    change ∀ᶠ y in map (f n) (𝓝 z), P y
    rw [m, ← nhdsNE_sup_pure, eventually_sup]
    exact ⟨hloc n z,hz⟩
  have den (n) : Dense (S n) := by
    intro z
    rw [mem_closure_iff_frequently]
    change ∃ᶠ y in map (f n) (𝓝 z), P y
    rw [m]
    exact (hloc n z).frequently.filter_mono nhdsWithin_le_nhds
  have : BaireSpace ℍ := isOpenEmbedding_coe.baireSpace
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen_nat op den).nonempty
  exact ⟨z,mem_iInter.mp hz⟩

theorem repeat_value (M : ℕ) [NeZero M]
    {ι A : Type*} [Finite ι] (Y : ℂ → A) (t : A → ι → ℂ)
    (hw : ∀ i, Whole (fun z => t (Y z) i))
    (S : Set A) (hi : Set.InjOn t S)
    (hs : ∀ᶠ z in codiscreteWithin (ball 0 1), Y z ∈ S)
    (hl : ∀ z : ℍ, Y (q (low M • z)) = Y (q z))
    (gs : ℕ → SL(2,ℤ)) :
    ∃ z : ℍ, ∃ n m : ℕ, n ≠ m ∧ Y (q (gs n • z)) = Y (q (gs m • z)) := by
  choose F hfin he using fun i =>
    (low_match M (fun z => t (Y z) i) (by intro z; simp only [hl])).fibers
      whole_pendulum.1 (hw i) pendulum_nonconst
  obtain ⟨z,hz⟩ := simultaneous (hs.and (eventually_all.mpr he)) gs
  let a := pendulum (q z)
  have (i : ι) : Finite (F i a) := (hfin i a).to_subtype
  let u (n : ℕ) (i : ι) : F i a :=
    ⟨t (Y (q (gs n • z))) i, by simpa only [pendulum_invariant] using (hz n).2 i⟩
  obtain ⟨n,m,eq,ne⟩ := Function.not_injective_iff.mp (not_injective_infinite_finite u)
  exact ⟨z,n,m,ne, hi (hz n).1 (hz m).1 (funext fun i => congrArg Subtype.val (congrFun eq i))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce
