module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignPolarity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Symbols of the detuning regulator

We use a positive (on the left side) high-pass damping operator. Computing
its principal symbols gives the actual-extra and rate formulas needed to apply
the wave sign calculus. The gain at high frequency holds uniformly in the
frequency-cut parameter (including the disabled case).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith
open Filter Set Ultra Micro
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {I : Type} {P : ℝ}

/-! ## Symbols and rate identities -/

def velSym (d : Damp) (k : ℝ) (z : PS 3) : ℝ :=
  d.pad z.1 * (hp k z.2 * (d.mass * d.pad z.1))

section

variable [DecidableEq I] (d : Damp) (k t : ℝ)

/-- Principal symbol *divided by i*, displacement kick. -/
def m0 : MSym 3 I I := fun z =>
  -d.pulse t • ((d.velSym k z * (d.vel z.1 ⬝ᵥ z.2)) • 1)

/-- Principal symbol, velocity kick. -/
def m1 : MSym 3 I I := fun z =>
  -d.pulse t • (d.velSym k z • 1)

lemma hp_pol (σ : Bool) (z : PS 3) :
    hp k (dilPhase (pol σ) z).2 = hp k z.2 := by
  cases σ <;> simp [pol, dilPhase, hp, brk_neg]

lemma velSym_pol (σ : Bool) (z : PS 3) :
    d.velSym k (dilPhase (pol σ) z) = d.velSym k z := by
  rw [velSym, hp_pol]
  rfl

lemma m0_pol (σ : Bool) (z : PS 3) :
    d.m0 (I := I) k t (dilPhase (pol σ) z) = pol σ • d.m0 k t z := by
  rw [m0, m0, velSym_pol]
  simp only [dilPhase, dotProduct_smul, smul_eq_mul, smul_smul]
  exact congrArg (fun s : ℝ => s • (1 : Matrix I I ℂ)) (by ring)

lemma m1_pol (σ : Bool) (z : PS 3) :
    d.m1 (I := I) k t (dilPhase (pol σ) z) = d.m1 k t z := by
  rw [m1, m1, velSym_pol]

lemma addRate (w : ℝ → WC 3 I) (z : PS 3) :
    (w t).addRate (d.m0 k t) (d.m1 k t) false z =
      -((d.eta w t z * hp k z.2) • (1 : Matrix I I ℂ)) := by
  rw [WC.addRate, pol_false, one_mul, eta, ham, m0, m1, velSym]
  simp only [smul_smul, ← sub_smul, ← neg_smul]
  exact congrArg (fun s : ℝ => s • (1 : Matrix I I ℂ)) (by ring)

lemma boostedRate [Fintype I] (w : ℝ → WC 3 I) (j : ℝ) (σ : Bool) (z : PS 3) :
    (w t).boostedRate (Ground.dt w t) (d.m0 k t) (d.m1 k t) j σ z =
      let q := dilPhase (pol σ) z
      rate w j t q - (d.eta w t q * hp k q.2) • (1 : Matrix I I ℂ) := by
  rw [WC.boostedRate_pol _ _ _ _ (d.m0_pol ..) (d.m1_pol ..),
    WC.boostedRate, Pi.add_apply, addRate]
  rfl

@[simp] lemma m0_off : d.m0 (I := I) 0 = 0 := by
  funext t z
  simp [m0, velSym, hp_off]

@[simp] lemma m1_off : d.m1 (I := I) 0 = 0 := by
  funext t z
  simp [m1, velSym, hp_off]

@[simp] lemma zero_m0 : m0 (I := I) 0 k = 0 := by
  funext t z
  simp [m0]

@[simp] lemma zero_m1 : m1 (I := I) 0 k = 0 := by
  funext t z
  simp [m1]

variable {d} in
lemma Good.per_m0 (h : d.Good P) :
    Function.Periodic (d.m0 (I := I) k) P := by
  intro s
  funext z
  rw [m0, m0, h.pp]

variable {d} in
lemma Good.per_m1 (h : d.Good P) :
    Function.Periodic (d.m1 (I := I) k) P := by
  intro s
  funext z
  rw [m1, m1, h.pp]

end

lemma gen_boost (d : Damp) (k t : ℝ) :
    d.gen (I := I) k t = accelBoost (d.kickU k t) (d.kickV k t) := rfl

/-! ## Symbol estimates -/

variable {d : Damp} {b : Budget}

lemma hp_Icc (k : ℝ) (ξ : V 3) : hp k ξ ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma hp_one {k : ℝ} {ξ : V 3} (hk : 0 < k) (h : 2 * k ≤ brk ξ) :
    hp k ξ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [(le_div_iff₀ hk).mpr h])

lemma hp_zero {k : ℝ} {ξ : V 3} (h : brk ξ ≤ k) :
    hp k ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one ((brk_pos _).trans_le h)).mpr h))

lemma hp_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → V 3)} {x : Hy E} {j : ℕ}
    (hf : JetAt b j (brk (f x)) f x) (k : Hy ℝ) :
    JetAt b j 1 (fun y => hp k (f y)) x := by
  let g : Hy (E → ℝ) := fun y => brk (f y) / k
  have hg : JetAt b j (g x) g x := by
    simpa only [g, div_eq_inv_mul, smul_eq_mul] using
      (jetAt_brk hf).const_smul (c := k⁻¹) .rfl
  have hh : Ev (g x < 1 ∨ 2 < g x ∨ g x ∈ Icc 1 2) := by
    filter_upwards with i
    rcases lt_or_ge (g x) 1 with h | h
    · exact .inl h
    rcases lt_or_ge 2 (g x) with h' | h'
    · exact .inr (.inl h')
    exact .inr (.inr ⟨h, h'⟩)
  rw [ev_or, ev_or] at hh
  change JetAt b j 1 (fun y => Real.smoothTransition (g y - 1)) x
  rcases hh with h | h | h
  · apply JetAt.zero.congr
    filter_upwards [hg.cd, h] with i hc hi
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hi)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)
  · apply (JetAt.const (c := (fun [UIdx] => (1 : ℝ))) (.const _)).congr
    filter_upwards [hg.cd, h] with i hc hi
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hi)] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith only [hy])
  · have hm : g x ≲[b] 1 :=
      (Budget.Bound.of_le (h.mono fun t => zero_le_one.trans t.1)
        (h.mono fun t => t.2)).trans (.const _)
    have hd : ContDiff ℝ j (fun t => Real.smoothTransition (t - 1)) :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    exact (hg.mono hm).comp_left
      (.of_compact isCompact_Icc (fun _ _ => hd.contDiffAt) h) (.const _)

lemma symb_hp (b : Budget) (k : Hy ℝ) :
    Symb b 1 0 0 (fun z : PS 3 => hp k z.2) where
  periodic _ := .of_forall (fun _ _ _ => rfl)
  jetAt z _ j _ := by
    simp only [Real.rpow_zero]
    refine hp_jet (f := fun y => (symZoom 1 0 z y).2) ?_ _
    have h : Symb b 1 0 1 (fun z : PS 3 => z.2) := SymOn.frequency le_rfl
    simpa only [symZoom_zero, Real.rpow_one] using h.allJet z j

lemma symb_space {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V n → E} (hf : ContDiff ℝ ∞ f) (hp : TPer f) (b : Budget) :
    Symb b 1 0 0 (fun z => f z.1) := by
  refine SymOn.position le_rfl (fun _ => .of_forall hp) fun x j _ => ?_
  obtain ⟨k, hk⟩ := ev_exists.mp
    (show Ev (∃ k, ‖x + grid k‖ ≤ 1/2) from .of_forall (exists_norm_add_grid_le x))
  have hc : JetAt b j 1 f (grid k + x) := .of_compact (isCompact_closedBall 0 (1/2))
    (fun _ _ => (hf.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    (by simpa only [Metric.mem_closedBall, dist_zero_right, add_comm (grid _)] using hk)
  refine (hc.comp_add_left (grid k)).congr (.of_forall (.of_forall fun y => ?_))
  exact ((congrArg f (add_comm _ _)).trans (hp y _)).symm

lemma Good.symb_velSym (h : d.Good P) (b : Budget) (k : Hy ℝ) :
    Symb b 1 0 0 (d.velSym k) :=
  let p := symb_space h.cc h.pc b
  (p.mul ((symb_hp b k).mul ((SymOn.const d.mass).mul p))).cong_order (by simp)

lemma Good.symb_dot (h : d.Good P) (b : Budget) :
    Symb b 1 0 1 (fun z => d.vel z.1 ⬝ᵥ z.2) :=
  SymOn.sum_apply (f := fun i z => d.vel z.1 i * z.2 i) fun i _ =>
    (((symb_space h.cv h.pv b).apply i).mul
      ((SymOn.frequency le_rfl).apply i)).cong_order (zero_add _)

private lemma clean {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (PS n → E)} {m : ℝ} (ha : Symb b 1 0 m a) :
    CleanSym b m a :=
  ⟨⟨ha.continuous.mono Continuous.continuousOn, ha.per.mono fun h _ _ => h _,
    fun z _ => ha.val z⟩, (ha.raw _).high⟩

private lemma per_bound {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f P) (hP : 0 < P) (t : Hy ℝ) : ‖f t‖ ≲[b] 1 := by
  obtain ⟨C, h⟩ := (isCompact_Icc (a := 0) (b := 0 + P)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (.const C)
  filter_upwards with i
  obtain ⟨z, hz⟩ := (existsUnique_add_zsmul_mem_Ico hP t 0).exists
  rw [← hp.zsmul z t]
  exact h _ (Ico_subset_Icc_self hz)

private lemma extra_static {n ℓ : ℕ} [Fintype I] {a : Hy (MSym n I I)}
    {m : ℝ} (ha : Symb b 1 0 m a)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hpp : Function.Periodic p P)
    (hP : 0 < P) (T : Hy (Set ℝ)) :
    ExtraJetOn b ℓ m T (timeJet fun t => p t • a) := by
  have hd (j : ℕ) : Differentiable ℝ (iteratedDeriv j p) :=
    hp.differentiable_iteratedDeriv j (by
      rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
  have he (j : ℕ) : Function.Periodic (iteratedDeriv j p) P := by
    apply funext_iff.mp
    rw [← iteratedDeriv_comp_add_const, funext hpp]
  have eqn (a : MSym n I I) :
      timeJet (fun t => p t • a) = fun t j => iteratedDeriv j p t • a := by
    funext t j z
    induction j generalizing t with
    | zero => rw [iteratedDeriv_zero]; rfl
    | succ j ih =>
      rw [timeJet_succ, funext ih, iteratedDeriv_succ]
      exact ((hd j t).hasDerivAt.smul_const (a z)).deriv
  simp only [eqn]
  refine ⟨fun {_} _ j _ => clean (ha.const_smul_of_bound
    (per_bound (hd j).continuous (he j) hP _)), ?_, ?_⟩
  · exact fun j _ => ha.continuous.mono fun h =>
      (((hd j).continuous.comp continuous_fst).smul (h.comp continuous_snd)).continuousOn
  · intro j _
    simp only [iteratedDeriv_succ]
    exact .of_forall (fun t _ z _ =>
      ((hd j t).hasDerivAt.smul_const (a z)).hasDerivWithinAt)

section
variable [Fintype I] [DecidableEq I] {ℓ : ℕ} {T : Hy (Set ℝ)} {k : Hy ℝ}

lemma Good.extra0 (h : d.Good P) (hP : 0 < P) :
    ExtraJetOn b ℓ 1 T (timeJet (d.m0 (I := I) k)) :=
  extra_static ((((h.symb_velSym b k).mul (h.symb_dot b)).smul
    (SymOn.const 1)).cong_order (by simp)) h.cp.neg
    (fun t => congrArg Neg.neg (h.pp t)) hP _

lemma Good.extra1 (h : d.Good P) (hP : 0 < P) :
    ExtraJetOn b ℓ 0 T (timeJet (d.m1 (I := I) k)) :=
  extra_static (((h.symb_velSym b k).smul
    (SymOn.const 1)).cong_order (zero_add _)) h.cp.neg
    (fun t => congrArg Neg.neg (h.pp t)) hP _

end

/-! ## Quantization of regulator -/

variable [Fintype I] [DecidableEq I]

lemma mmulOp_scalar {K : Type} (f : K → ℝ) :
    mmulOp (fun x => f x • (1 : Matrix I I ℂ)) =
      componentOp (diagOp (fun x => f x)) := by
  refine LinearMap.ext fun v => vecAt_ext fun k => ?_
  rw [vecAt_mmulOp, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

lemma vmulOp_scalar {n : ℕ} (f : V n → ℝ) :
    vmulOp (fun x => f x • (1 : Matrix I I ℂ)) =
      componentOp (mulOp (fun x => f x)) := by
  refine entry_ext fun j i => ?_
  rw [entry_vmulOp]
  refine LinearMap.ext fun v => ?_
  change _ = pr j (componentOp _ (inj i v))
  rw [pr_componentOp, pr_inj, map_smul]
  by_cases h : j = i
  · subst j
    simp
  · simp [h, ← Pi.zero_def]

variable [QuantAPI]

local notation "One" => (1 : Matrix I I ℂ)

lemma quant_space {n : ℕ} {f : V n → ℝ} (hf : ContDiff ℝ ∞ f) (hp : TPer f)
    (b : Budget) (g : ℝ) (hg : 0 ≤ g := by rarith) :
    Quant b 0 g (fun z => f z.1 • One)
      (componentOp (mulOp fun x => f x)) true := by
  simp only [← vmulOp_scalar]
  exact Quant.spaceMul (f := fun x => f x • One) (proxySym_classic
    (((symb_space hf hp b).smul (SymOn.const One)).cong_order (zero_add _))) hg

lemma quant_FHP (b : Budget) (k : Hy ℝ) (g : ℝ) (hg : 0 ≤ g := by rarith) :
    Quant b 0 g (fun z => hp k z.2 • One) (FHP k) true := by
  simp only [FHP, high, ← mmulOp_scalar]
  exact Quant.freqMul (f := fun ξ => hp k ξ • One) (proxySym_classic
    (((symb_hp b k).smul (SymOn.const One)).cong_order (zero_add _))) hg

omit [QuantAPI] in
lemma proj_high :
    projOp {0} = LinearMap.id - high 1 := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [projOp_apply, LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply, high, diagOp_apply]
  by_cases h : i = 0
  · subst i
    rw [freq_zero, hp_zero (k := 1) (ξ := 0) (by simp [brk])]
    simp
  · have h' : 2 * 1 ≤ brk (freq i) := calc
      _ ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
      _ ≤ _ := (two_pi_le_norm_freq h).trans (norm_le_brk _)
    simp [h, hp_one one_pos h']

lemma quant_proj (b : Budget) (g : ℝ) (hg : 0 ≤ g := by rarith) :
    Quant b 0 g 0 (componentOp (K := I) (projOp ({0} : Set (Λ 3)))) true := by
  simp only [proj_high, map_sub, componentOp_id]
  refine ((Quant.id hg).sub (quant_FHP b 1 g hg)).congrHigh fun z hz => ?_
  have h : Ev (2 * 1 ≤ brk z.2) := by
    rcases ev_or.mp (show Ev (2*1 ≤ brk z.2 ∨ brk z.2 ≤ 2*1) from
      .of_forall (le_total _ _)) with h | h
    · exact h
    exact (hz ((Budget.Bound.of_le (.of_forall (brk_pos _).le) h).trans (.const _))).elim
  filter_upwards [h] with i hi
  simp [hp_one one_pos hi]

namespace Good

local notation "Q" => (99 / 100 : ℝ)

lemma quant_m (h : d.Good P) (b : Budget) :
    Quant b 0 Q (fun z => d.pad z.1 • One) (componentOp d.m) true :=
  quant_space h.cc h.pc b Q

lemma quant_s (h : d.Good P) (b : Budget) :
    Quant b 0 Q (fun z => (d.mass * d.pad z.1) • One) (componentOp d.s) true := by
  simp only [s, map_sub, map_smul, componentOp_comp]
  have hm := h.quant_m (I := I) b
  refine ((hm.smul_const d.mass).sub
    (hm.comp ((quant_proj b Q).comp hm)).order).congrHigh fun _ _ => ?_
  filter_upwards with i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Matrix.zero_mul,
    Matrix.mul_zero, sub_zero, Complex.coe_smul, smul_smul]

lemma quant_velocity (h : d.Good P) (b : Budget) (k : Hy ℝ) :
    Quant b 0 Q (fun z => d.velSym k z • One)
      (componentOp (d.velocity k)) true := by
  simp only [velocity_def, componentOp_comp]
  refine (((h.quant_m b).comp ((quant_FHP b k Q).comp (h.quant_s b))).order
    (m' := 0) (by rarith)).congrHigh fun _ _ => ?_
  filter_upwards with i
  simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, velSym]

lemma quant_transport (h : d.Good P) (b : Budget) :
    Quant b 1 Q (fun z => Complex.I • (d.vel z.1 ⬝ᵥ z.2) • One)
      (componentOp d.transport) true := by
  simp only [transport, map_sum, componentOp_comp]
  let A (i : Fin 3) : FOp 3 I I :=
    componentOp (mulOp (fun x => d.vel x i)) ∘ₗ vdiffOp i
  let a (i : Fin 3) (z : PS 3) : Matrix I I ℂ :=
    Complex.I • (d.vel z.1 i * z.2 i) • One
  have hq (i : Fin 3) : Quant b 1 Q (a i) (A i) true := by
    have hc : ContDiff ℝ ∞ (fun x => d.vel x i) := contDiff_pi.mp h.cv i
    have hp : TPer (fun x => d.vel x i) := fun x z => congrFun (h.pv x z) i
    refine (((quant_space hc hp b Q).comp (Quant.vdiff i)).order
      (m' := 1) (by rarith)).congrHigh fun z _ => ?_
    filter_upwards with u
    rw [Matrix.smul_mul, Matrix.one_mul, mul_smul, Complex.coe_smul,
      smul_comm _ Complex.I, smul_smul]
  refine (Quant.sum (s := Finset.univ) (A := A) (a := a)
    (fun i _ => hq i)).congrHigh fun z _ => ?_
  filter_upwards with u
  simp only [Finset.sum_apply, a, dotProduct, Finset.sum_smul, Finset.smul_sum]

lemma quant_displacement (h : d.Good P) (b : Budget) (k : Hy ℝ) :
    Quant b 1 Q (fun z => Complex.I • (d.velSym k z * (d.vel z.1 ⬝ᵥ z.2)) • One)
      (componentOp (d.displacement k)) true := by
  simp only [displacement_def, componentOp_comp]
  refine (((h.quant_velocity b k).comp (h.quant_transport b)).order
    (m' := 1) (by rarith)).congrHigh fun _ _ => ?_
  filter_upwards with i
  rw [Matrix.smul_mul, Matrix.one_mul, smul_comm _ Complex.I, smul_smul]

omit [QuantAPI] in
private lemma prefactor_bd (h : d.Good P) (hP : 0 < P) (t : Hy ℝ) :
    ‖((-d.pulse t : ℝ) : ℂ)‖ ≲[b] 1 := by
  simpa only [Complex.norm_real, norm_neg] using per_bound h.cp.continuous h.pp hP t

lemma kickU_full (h : d.Good P) (hP : 0 < P) (b : Budget) (k t : Hy ℝ) :
    Quant b 1 Q (Complex.I • d.m0 (I := I) k t) (d.kickU k t) true := by
  simp only [kickU, lift_eq]
  refine ((h.quant_displacement b k).smul (h.prefactor_bd hP t)).congr ?_ ?_
  · filter_upwards with i
    funext z
    rw [Pi.smul_apply, Pi.smul_apply, Complex.coe_smul, smul_comm _ Complex.I]
    rfl
  · exact .of_forall (IsScalarTower.algebraMap_smul (R := ℝ) ℂ _ _)

lemma kickV_full (h : d.Good P) (hP : 0 < P) (b : Budget) (k t : Hy ℝ) :
    Quant b 0 Q (d.m1 (I := I) k t) (d.kickV k t) true := by
  simp only [kickV, lift_eq]
  refine ((h.quant_velocity b k).smul (h.prefactor_bd hP t)).congr ?_ ?_
  · filter_upwards with i
    funext z
    rw [Pi.smul_apply, Complex.coe_smul]
    rfl
  · exact .of_forall (IsScalarTower.algebraMap_smul (R := ℝ) ℂ _ _)

lemma kickU_quant (h : d.Good P) (hP : 0 < P) {k t : Hy ℝ} :
    Quant b 1 (98/100) (Complex.I • d.m0 (I := I) k t) (d.kickU k t) :=
  (h.kickU_full hP b k t).lite.gain _

lemma kickV_quant (h : d.Good P) (hP : 0 < P) {k t : Hy ℝ} :
    Quant b 0 (98/100) (d.m1 (I := I) k t) (d.kickV k t) :=
  (h.kickV_full hP b k t).lite.gain _

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp
