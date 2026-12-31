module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Bounded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Wave front set

Each cleanliness notion reduces to `PClean` (point criterion with halo test amplitudes):

* `HClean` iff point criterion throughout a neighborhood.
* `Clean` is `HClean` for a conventional distribution.
* `RF` iff weak and the point criterion holds throughout a neighborhood,
  for every representative (or just the late ones in the ultrasense).

Conic, open (except point), differential algebra. Also `RF.clean`. Also
`PClean.ray` for a weighted ray measure (plus a smooth term).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

open Ultra.Extensions
open scoped Ultra.Grow

namespace FastComplex

/- Optional instance shortcuts (as in `FastInstances`). -/

@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ ℂ :=
  NormedAlgebra.toNormedSpace ℂ

@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ ℂ :=
  NormedAlgebra.toNormedSpace ℂ

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ (E →L[ℝ] ℂ) :=
  inferInstance

scoped instance (priority := 1001) : IsScalarTower ℝ ℂ (E →L[ℝ] ℂ) :=
  inferInstance

end FastComplex

open scoped FastComplex

open Ultra Stab.Laser

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {s : Set E} {x : E}

/-! ## Rapid decay -/

abbrev Rapid (σ : Scale) (v : Hy F) := ‖v‖ ≺[σ.poly] 1

theorem huge_zero_iff {n : Hy ℝ} : Huge 0 n ↔ Near atTop n := by
  constructor
  · intro h; exact near_atTop.mpr fun y => (h y (.const _)).mono fun h => h.le
  · intro h x hx
    obtain ⟨a, ha⟩ := std_zero_iff.mp hx
    exact (ha.and (h.ev (eventually_gt_atTop a))).mono fun ⟨h, g⟩ => h.trans_lt g

theorem scale_top (σ : Scale) : Near atTop σ.K := huge_zero_iff.mp σ.huge

namespace Rapid
variable {σ : Scale} {v w : Hy F}

section
omit [NormedSpace ℝ F]

theorem of_bound {z : Hy ℝ} (hz : z ≺[σ.poly] 1) (h : ‖v‖ ≲[σ.poly] z) : Rapid σ v :=
  fun hn => hz (hn.trans h)

theorem of_le {z : Hy ℝ} (hz : z ≺[σ.poly] 1) (h : Ev (‖v‖ ≤ z)) : Rapid σ v :=
  of_bound hz (.of_le (.of_forall (norm_nonneg _)) h)

theorem of_eq (e : Ev (v = w)) (h : Rapid σ w) : Rapid σ v :=
  of_le h (e.mono fun e => (congrArg norm e).le)

theorem zero : Rapid σ (F := F) 0 := by simp only [Rapid, norm_zero]; ugrow []

theorem add (hv : Rapid σ v) (hw : Rapid σ w) : Rapid σ (v + w) := by
  unfold Rapid at hv hw
  exact of_le (by ugrow [hv, hw]) (.of_forall (norm_add_le _ _))

theorem neg (hv : Rapid σ v) : Rapid σ (-v) := by
  simpa only [Rapid, norm_neg] using hv

theorem smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 F] (hv : Rapid σ v) {c : Hy 𝕜}
    (hc : ‖c‖ ≲[σ.poly] 1) : Rapid σ (c • v) := by
  simp only [Rapid, norm_smul] at *
  ugrow [hv, hc]

theorem bound_pow (h : Rapid σ v) (k : ℕ) : ‖v‖ * σ.K ^ k ≲ 1 := by
  apply StrictBound.bound
  apply Budget.StrictBound.strict (b := σ.poly)
  unfold Rapid at h
  ugrow [h, σ.Kpow_poly k]

theorem of_pow (h : ∀ k : ℕ, ‖v‖ * σ.K ^ k ≲ 1) : Rapid σ v := by
  apply σ.negl_iff.mpr
  intro k
  obtain ⟨C, -, hc⟩ := h (k+1)
  filter_upwards [hc, σ.K_pos, σ.huge C (.const _)] with i h p g
  rw [abs_mul, abs_of_pos (pow_pos p _), abs_one, mul_one, pow_succ, ← mul_assoc] at h
  rw [abs_one, mul_comm, ← mul_lt_mul_iff_left₀ p, one_mul]
  exact lt_of_le_of_lt h g

theorem of_abs_pow (h : ∀ k : ℕ, ‖v‖ * |σ.K| ^ k ≲ 1) : Rapid σ v :=
  of_pow fun k => by
    simp_rw [← abs_pow] at h
    ugrow [h k]

theorem bound_inv (h : Rapid σ v) (k : ℕ) : ‖v‖ ≲[Budget.base] (σ.K ^ k)⁻¹ := by
  rw [Budget.bound_base]
  have p : Ev (0 < σ.K ^ k) := σ.K_pos.mono fun h => pow_pos h _
  ugrow [h.bound_pow k, p]

theorem of_inv (h : ∀ k : ℕ, ‖v‖ ≲[Budget.base] (σ.K ^ k)⁻¹) : Rapid σ v :=
  of_pow fun k => by ugrow [h k]

theorem mono {τ : Scale} (h : Rapid σ v) (g : τ.K ≲[σ.poly] 1) : Rapid τ v := by
  refine of_pow fun k => (Budget.StrictBound.strict (b := σ.poly) ?_).bound
  have gi : τ.K ^ k ≲[σ.poly] 1 := by
    induction k with
    | zero => simp only [pow_zero]; exact .rfl
    | succ k ih => simp only [pow_succ]; ugrow [g, ih]
  unfold Rapid at h
  ugrow [h, gi]

end

theorem clm (hv : Rapid σ v) (L : F →L[ℝ] G) : Rapid σ (L v) := by
  unfold Rapid at hv
  exact of_le (by ugrow [hv]) (.of_forall (L.le_opNorm _))

theorem of_re_im {v : Hy ℂ} (hr : Rapid σ v.re) (hi : Rapid σ v.im) : Rapid σ v :=
  of_eq (.of_forall (Complex.re_add_im v).symm)
    ((hr.clm Complex.ofRealCLM).add (hi.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I)))

end Rapid

/-! ## Modulation -/

section
variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def modu (k : ℝ) (ψ : E → ℝ) (a : E → F) (y : E) : F :=
  wave k (ψ y) • a y

theorem wave_add (k a b : ℝ) : wave k (a+b) = wave k a * wave k b := by
  rw [wave, Complex.ofReal_add, mul_add, Complex.exp_add]; rfl

theorem wave_mul (k a b : ℝ) : wave k (a*b) = wave (k*a) b := by
  rw [wave, wave, Complex.ofReal_mul, Complex.ofReal_mul, ← mul_assoc _ (a : ℂ), mul_assoc _ (k : ℂ)]

open scoped ComplexConjugate in
theorem wave_neg (k a : ℝ) : wave k (-a) = conj (wave k a) := by
  rw [wave, wave, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul, neg_mul]

theorem norm_wave (k a : ℝ) : ‖wave k a‖ = 1 := by
  simp only [wave, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    zero_mul, mul_zero, sub_zero, Real.exp_zero]

theorem osc_wave (k a : ℝ) : osc (k * a) = wave k (-a) := by
  rw [osc, wave, Complex.ofReal_mul, Complex.ofReal_neg, mul_neg, mul_assoc, neg_mul, mul_comm]

variable {ψ : E → ℝ} {a : E → F}

theorem wave_cd (k : ℝ) (h : ContDiffAt ℝ ∞ ψ x) :
    ContDiffAt ℝ ∞ (fun y => wave k (ψ y)) x :=
  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x h)).cexp

theorem wave_sm (k : ℝ) (h : Sm ψ x) : Sm (fun y => wave k (ψ y)) x :=
  h.mono fun _ => wave_cd k

theorem Test.modulate (ha : Test a s) (k : ℝ) (h : ∀ y ∈ s, Sm ψ y) :
    Test (modu k ψ a) s :=
  ha.of_map (fun x e => by rw [modu, e, smul_zero])
    fun y hy => (wave_cd k (h y hy).cd).smul ha.cd.contDiffAt

theorem Test.plane (ha : Test a s) (k : ℝ) (ξ : E →L[ℝ] ℝ) :
    Test (modu k ξ a) s :=
  ha.modulate k fun _ _ => Eventually.of_forall fun _ => ξ.contDiff.contDiffAt

theorem fderiv_wave (k : ℝ) (h : DifferentiableAt ℝ ψ x) (v : E) :
    fderiv ℝ (fun y => wave k (ψ y)) x v =
      wave k (ψ x) * (Complex.I * k * fderiv ℝ ψ x v) := by
  rw [show fderiv ℝ (fun y => wave k (ψ y)) x = _ from
    (((Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).const_mul
      (Complex.I * k)).cexp).fderiv]
  rfl

theorem fderiv_modu (k : ℝ) (h : Sm ψ x) (ha : DifferentiableAt ℝ a x) (v : E) :
    fderiv ℝ (modu k ψ a) x v = wave k (ψ x) • fderiv ℝ a x v +
      (Complex.I * k * fderiv ℝ ψ x v) • modu k ψ a x := by
  unfold modu
  rw [fderiv_fun_smul ((wave_sm k h).cd.differentiableAt (by simp)) ha,
    add_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_wave k (h.cd.differentiableAt (by simp)),
    mul_comm (wave ..), mul_smul]
  rfl

end

theorem CNear.clm_apply {f : Hy (E → F)} {f₀ : E → F}
    {g : Hy (E → F →L[ℝ] G)} {g₀ : E → F →L[ℝ] G}
    (hg : CNear g g₀ x) (hf : CNear f f₀ x) :
    CNear (fun y => g y (f y)) (fun y => g₀ y (f₀ y)) x :=
  (Sm.cnear (f₀ := fun y : (F →L[ℝ] G) × F => y.1 y.2)
    (.of_forall fun _ => (contDiff_fst.clm_apply contDiff_snd).contDiffAt)).comp (hg.prodMk hf)

theorem cnear_id : CNear (fun y => y) (fun y => y) x :=
  Sm.cnear (.of_forall fun _ => contDiffAt_id)

theorem cnear_clm {L : Hy (E →L[ℝ] F)} {L₀} (h : Near (𝓝 L₀) L) :
    CNear L L₀ x :=
  (CNear.const h).clm_apply cnear_id

theorem bound_near_ne {a : ℝ} {z : Hy ℝ} (h : Near (𝓝 a) z) (ha : a ≠ 0) : 1 ≲ z :=
  not_not.mp fun hn => ha (tendsto_nhds_unique h.tendsto (near_zero_iff.mpr hn))

variable [MeasureSpace E]

section NSP
variable [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {ψ : Hy (E → ℝ)} {ψ₀ : E → ℝ} {a : Hy (E → F)}

theorem rapid_nonstationary (σ : Scale) (hc : IsCompact s)
    (hs : Ev (Function.support a ⊆ s))
    (h : ∀ x ∈ s, (∃ y : Hy E, Near (𝓝 x) y ∧ Ev (y ∈ tsupport a)) →
      CNear ψ ψ₀ x ∧ fderiv ℝ ψ₀ x ≠ 0 ∧ CB .base a x 1) :
    Rapid σ (∫ x, wave σ.K (ψ x) • a x) := by
  refine .of_abs_pow fun k => Budget.bound_base.mp
    (nonstationary volume (φ := ψ) σ.K k hc hs fun y hy => ?_)
  have hy' : Ev (y ∈ s) := by
    filter_upwards [hy, hs] with _ hy hs using closure_minimal hs hc.isClosed hy
  obtain ⟨x, hx, hxy⟩ := hc.exists_near hy'
  obtain ⟨hp, hn, ha⟩ := h x hx ⟨y, hxy, hy⟩
  exact ⟨hp.cb.jet hxy, Budget.bound_base.mpr
    (bound_near_ne (hp.fderiv.near hxy).norm (norm_ne_zero_iff.mpr hn)), ha.jet hxy⟩

theorem HaloTest.nonstationary (ha : HaloTest a x) (σ : Scale)
    (hp : CNear ψ ψ₀ x) (hn : _root_.fderiv ℝ ψ₀ x ≠ 0) :
    Rapid σ (∫ x, wave σ.K (ψ x) • a x) := by
  obtain ⟨s, hc, -, g⟩ := (ha.btest univ_mem).compact
  refine rapid_nonstationary (ψ₀ := ψ₀) σ hc g.supp ?_
  rintro z - ⟨y, hy, h⟩
  have e := tendsto_nhds_unique hy.tendsto (ha.near_of_mem h).tendsto
  exact e.symm ▸ ⟨hp, hn, ha.cb _⟩

end NSP

/-! ## From halo tests to bounded tests -/

variable [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {u v w : Hy (Sq (E → F))} {a : Hy (E → F →L[ℝ] ℂ)}
  {ξ : E →L[ℝ] ℝ} {η : Hy (E →L[ℝ] ℝ)} {σ : Scale}

theorem pair_modu_smul {u : Sq (E → F)} {ψ : E → ℝ} (k : ℝ)
    (hu : ∀ y ∈ s, Weak u y) (hp : ∀ y ∈ s, Sm ψ y)
    {a : E → F →L[ℝ] ℂ} (ha : Test a s) (c : ℝ) :
    pair u (modu k ψ (c • a)) = c • pair u (modu k ψ a) := by
  rw [← pair_smul hu (ha.modulate k hp)]
  exact congrArg _ (funext fun y => smul_comm (wave k (ψ y)) c (a y))

variable {ψ : Hy (E → ℝ)}

/-- Halo vanishing implies a local, finite-order estimate with a fixed power gain.
Here we test just one scale and one phase; this generality helps for proving decay
uniformly on a *given* compact where each point passes the halo criterion. -/
theorem testBound_rapid (hu : HWeak u x) (hp : HSm ψ x) (n : ℕ)
    (h : ∀ a : Hy (E → F →L[ℝ] ℂ), HaloTest a x → Rapid σ (pair u (modu σ.K ψ a))) :
    ∃ s ∈ 𝓝 x, ∃ k, ∃ C : Hy ℝ, C ≲[Budget.base] (σ.K ^ n)⁻¹ ∧
      Ev (TestBound (G := ℂ) (fun a => pair u (modu σ.K ψ a)) s k C) := by
  obtain ⟨s, hs, g⟩ := hu
  obtain ⟨t, ht, g'⟩ := hp
  refine testBound_of_near .base (inter_mem hs ht) ?_ fun a p q => (h a ⟨p, q⟩).bound_inv n
  filter_upwards [g, g'] with _ g g'
  exact fun _ ha => pair_modu_smul _ (fun y hy => g y hy.1) (fun y hy => g' y hy.2) ha

theorem rapid_btest (ha : BTest a s) (hu : ∀ x ∈ s, HWeak u x) (hp : ∀ x ∈ s, HSm ψ x)
    (h : ∀ x ∈ s, ∀ a : Hy (E → F →L[ℝ] ℂ), HaloTest a x → Rapid σ (pair u (modu σ.K ψ a))) :
    Rapid σ (pair u (modu σ.K ψ a)) := by
  obtain ⟨t, hc, st, ha⟩ := ha.compact
  have eu := HWeak.compact hc fun x hx => hu x (st hx)
  have ep := HSm.compact hc fun x hx => hp x (st hx)
  -- Now the local estimates patch over t by partition of unity.
  refine .of_inv fun n => ?_
  refine (testBound_compact hc DCountable.base ?_ ?_
    (fun x hx => testBound_rapid (hu x (st hx)) (hp x (st hx)) n (h x (st hx)))).elim
    fun _ ⟨_, g, g'⟩ => (Budget.bound_base.mpr (ha.bound_of_testBound g')).trans g
  · filter_upwards [eu, ep] with _ eu ep
    intro a b ha hb
    rw [← pair_add eu (ha.modulate _ ep) (hb.modulate _ ep)]
    exact congrArg _ (funext fun y => smul_add (wave σ.K (ψ y)) (a y) (b y))
  · filter_upwards [eu, ep] with _ eu ep
    exact fun _ ha => pair_modu_smul _ eu ep ha

/-! ## Point criterion -/

section
omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem PClean.modulated (h : PClean u x ξ) (σ : Scale) (he : Near (𝓝 ξ) η)
    (ha : HaloTest a x) : Rapid σ (pair u (modu σ.K η a)) :=
  h.rapid σ he ha

theorem PClean.of_modulated (hu : DB .base u x 1) (hn : ξ ≠ 0)
    (h : ∀ (σ : Scale) (η : Hy (E →L[ℝ] ℝ)), Near (𝓝 ξ) η →
      ∀ a : Hy (E → F →L[ℝ] ℂ), HaloTest a x → Rapid σ (pair u (modu σ.K η a))) :
    PClean u x ξ :=
  ⟨hu, hn, h⟩
end

theorem PClean.btest (h : ∀ x ∈ s, PClean u x ξ) (σ : Scale) (he : Near (𝓝 ξ) η)
    (ha : BTest a s) : Rapid σ (pair u (modu σ.K η a)) :=
  rapid_btest ha (fun x hx => (h x hx).db.hweak) (fun _ _ => (cnear_clm he).hsm)
    fun x hx _ => (h x hx).modulated σ he

theorem CB.pclean {f : Hy (E → F)} (h : CB .base f x 1) (hn : ξ ≠ 0) : PClean f x ξ := by
  refine .of_modulated h.db hn fun σ η he a ha => ?_
  have ht := ha.bilinear (ContinuousLinearMap.id ℝ (F →L[ℝ] ℂ)) h
  simp_rw [pair_const]
  exact ht.nonstationary σ (cnear_clm he) (by rw [ξ.fderiv]; exact hn)

theorem HSame.pclean (h : HSame x u v) (hv : PClean v x ξ) : PClean u x ξ := by
  refine .of_modulated (h.db hv.db) hv.ne fun σ η he a ha =>
    .of_eq ?_ (hv.modulated σ he ha)
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, hv⟩ := hv.db.hweak
  filter_upwards [h, hv, ha.support _ (inter_mem hs ht)] with _ h g ha
  exact pair_congr (fun x hx => h x hx.1) (fun x hx => g x hx.2) (ha.plane _ η)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem HaloTest.post {a : Hy (E → F →L[ℝ] G)} (ha : HaloTest a x) (L : G →L[ℝ] H) :
    HaloTest (fun y => L.comp (a y)) x :=
  ha.clm (ContinuousLinearMap.compL _ _ _ _ L)

open scoped ComplexConjugate in
theorem PClean.reverse (h : PClean u x ξ) : PClean u x (-ξ) := by
  refine .of_modulated h.db (neg_ne_zero.mpr h.ne) fun σ η he a ha => ?_
  let L := Complex.conjCLE.toContinuousLinearMap
  have he' : Near (𝓝 ξ) (-η) := by simpa only [neg_neg] using he.neg
  refine .of_eq ?_ ((h.modulated σ he' (ha.post L)).clm L)
  obtain ⟨s, hs, g⟩ := h.db.hweak
  filter_upwards [g, (ha.post L).support s hs] with _ g ht
  rw [← pair_post g (ht.plane _ (-η))]
  refine congrArg _ (funext fun y => ContinuousLinearMap.ext fun z => ?_)
  change wave σ.K (η y) * a y z = conj (wave σ.K (-η y) * conj (a y z))
  rw [wave_neg, map_mul, starRingEnd_self_apply, starRingEnd_self_apply]

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem PClean.scale_pos (h : PClean u x ξ) {r : ℝ} (hr : 0 < r) :
    PClean u x (r • ξ) := by
  refine .of_modulated h.db (smul_ne_zero hr.ne' h.ne) fun σ η he a ha => ?_
  have he' : Near (𝓝 ξ) (r⁻¹ • η) := by
    simpa only [inv_smul_smul₀ hr.ne'] using (Near.const r⁻¹).smul he
  let τ : Scale := ⟨σ.K * r, huge_zero_iff.mpr ((scale_top σ).tendsto.atTop_mul_const hr)⟩
  have e : Ev (σ.K = τ.K * r⁻¹) := .of_forall (mul_inv_cancel_right₀ hr.ne' σ.K).symm
  refine .of_eq ?_ ((h.modulated τ he' ha).mono (by ugrow [τ.K_poly, e]))
  exact e.mono fun e => congrArg _ (funext fun y => by
    change wave _ _ • _ = wave τ.K (r⁻¹ * η y) • _
    rw [wave_mul, e])

theorem PClean.scale (h : PClean u x ξ) {r : ℝ} (hr : r ≠ 0) :
    PClean u x (r • ξ) := by
  rcases hr.lt_or_gt with hr|hr
  · simpa only [neg_smul, neg_neg] using (h.scale_pos (neg_pos.mpr hr)).reverse
  exact h.scale_pos hr

namespace PClean

theorem zero (hn : ξ ≠ 0) : PClean (F := F) 0 x ξ :=
  CB.zero.pclean hn

theorem add (h : PClean u x ξ) (g : PClean v x ξ) : PClean (u + v) x ξ := by
  refine .of_modulated (h.db.add g.db) h.ne fun σ η he a ha =>
    .of_eq ?_ ((h.modulated σ he ha).add (g.modulated σ he ha))
  obtain ⟨s, hs, h⟩ := h.db.hweak
  obtain ⟨t, ht, g⟩ := g.db.hweak
  filter_upwards [h, g, ha.support _ (inter_mem hs ht)] with _ h g ha
  exact add_pair (fun x hx => h x hx.1) (fun x hx => g x hx.2) (ha.plane _ η)

theorem clm_apply {L : Hy (E → F →L[ℝ] G)} (h : PClean u x ξ) (hL : CB .base L x 1) :
    PClean (fun y => L y (u y)) x ξ := by
  refine .of_modulated ((h.db.clm_apply hL).one_mul) h.ne
    fun σ η he a ha => Rapid.of_eq ?_ (h.modulated σ he (ha.clm_comp hL))
  refine .of_forall ((clm_apply_pair u L (modu σ.K η a)).trans ?_)
  exact congrArg (pair u) (funext fun y => ContinuousLinearMap.ext fun _ => rfl)

theorem clm (h : PClean u x ξ) (L : F →L[ℝ] G) : PClean (fun y => L (u y)) x ξ :=
  h.clm_apply (.const (.const _))

theorem bilinear {g : Hy (E → G)} (h : PClean u x ξ)
    (L : G →L[ℝ] F →L[ℝ] H) (hg : CB .base g x 1) :
    PClean (fun y => L (g y) (u y)) x ξ :=
  h.clm_apply (hg.clm L)

theorem smul {g : Hy (E → ℝ)} (h : PClean u x ξ) (hg : CB .base g x 1) :
    PClean (fun y => g y • u y) x ξ :=
  h.bilinear (.lsmul ℝ ℝ) hg

theorem neg (h : PClean u x ξ) : PClean (-u) x ξ :=
  h.clm (-.id ℝ F)

theorem sub (h : PClean u x ξ) (g : PClean v x ξ) : PClean (u - v) x ξ := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {ι : Type} {s : Finset ι} {f : Hy (Sq (ι → E → F))}
    (hn : ξ ≠ 0) (hf : ∀ i ∈ s, PClean (f i) x ξ) :
    PClean (fun y => ∑ i ∈ s, f i y) x ξ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact PClean.zero hn
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih (fun _ h => hf _ (Finset.mem_insert_of_mem h)))

theorem prodMk {v : Hy (Sq (E → G))} (h : PClean u x ξ) (g : PClean v x ξ) :
    PClean (fun y => (u y, v y)) x ξ := by
  simpa only [Pi.add_def, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, zero_add, add_zero] using
    (h.clm (.inl _ _ G)).add (g.clm (.inr _ F _))

theorem pi {ι : Type} [Fintype ι] {u : Hy (Sq (E → ι → F))}
    (hn : ξ ≠ 0) (h : ∀ i, PClean (fun y => u y i) x ξ) : PClean u x ξ := by
  classical
  have g : PClean (fun y => ∑ i, Pi.single i (u y i)) x ξ :=
    PClean.sum hn fun i _ => (h i).clm (.single _ (fun _ => F) i)
  simpa only [Finset.univ_sum_single] using g

theorem of_apply [FiniteDimensional ℝ G] {u : Hy (Sq (E → G →L[ℝ] F))}
    (h : ∀ y, PClean (fun z => u z y) x ξ) : PClean u x ξ := by
  obtain ⟨n, e, C, g⟩ := clm_frame G F
  have hw : PClean (fun z => ∑ i, C i (u z (e i))) x ξ :=
    PClean.sum (f := fun i z => C i (u z (e i))) (h 0).ne (fun i _ => (h (e i)).clm (C i))
  simpa only [g] using hw

theorem of_dual [FiniteDimensional ℝ F]
    (h : ∀ l : F →L[ℝ] ℝ, PClean (fun z => l (u z)) x ξ) :
    PClean u x ξ := by
  obtain ⟨n, e, l, g⟩ := exists_frame F
  have hw : PClean (fun z => ∑ i, l i (u z) • e i) x ξ :=
    PClean.sum (f := fun i z => l i (u z) • e i) (h 0).ne
      fun i _ => (h (l i)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))
  simpa only [g] using hw

end PClean

theorem pair_plane_fderiv {u : Sq (E → F)} (hu : ∀ y ∈ s, Weak u y)
    {a : E → F →L[ℝ] ℂ} (ha : Test a s) (v : E) (k : ℝ) (ξ : E →L[ℝ] ℝ) :
    pair (fun y => fderiv ℝ u y v) (modu k ξ a) =
      -(pair u (modu k ξ (fun y => fderiv ℝ a y v)) +
        (Complex.I * k * ξ v) • pair u (modu k ξ a)) := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ (Complex.I * k * ξ v)
  change _ = -(_ + L _)
  have hd : Test (fun y => fderiv ℝ a y v) s := ha.fderiv.clm (.apply ℝ _ v)
  rw [← pair_post hu (ha.plane k ξ) L,
    ← pair_add hu (hd.plane k ξ) ((ha.plane k ξ).post L),
    fderiv_apply_pair hu (ha.plane k ξ)]
  refine congrArg Neg.neg (congrArg (pair u) (funext fun y => ?_))
  have sm : Sm ξ y := .of_forall fun _ => ξ.contDiff.contDiffAt
  rw [fderiv_modu k sm (ha.cd.differentiable (by simp) y), ξ.fderiv]
  exact ContinuousLinearMap.ext fun _ => rfl

theorem PClean.fderiv_apply (h : PClean u x ξ) (v : E) :
    PClean (fun y => fderiv ℝ u y v) x ξ := by
  refine .of_modulated (h.db.fderiv_apply v) h.ne fun σ η he a ha => ?_
  have hd : HaloTest (fun y => fderiv ℝ a y v) x := ha.fderiv.clm (.apply ℝ _ v)
  have hc : ‖Complex.I * σ.K * η v‖ ≲[σ.poly] 1 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ugrow [σ.K_poly, bound_near (he.clm_apply (.const v))]
  refine .of_eq ?_ ((h.modulated σ he hd).add ((h.modulated σ he ha).smul hc)).neg
  obtain ⟨s, hs, g⟩ := h.db.hweak
  filter_upwards [g, ha.support s hs] with _ g ha using pair_plane_fderiv g ha v σ.K η

theorem PClean.fderiv (h : PClean u x ξ) : PClean (fderiv ℝ u) x ξ :=
  .of_apply h.fderiv_apply

/-! ## Neighborhood cleanliness -/

variable {t : Set (E →L[ℝ] ℝ)}

theorem Decay.pclean (h : Decay (pair u) s t) (hs : s ∈ 𝓝 x) (ht : t ∈ 𝓝 ξ)
    (hu : DB .base u x 1) (hn : ξ ≠ 0) : PClean u x ξ := by
  have hm : PClean u x (-ξ) := by
    refine .of_modulated hu (neg_ne_zero.mpr hn) fun σ η he a ha => .of_pow fun k => ?_
    have hg : Near (𝓝 ξ) (-η) := by simpa only [neg_neg] using he.neg
    have g := h (ha.btest hs) (scale_top σ) (hg.mem ht) k
    simp only [osc_wave, neg_apply, neg_neg] at g
    exact g
  simpa only [neg_neg] using hm.reverse

theorem decay_of_pclean (hc : IsCompact t) (h : ∀ x ∈ s, ∀ ξ ∈ t, PClean u x ξ) :
    Decay (pair u) s t := by
  intro a ha n hn η he k
  obtain ⟨ξ, hx, hg⟩ := hc.exists_near he
  simp only [osc_wave]
  exact (PClean.btest (fun y hy => (h y hy ξ hx).reverse)
    ⟨n, huge_zero_iff.mpr hn⟩ hg.neg ha).bound_pow k

theorem HClean.pclean (h : HClean u x ξ) : PClean u x ξ := by
  obtain ⟨_, hs, _, ht, g⟩ := h.localDecay
  exact g.pclean hs ht h.db h.ne

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem HClean.eventually (h : HClean u x ξ) : ∀ᶠ p in 𝓝 (x, ξ), HClean u p.1 p.2 := by
  obtain ⟨s, hs, t, ht, g⟩ := h.localDecay
  filter_upwards [(h.db.eventually.and (eventually_eventually_nhds.mpr hs)).prod_nhds
      ((eventually_ne_nhds h.ne).and (eventually_eventually_nhds.mpr ht))]
    with p ⟨⟨hu, hs⟩, hn, ht⟩
  exact ⟨hu, hn, s, hs, t, ht, g⟩

theorem HClean.localPC (h : HClean u x ξ) : ∀ᶠ p in 𝓝 (x, ξ), PClean u p.1 p.2 :=
  h.eventually.mono fun _ hp => hp.pclean

theorem HClean.of_pclean (h : ∀ᶠ p in 𝓝 (x, ξ), PClean u p.1 p.2) :
    HClean u x ξ := by
  obtain ⟨s, hs, t, ht, g⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨t', ⟨ht', hc⟩, sub⟩ := (compact_basis_nhds ξ).mem_iff.mp ht
  exact ⟨h.self_of_nhds.db, h.self_of_nhds.ne, s, hs, t', ht',
    decay_of_pclean hc fun y hy η he => @g (y, η) ⟨hy, sub he⟩⟩

theorem hclean_iff : HClean u x ξ ↔ ∀ᶠ p in 𝓝 (x, ξ), PClean u p.1 p.2 :=
  ⟨HClean.localPC, HClean.of_pclean⟩

/-! ## Sampling and representative cleanliness -/

section
variable {u : Sq (E → F)}

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem RF.eventually (h : RF u x ξ) : ∀ᶠ p in 𝓝 (x, ξ), RF u p.1 p.2 := by
  obtain ⟨s, hs, t, ht, g⟩ := h.localDecay
  filter_upwards [(h.weak.eventually.and (eventually_eventually_nhds.mpr hs)).prod_nhds
      ((eventually_ne_nhds h.ne).and (eventually_eventually_nhds.mpr ht))]
    with p ⟨⟨hu, hs⟩, hn, ht⟩
  exact ⟨hu, hn, s, hs, t, ht, g⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem decay_eval_iff (i : Hy RIdx) :
    Decay (eval (sample u i)) s t ↔ Decay (pair (sample u i)) s t := by
  simp only [Decay, pair_const]

variable [FiniteDimensional ℝ F]

/-- Clean reps means that even varying the index in the ultra sense,
we have cleanliness. -/
theorem RF.sample_pclean (h : RF u x ξ) (i : Hy RIdx) : PClean (sample u i) x ξ := by
  obtain ⟨_, hs, _, ht, g⟩ := h.localDecay
  exact ((decay_eval_iff i).mp (g i)).pclean hs ht (h.weak.sample_db i) h.ne

theorem RF.localPC (h : RF u x ξ) :
    ∀ᶠ p in 𝓝 (x, ξ), ∀ i : Hy RIdx, PClean (sample u i) p.1 p.2 :=
  h.eventually.mono fun _ => RF.sample_pclean

theorem RF.sample_hclean (h : RF u x ξ) (i : Hy RIdx) : HClean (sample u i) x ξ :=
  .of_pclean <| h.localPC.mono fun _ hp => hp i

omit [FiniteDimensional ℝ F] in
theorem RF.of_samples (hu : Weak u x)
    (h : ∀ᶠ p in 𝓝 (x, ξ), ∀ i : Hy RIdx, PClean (sample u i) p.1 p.2) :
    RF u x ξ := by
  obtain ⟨s, hs, t, ht, g⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨t', ⟨ht', hc⟩, sub⟩ := (compact_basis_nhds ξ).mem_iff.mp ht
  exact ⟨hu, (h.self_of_nhds default).ne, s, hs, t', ht', fun i =>
    (decay_eval_iff i).mpr (decay_of_pclean hc fun y hy η he => @g (y, η) ⟨hy, sub he⟩ i)⟩

theorem rf_iff : RF u x ξ ↔ Weak u x ∧
    ∀ᶠ p in 𝓝 (x, ξ), ∀ i : Hy RIdx, PClean (sample u i) p.1 p.2 :=
  ⟨fun h => ⟨h.weak, h.localPC⟩, fun h => RF.of_samples h.1 h.2⟩

theorem tail_dichotomy (i : Hy RIdx) : Near tail i ∨ ∃ j : RIdx, Ev (i = j) := by
  by_cases h : Near atTop (fun [UIdx] => @RIdx.index i)
  · exact .inl (h.map (f := RIdx.mk) tendsto_map)
  · obtain ⟨n, hn⟩ := not_forall.mp (mt near_atTop.mpr h)
    have hu : Ev (@RIdx.index i ∈ Iio n) := (ev_not.mpr hn).mono fun h => lt_of_not_ge h
    obtain ⟨j, -, g⟩ := (finite_Iio n).isCompact.exists_near hu
    exact .inr ⟨⟨j⟩, (g.mem ((isOpen_discrete {j}).mem_nhds rfl)).mono fun h =>
      congrArg RIdx.mk h⟩

omit [FiniteDimensional ℝ F] in
/-- It suffices to test late representatives. -/
theorem RF.of_late (hu : Weak u x)
    (h : ∀ᶠ p in 𝓝 (x, ξ), ∀ i : Hy RIdx, Near tail i → PClean (sample u i) p.1 p.2) :
    RF u x ξ := by
  apply RF.of_samples hu
  filter_upwards [h, continuousAt_fst.eventually hu.reps.eventually] with p hp hr
  intro i
  rcases tail_dichotomy i with hi | ⟨j, g⟩
  · exact hp i hi
  obtain ⟨z, hz⟩ := exists_near tail
  have hj : Sm (sample u j) p.1 := @Reps.sm _ _ _ _ _ _ _ _ hr j
  exact ((hj.cb.congr (fun y _ => g.mono fun e => congrArg (fun i => sample u i y) e)).pclean
    (hp z hz).ne)

end

theorem PClean.of_samples (hu : HWeak u x)
    (h : ∀ i : Hy RIdx, Near tail i → PClean (sample u i) x ξ) :
    PClean u x ξ := by
  obtain ⟨z, hz⟩ := exists_near tail
  refine .of_modulated (.of_samples .base hu fun i hi => (h i hi).db) (h z hz).ne
    fun σ η he a ha => ?_
  -- Late enough representatives match even the oscillatory pairing.
  obtain ⟨i, hi, g⟩ := exists_sample_pair (ha.ev_test.mono fun h => h.plane σ.K η) (hu.on ha)
  have hr := (h i hi).modulated σ he ha
  simp_rw [pair_const] at hr
  exact .of_bound hr (σ.poly.of_bound g)

theorem HClean.of_samples (hu : HWeak u x)
    (h : ∀ᶠ p in 𝓝 (x, ξ), ∀ i : Hy RIdx, Near tail i → PClean (sample u i) p.1 p.2) :
    HClean u x ξ :=
  .of_pclean <| ((continuousAt_fst.eventually hu.eventually).and h).mono
    fun _ hp => .of_samples hp.1 hp.2

theorem RF.clean [FiniteDimensional ℝ F] {u : Sq (E → F)} (h : RF u x ξ) : Clean u x ξ :=
  HClean.of_samples h.weak.hweak (h.localPC.mono fun _ hp i _ => hp i)

/-! ## Algebra -/

theorem CB.hclean {f : Hy (E → F)} (h : CB .base f x 1) (hn : ξ ≠ 0) : HClean f x ξ :=
  .of_pclean <| (h.eventually.prod_nhds (eventually_ne_nhds hn)).mono fun _ hp => hp.1.pclean hp.2

theorem HSame.hclean (h : HSame x u v) (hv : HClean v x ξ) : HClean u x ξ :=
  .of_pclean <| ((continuousAt_fst.eventually h.eventually).and hv.localPC).mono
    fun _ hp => hp.1.pclean hp.2

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace E] [NormedSpace ℝ E] in
theorem lift_scale {ξ : F} {P : E → F → Prop}
    (h : ∀ᶠ p in 𝓝 (x, ξ), P p.1 p.2) {r : ℝ} (hr : r ≠ 0)
    (s : ∀ y η, P y η → P y (r • η)) :
    ∀ᶠ p in 𝓝 (x, r • ξ), P p.1 p.2 := by
  have ht : Tendsto (fun p => (p.1, r⁻¹ • p.2)) (𝓝 (x, r • ξ)) (𝓝 (x, ξ)) := by
    have g := (continuousAt_fst (p := (x, r • ξ))).prodMk_nhds
      (continuousAt_snd.const_smul r⁻¹)
    simpa only [Pi.smul_apply, inv_smul_smul₀ hr] using g
  exact (ht.eventually h).mono fun _ hp => by simpa only [smul_inv_smul₀ hr] using s _ _ hp

namespace HClean

theorem scale (h : HClean u x ξ) {r : ℝ} (hr : r ≠ 0) : HClean u x (r • ξ) := by
  exact .of_pclean (lift_scale h.localPC hr fun _ _ hp => hp.scale hr)

theorem zero (hn : ξ ≠ 0) : HClean (F := F) 0 x ξ :=
  CB.zero.hclean hn

theorem add (h : HClean u x ξ) (g : HClean v x ξ) : HClean (u + v) x ξ :=
  .of_pclean <| (h.localPC.and g.localPC).mono fun _ hp => hp.1.add hp.2

theorem clm_apply {L : Hy (E → F →L[ℝ] G)} (h : HClean u x ξ) (hL : CB .base L x 1) :
    HClean (fun y => L y (u y)) x ξ :=
  .of_pclean <| (h.localPC.and (continuousAt_fst.eventually hL.eventually)).mono
    fun _ hp => hp.1.clm_apply hp.2

theorem clm (h : HClean u x ξ) (L : F →L[ℝ] G) : HClean (fun y => L (u y)) x ξ :=
  h.clm_apply (.const (.const _))

theorem bilinear {g : Hy (E → G)} (h : HClean u x ξ)
    (L : G →L[ℝ] F →L[ℝ] H) (hg : CB .base g x 1) :
    HClean (fun y => L (g y) (u y)) x ξ :=
  h.clm_apply (hg.clm L)

theorem smul {g : Hy (E → ℝ)} (h : HClean u x ξ) (hg : CB .base g x 1) :
    HClean (fun y => g y • u y) x ξ :=
  h.bilinear (.lsmul ℝ ℝ) hg

theorem neg (h : HClean u x ξ) : HClean (-u) x ξ :=
  h.clm (-.id ℝ F)

theorem sub (h : HClean u x ξ) (g : HClean v x ξ) : HClean (u - v) x ξ :=
  .of_pclean <| (h.localPC.and g.localPC).mono fun _ hp => hp.1.sub hp.2

theorem sum {ι : Type} {s : Finset ι} {f : Hy (Sq (ι → E → F))}
    (hn : ξ ≠ 0) (hf : ∀ i ∈ s, HClean (f i) x ξ) :
    HClean (fun y => ∑ i ∈ s, f i y) x ξ :=
  .of_pclean <| ((zero (F := F) hn).localPC.and
    ((eventually_all_finset s).mpr fun i hi => (hf i hi).localPC)).mono
      fun _ hp => PClean.sum hp.1.ne hp.2

theorem prodMk {v : Hy (Sq (E → G))} (h : HClean u x ξ) (g : HClean v x ξ) :
    HClean (fun y => (u y, v y)) x ξ :=
  .of_pclean <| (h.localPC.and g.localPC).mono fun _ hp => hp.1.prodMk hp.2

theorem pi {ι : Type} [Fintype ι] {u : Hy (Sq (E → ι → F))}
    (hn : ξ ≠ 0) (h : ∀ i, HClean (fun y => u y i) x ξ) : HClean u x ξ :=
  .of_pclean <| ((zero (F := F) hn).localPC.and
    (eventually_all.mpr fun i => (h i).localPC)).mono fun _ hp => PClean.pi hp.1.ne hp.2

theorem of_apply [FiniteDimensional ℝ G] {u : Hy (Sq (E → G →L[ℝ] F))}
    (h : ∀ y, HClean (fun z => u z y) x ξ) : HClean u x ξ := by
  obtain ⟨n, e, C, g⟩ := clm_frame G F
  have hw : HClean (fun z => ∑ i, C i (u z (e i))) x ξ :=
    HClean.sum (f := fun i z => C i (u z (e i))) (h 0).ne (fun i _ => (h (e i)).clm (C i))
  simpa only [g] using hw

theorem of_dual [FiniteDimensional ℝ F]
    (h : ∀ l : F →L[ℝ] ℝ, HClean (fun z => l (u z)) x ξ) :
    HClean u x ξ := by
  obtain ⟨n, e, l, g⟩ := exists_frame F
  have hw : HClean (fun z => ∑ i, l i (u z) • e i) x ξ :=
    HClean.sum (f := fun i z => l i (u z) • e i) (h 0).ne
      fun i _ => (h (l i)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))
  simpa only [g] using hw

theorem fderiv_apply (h : HClean u x ξ) (v : E) :
    HClean (fun y => fderiv ℝ u y v) x ξ :=
  .of_pclean <| h.localPC.mono fun _ hp => hp.fderiv_apply v

theorem fderiv (h : HClean u x ξ) : HClean (fderiv ℝ u) x ξ :=
  .of_apply h.fderiv_apply

theorem reverse (h : HClean u x ξ) : HClean u x (-ξ) := by
  simpa only [neg_one_smul] using h.scale (neg_ne_zero.mpr one_ne_zero)

end HClean

section
variable {u v : Sq (E → F)}

theorem Sm.clean {f : E → F} (h : Sm f x) (hn : ξ ≠ 0) : Clean f x ξ :=
  h.cb.hclean hn

theorem Same.clean (h : u =ᵈ[x] v) (hv : Clean v x ξ) : Clean u x ξ :=
  h.hsame.hclean hv

theorem Smooth.clean (h : Smooth u x) (hn : ξ ≠ 0) : Clean u x ξ :=
  let ⟨_, g, e⟩ := h; e.clean (g.clean hn)

namespace Clean

section
omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem hclean (h : Clean u x ξ) : HClean u x ξ := h

theorem weak (h : Clean u x ξ) : Weak u x :=
  ev_const.mp (h.hclean.db.hweak.ev (.const _))

theorem ne (h : Clean u x ξ) : ξ ≠ 0 := h.hclean.ne

theorem eventually (h : Clean u x ξ) : ∀ᶠ p in 𝓝 (x, ξ), Clean u p.1 p.2 :=
  h.hclean.eventually
end

theorem scale (h : Clean u x ξ) {r : ℝ} (hr : r ≠ 0) : Clean u x (r • ξ) :=
  h.hclean.scale hr

theorem zero (hn : ξ ≠ 0) : Clean (F := F) 0 x ξ :=
  HClean.zero hn

theorem add (h : Clean u x ξ) (g : Clean v x ξ) : Clean (u + v) x ξ :=
  h.hclean.add g

theorem clm_apply {L : E → F →L[ℝ] G} (h : Clean u x ξ) (hL : Sm L x) :
    Clean (fun y => L y (u y)) x ξ :=
  h.hclean.clm_apply hL.cb

theorem clm (h : Clean u x ξ) (L : F →L[ℝ] G) : Clean (fun y => L (u y)) x ξ :=
  h.hclean.clm L

theorem bilinear {g : E → G} (h : Clean u x ξ)
    (L : G →L[ℝ] F →L[ℝ] H) (hg : Sm g x) :
    Clean (fun y => L (g y) (u y)) x ξ :=
  h.hclean.bilinear L hg.cb

theorem smul {g : E → ℝ} (h : Clean u x ξ) (hg : Sm g x) :
    Clean (fun y => g y • u y) x ξ :=
  h.bilinear (.lsmul ℝ ℝ) hg

theorem neg (h : Clean u x ξ) : Clean (-u) x ξ :=
  h.hclean.neg

theorem sub (h : Clean u x ξ) (g : Clean v x ξ) : Clean (u - v) x ξ :=
  h.hclean.sub g

theorem sum {ι : Type} {s : Finset ι} {f : Sq (ι → E → F)}
    (hn : ξ ≠ 0) (hf : ∀ i ∈ s, Clean (f i) x ξ) :
    Clean (fun y => ∑ i ∈ s, f i y) x ξ :=
  HClean.sum hn hf

theorem prodMk {v : Sq (E → G)} (h : Clean u x ξ) (g : Clean v x ξ) :
    Clean (fun y => (u y, v y)) x ξ :=
  h.hclean.prodMk g

theorem pi {ι : Type} [Fintype ι] {u : Sq (E → ι → F)}
    (hn : ξ ≠ 0) (h : ∀ i, Clean (fun y => u y i) x ξ) : Clean u x ξ :=
  HClean.pi hn h

theorem of_apply [FiniteDimensional ℝ G] {u : Sq (E → G →L[ℝ] F)}
    (h : ∀ y, Clean (fun z => u z y) x ξ) : Clean u x ξ :=
  HClean.of_apply h

theorem of_dual [FiniteDimensional ℝ F]
    (h : ∀ l : F →L[ℝ] ℝ, Clean (fun z => l (u z)) x ξ) :
    Clean u x ξ :=
  HClean.of_dual h

theorem fderiv_apply (h : Clean u x ξ) (v : E) :
    Clean (fun y => fderiv ℝ u y v) x ξ :=
  h.hclean.fderiv_apply v

theorem fderiv (h : Clean u x ξ) : Clean (fderiv ℝ u) x ξ :=
  h.hclean.fderiv

theorem reverse (h : Clean u x ξ) : Clean u x (-ξ) :=
  h.hclean.reverse

end Clean

theorem Sm.rf {f : E → F} (h : Sm f x) (hn : ξ ≠ 0) : RF f x ξ :=
  .of_samples h.weak <| (h.cb.hclean hn).localPC.mono fun _ hp _ => hp

namespace RF

variable [FiniteDimensional ℝ F]

theorem congr (h : RF u x ξ) (e : ∀ᶠ y in 𝓝 x, ∀ [RIdx], v y = u y) : RF v x ξ := by
  apply RF.of_samples (h.weak.congr e)
  filter_upwards [h.localPC, continuousAt_fst.eventually e.eventually_nhds] with p hp e
  intro i
  refine HSame.pclean (.of_eq fun y hy => ?_) (hp i)
  exact (hy.ev e).mono fun g _ => @g i

theorem scale (h : RF u x ξ) {r : ℝ} (hr : r ≠ 0) : RF u x (r • ξ) :=
  .of_samples h.weak (lift_scale (P := fun x ξ => ∀ i : Hy RIdx, PClean (sample u i) x ξ)
    h.localPC hr fun _ _ hp i => (hp i).scale hr)

omit [FiniteDimensional ℝ F] in
theorem zero (hn : ξ ≠ 0) : RF (F := F) 0 x ξ :=
  Sm.zero.rf hn

theorem add (h : RF u x ξ) (g : RF v x ξ) : RF (u + v) x ξ :=
  .of_samples (h.weak.add g.weak) <| (h.localPC.and g.localPC).mono
    fun _ hp i => (hp.1 i).add (hp.2 i)

theorem clm_apply {L : E → F →L[ℝ] G} (h : RF u x ξ) (hL : Sm L x) :
    RF (fun y => L y (u y)) x ξ :=
  .of_samples (h.weak.clm_apply hL) <|
    (h.localPC.and (continuousAt_fst.eventually hL.cb.eventually)).mono
      fun _ hp i => (hp.1 i).clm_apply hp.2

theorem clm (h : RF u x ξ) (L : F →L[ℝ] G) : RF (fun y => L (u y)) x ξ :=
  h.clm_apply (.const _)

theorem bilinear {g : E → G} (h : RF u x ξ)
    (L : G →L[ℝ] F →L[ℝ] H) (hg : Sm g x) :
    RF (fun y => L (g y) (u y)) x ξ :=
  h.clm_apply ((Sm.const L).clm_apply hg)

theorem smul {g : E → ℝ} (h : RF u x ξ) (hg : Sm g x) :
    RF (fun y => g y • u y) x ξ :=
  h.bilinear (.lsmul ℝ ℝ) hg

theorem neg (h : RF u x ξ) : RF (-u) x ξ :=
  h.clm (-.id ℝ F)

theorem sub (h : RF u x ξ) (g : RF v x ξ) : RF (u - v) x ξ := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {ι : Type} {s : Finset ι} {f : Sq (ι → E → F)}
    (hn : ξ ≠ 0) (hf : ∀ i ∈ s, RF (f i) x ξ) :
    RF (fun y => ∑ i ∈ s, f i y) x ξ :=
  .of_samples (.sum fun i hi => (hf i hi).weak) <|
    ((zero (F := F) hn).localPC.and
      ((eventually_all_finset s).mpr fun i hi => (hf i hi).localPC)).mono
        fun _ hp j => PClean.sum (f := sample f j) (hp.1 j).ne (fun i hi => hp.2 i hi j)

theorem prodMk [FiniteDimensional ℝ G] {v : Sq (E → G)} (h : RF u x ξ) (g : RF v x ξ) :
    RF (fun y => (u y, v y)) x ξ := by
  simpa only [Pi.add_def, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, zero_add, add_zero] using
    (h.clm (.inl _ _ G)).add (g.clm (.inr _ F _))

theorem pi {ι : Type} [Fintype ι] {u : Sq (E → ι → F)}
    (hn : ξ ≠ 0) (h : ∀ i, RF (fun y => u y i) x ξ) : RF u x ξ := by
  classical
  have g : RF (fun y => ∑ i, Pi.single i (u y i)) x ξ :=
    RF.sum hn fun i _ => (h i).clm (.single _ (fun _ => F) i)
  simpa only [Finset.univ_sum_single] using g

theorem of_apply [FiniteDimensional ℝ G] {u : Sq (E → G →L[ℝ] F)}
    (h : ∀ y, RF (fun z => u z y) x ξ) : RF u x ξ := by
  obtain ⟨n, e, C, g⟩ := clm_frame G F
  have hw : RF (fun z => ∑ i, C i (u z (e i))) x ξ :=
    RF.sum (f := fun i z => C i (u z (e i))) (h 0).ne (fun i _ => (h (e i)).clm (C i))
  simpa only [g] using hw

theorem of_dual
    (h : ∀ l : F →L[ℝ] ℝ, RF (fun z => l (u z)) x ξ) :
    RF u x ξ := by
  obtain ⟨n, e, l, g⟩ := exists_frame F
  have hw : RF (fun z => ∑ i, l i (u z) • e i) x ξ :=
    RF.sum (f := fun i z => l i (u z) • e i) (h 0).ne
      fun i _ => (h (l i)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))
  simpa only [g] using hw

theorem fderiv_apply (h : RF u x ξ) (v : E) :
    RF (fun y => fderiv ℝ u y v) x ξ :=
  .of_samples (h.weak.fderiv_apply v) <| h.localPC.mono fun _ hp i => (hp i).fderiv_apply v

theorem fderiv (h : RF u x ξ) : RF (fderiv ℝ u) x ξ :=
  .of_apply h.fderiv_apply

theorem reverse (h : RF u x ξ) : RF u x (-ξ) := by
  simpa only [neg_one_smul] using h.scale (neg_ne_zero.mpr one_ne_zero)

end RF
end

/-! ## Weighted rays -/

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasureSpace D] [BorelSpace D]
  [Measure.IsAddHaarMeasure (volume : Measure D)]
  {K : Set D} {r : Hy (D → E)} {r₀ : D → E} {g : Hy (D → F)}

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem rapid_push (ha : HaloTest a x) (σ : Scale) (he : Near (𝓝 ξ) η)
    (hc : IsCompact K) (hr : ∀ t ∈ K, CNear r r₀ t) (hg : ∀ t ∈ K, CB .base g t 1)
    (transverse : ∀ t ∈ K, r₀ t = x → t ∈ interior K ∧ ξ.comp (fderiv ℝ r₀ t) ≠ 0) :
    Rapid σ (∫ t in K, modu σ.K η a (r t) (g t)) := by
  let A : Hy (D → ℂ) := K.indicator fun t => a (r t) (g t)
  refine .of_eq (.of_forall ?_) (rapid_nonstationary (a := A)
    (ψ := fun t => η (r t)) (ψ₀ := ξ ∘ r₀) σ hc (.of_forall ?_) ?_)
  · intro i
    rw [← integral_indicator hc.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [A]
    by_cases ht : t ∈ K
    · rw [indicator_of_mem ht, indicator_of_mem ht]; rfl
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  · exact fun ht => by_contra fun hn => ht (indicator_of_notMem hn _)
  · rintro t ht ⟨y, hy, h⟩
    have hr := hr t ht
    have supp : Ev (r y ∈ tsupport a) := by
      filter_upwards [h, hr.hsm.cd hy] with _ h d
      by_contra hn
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
      filter_upwards [d.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)]
        with z hz
      exact indicator_apply_eq_zero.mpr (fun _ => by rw [hz]; rfl)
    have eq := tendsto_nhds_unique (hr.near hy).tendsto (ha.near_of_mem supp).tendsto
    obtain ⟨hi, hn⟩ := transverse t ht eq
    refine ⟨(cnear_clm he).comp hr, ?_, ?_⟩
    · rw [fderiv_comp _ ξ.differentiableAt (hr.sm.cd.differentiableAt (by simp)), ξ.fderiv]
      exact hn
    · refine (((ha.cb _).comp hr).clm_apply (hg t ht)).one_mul.congr fun z hz => ?_
      exact (hz.mem (mem_interior_iff_mem_nhds.mp hi)).mono fun h => indicator_of_mem h _

omit [FiniteDimensional ℝ D] in
theorem pair_push_extend [FiniteDimensional ℝ G] (hc : IsCompact K)
    {r : D → E} {g : D → F} (hr : ∀ t ∈ K, Sm r t) (hg : ∀ t ∈ K, Sm g t)
    {u v : Sq (E → F)} (hu : ∀ y ∈ s, Weak u y) (hv : ∀ y ∈ s, Weak v y)
    (eq : ∀ a : E → F →L[ℝ] ℝ, Test a s →
      pair u a = (∫ t in K, a (r t) (g t)) + pair v a)
    {a : E → F →L[ℝ] G} (ha : Test a s) :
    pair u a = (∫ t in K, a (r t) (g t)) + pair v a := by
  have c : ContinuousOn (fun t => a (r t) (g t)) K := fun t ht =>
    ((ha.cd.continuous.continuousAt.comp (hr t ht).cd.continuousAt).clm_apply
      (hg t ht).cd.continuousAt).continuousWithinAt
  refine ext_dual fun L => ?_
  rw [map_add, ← pair_post hu ha, ← pair_post hv ha, eq _ (ha.post L),
    ← L.integral_comp_comm (c.integrableOn_compact hc)]
  rfl

theorem PClean.of_push (hu : DB .base u x 1) (hv : PClean v x ξ)
    (hc : IsCompact K) (hr : ∀ t ∈ K, CNear r r₀ t) (hg : ∀ t ∈ K, CB .base g t 1)
    (transverse : ∀ t ∈ K, r₀ t = x → t ∈ interior K ∧ ξ.comp (_root_.fderiv ℝ r₀ t) ≠ 0)
    (hs : s ∈ 𝓝 x)
    (eq : Ev (∀ a : E → F →L[ℝ] ℝ, Test a s →
      pair u a = (∫ t in K, a (r t) (g t)) + pair v a)) :
    PClean u x ξ := by
  refine .of_modulated hu hv.ne fun σ η he a ha =>
    .of_eq ?_ ((rapid_push ha σ he hc hr hg transverse).add (hv.modulated σ he ha))
  filter_upwards [hu.hweak.on ha, hv.db.hweak.on ha, eq, ha.ev_test, ha.support _ hs,
      HSm.compact hc fun t ht => (hr t ht).hsm,
      HSm.compact hc fun t ht => (hg t ht).hsm]
    with _ hu hv eq ht hs hr hg
  exact pair_push_extend hc hr hg hu hv (fun a ha => eq a (ha.mono hs.support)) (ht.plane _ η)

end

/-- A weighted ray source (plus smooth term) is point-clean away from
the conormal and endpoints. -/
theorem PClean.ray {I : Type} [Fintype I] {K : Set ℝ}
    {r : Hy (ℝ → E)} {r₀ : ℝ → E} {g : Hy (ℝ → I → ℝ)}
    {u : Hy (Sq (E → I → ℝ))} {b : Hy (E → I → ℝ)}
    (hu : DB .base u x 1) (hb : CB .base b x 1) (hn : ξ ≠ 0)
    (hc : IsCompact K) (hr : ∀ t ∈ K, CNear r r₀ t) (hg : ∀ t ∈ K, CB .base g t 1)
    (transverse : ∀ t ∈ K, r₀ t = x → t ∈ interior K ∧ ξ (deriv r₀ t) ≠ 0)
    (hs : s ∈ 𝓝 x)
    (eq : Ev (∀ a, Test a s →
      dotPair u a = (∫ t in K, a (r t) ⬝ᵥ g t) + ∫ y, a y ⬝ᵥ b y)) :
    PClean u x ξ := by
  refine .of_push hu (hb.pclean hn) hc hr hg ?_ hs ?_
  · intro t ht e
    obtain ⟨hi, h⟩ := transverse t ht e
    exact ⟨hi, fun he => h (DFunLike.congr_fun he 1)⟩
  · filter_upwards [eq] with _ eq
    intro a ha
    rw [← dotPair_undual, eq _ ha.undual, pair_const]
    simp only [← dotDual_apply, ContinuousLinearEquiv.apply_symm_apply, eval]

/-! ## Compactness in direction -/

section
variable {α β : Type} [TopologicalSpace α] [TopologicalSpace β]

/-- An open condition on covectors invariant under nonzero scaling. -/
structure Conic (p : α → F → Prop) : Prop where
  nhds : ∀ ⦃x η⦄, p x η → ∀ᶠ z in 𝓝 (x, η), p z.1 z.2
  scale : ∀ ⦃x η⦄, p x η → ∀ ⦃c : ℝ⦄, c ≠ 0 → p x (c • η)

variable [FiniteDimensional ℝ F]

/-- General cone compactness lemma: local hypothesis only needed at
directions over the center. -/
theorem eventually_conic {p : α → F → Prop} {x : α}
    (h : ∀ η, η ≠ 0 → ∀ᶠ z in 𝓝 (x, η), p z.1 z.2)
    (scale : ∀ y η, p y η → ∀ c : ℝ, c ≠ 0 → p y (c • η)) :
    ∀ᶠ y in 𝓝 x, ∀ η, η ≠ 0 → p y η := by
  have g : ∀ᶠ y in 𝓝 x, ∀ η ∈ Metric.sphere (0:F) 1, p y η :=
    (isCompact_sphere ..).eventually_forall_of_forall_eventually fun η he => h η (by
      rintro rfl; simp at he)
  filter_upwards [g] with y g
  intro η hn
  rw [← smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) η]
  refine scale y _ (g _ ?_) _ (norm_ne_zero_iff.mpr hn)
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem eventually_conic_kernel {p : α → F → Prop} {x : α} (T : α → F → G)
    (ht : ∀ η, ContinuousAt (fun z => T z.1 z.2) (x, η))
    (hom : ∀ y η (c : ℝ), T y (c • η) = c • T y η)
    (h : ∀ η, η ≠ 0 → T x η = 0 → ∀ᶠ z in 𝓝 (x, η), p z.1 z.2)
    (scale : ∀ y η, p y η → ∀ c : ℝ, c ≠ 0 → p y (c • η)) :
    ∀ᶠ y in 𝓝 x, ∀ η, η ≠ 0 → T y η = 0 → p y η := by
  refine eventually_conic ?_ ?_
  · intro η hn
    by_cases he : T x η = 0
    · exact (h η hn he).mono fun _ g _ => g
    · exact ((ht η).eventually_ne he).mono fun _ h e => (h e).elim
  · intro y η h c hc e
    rw [hom] at e
    exact scale y η (h ((smul_eq_zero_iff_right hc).mp e)) c hc

theorem Conic.eventually_all {p : α → F → Prop} (hp : Conic p) {x : α}
    (h : ∀ η, η ≠ 0 → p x η) :
    ∀ᶠ y in 𝓝 x, ∀ η, η ≠ 0 → p y η :=
  eventually_conic (fun η hn => hp.nhds (h η hn)) (fun _ _ h _ hc => hp.scale h hc)

variable {p : β → (F →L[ℝ] ℝ) → Prop} {f : α → β} {L : α → G →L[ℝ] F} {x : α}

theorem Conic.vertical (hp : Conic p) (hf : ContinuousAt f x) (hL : ContinuousAt L x)
    (h : ∀ η : F →L[ℝ] ℝ, η ≠ 0 → η.comp (L x) = 0 → p (f x) η) :
    ∀ᶠ y in 𝓝 x, ∀ η : F →L[ℝ] ℝ, η ≠ 0 → η.comp (L y) = 0 → p (f y) η :=
  eventually_conic_kernel (p := fun y => p (f y)) (fun y η => η.comp (L y))
    (fun _ => continuousAt_snd.clm_comp (hL.comp continuousAt_fst))
    (fun _ _ _ => rfl)
    (fun η hn he => ((hf.tendsto.comp (continuousAt_fst (p := (x, η)))).prodMk_nhds
      continuousAt_snd).eventually
      (hp.nhds (h η hn he)))
    (fun _ _ h _ hc => hp.scale h hc)

omit [FiniteDimensional ℝ F] in
/-- Compactify the pullback relation: looking for covectors η pulling back to ξ
ends up requiring control also at the verticals (q=0). -/
theorem Conic.resonance (hp : Conic p) {A : G →L[ℝ] F} {ξ : G →L[ℝ] ℝ} {b : β}
    (v : ∀ η : F →L[ℝ] ℝ, η ≠ 0 → η.comp A = 0 → p b η)
    (h : ∀ η : F →L[ℝ] ℝ, η.comp A = ξ → p b η)
    (η : F →L[ℝ] ℝ) (q : ℝ) (hn : (η, q) ≠ 0) (he : η.comp A = q • ξ) :
    p b η := by
  by_cases z : q = 0
  · rw [z, zero_smul] at he
    exact v η (fun e => hn (Prod.ext e z)) he
  · rw [← smul_inv_smul₀ z η]
    refine hp.scale (h _ ?_) z
    change q⁻¹ • η.comp A = ξ
    rw [he, inv_smul_smul₀ z]

/-- Stability when we have both vertical and horizontal control. -/
theorem Conic.horizontal (hp : Conic p) (hf : ContinuousAt f x) (hL : ContinuousAt L x)
    {ξ : α → G →L[ℝ] ℝ} (hc : ContinuousAt ξ x)
    (v : ∀ η : F →L[ℝ] ℝ, η ≠ 0 → η.comp (L x) = 0 → p (f x) η)
    (h : ∀ η : F →L[ℝ] ℝ, η.comp (L x) = ξ x → p (f x) η) :
    ∀ᶠ y in 𝓝 x, ∀ η : F →L[ℝ] ℝ, η.comp (L y) = ξ y → p (f y) η := by
  have e := eventually_conic_kernel (p := fun y z => p (f y) z.1)
    (fun y (z : (F →L[ℝ] ℝ) × ℝ) => z.1.comp (L y) - z.2 • ξ y)
    (x := x)
    (fun _ => (continuousAt_snd.fst.clm_comp (hL.comp continuousAt_fst)).sub
      (continuousAt_snd.snd.smul (hc.comp continuousAt_fst)))
    (fun y z c => by rw [smul_sub, ← mul_smul]; rfl)
    (fun z hn he => ((hf.tendsto.comp (continuousAt_fst (p := (x, z)))).prodMk_nhds
      continuousAt_snd.fst).eventually
      (hp.nhds (hp.resonance v h _ _ hn (sub_eq_zero.mp he))))
    (fun _ _ h _ hc => hp.scale h hc)
  exact e.mono fun y g η he => g (η, 1) (fun e => one_ne_zero (congrArg Prod.snd e))
    (sub_eq_zero.mpr (he.trans (one_smul ℝ _).symm))

end

theorem hclean_conic : Conic (HClean u) :=
  ⟨fun _ _ => HClean.eventually, fun _ _ h _ => h.scale⟩

theorem clean_conic {u : Sq (E → F)} : Conic (Clean u) :=
  hclean_conic

theorem rf_conic [FiniteDimensional ℝ F] {u : Sq (E → F)} : Conic (RF u) :=
  ⟨fun _ _ => RF.eventually, fun _ _ h _ => h.scale⟩

/-! ## Openness of transversality -/

-- map from G to E

section
variable {f : Hy (G → E)} {f₀ : G → E} {z : G}

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem Conic.vertical_open {p : E → (E →L[ℝ] ℝ) → Prop} (hp : Conic p) {x : E}
    {A : G →L[ℝ] E} (h : ∀ η : E →L[ℝ] ℝ, η ≠ 0 → η.comp A = 0 → p x η) :
    ∀ᶠ z in 𝓝 (x, A), ∀ η : E →L[ℝ] ℝ, η ≠ 0 → η.comp z.2 = 0 → p z.1 η :=
  hp.vertical continuousAt_fst continuousAt_snd h

theorem HTransverse.eventually (h : HTransverse u f f₀ z) :
    ∀ᶠ z' in 𝓝 z, HTransverse u f f₀ z' := by
  have hc := h.cnear.sm.cd.continuousAt
  have v := hclean_conic.vertical hc h.cnear.fderiv.sm.cd.continuousAt h.vertical
  obtain ⟨s, hs, g⟩ := h.loc
  filter_upwards [v, hc.eventually h.db.eventually, h.cnear.eventually, eventually_mem_nhds_iff.mpr hs]
    with y p q r t
  exact ⟨r, ⟨s, t, g⟩, q, p⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem HTransverse.ev (h : HTransverse u f f₀ z) {y : Hy G} (hy : Near (𝓝 z) y) :
    Ev (Transverse u f y) :=
  local_ev h.loc hy

variable {u : Sq (E → F)} [FiniteDimensional ℝ F]

theorem Transverse.eventually (h : Transverse u f₀ z) :
    ∀ᶠ z' in 𝓝 z, Transverse u f₀ z' := by
  have hc := h.sm.cd.continuousAt
  have v := rf_conic.vertical hc h.sm.fderiv.cd.continuousAt h.vertical
  filter_upwards [v, h.sm.eventually, hc.eventually h.weak.eventually]
    with y v sm w using ⟨sm, w, v⟩

theorem Transverse.htransverse (h : Transverse u f₀ z) (hf : CNear f f₀ z) :
    HTransverse u f f₀ z := by
  refine ⟨hf, ?_, h.weak.db, fun η hn he => (h.vertical η hn he).clean⟩
  refine exists_set_of_near _ fun y hy => ?_
  have v := rf_conic.vertical_open h.vertical
  filter_upwards [hf.hsm.ev hy, (hf.near hy).ev h.weak.eventually,
      ((hf.near hy).prodMk (hf.fderiv.near hy)).ev v]
    with _ sm w v using ⟨sm, w, v⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
