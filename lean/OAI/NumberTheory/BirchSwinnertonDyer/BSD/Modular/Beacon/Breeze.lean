module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Beacon.Harbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs

/-!
# Logarithmic derivative and its automorphy
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Beacon

open Filter Topology Common Sch GF Honda PowerSeries Auto UpperHalfPlane
open scoped LaurentSeries MatrixGroups

open scoped Analytic ModularForm Manifold

structure Wind (E : EC ℚ) where
  P : Palette E.toGS
  v : E.Lie
  nonzero : E.lieExtend ℂ v ≠ 0

namespace Wind

variable {E : EC ℚ} (W : Wind E)

def line : ℂ ≃L[ℂ] E.LieOver ℂ :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ _ (E.lieExtend ℂ W.v))
    (by
      have eq : Module.finrank ℂ ℂ = Module.finrank ℂ (E.LieOver ℂ) := by
        rw [Module.finrank_self,E.finrank_lieOver_eq,E.dim_eq_one]
      rw [Function.Bijective, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq,
        and_self]
      intro x y e
      exact smul_left_injective ℂ W.nonzero e)).toContinuousLinearEquiv

lemma line_apply (z) : W.line z = z • E.lieExtend ℂ W.v := rfl

lemma local_sail : IsLocalHomeomorph (sail W.v) :=
  E.isLocalHomeomorph_expOver.comp W.line.toHomeomorph.isLocalHomeomorph

lemma witness : ∃ i, coeff 1 (W.P.wave W.v i) ≠ 0 :=
  W.P.wave_nonzero W.v W.nonzero

/-- Local logarithm axiomatics. -/
structure Log where
  fn : E.pts ℂ → ℂ
  left : ∀ᶠ z in 𝓝 (0:ℂ), fn (sail W.v z) = z
  analytic {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {x : D → E.pts ℂ} {a} (hx : E.AnalyticPtAt x a) (h0 : x a = 0) :
    AnalyticAt ℂ (fn ∘ x) a

lemma exists_log : Nonempty W.Log := by
  obtain ⟨i,hi⟩ := W.witness
  have ha := W.P.track_analytic W.v i
  have hn : deriv (W.P.track W.v i) 0 ≠ 0 := by rw [← coeff_one_jet]; exact hi
  let u := ha.hasStrictDerivAt.localInverse _ _ _ hn
  refine ⟨fun x => u (W.P.c.coord (W.P.w i) x),
    ha.hasStrictDerivAt.eventually_left_inverse hn,?_⟩
  intro D _ _ x a hx h0
  change AnalyticAt ℂ (u ∘ (fun t => W.P.c.coord (W.P.w i) (x t))) a
  exact AnalyticAt.comp
    (by
      have e : x a = sail W.v 0 := h0.trans (map_zero _).symm
      rw [e]
      exact ha.analyticAt_localInverse hn)
    (hx.coord W.P.c (by rw [h0]; exact W.P.origin' _) (W.P.w i))

def log : E.pts ℂ → ℂ := W.exists_log.some.fn

lemma log_sail : ∀ᶠ z in 𝓝 (0:ℂ), W.log (sail W.v z) = z :=
  W.exists_log.some.left

@[simp] lemma log_zero : W.log 0 = 0 := by simpa using W.log_sail.self_of_nhds

lemma sail_log : ∀ᶠ x in 𝓝 (0 : E.pts ℂ), sail W.v (W.log x) = x := by
  rw [← map_zero (sail W.v),← W.local_sail.map_nhds_eq, eventually_map]
  filter_upwards [W.log_sail] with z hz; rw [hz]

lemma log_analytic {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {x : D → E.pts ℂ} {a} (hx : E.AnalyticPtAt x a) (h0 : x a = 0) :
    AnalyticAt ℂ (W.log ∘ x) a :=
  W.exists_log.some.analytic hx h0

lemma local_log {x : ℂ → E.pts ℂ} {a} (h : E.AnalyticPtAt x a) :
    ∃ H, AnalyticAt ℂ H a ∧ H a = 0 ∧ ∀ᶠ z in 𝓝 a, x z = sail W.v (H z) + x a := by
  have hh := h.sub (GS.analyticPtAt_const (p := x a))
  refine ⟨_,W.log_analytic hh (sub_self _),by simp,?_⟩
  have ht : Tendsto (fun z => x z - x a) (𝓝 a) (𝓝 0) := by
    simpa [ContinuousAt] using hh.continuousAt
  exact (ht.eventually W.sail_log).mono fun _ e => sub_eq_iff_eq_add.mp e.symm

open Complex

/-- Logarithmic derivative on half-plane maps, with weight-two normalization. -/
def ld (x : ℍ → E.pts ℂ) (z : ℍ) : ℂ :=
  deriv (fun w => W.log (x (ofComplex w) - x z)) z / (2 * Real.pi * Complex.I)

variable {x : ℍ → E.pts ℂ}

lemma ld_eq (z : ℍ) {H : ℂ → ℂ} {v : E.pts ℂ} {c : ℂ} (hd : HasDerivAt H c z)
    (he : ∀ᶠ w in 𝓝 (z:ℂ), x (ofComplex w) = sail W.v (H w) + v) :
    W.ld x z = c / (2 * Real.pi * Complex.I) := by
  have ht : Tendsto (fun w => H w - H z) (𝓝 (z:ℂ)) (𝓝 0) := by
    simpa [ContinuousAt] using hd.continuousAt.sub_const (H z)
  unfold ld
  congr 1
  refine ((hd.sub_const (H z)).congr_of_eventuallyEq ?_).deriv
  have hz : x z = sail W.v (H z) + v := by simpa using he.self_of_nhds
  filter_upwards [ht.eventually W.log_sail,he] with w hw ew
  rw [hz,ew,add_sub_add_right_eq_sub,← map_sub,hw]

def Hol (x : ℍ → E.pts ℂ) : Prop :=
  ∀ z : ℍ, E.AnalyticPtAt (x ∘ ofComplex) (z : ℂ)

lemma ld_analytic (hx : Hol x) (z : ℍ) :
    AnalyticAt ℂ (W.ld x ∘ ofComplex) (z : ℂ) := by
  obtain ⟨H,h,-,e⟩ := W.local_log (hx z)
  refine (h.deriv.div_const (c := 2 * Real.pi * Complex.I)).congr ?_
  filter_upwards [h.eventually_analyticAt, e.eventually_nhds,
    eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw ew (we : (ofComplex w : ℂ) = w)
  refine (W.ld_eq (ofComplex w) (H := H) (v := (x ∘ ofComplex) z) ?_ ?_).symm
  · rw [we]; exact hw.differentiableAt.hasDerivAt
  · rwa [we]

lemma ld_slash (hx : Hol x) (γ : SL(2,ℤ)) :
    W.ld x ∣[(2 : ℤ)] γ = W.ld (fun z => x (γ • z)) := by
  ext z
  let y := γ • z
  let F w := W.log (x (ofComplex w) - x y)
  have ha : AnalyticAt ℂ F (y : ℂ) :=
    W.log_analytic ((hx y).sub GS.analyticPtAt_const) (by simp)
  let g := γ.mapGL ℝ
  have hdet : g.val.det = 1 := (γ.map (Int.castRingHom ℝ)).prop
  have hd := (hasStrictDerivAt_smul (g := g) (by rw [hdet]; norm_num) z).hasDerivAt
  have hf : HasDerivAt F (deriv F y) ↑(g • ofComplex z) := by
    rw [ofComplex_apply]
    exact ha.differentiableAt.hasDerivAt
  have eq := (hf.comp (z:ℂ) (h := fun w => (↑(g • ofComplex w) : ℂ)) hd).deriv
  rw [hdet,ofReal_one] at eq
  conv_lhs at eq => arg 1; simp only [F,Function.comp_def,ofComplex_apply]
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_ofNat]
  change deriv F y / _ * (denom g z ^ 2)⁻¹ =
    deriv (fun w => W.log (x (g • ofComplex w) - x y)) z / _
  rw [eq]
  ring

/-- Fourier germ of the derivative. -/
lemma ld_high {d : ℕ} (hd : 0 < d) {H : ℂ → ℂ} {v : E.pts ℂ} (ha : AnalyticAt ℂ H 0)
    (he : ∀ᶠ z in atImInfty, x z = sail W.v (H (qp d z)) + v) :
    ∀ᶠ z in atImInfty, W.ld x z = deriv H (qp d z) * qp d z / d := by
  filter_upwards [Mer.high he,
    (tendsto_nhdsWithin_iff.mp (qp_lim hd)).1.eventually ha.eventually_analyticAt]
    with z hz hw
  have hq : HasDerivAt (qp d) (qp d z * ((2 * Real.pi * Complex.I) / d)) z := by
    unfold qp Function.Periodic.qParam
    simpa using!
      ((((hasDerivAt_id' (z:ℂ)).const_mul (2 * Real.pi * Complex.I)).div_const (d:ℂ)).cexp)
  have ht : Tendsto ofComplex (𝓝 (z:ℂ)) (𝓝 z) :=
    isEmbedding_coe.tendsto_nhds_iff.mpr
      (tendsto_id.congr' (eventuallyEq_coe_comp_ofComplex z.im_pos).symm)
  rw [W.ld_eq z (v := v) (hw.differentiableAt.hasDerivAt.comp (z:ℂ) hq)]
  · rw [div_eq_iff two_pi_I_ne_zero]; ring
  · filter_upwards [ht.eventually hz,eventuallyEq_coe_comp_ofComplex z.im_pos]
      with w ew (we : (↑(ofComplex w) : ℂ) = w)
    rw [ew,we]
    rfl

def form (P : E.pts F) := W.ld (portrait P)

lemma form_slash (P : E.pts F) (γ : SL(2,ℤ)) :
    W.form P ∣[(2 : ℤ)] γ = W.form (turn (GQ.int γ) P) := by
  unfold form
  rw [W.ld_slash (portrait_analytic P)]
  congr 1
  ext z
  rw [portrait_turn,GQ.real_int]
  rfl

lemma form_vanish (P : E.pts F) : IsZeroAtImInfty (W.form P) := by
  obtain ⟨d,hd,-,t,h⟩ := recorded P
  obtain ⟨f,hf,-,eq⟩ := h.cusp
  obtain ⟨H,ha,-,e⟩ := W.local_log hf.analytic
  have hp := NeZero.pos d
  have ht := (tendsto_nhdsWithin_iff.mp (qp_lim hp)).1
  have he := W.ld_high hp ha
    ((ht.eventually e).mono fun z hz => (eq z).trans hz)
  change Tendsto _ _ _
  have k := ((ha.deriv.continuousAt.tendsto.comp ht).mul ht).div_const (d:ℂ)
  rw [mul_zero,zero_div] at k
  exact k.congr' (he.mono fun _ => Eq.symm)

lemma form_cusp {P : E.pts F} {d : ℕ} [NeZero d] (h : Level P d) :
    IsCuspForm (CongruenceSubgroup.Gamma d) 2 (W.form P) := by
  have hv : Vanishing 2 (W.form P) := fun γ => by rw [form_slash]; apply form_vanish
  refine ⟨IsForm.of_bounded (fun z => mdifferentiableAt_iff.mpr
    (W.ld_analytic (portrait_analytic P) z).differentiableAt)
    (fun γ hg => by rw [form_slash,h γ hg]) (fun γ => (hv γ).isBoundedAtImInfty),hv⟩

lemma form_period {P : E.pts F} {t} (h : Record 1 P t) : Period 1 (W.form P) := by
  have e : GQ.int ModularGroup.T = GQ.upper (↑(1:ℕ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T]
  simpa using (slash_T_eq_iff (W.form P) 2 1).mp
    (by rw [zpow_one,form_slash,e,h.period])

/-- Logarithm of a convergent arc through zero. -/
def Script (t : Arc E.toGS) (s : ℂ⟦X⟧) : Prop :=
  ∃ H, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ jet H = s ∧
    Stamp E.toGS (fun z => sail W.v (H z)) t

lemma form_series {P : E.pts F} {t s} (h : Record 1 P t) (k : W.Script t s) :
    QSeries 1 (W.form P) (fun n => coeff n s * n) := by
  obtain ⟨H,ha,-,rfl,hH⟩ := k
  obtain ⟨d,hd,hl,-⟩ := recorded P
  have hq := (W.form_cusp hl).form.controlled.qseries one_pos (W.form_period h)
  obtain ⟨f,hf,-,e⟩ := h.cusp
  have ht := qp_lim (by decide : 0 < 1)
  have ht' := (tendsto_nhdsWithin_iff.mp ht).1
  have hi := W.ld_high (by decide : 0 < 1) ha (x := portrait P) (v := 0) (by
    filter_upwards [ht'.eventually (stamp_germ hf hH)] with z hz; rw [e,hz,add_zero])
  have eq : PowerSeries.mk (qcoef 1 (W.form P)) = jet (fun z => deriv H z * z) := by
    refine IsFractionRing.injective ℂ⟦X⟧ ℂ⸨X⸩
      (Reads.unique_germ ht ?_ (ht'.eventually (jet_reads (ha.deriv.mul analyticAt_id))))
    filter_upwards [hi] with z hz
    rw [Nat.cast_one,div_one] at hz
    dsimp only [id,Pi.mul_apply]
    rw [← hz]
    apply (Reads.powerSeries _).mpr
    simpa [qp] using! hq z
  rw [jet_mul (g := fun z => z) ha.deriv analyticAt_id,jet_id] at eq
  convert hq using 1
  ext n
  rw [← coeff_mk n (qcoef 1 (W.form P)),eq]
  cases n with
  | zero => simp
  | succ n => simp [coeff_jet_deriv]

def Navigates (s : ℂ⟦X⟧) : Prop :=
  ∃ P t, Record 1 P t ∧ W.Script t s

lemma script_exists {t : Arc E.toGS} {P : E.pts F}
    (h : Record 1 P t) (hc : center t = 0) : ∃ s, W.Script t s := by
  obtain ⟨f,hf,f0,-⟩ := h.cusp
  obtain ⟨H,ha,h0,e⟩ := W.local_log hf.analytic
  simp only [f0,hc,add_zero] at e
  exact ⟨_,_,ha,h0,rfl,hf.congr e⟩

variable {W} {t u : Arc E.toGS} {s r : ℂ⟦X⟧}

lemma Script.add (h : W.Script t s) (k : W.Script u r) : W.Script (t+u) (s+r) := by
  obtain ⟨H,ha,h0,rfl,hH⟩ := h
  obtain ⟨K,ka,k0,rfl,kK⟩ := k
  exact ⟨fun z => H z + K z,ha.add ka,by simp [h0,k0],jet_add ha ka,
    (hH.add kK).congr (.of_forall fun _ => (map_add ..).symm)⟩

lemma Script.zero : W.Script 0 0 :=
  ⟨fun _ => 0,analyticAt_const,rfl,by simp [jet_const],by simp; exact Stamp.zero⟩

lemma Script.origin (h : W.Script t s) : center t = 0 := by
  obtain ⟨_,_,h0,-,k⟩ := h
  unfold center move
  rw [k.center,h0,map_zero]

lemma Script.constant (h : W.Script t s) : constantCoeff s = 0 := by
  obtain ⟨_,_,h0,rfl,-⟩ := h
  simp [h0]

lemma Script.ext (h : W.Script t s) (k : W.Script u s) : t = u := by
  obtain ⟨H,ha,-,rfl,hH⟩ := h
  obtain ⟨K,ka,-,e,kK⟩ := k
  exact hH.unique (kK.congr ((jet_eq ka ha e).fun_comp _))

lemma Script.chart (h : W.Script t s) :
    W.P.c.contains t ∧ ∀ i, W.P.c.coord (W.P.w i) t = chain (W.P.wave W.v i) s := by
  obtain ⟨_,ha,h0,rfl,k⟩ := h
  exact W.P.stamped W.v ha h0 k

lemma Script.wave_unique (h : W.Script t s) (hc : constantCoeff r = 0)
    (e : ∀ i, W.P.c.coord (W.P.w i) t = chain (W.P.wave W.v i) r) : s = r := by
  obtain ⟨i,hi⟩ := W.witness
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz,h.constant,hc]
    have eq := coeff_chain_diff (W.P.wave W.v i) h.constant hc n (by omega) ih
    rw [← h.chart.2, e, sub_self] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left hi)

lemma Script.unique (h : W.Script t s) (k : W.Script t r) : s = r :=
  h.wave_unique k.constant k.chart.2

lemma Navigates.constant (h : W.Navigates s) : constantCoeff s = 0 := by
  obtain ⟨_,_,-,k⟩ := h
  exact k.constant

lemma Navigates.zero : W.Navigates 0 := ⟨0,0,.zero,.zero⟩

lemma Navigates.add (h : W.Navigates s) (k : W.Navigates r) : W.Navigates (s+r) := by
  obtain ⟨_,_,h,a⟩ := h
  obtain ⟨_,_,k,b⟩ := k
  exact ⟨_,_,h.add k,a.add b⟩

lemma navigates_sum {ι : Type*} (f : ι → ℂ⟦X⟧) (hf : ∀ i, W.Navigates (f i))
    (J : Finset ι) : W.Navigates (∑ i ∈ J, f i) := by
  classical
  induction J using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i _ h ih => rw [Finset.sum_insert h]; exact (hf i).add ih

end Wind
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Beacon
