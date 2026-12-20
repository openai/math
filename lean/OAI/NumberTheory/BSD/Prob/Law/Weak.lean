module

public import OAI.NumberTheory.BSD.Prob.Law.Limits
public import OAI.NumberTheory.BSD.Prob.Law.Tail
public import OAI.NumberTheory.BSD.Prob.Law.Square
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Semicontinuity.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Integrable laws: weak convergence and compactness

Weak limits preserve bounded moments of nonnegative continuous functions
(as inequalities). Bounded zeroth and absolute first moment imply weak
compactness. Along ultrafilters obtain a limiting law and two nonnegative
first moment escapes; UI iff convergence as laws (no escape).

Convergence of laws implies convergence of all continuous linear-growth
integrals. More generally for weak convergence of finite measures,
integrable continuous domination transports convergence of integrals.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.BSD.Law

variable {ι : Type*} {l : Filter ι} {f g : ι → Law} {m n : Law}
variable {r d r' d' : ℝ}

section
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
variable {ν : ι → FiniteMeasure X} {μ : FiniteMeasure X}

lemma weak_lsc {φ : X → ℝ} (hφ : Continuous φ) (hφ₀ : 0 ≤ φ) :
    LowerSemicontinuous (fun μ : FiniteMeasure X => ∫⁻ x, ENNReal.ofReal (φ x) ∂μ) := by
  let e (n : ℕ) := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (φ x) n)
    (by fun_prop) n (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hφ₀ x) (by positivity))]
      exact min_le_right ..)
  have he (μ : FiniteMeasure X) : (∫⁻ x, ENNReal.ofReal (φ x) ∂μ)
      = ⨆ n : ℕ, ENNReal.ofReal (∫ x, e n x ∂μ) := by
    have h n := ofReal_integral_eq_lintegral_ofReal (μ := μ.toMeasure)
      ((e n).integrable _) (.of_forall fun x => le_min (hφ₀ x) (by positivity))
    simp_rw [h]

    rw [← lintegral_iSup (by fun_prop)]
    · refine lintegral_congr fun x => le_antisymm ?_
        (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left ..))
      obtain ⟨n,hn⟩ := exists_nat_gt (φ x)
      exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn.le))
    · exact fun i j hij x => ENNReal.ofReal_le_ofReal
        (min_le_min le_rfl (Nat.cast_le.mpr hij))
  simp_rw [he]
  exact lowerSemicontinuous_iSup fun n =>
    (ENNReal.continuous_ofReal.comp
      (FiniteMeasure.continuous_integral_boundedContinuousFunction (e n))).lowerSemicontinuous

lemma weak_integrable [l.NeBot] (h : Tendsto ν l (𝓝 μ)) {φ : X → ℝ}
    (hφ : Continuous φ) (hφ₀ : 0 ≤ φ) {C : ℝ}
    (hb : ∀ᶠ i in l, Integrable φ (ν i) ∧ (∫ x, φ x ∂(ν i)) ≤ C) :
    Integrable φ μ ∧ (∫ x, φ x ∂μ) ≤ C := by
  have hC : 0 ≤ C :=
    let ⟨_,he⟩ := hb.exists
    (integral_nonneg hφ₀).trans he.2
  have hl : (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) ≤ ENNReal.ofReal C :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp (weak_lsc hφ hφ₀)
      (ENNReal.ofReal C)).mem_of_tendsto h (hb.mono fun _ hi =>
        (ofReal_integral_eq_lintegral_ofReal hi.1 (.of_forall hφ₀)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hi.2))

  have hi : Integrable φ μ :=
    ⟨hφ.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hφ₀)).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hφ₀),
      ENNReal.ofReal_le_ofReal_iff hC] at hl
  exact ⟨hi,hl⟩

private lemma weak_integral_lt (h : Tendsto ν l (𝓝 μ)) {φ : X → ℝ}
    (hφ : Continuous φ) (hφ₀ : 0 ≤ φ) (hi : Integrable φ μ)
    (hf : ∀ᶠ i in l, Integrable φ (ν i)) {C : ℝ}
    (hC : C < ∫ x, φ x ∂μ) :
    ∀ᶠ i in l, C < ∫ x, φ x ∂(ν i) := by
  rcases lt_or_ge C 0 with hc | hc
  · exact .of_forall fun i => hc.trans_le (integral_nonneg hφ₀)
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc,
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall hφ₀)] at hC
  filter_upwards [h.eventually (weak_lsc hφ hφ₀ μ _ hC), hf] with i h1 h2
  rwa [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc,
      ofReal_integral_eq_lintegral_ofReal h2 (.of_forall hφ₀)]

lemma weak_dominated (h : Tendsto ν l (𝓝 μ)) {φ ψ : X → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hb : ∀ x, |φ x| ≤ ψ x)
    (hi : Integrable ψ μ) (hf : ∀ᶠ i in l, Integrable ψ (ν i))
    (hm : Tendsto (fun i => ∫ x, ψ x ∂(ν i)) l (𝓝 (∫ x, ψ x ∂μ))) :
    Tendsto (fun i => ∫ x, φ x ∂(ν i)) l (𝓝 (∫ x, φ x ∂μ)) := by
  have hh {m : Measure X} (ht : Integrable ψ m) : Integrable φ m :=
    ht.mono' hφ.aestronglyMeasurable (.of_forall hb)

  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let a := (∫ x, ψ x ∂μ) + ε/2
  let b := (∫ x, ψ x + φ x ∂μ) - ε/2
  let c := (∫ x, ψ x - φ x ∂μ) - ε/2
  filter_upwards [hf, hm.eventually_lt_const (show (∫ x, ψ x ∂μ) < a by unfold a; linarith),
      weak_integral_lt h (hψ.add hφ) (fun x => by simpa using neg_le_iff_add_nonneg'.mp (abs_le.mp (hb x)).1)
        (hi.add (hh hi)) (hf.mono fun _ t => t.add (hh t)) (C := b) (by
          exact sub_lt_self _ (by positivity)),
      weak_integral_lt h (hψ.sub hφ) (fun x => sub_nonneg.mpr (abs_le.mp (hb x)).2)
        (hi.sub (hh hi)) (hf.mono fun _ t => t.sub (hh t)) (C := c) (by
          exact sub_lt_self _ (by positivity))]
    with i t ha hb hc
  simp only [Pi.add_apply, Pi.sub_apply, b, c, integral_add t (hh t), integral_add hi (hh hi),
    integral_sub t (hh t), integral_sub hi (hh hi)] at hb hc
  rw [Real.dist_eq]
  unfold a at ha
  exact abs_lt.mpr (by constructor <;> linarith)

end

def weak (m : Law) : FiniteMeasure ℝ := ⟨m.μ,inferInstance⟩

@[simp] lemma measure_weak (m : Law) : (m.weak : Measure ℝ) = m.μ := rfl
@[simp] lemma mass_weak (m : Law) : (m.weak.mass : ℝ) = m.mass := rfl

lemma weak_injective : Function.Injective weak := fun _ _ h =>
  μ_injective (congrArg FiniteMeasure.toMeasure h)

lemma mass_of_weak (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak)) :
    Tendsto (fun i => (f i).mass) l (𝓝 m.mass) :=
  (NNReal.continuous_coe.tendsto _).comp hw.mass

lemma call_sub_of_weak (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak)) (s t : ℝ) :
    Tendsto (fun i => (f i).call s - (f i).call t) l (𝓝 (m.call s - m.call t)) := by
  let φ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (x-s) 0 - max (x-t) 0) (by fun_prop) |s-t| (fun x => by cash)
  have e (n : Law) : n.call s - n.call t = ∫ x, φ x ∂n.μ :=
    (integral_sub (n.call_int s) (n.call_int t)).symm
  simp_rw [e]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ

lemma put_sub_of_weak (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak)) (s t : ℝ) :
    Tendsto (fun i => (f i).put s - (f i).put t) l (𝓝 (m.put s - m.put t)) := by

  have e (n : Law) : n.put s - n.put t = n.call s - n.call t + (s-t)*n.mass := by
    rw [put_eq, put_eq]; ring
  simp_rw [e]
  exact (call_sub_of_weak hw _ _).add ((mass_of_weak hw).const_mul _)

lemma escape_of_weak (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak))
    (hc : Tendsto (fun i => (f i).call 0) l (𝓝 (m.call 0 + r)))
    (hp : Tendsto (fun i => (f i).put 0) l (𝓝 (m.put 0 + d))) : Escape l f m r d :=
  ⟨mass_of_weak hw,
    fun s => by simpa [← add_assoc] using (call_sub_of_weak hw s 0).add hc,
    fun s => by simpa [← add_assoc] using (put_sub_of_weak hw s 0).add hp⟩

variable {U : Ultrafilter ι}

private lemma compact_lim {X : Type*} [TopologicalSpace X] {g : ι → X}
    {S : Set X} (hS : IsCompact S) (he : ∀ᶠ i in (U : Filter ι), g i ∈ S) :
    ∃ x, Tendsto g U (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := hS.ultrafilter_le_nhds (U.map g) (le_principal_iff.mpr he)
  exact ⟨x,hx⟩

/-- Bounded zeroth and absolute first moment. -/
def Bdd (l : Filter ι) (f : ι → Law) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, (f i).mass + (f i).absMean ≤ C

lemma Escape.bdd (h : Escape l f m r d) : Bdd l f :=
  let ⟨_,he⟩ := exists_gt (m.mass + (m.absMean+r+d))
  ⟨_, (h.mass.add h.absMean).eventually_le_const he⟩

lemma Bdd.mono (h : Bdd l f) {l' : Filter ι} (hle : l' ≤ l) : Bdd l' f :=
  h.imp fun _ h => hle h

lemma Bdd.ultra_weak (h : Bdd U f) :
    ∃ m : Law, Tendsto (fun i => (f i).weak) U (𝓝 m.weak) := by
  obtain ⟨C,hC⟩ := h
  let t (j : ℕ) : ℝ := j + 1
  have ht j : 0 < t j := by unfold t; positivity
  let K j := Icc (-t j) (t j)
  have hu : Tendsto (fun j => (C / t j).toNNReal) atTop (𝓝 0) := by

    have ht' : Tendsto t atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hc : Continuous Real.toNNReal := by fun_prop
    simpa [Function.comp_def] using (hc.tendsto _).comp ((tendsto_const_nhds (x := C)).div_atTop ht')
  obtain ⟨μ, hμ⟩ : ∃ μ, Tendsto (fun i => (f i).weak) U (𝓝 μ) := by
    apply compact_lim (isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
      (K := K) C.toNNReal hu (fun _ => isCompact_Icc) (.inl inferInstance))
    filter_upwards [hC] with i hi
    constructor
    · rw [← NNReal.coe_le_coe, mass_weak]
      exact le_trans (by linarith [(f i).absMean_nonneg]) (Real.le_coe_toNNReal C)
    · intro j
      rw [← NNReal.coe_le_coe]
      apply le_trans _ (Real.le_coe_toNNReal _)
      rw [le_div_iff₀' (ht _)]
      calc
        _ ≤ t j * (f i).μ.real {x | t j ≤ |x|} :=
          mul_le_mul_of_nonneg_left (measureReal_mono (fun x (hx : x ∈ (K j)ᶜ) =>
            le_of_not_ge (fun he => hx (abs_le.mp he)))) (ht _).le
        _ ≤ (f i).absMean :=
          mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) (f i).int.abs _
        _ ≤ _ := by linarith [(f i).mass_nonneg]
  have hint : Integrable (fun x : ℝ => |x|) μ :=
    (weak_integrable hμ continuous_abs (fun _ => abs_nonneg _) (C := C)
      (hC.mono fun i hi => ⟨(f i).int.abs,
        show (f i).absMean ≤ C by linarith [(f i).mass_nonneg]⟩)).1
  exact ⟨⟨μ,hint.mono' (by fun_prop) (.of_forall fun _ => le_rfl)⟩,hμ⟩

lemma Escape.mono (h : Escape l f m r d) {k : Filter ι} (he : k ≤ l) : Escape k f m r d :=
  h.comp (j := id) (tendsto_id'.mpr he)

lemma Escape.weak (h : Escape l f m r d) :
    Tendsto (fun i => (f i).weak) l (𝓝 m.weak) := by
  rw [tendsto_iff_ultrafilter]
  intro U hu
  have he := h.mono hu
  obtain ⟨n,hn⟩ := he.bdd.ultra_weak
  have hn' : Escape U f n (m.call 0 + r - n.call 0) (m.put 0 + d - n.put 0) :=
    escape_of_weak hn (by simpa using he.call 0) (by simpa using he.put 0)
  rwa [(he.unique hn').1]

@[fun_prop] lemma continuous_weak : Continuous weak :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_id.law_escape.weak

lemma _root_.Filter.Tendsto.law_weak (h : Tendsto f l (𝓝 m)) :
    Tendsto (fun i => (f i).weak) l (𝓝 m.weak) := h.law_escape.weak

lemma Bdd.exists_escape (h : Bdd U f) : ∃ m r d, Escape U f m r d := by
  obtain ⟨m,hm⟩ := h.ultra_weak
  obtain ⟨C,hC⟩ := h
  obtain ⟨a,ha⟩ : ∃ a, Tendsto (fun i => (f i).call 0) U (𝓝 a) :=
    compact_lim (S := Icc 0 C) isCompact_Icc <|
      hC.mono fun i hi => ⟨call_nonneg .., by cash [(f i).absMean_eq,(f i).put_nonneg 0,(f i).mass_nonneg]⟩

  obtain ⟨b,hb⟩ : ∃ b, Tendsto (fun i => (f i).put 0) U (𝓝 b) :=
    compact_lim (S := Icc 0 C) isCompact_Icc <|
      hC.mono fun i hi => ⟨put_nonneg .., by cash [(f i).absMean_eq,(f i).call_nonneg 0,(f i).mass_nonneg]⟩
  exact ⟨m,a-m.call 0,b-m.put 0,
    escape_of_weak hm (by simpa using ha) (by simpa using hb)⟩

lemma ui_ultra_iff : UI U f ↔ ∃ m, Tendsto f U (𝓝 m) := by
  refine ⟨fun h => ?_, by rintro ⟨_,h⟩; exact h.law_ui⟩
  obtain ⟨m,r,d,he⟩ := Bdd.exists_escape h.bdd
  exact ⟨m,he.tendsto h⟩

lemma UI.tendsto (h : UI U f) : Tendsto f U (𝓝 (limUnder U f)) :=
  tendsto_nhds_limUnder (ui_ultra_iff.mp h)

lemma tendsto_ultra_iff : Tendsto f U (𝓝 m) ↔ UI U f ∧ limUnder U f = m :=
  ⟨fun h => ⟨h.law_ui,h.limUnder_eq⟩, by rintro ⟨h,rfl⟩; exact h.tendsto⟩

lemma tendsto_iff_ui_weak :
    Tendsto f l (𝓝 m) ↔ UI l f ∧ Tendsto (fun i => (f i).weak) l (𝓝 m.weak) := by
  refine ⟨fun h => ⟨h.law_ui,h.law_weak⟩, fun h => (tendsto_iff_ultrafilter ..).mpr fun U hu => ?_⟩
  have ht := (h.1.mono hu).tendsto
  rwa [weak_injective (tendsto_nhds_unique (h.2.mono_left hu) ht.law_weak)]

lemma tendsto_iff_weak_absMean :
    Tendsto f l (𝓝 m) ↔
      Tendsto (fun i => (f i).weak) l (𝓝 m.weak) ∧
      Tendsto (fun i => (f i).absMean) l (𝓝 m.absMean) := by
  refine ⟨fun h => ⟨h.law_weak,h.law_absMean⟩, fun ⟨hw,ha⟩ => ?_⟩
  apply escape_zero_iff.mp
  apply escape_of_weak hw <;> rw [add_zero] <;>
    exact weak_dominated hw (by fun_prop) continuous_abs (fun x => by cash)
      m.int.abs (.of_forall fun i => (f i).int.abs) ha

lemma _root_.Filter.Tendsto.law_integral (h : Tendsto f l (𝓝 m))
    {φ : ℝ → ℝ} (hφ : Continuous φ) {A B : ℝ} (hb : ∀ x, |φ x| ≤ A + B * |x|) :
    Tendsto (fun i => ∫ x, φ x ∂(f i).μ) l (𝓝 (∫ x, φ x ∂m.μ)) := by
  have hi (n : Law) := (integrable_const A).add (n.int.abs.const_mul B)
  apply weak_dominated h.law_weak hφ (by fun_prop) hb (hi m) (.of_forall fun _ => hi _)
  have e (n : Law) : (∫ x, A + B * |x| ∂n.weak) = n.mass * A + B * n.absMean := by
    rw [measure_weak, integral_add (integrable_const A) (n.int.abs.const_mul B),
      integral_const, integral_const_mul]
    rfl
  simp_rw [e]
  exact (h.law_mass.mul_const _).add (h.law_absMean.const_mul _)

private lemma ultra_aux {p : ℝ → ι → Prop} (hp : Monotone p)
    (h : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∃ c, ∀ᶠ i in (U : Filter ι), p c i) :
    ∃ c, ∀ᶠ i in l, p c i := by
  by_contra! hn
  let k c := l ⊓ 𝓟 {i | ¬p c i}
  have hk : Antitone k := fun _ _ he =>
    inf_le_inf le_rfl (principal_mono.mpr (fun i => mt (hp he i)))
  obtain ⟨U, hu⟩ := exists_ultrafilter_iff.mpr
    ((iInf_neBot_iff_of_directed' hk.directed_ge).mpr fun c => frequently_iff_neBot.mp (hn c))
  obtain ⟨c,hc⟩ := h U ((hu.trans (iInf_le _ 0)).trans inf_le_left)
  have hd : ∀ᶠ i in (U : Filter ι), ¬p c i :=
    le_principal_iff.mp ((hu.trans (iInf_le _ c)).trans inf_le_right)
  obtain ⟨i,a,b⟩ := (hc.and hd).exists
  exact b a

lemma ui_iff_ultra : UI l f ↔ ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → UI U f :=
  ⟨fun h _ => h.mono, fun h =>
    ⟨ultra_aux (fun _ _ he _ hi => hi.trans he) (fun U hu => (h U hu).1),
      fun ε hε => ultra_aux (fun _ _ he _ hi =>
        le_trans (add_le_add (call_anti _ he) (put_mono _ (neg_le_neg he))) hi)
        (fun U hu => (h U hu).2 ε hε)⟩⟩

lemma UI.add (h : UI l f) (k : UI l g) : UI l (fun i => f i + g i) :=
  ui_iff_ultra.mpr fun _ hu => ((h.mono hu).tendsto.add (k.mono hu).tendsto).law_ui

lemma UI.smul {c : ι → ℝ≥0} {a : ℝ≥0} (h : UI l f) (hc : Tendsto c l (𝓝 a)) :
    UI l (fun i => c i • f i) :=
  ui_iff_ultra.mpr fun _ hu => ((hc.mono_left hu).smul (h.mono hu).tendsto).law_ui

lemma UI.rev (h : UI l f) : UI l (fun i => (f i).rev) :=
  ui_iff_ultra.mpr fun _ hu => (h.mono hu).tendsto.law_rev.law_ui

lemma UI.scale {c : ι → ℝ} {a : ℝ} (h : UI l f) (hc : Tendsto c l (𝓝 a)) :
    UI l (fun i => (f i).scale (c i)) :=
  ui_iff_ultra.mpr fun _ hu => ((h.mono hu).tendsto.law_scale (hc.mono_left hu)).law_ui

lemma UI.of_le (h : UI l f) (hm : ∀ᶠ i in l, (g i).mass ≤ (f i).mass)
    (hc : ∀ s, ∀ᶠ i in l, (g i).call s ≤ (f i).call s)
    (hp : ∀ s, ∀ᶠ i in l, (g i).put s ≤ (f i).put s) :
    UI l g := by
  obtain ⟨C,hC⟩ := h.1
  refine ⟨⟨C,hm.mp (hC.mono fun _ h h' => h'.trans h)⟩, fun ε hε => ?_⟩

  obtain ⟨T,hT⟩ := h.2 ε hε
  use T
  filter_upwards [hc T,hp (-T),hT] with i ha hb he
  exact (add_le_add ha hb).trans he

/-!
# Convolution convergence

Even with escapes, explicit defects at both ends. Key estimate:
pointwise convergence of call curves with escaped dollar constant
upgrades to uniform convergence with linear weight.
-/

lemma Escape.local_call (h : Escape l f m r d) :
    TendstoLocallyUniformly (fun i => (f i).call) (fun s => m.call s + r) l := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun s => ?_
  exact ((((m.continuous_call.tendsto s).comp tendsto_snd).add_const r).prodMk_nhds
    ((h.comp tendsto_fst).call' tendsto_snd)).mono_right (nhds_le_uniformity _)

lemma call_approx (m : Law) (s : ℝ) :
    |m.call s - m.mass * max (-s) 0| ≤ m.absMean := by
  rw [call, mass, ← smul_eq_mul, ← integral_const,
      ← integral_sub (m.call_int _) (integrable_const _)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((m.call_int _).sub (integrable_const _)).abs m.int.abs
  intro x
  change |max (x - s) 0 - max (-s) 0| ≤ |x|
  cash

lemma call_diff_approx (m n : Law) (s r : ℝ) :
    |m.call s - (n.call s + r)| ≤
      (m.absMean + n.absMean + |r|) + |m.mass-n.mass| * |s| := by
  have : |(m.mass-n.mass) * max (-s) 0| ≤ |m.mass-n.mass| * |s| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by cash) (abs_nonneg _)

  obtain ⟨a,b⟩ := abs_le.mp (m.call_approx s)
  obtain ⟨c,d⟩ := abs_le.mp (n.call_approx s)
  obtain ⟨e,f⟩ := abs_le.mp this
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self r, neg_le_abs r]

lemma Escape.uniform_call (h : Escape l f m r d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ s : ℝ, |(f i).call s - (m.call s + r)| ≤ ε * (1 + |s|) := by
  obtain ⟨C,hC⟩ := exists_gt ((m.absMean+r+d)+m.absMean+|r|)
  let R := C / (ε/2)
  filter_upwards [((h.absMean.add_const _).add_const _).eventually_le_const hC,
    Metric.tendsto_nhds.mp h.mass (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp h.local_call (Icc (-R) R) isCompact_Icc)
      ε hε] with i hc hm hk s
  rcases le_total |s| R with hs|hs
  · have e := hk s (abs_le.mp hs)
    rw [dist_comm, Real.dist_eq] at e
    exact e.le.trans (le_mul_of_one_le_right hε.le (by linarith [abs_nonneg s]))
  · apply (call_diff_approx ..).trans
    rw [Real.dist_eq] at hm
    linarith [(div_le_iff₀ (by positivity : 0 < ε/2)).mp hs,
      mul_le_mul_of_nonneg_right hm.le (abs_nonneg s)]

lemma Escape.uniform_put (h : Escape l f m r d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ s : ℝ, |(f i).put s - (m.put s + d)| ≤ ε * (1 + |s|) :=
  (h.rev.uniform_call hε).mono fun _ hi s => by simpa using hi (-s)

lemma call_mul_diff_le (g : Law) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, |m.call s - (n.call s+r)| ≤ C * (1+|s|)) (s : ℝ) :
    |(g*m).call s - (g*n).call s - g.mass*r| ≤
      C * (g.mass*(1+|s|) + g.absMean) := by
  have e : Integrable (fun x => m.call (s-x) - n.call (s-x)) g.μ :=
    (g.call_mul_int m s).sub (g.call_mul_int n s)
  rw [call_mul, call_mul, ← integral_sub (g.call_mul_int m s) (g.call_mul_int n s),
    mass, ← smul_eq_mul, ← integral_const, ← integral_sub e (integrable_const _),
    ← smul_eq_mul (g.μ.real _), ← integral_const, absMean, ← integral_add (integrable_const _) g.int.abs,
    ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (e.sub (integrable_const _)).abs
    (((integrable_const _).add g.int.abs).const_mul _)
  intro x
  change |m.call (s-x) - n.call (s-x) - r| ≤ C * (1 + |s| + |x|)
  rw [sub_sub]
  exact (h _).trans (mul_le_mul_of_nonneg_left (by cash) hC)

lemma Escape.call_mul_sub (h : Escape l f m r d) (k : Escape l g n r' d') (s : ℝ) :
    Tendsto (fun i => (g i * f i).call s - (g i * m).call s) l (𝓝 (n.mass*r)) := by
  suffices Tendsto (fun i => (g i * f i).call s - (g i * m).call s - (g i).mass*r)
      l (𝓝 0) by simpa using this.add (k.mass.mul_const r)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B,hB⟩ := exists_gt (max (n.mass*(1+|s|)+(n.absMean+r'+d')) 0)
  obtain ⟨hb,hb'⟩ := max_lt_iff.mp hB
  have hδ := div_pos hε hb'
  filter_upwards [h.uniform_call hδ,
    ((k.mass.mul_const _).add k.absMean).eventually_lt_const hb] with i hi hm
  rw [Real.dist_eq, sub_zero]
  apply (call_mul_diff_le _ hδ.le hi _).trans_lt
  exact (mul_lt_mul_of_pos_left hm hδ).trans_eq (div_mul_cancel₀ _ hb'.ne')

lemma Escape.mul (h : Escape l f m r d) (k : Escape l g n r' d') :
    Escape l (fun i => f i * g i) (m*n)
      (r*n.mass + m.mass*r') (d*n.mass + m.mass*d') := by
  refine escape_of_call (by simpa using h.mass.mul k.mass) ?_ (fun s => ?_)
  · have hh := (h.mean.mul k.mass).add (h.mass.mul k.mean)
    simp_rw [mean_mul]
    convert hh using 2; ring

  · have hn : Escape l (fun _ => n) n 0 0 := tendsto_const_nhds.law_escape
    rw [show (m*n).call s + (r*n.mass + m.mass*r') = m.mass*r' + n.mass*r + (m*n).call s by ring]
    exact (((k.call_mul_sub h s).add (h.call_mul_sub hn s)).add_const _).congr fun i => by
      rw [mul_comm n (f i), mul_comm n m]
      ring

instance : ContinuousMul Law where
  continuous_mul := continuous_iff_continuousAt.mpr fun p => by
    have h := tendsto_id (x := 𝓝 p)
    apply escape_zero_iff.mp
    simpa using h.fst_nhds.law_escape.mul h.snd_nhds.law_escape

lemma UI.mul (h : UI l f) (k : UI l g) : UI l (fun i => f i * g i) :=
  ui_iff_ultra.mpr fun _ hu => ((h.mono hu).tendsto.mul (k.mono hu).tendsto).law_ui

/-! ## Dense strikes -/

lemma call_limit_dense {C : ℝ → ℝ} (hC : Continuous C) {S : Set ℝ} (hS : Dense S)
    (hc : ∀ t ∈ S, Tendsto (fun i => (f i).call t) l (𝓝 (C t))) (s : ℝ) :
    Tendsto (fun i => (f i).call s) l (𝓝 (C s)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp ((hC.tendsto s).eventually_const_lt hb)
    obtain ⟨t,ht,lt,gt⟩ := hS.exists_between (show s < s+ε by linarith)
    have : b < C t := he (by cash)
    exact ((hc t ht).eventually_const_lt this).mono fun _ h => h.trans_le (call_anti _ lt.le)
  · intro b hb
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp ((hC.tendsto s).eventually_lt_const hb)
    obtain ⟨t,ht,lt,gt⟩ := hS.exists_between (show s-ε < s by linarith)
    have : C t < b := he (by cash)
    exact ((hc t ht).eventually_lt_const this).mono fun _ h => (call_anti _ gt.le).trans_lt h

lemma ratEmbedding : Topology.IsEmbedding (fun m : Law => (m.mass,m.mean,fun t : ℚ => m.call t)) := by
  let g := fun m : Law => (m.mass,m.mean,fun t : ℚ => m.call t)
  change Topology.IsEmbedding g
  apply Topology.IsInducing.isEmbedding
  rw [Topology.isInducing_iff_nhds]

  intro m
  apply le_antisymm
  · exact tendsto_iff_comap.mp (tendsto_id.law_mass.prodMk_nhds
      (tendsto_id.law_mean.prodMk_nhds (tendsto_pi_nhds.mpr fun _ => tendsto_id.law_call _)))
  · have h : Tendsto g (comap g (𝓝 (g m))) (𝓝 (g m)) := tendsto_iff_comap.mpr le_rfl
    apply tendsto_id'.mp
    refine tendsto_iff.mpr ⟨h.fst_nhds, h.snd_nhds.fst_nhds,
      call_limit_dense m.continuous_call Rat.denseRange_cast ?_⟩
    rintro _ ⟨q,rfl⟩
    exact tendsto_pi_nhds.mp h.snd_nhds.snd_nhds q

instance : SecondCountableTopology Law := ratEmbedding.secondCountableTopology

instance : TopologicalSpace.MetrizableSpace Law := ratEmbedding.metrizableSpace

/-!
# Stability of tails and moments

Tails via weak convergence only. Lower/upper semicontinuity, convergence at
non-atoms, preservation of stochastic dominance. Also splitting with law
convergence.

Second moments lower semicontinuous, bound gives UI when masses bounded.
-/

variable {t : ι → ℝ} {s x : ℝ}

lemma tail_le_of_weak [l.NeBot] (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak))
    (hk : Tendsto (fun i => (g i).weak) l (𝓝 n.weak))
    (hle : ∀ᶠ i in l, (f i).tail ≤ (g i).tail) :
    m.tail ≤ n.tail :=
  tail_le_iff_call_sub_le.mpr fun _ _ h =>
    le_of_tendsto_of_tendsto (call_sub_of_weak hw _ _) (call_sub_of_weak hk _ _)
      (hle.mono fun _ hi => call_sub_le_of_tail_le hi h)

lemma tail_lower (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak))
    (ht : Tendsto t l (𝓝 s)) (hx : x < m.tail s) :
    ∀ᶠ i in l, x < (f i).tail (t i) := by
  obtain ⟨a,ha,ha'⟩ := ((m.tail_right s |>.eventually_const_lt hx).and self_mem_nhdsWithin).exists
  obtain ⟨b,hb,hb'⟩ := ((m.secant_right a |>.eventually_const_lt ha).and self_mem_nhdsWithin).exists

  change a < b at hb'
  filter_upwards [ht.eventually_le_const ha',
    ((call_sub_of_weak hw a b).div_const (b-a)).eventually_const_lt hb] with i hi hc
  exact hc.trans_le (((div_le_iff₀ (sub_pos.mpr hb')).mpr ((f i).call_sub_mem hb'.le).2).trans
    ((f i).tail_anti hi))

lemma tail_upper (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak))
    (ht : Tendsto t l (𝓝 s)) (hx : m.tail' s < x) :
    ∀ᶠ i in l, (f i).tail' (t i) < x := by
  obtain ⟨a,ha,ha'⟩ := ((m.tail'_left s |>.eventually_lt_const hx).and self_mem_nhdsWithin).exists
  obtain ⟨b,hb,hb'⟩ := ((m.secant_left a |>.eventually_lt_const ha).and self_mem_nhdsWithin).exists
  change b < a at hb'
  filter_upwards [ht.eventually_const_le ha',
    ((call_sub_of_weak hw b a).div_const (a-b)).eventually_lt_const hb] with i hi hc
  exact ((f i).tail'_anti hi).trans_lt
    (((le_div_iff₀ (sub_pos.mpr hb')).mpr ((f i).call_sub_mem hb'.le).1).trans_lt hc)

lemma tail_tendsto (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak))
    (ht : Tendsto t l (𝓝 s)) (hj : m.tail s = m.tail' s) :
    Tendsto (fun i => (f i).tail (t i)) l (𝓝 (m.tail s)) :=
  tendsto_order.mpr ⟨fun _ => tail_lower hw ht, fun _ hx =>
    (tail_upper hw ht (hj.symm.trans_lt hx)).mono fun _ hi => (tail_le_tail' ..).trans_lt hi⟩

lemma tail'_tendsto (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak))
    (ht : Tendsto t l (𝓝 s)) (hj : m.tail s = m.tail' s) :
    Tendsto (fun i => (f i).tail' (t i)) l (𝓝 (m.tail' s)) :=
  tendsto_order.mpr ⟨fun _ hx =>
    (tail_lower hw ht (hx.trans_eq hj.symm)).mono (fun _ hi => hi.trans_le (tail_le_tail' ..)),
    fun _ => tail_upper hw ht⟩

lemma tendsto_of_add {k : ι → Law} {q : Law}
    (h : Tendsto f l (𝓝 m)) (hk : Tendsto k l (𝓝 q))
    (hi : ∀ᶠ i in l, f i + g i = k i) (he : m + n = q) :
    Tendsto g l (𝓝 n) := by
  subst q
  refine tendsto_iff.mpr ⟨?_,?_,fun s => ?_⟩
  · have hh := hk.law_mass.sub h.law_mass
    rw [mass_add, add_sub_cancel_left] at hh
    exact hh.congr' (hi.mono fun i e => by rw [← e, mass_add, add_sub_cancel_left])
  · have hh := hk.law_mean.sub h.law_mean
    rw [mean_add, add_sub_cancel_left] at hh
    exact hh.congr' (hi.mono fun i e => by rw [← e, mean_add, add_sub_cancel_left])
  · have hh := (hk.law_call s).sub (h.law_call s)
    rw [call_add, add_sub_cancel_left] at hh
    exact hh.congr' (hi.mono fun i e => by rw [← e, call_add, add_sub_cancel_left])

lemma call_high {p : Law} (e : m + n = p) (hm : m.Lower s) (hn : n.Upper s) (a : ℝ) :
    m.call a = p.call (max s a) + max (s-a) 0 * m.mass := by
  rcases le_total s a with h|h
  · rw [call_eq_of_high e hn h, max_eq_right h, max_eq_right (sub_nonpos.mpr h), zero_mul, add_zero]
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), call_split e hm hn]
    linarith [m.call_sub_put a, hm.put h]

lemma tendsto_high {k : ι → Law} {p : Law}
    (hi : ∀ᶠ i in l, f i + g i = k i ∧ (f i).Lower (t i) ∧ (g i).Upper (t i))
    (he : m + n = p) (hm : m.Lower s) (hn : n.Upper s)
    (ht : Tendsto t l (𝓝 s)) (hk : Tendsto k l (𝓝 p))
    (hf : Tendsto (fun i => (f i).mass) l (𝓝 m.mass)) : Tendsto f l (𝓝 m) := by
  refine tendsto_iff.mpr ⟨hf, ?_, fun a => ?_⟩
  · rw [← sub_add_cancel m.mean (s*m.mass), ← call_split he hm hn]
    exact ((hk.law_call' ht).add (ht.mul hf)).congr'
      (hi.mono fun i h => sub_eq_iff_eq_add.mp (call_split h.1 h.2.1 h.2.2).symm |>.symm)
  · rw [call_high he hm hn]
    exact ((hk.law_call' (ht.max tendsto_const_nhds)).add
      (((ht.sub_const a).max tendsto_const_nhds).mul hf)).congr'
        (hi.mono fun i h => (call_high h.1 h.2.1 h.2.2 a).symm)

lemma tendsto_restrict_Ioi (h : Tendsto f l (𝓝 m)) (ht : Tendsto t l (𝓝 s))
    (hj : m.tail s = m.tail' s) :
    Tendsto (fun i => (f i).restrict (Ioi (t i))) l (𝓝 (m.restrict (Ioi s))) :=
  tendsto_high (g := fun i => (f i).restrict (Iic (t i)))
    (.of_forall fun i => ⟨restrict_Ioi_add .., restrict_Ioi_lower .., restrict_Iic_upper ..⟩)
    (restrict_Ioi_add ..) (restrict_Ioi_lower ..) (restrict_Iic_upper ..) ht h
    (by simpa [tail] using tail_tendsto h.law_weak ht hj)

lemma tendsto_restrict_Iic (h : Tendsto f l (𝓝 m)) (ht : Tendsto t l (𝓝 s))
    (hj : m.tail s = m.tail' s) :
    Tendsto (fun i => (f i).restrict (Iic (t i))) l (𝓝 (m.restrict (Iic s))) :=
  tendsto_of_add (tendsto_restrict_Ioi h ht hj) h (.of_forall fun _ => restrict_Ioi_add ..)
    (restrict_Ioi_add ..)

lemma tendsto_restrict_Ici (h : Tendsto f l (𝓝 m)) (ht : Tendsto t l (𝓝 s))
    (hj : m.tail s = m.tail' s) :
    Tendsto (fun i => (f i).restrict (Ici (t i))) l (𝓝 (m.restrict (Ici s))) :=
  tendsto_high (g := fun i => (f i).restrict (Iio (t i)))
    (.of_forall fun i => ⟨restrict_Ici_add .., restrict_Ici_lower .., restrict_Iio_upper ..⟩)
    (restrict_Ici_add ..) (restrict_Ici_lower ..) (restrict_Iio_upper ..) ht h
    (by simpa [tail'] using tail'_tendsto h.law_weak ht hj)

lemma tendsto_restrict_Iio (h : Tendsto f l (𝓝 m)) (ht : Tendsto t l (𝓝 s))
    (hj : m.tail s = m.tail' s) :
    Tendsto (fun i => (f i).restrict (Iio (t i))) l (𝓝 (m.restrict (Iio s))) :=
  tendsto_of_add (tendsto_restrict_Ici h ht hj) h (.of_forall fun _ => restrict_Ici_add ..)
    (restrict_Ici_add ..)

lemma eSecond_lsc : LowerSemicontinuous eSecond :=
  (weak_lsc (φ := fun x : ℝ => x^2) (by fun_prop) (fun _ => sq_nonneg _)).comp continuous_weak

lemma second_le_limit [l.NeBot] (hw : Tendsto (fun i => (f i).weak) l (𝓝 m.weak))
    {C : ℝ} (hb : ∀ᶠ i in l, (f i).Sq ∧ (f i).second ≤ C) :
    m.Sq ∧ m.second ≤ C :=
  weak_integrable (φ := fun x : ℝ => x^2) hw (by fun_prop) (fun _ => sq_nonneg _) hb

lemma ui_of_second {A B : ℝ}
    (hm : ∀ᶠ i in l, (f i).mass ≤ A) (hs : ∀ᶠ i in l, (f i).Sq ∧ (f i).second ≤ B) : UI l f := by
  refine ⟨⟨_,hm⟩, fun ε hε => ?_⟩
  obtain ⟨t,ht⟩ := exists_gt (max 0 (B/(4*ε)))
  obtain ⟨ht,hb⟩ := max_lt_iff.mp ht
  exact ⟨t, hs.mono fun i h => le_of_mul_le_mul_left
    ((call_put_le_second h.1 ht.le).trans (h.2.trans (by cash))) (by positivity)⟩

lemma isCompact_second (A B : ℝ) :
    IsCompact {m : Law | m.mass ≤ A ∧ m.Sq ∧ m.second ≤ B} := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro U hu
  rw [le_principal_iff] at hu
  change ∀ᶠ m in (U : Filter Law), m.mass ≤ A ∧ m.Sq ∧ m.second ≤ B at hu
  have hm : ∀ᶠ m in (U : Filter Law), m.mass ≤ A := hu.mono fun _ => And.left
  have hs : ∀ᶠ m in (U : Filter Law), m.Sq ∧ m.second ≤ B := hu.mono fun _ => And.right
  obtain ⟨m,h⟩ := ui_ultra_iff.mp (ui_of_second (f := id) hm hs)
  exact ⟨m,⟨le_of_tendsto h.law_mass hm, second_le_limit h.law_weak hs⟩,h⟩

end OAI.NumberTheory.BSD.Law
