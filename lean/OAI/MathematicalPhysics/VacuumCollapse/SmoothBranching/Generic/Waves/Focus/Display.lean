module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.EikBuilder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericWavesFocusStationary
public import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Showing waves and testing

Nonstationary phase applied to local waves and oscillatory integrals,
against smooth real-linear tests. Also physical-domain estimates for
waves displayed as integrals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Ultra.Extensions
open scoped Extensions.Matrix Ultra.Auction

open Set Filter WJ Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open MeasureTheory

section Testing
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

def complexTest (a : E →L[ℝ] ℝ) (v : E) : ℂ :=
  (a v : ℂ) - Complex.I * (a (Complex.I • v) : ℂ)

lemma complexTest_re (z : ℂ) (a : E →L[ℝ] ℝ) (v : E) :
    (z * complexTest a v).re = a (z • v) := by
  conv_rhs => rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  simp [complexTest]

theorem test_cost (μ : Measure X) [μ.IsAddHaarMeasure]
    {φ : Hy (X → ℝ)} {u : Hy (X → E)} {test : Hy (X → E →L[ℝ] ℝ)}
    {B : Hy ℝ} {k : ℕ} {S} (hS : IsCompact S)
    (hs : Ev (∀ x, test x ≠ 0 → u x ≠ 0 → x ∈ S))
    (h : ∀ x : Hy X, Ev (x ∈ S) →
      JetAt .base (k+1) 1 φ x ∧ 1 ≲ ‖fderiv ℝ φ x‖ ∧
      JetAt .base k B (demod φ u) x ∧ JetAt .base k 1 test x) :
    (∫ x, test x (u x) ∂μ) ≲ B/K^k := by
  let a : Hy (X → ℂ) := fun x => complexTest (test x) (demod φ u x)
  have aj (x : Hy X) (hx : Ev (x ∈ S)) : JetAt .base k B a x := by
    obtain ⟨-, -, hu, ht⟩ := h x hx
    have j := hu.map ((ContinuousLinearMap.lsmul ℝ ℂ) Complex.I)
    let L := ((ContinuousLinearMap.mul ℝ ℂ) Complex.I).comp Complex.ofRealCLM
    exact (((ht.clm_apply hu (.const _)).map Complex.ofRealCLM).sub
      ((ht.clm_apply j (.const _)).map L)).mono (by aprice [])
  have sp : Ev (Function.support a ⊆ S) := hs.mono fun hs x hx =>
    hs x (fun e => hx (by simp [a,complexTest,e])) (fun e => hx (by simp [a,complexTest,demod,e]))
  have q := nonstationary_jet μ K (Budget.PowClosed.const (b := .base) k)
    (ev_const.mpr hS) sp (φ := φ) (A := B) fun x hx => by
      have hy : Ev (x ∈ S) := (hx.and sp).mono fun p => closure_minimal p.2 hS.isClosed p.1
      exact ⟨(h x hy).1, by aprice [(h x hy).2.1], aj x hy⟩
  let b : Hy (X → ℂ) := fun x => tone (φ x) * a x
  have hc : Ev (∀ x ∈ S, ContinuousAt b x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ((modulate_jet ((h x hx).1.of_le (.of_forall (by omega))) (aj x hx)).cd).mono
        fun hd => hd.continuousAt
  have e : Ev (|∫ x, test x (u x) ∂μ| ≤ ‖∫ x, Complex.exp (Complex.I*K*(φ x)) • a x ∂μ‖) := by
    filter_upwards [sp, hc] with i sp hc
    have hb : Integrable b μ := NSP.integ hS hc fun x hx => by
      have : a x = 0 := by_contra fun he => hx (sp he)
      simp [b,this]
    have re x : Complex.re (b x) = test x (u x) := by
      simp only [b,a,complexTest_re]
      rw [← modulate, modulate_demod]
    have eq : (fun x => Complex.exp (Complex.I*K*(φ x)) • a x) = b := by
      funext x
      simp [b,tone,mul_assoc, mul_comm _ Complex.I]
    rw [eq]
    have id := integral_re hb
    simp only [RCLike.re_eq_complex_re, re] at id
    rw [id]
    exact Complex.abs_re_le_norm _
  aprice [q, K_one, e]

theorem test_small (μ : Measure X) [μ.IsAddHaarMeasure]
    {φ : X → ℝ} {u : Hy (X → E)} {test : X → E →L[ℝ] ℝ} {B : Hy ℝ}
    {S} (hS : IsCompact S)
    (hs : Ev (∀ x, test x ≠ 0 → u x ≠ 0 → x ∈ S))
    (hp : ∀ x ∈ S, ContDiffAt ℝ ∞ φ x ∧ fderiv ℝ φ x ≠ 0)
    (ht : ContDiff ℝ ∞ test) (hb : B ≲[poly] 1)
    (hu : Amp S B (demod φ u)) :
    (∫ x, test x (u x) ∂μ) ≺[poly] 1 := by
  obtain ⟨d, hd, h⟩ := huge_K.bound_poly_iff.mp hb
  obtain ⟨d₀,e⟩ := std_zero_iff.mp hd
  obtain ⟨n,hn⟩ := exists_nat_gt d₀
  have b : Ev (|B| ≤ K^n) := by
    filter_upwards [h,e] with i h e
    rw [e, abs_one, mul_one] at h
    rw [← Real.rpow_natCast]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le one_le_K hn.le)
  refine rapid.mpr fun k => ?_
  suffices q : (∫ x, test x (u x) ∂μ) ≲ B/K^(n+k) by aprice [b, q, K_one]
  refine test_cost μ (φ := φ) hS hs fun z hz => ?_
  obtain ⟨x,hx,hz⟩ := hS.exists_near hz
  refine ⟨AllJetAt.of_near (hp x hx).1 hz _, ?_, hu z ⟨x,hx,hz⟩ _, .of_near
    ((ht.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hz⟩
  have hn := hz.map (((hp x hx).1.fderiv_right (m := 0) (by decide)).continuousAt.norm)
  by_contra h
  have hn0 := near_zero_iff.mpr h
  exact (norm_ne_zero_iff.mpr (hp x hx).2) (tendsto_nhds_unique hn.tendsto hn0.tendsto)

theorem fades_simple {x : V 4} {φ : V 4 → ℝ} {B : Hy ℝ} {u : Hy (V 4 → E)}
    {U} (hx : U ∈ 𝓝 x)
    (hp : ∀ y ∈ U, ContDiffAt ℝ ∞ φ y ∧ fderiv ℝ φ y ≠ 0) (hb : B ≲[poly] 1)
    (hu : Amp U B (demod φ u)) : Fades u x := by
  obtain ⟨S, ⟨hx',hS⟩,hs⟩ := (compact_basis_nhds _).mem_iff.mp hx
  refine ⟨S,hx', ?_, fun a ha _ sa => test_small volume (φ := φ) hS
    (.of_forall fun _ h _ => sa (subset_tsupport _ h))
    (fun _ hy => hp _ (hs hy)) ha hb (hu.restrict hs)⟩
  exact ev_forall.mpr fun z => ev_imp.mpr fun hz => by
    obtain ⟨y,hy,hyz⟩ := hS.exists_near hz
    have hm := modulate_jet (AllJetAt.of_near (hp y (hs hy)).1 hyz 0) (hu z ⟨y,hs hy,hyz⟩ 0)
    simp only [modulate_demod] at hm
    exact hm.cd.mono fun h => h.continuousAt.continuousWithinAt

end Testing

theorem fadesProvider : FadesAPI where
  estimate hS hs h := test_cost _ hS hs h
  nonstationary {E} _ _ {u} {x} {φ} {B} hp hg hb hu := by
    have hd : fderiv ℝ φ x ≠ 0 := fun e => hg (by ext; simp [grad,pd,e])
    have hn := (hp.self_of_nhds.fderiv_right (m := 0) (by decide)).continuousAt.eventually_ne hd
    exact fades_simple (show {y | _} ∈ 𝓝 x from ((hp.and hn).and hu))
      (fun _ hy => hy.1) hb fun z ⟨_,hy,hz⟩ => hy.2 z hz

/-! ## Compact displays -/

def front : Physical (V 4 × V 4) := ContinuousLinearMap.inl ℝ _ _

lemma front_d (x w : V 4) : HasFDerivAt (fun y => (y,w)) front x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const w x)

variable {S U : Set (V 4)}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def display (S : Set (V 4)) (n : ℝ) (f : V 4 × V 4 → E) (x : V 4) :=
  n • ∫ w in S, f (x,w)

lemma j_integrable (hc : IsCompact S) {x : V 4} {f : V 4 × V 4 → E}
    (hf : ∀ w ∈ S, ContDiffAt ℝ 2 f (x,w)) :
    IntegrableOn (fun w => front.j f (x,w)) S := by
  refine ContinuousOn.integrableOn_compact hc fun w hw => ?_
  have j : ContinuousAt (front.j f) (x,w) :=
    .prodMk ((hf w hw).continuousAt.prodMk (continuousAt_pi.mpr fun i =>
      (front.d_cd (hf w hw) (m := 1) (by decide) i).continuousAt))
      (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
        (front.d_cd (front.d_cd (hf w hw) (m := 1) (by decide) k) (m := 0)
          (by decide) i).continuousAt)
  exact (j.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

open ContinuousLinearMap

lemma j_display [CompleteSpace E] (hc : IsCompact S) {x : V 4} {f : V 4 × V 4 → E}
    (hf : ∀ w ∈ S, ContDiffAt ℝ 2 f (x,w)) (n : ℝ) :
    j2 (display S n f) x = n • ∫ w in S, front.j f (x,w) := by
  have read (p : Jet2 E →L[ℝ] E) (l : List (Fin 4)) (le : (l.length : ℕ∞ω) ≤ 2)
      (hp : ∀ f, p (j2 f x) = pds l f x) :
      p (j2 (display S n f) x) = p (n • ∫ w in S, front.j f (x,w)) := by
    rw [hp, map_smul, ← integral_comp_comm p (j_integrable hc hf)]
    rw [show display S n f = n • (fun x => ∫ w in S, f (x,w)) from rfl,
      pds_const_smul,
      pds_setIntegral_compact (f := fun x w => f (x,w)) hc l (fun w hw => (hf w hw).of_le le)]
    congr 1
    exact setIntegral_congr_fun hc.measurableSet fun w hw => by
      rw [← hp, ← front.realize (g := fun y => (y,w)) (hf w hw) (fun y => front_d y w)]
      rfl
  let p1 (i : Fin 4) : (Fin 4 → E) →L[ℝ] E := ContinuousLinearMap.proj i
  let p2 (i : Fin 4) : Hess E →L[ℝ] (Fin 4 → E) := ContinuousLinearMap.proj i
  exact Prod.ext (Prod.ext
    (read ((fst ℝ _ _).comp (fst ℝ _ _)) [] (by decide) (fun _ => rfl))
    (funext fun i => read ((p1 i).comp ((snd ℝ _ _).comp (fst ℝ _ _))) [i]
      (show (↑(1:ℕ):ℕ∞ω) ≤ 2 by decide) (fun _ => rfl)))
    (funext fun i => funext fun j => read ((p1 j).comp ((p2 i).comp (snd ℝ _ _))) [i,j]
      (show (↑(2:ℕ):ℕ∞ω) ≤ 2 by decide) (fun _ => rfl))

lemma pair_inRegion {x : Hy (V 4)} (hx : InRegion U x) (hc : IsCompact S)
    {w : Hy (V 4)} (hw : Ev (w ∈ S)) : InRegion (U ×ˢ S) (x,w) := by
  obtain ⟨_, hy, hx⟩ := hx
  obtain ⟨_, hz, hw⟩ := hc.exists_near hw
  exact ⟨(_, _), ⟨hy,hz⟩, hx.prodMk hw⟩

variable {f : Hy (V 4 × V 4 → E)} {n : Hy ℝ}

lemma Mild.slice (hf : Mild (U ×ˢ S) f) (hc : IsCompact S)
    {x : Hy (V 4)} (hx : InRegion U x) (k : ℕ) :
    Ev (∀ w ∈ S, ContDiffAt ℝ k f (x,w)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hw => hf.cd k (pair_inRegion hx hc hw)

lemma Mild.display (hf : Mild (U ×ˢ S) f) (hc : IsCompact S) (hn : n ≲ K^2) :
    Mild U (display S n f) := by
  have hn' : ‖n‖ ≲[poly] 1 := by aprice [hn, K_poly]
  intro x hx k
  have integral := JetAt.setIntegral_compact (μ := volume) (f := fun x w => f (x,w))
    (ev_const.mpr hc) fun _ hw => hf _ (pair_inRegion hx hc hw) k
  exact ((JetAt.const hn').smul integral (.const _)).mono (by aprice [])

lemma Dust.display (hf : Dust (U ×ˢ S) f) (hc : IsCompact S) (hn : n ≲ K^2) :
    Dust U (display S n f) := by
  have hn' : ‖n‖ ≲[Budget.base] K^2 := by aprice [hn]
  refine dust.mpr fun d x hx k => ?_
  have integral := JetAt.setIntegral_compact (μ := volume) (f := fun x w => f (x,w))
    (ev_const.mpr hc) fun _ hw => hf.amp (d+2) _ (pair_inRegion hx hc hw) k
  exact ((JetAt.const hn').smul integral (.const _)).mono (by aprice [])

end

open Current

variable {ι : Type} [Fintype ι]

def frontWave (l : V 4 → LC ι ℝ) := front.wave (l ∘ Prod.fst)

lemma emit_display (hc : IsCompact S) {x} {f : SectionC (V 4 × V 4) ι}
    (hf : ∀ w ∈ S, ContDiffAt ℝ 2 f (x,w)) (l) (n : ℝ) :
    emit l (display S n f) x = display S n (frontWave l f) x ∧
    IntegrableOn (fun w => frontWave l f (x,w)) S := by
  let L := LC.residL _ _ (l x).toComplex
  have hi := j_integrable hc hf
  refine ⟨?_, L.integrable_comp hi⟩
  rw [emit, j_display hc hf, ← LC.residL_apply, map_smul, ← L.integral_comp_comm hi]
  rfl

lemma coupled_display (hc : IsCompact S)
    {u v : Hy (SectionC (V 4 × V 4) ι)}
    (hu : Mild (U ×ˢ S) u) (hv : Mild (U ×ˢ S) v)
    {l m : V 4 → LC ι ℝ}
    (hr : Dust (U ×ˢ S) (frontWave l u + frontWave m v))
    {n : Hy ℝ} (hn : n ≲ K^2) :
    Dust U (emit l (display S n u) + emit m (display S n v)) := by
  refine (hr.display hc hn).congr fun x hx => ?_
  filter_upwards [hu.slice hc hx 2, hv.slice hc hx 2] with i hu hv
  obtain ⟨e, a⟩ := emit_display hc hu l n
  obtain ⟨f, b⟩ := emit_display hc hv m n
  simp only [Pi.add_apply, e, f, display, integral_add a b, smul_add]

/-! ## Fading displays -/
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem haar : ((volume.prod volume) : Measure (V 4 × V 4)).IsAddHaarMeasure := .mk

lemma test_display {f : V 4 × V 4 → E} {t : V 4 → E →L[ℝ] ℝ}
    (hU : IsCompact U) (hc : IsCompact S)
    (ht : Continuous t) (st : Function.support t ⊆ U)
    (hf : ∀ z ∈ U ×ˢ S, ContinuousAt f z)
    (sf : ∀ z, z.1 ∈ U → f z ≠ 0 → z.2 ∈ S)
    (n : ℝ) :
    (∫ x, t x (display S n f x)) = n * ∫ z, t z.1 (f z) := by
  have := haar
  have hi : Integrable (fun z => t z.1 (f z)) (volume.prod volume) := by
    refine NSP.integ (hU.prod hc) (fun z hz =>
      (ht.comp continuous_fst).continuousAt.clm_apply (hf z hz)) (fun z hz => ?_)
    by_cases ht : t z.1 = 0
    · simp [ht]
    have h : f z = 0 := by_contra fun hn => hz ⟨@st z.1 ht, sf z (@st z.1 ht) hn⟩
    simp [h]
  change _ = n * ∫ z, t z.1 (f z) ∂volume.prod volume
  rw [integral_prod _ hi, ← integral_const_mul]
  congr 1
  funext x
  by_cases ht : t x = 0
  · simp [ht]
  have hi : Integrable (fun w => f (x,w)) volume :=
    NSP.integ hc (fun w hw => (hf (x,w) ⟨st ht, hw⟩).comp (continuousAt_const.prodMk continuousAt_id))
      (fun w hw => by_contra fun hn => hw (sf (x,w) (st ht) hn))
  rw [display, map_smul, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw => by_contra fun hn => hw (sf (x,w) (st ht) hn)), ← (t x).integral_comp_comm hi]
  rfl

lemma Mild.cont_ev {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Hy (X → F)} {S : Set X} (hu : Mild S u) (hc : IsCompact S) :
    Ev (∀ x ∈ S, ContinuousAt u x) :=
  ev_forall.mpr fun z => ev_imp.mpr fun hz => by
    obtain ⟨x,hx,hz⟩ := hc.exists_near hz
    exact (hu.cd 0 ⟨x,hx,hz⟩).mono fun h => h.continuousAt

theorem fades_display {u : Hy (V 4 × V 4 → E)} {x} {n B : Hy ℝ} {φ : V 4 × V 4 → ℝ}
    (hU : IsCompact U) (hx : U ∈ 𝓝 x) (hc : IsCompact S)
    (hn : n ≲ K^2)
    (hu : Mild (U ×ˢ S) u)
    {T} (hc' : IsCompact T)
    (hs : Ev (∀ z, z.1 ∈ U → u z ≠ 0 → z.2 ∈ S ∧ z ∈ T))
    (hp : ∀ z ∈ T, ContDiffAt ℝ ∞ φ z ∧ fderiv ℝ φ z ≠ 0)
    (hb : B ≲[poly] 1) (ha : Amp T B (demod φ u)) :
    Fades (display S n u) x := by
  refine ⟨U,hx, ((hu.display hc hn).cont_ev hU).mono
    (fun h x hx => (h x hx).continuousWithinAt), ?_⟩
  intro t ht _ st
  have st : Function.support t ⊆ U := (subset_tsupport t).trans st
  have : (volume : Measure (V 4 × V 4)).IsAddHaarMeasure := haar
  have small : (∫ z, t z.1 (u z)) ≺[poly] 1 :=
    test_small (test := fun z : V 4 × V 4 => t z.1) volume hc'
      (hs.mono fun h z hz hn => (h z (st hz) hn).2) hp (ht.comp contDiff_fst) hb ha
  have e : Ev ((∫ x, t x (display S n u x)) = n * ∫ z, t z.1 (u z)) := by
    filter_upwards [hu.cont_ev (hU.prod hc), hs] with i hu hs
    exact test_display hU hc ht.continuous st hu (fun z hz hn => (hs z hz hn).1) n
  aprice [hn, K_poly, small, e]

end

/-! ## Endpoint symbol -/
open SP

def normalization [UIdx] := weight (Fin 4) K

lemma normalization_cost : normalization ≲ K^2 := by
  have e [UIdx] : normalization = K^2 / (2*Real.pi)^2 := by
    rw [normalization, weight, Fintype.card_fin, show 4 = 2*2 from rfl, pow_mul,
      Real.sq_sqrt, div_pow]
    exact div_nonneg K_pos.le (by positivity)
  simp only [e]
  aprice []

structure Bench where
  U : Set (V 4)
  φ : V 4 × V 4 → ℝ
  ψ : V 4 → ℝ
  p : V 4 → V 4
  S : Set (V 4)

namespace Bench

variable (b : Bench)

def phase (z : V 4 × V 4) := b.φ z - b.ψ z.1

structure SetUp : Prop where
  op : IsOpen b.U
  station : ∀ x ∈ b.U, Station b.phase b.p x b.S

def factor (x : V 4) := fre (SP.hess b.phase (x, b.p x))

lemma ne (x) : b.factor x ≠ 0 := fre_ne_zero _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def readout [UIdx] (a : V 4 × V 4 → E) (x : V 4) :=
  osci K (fun w => b.phase (x,w)) (fun w => a (x,w))

lemma read_display [UIdx] (x) (u : V 4 × V 4 → E)
    (hs : ∀ w, u (x,w) ≠ 0 → w ∈ S) :
    demod b.ψ (display S normalization u) x = b.readout (demod b.φ u) x := by
  rw [demod, display, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw => by_contra fun hn => hw (hs w hn)), smul_comm, ← integral_smul,
    normalization, readout, osci]
  congr 2
  funext w
  have cis t : Micro.cis (K*t) = tone t := by rw [tone, Micro.cis, mul_comm Complex.I]
  have p : b.phase (x,w) = -b.ψ x + b.φ (x,w) := by simp only [phase]; ring
  rw [cis, p, tone_add, tone_neg, demod, smul_smul, mul_assoc, tone_mul_untone, mul_one]

def pilot [UIdx] (χ : V 4 → ℝ) (x : V 4) := b.readout (fun z => (χ z.2 : ℂ)) x

variable [CompleteSpace E]

lemma read_pilot [UIdx] {x} {a : V 4 × V 4 → E} (χ : V 4 → ℝ) (v : E)
    (ha : ∀ w, a (x,w) = χ w • v) :
    b.readout a x = b.pilot χ x • v := by
  simp only [pilot, readout, osci, ha]
  rw [smul_assoc, ← integral_smul_const]
  simp only [smul_assoc, Complex.coe_smul]

def Supported (a : Hy (V 4 × V 4 → E)) :=
  Ev (∀ x ∈ b.U, ∀ w, a (x,w) ≠ 0 → w ∈ b.S)

namespace SetUp

variable {b} (h : b.SetUp)
  {B : Hy ℝ} {a : Hy (V 4 × V 4 → E)}
include h

lemma amp (ha : Amp (b.U ×ˢ b.S) B a) (hs : b.Supported a) :
    Amp b.U B (b.readout a) :=
  fun _ ⟨x,hx,hy⟩ => (h.station x hx).bound K_one
    (fun z hz => (hs.and (hz.ev (h.op.mem_nhds hx))).mono fun p => p.1 z p.2)
    (fun w hw t ht => ha t ⟨(x,w),⟨hx,hw⟩,ht⟩) hy

lemma near (ha : Amp (b.U ×ˢ b.S) 1 a) (hs : b.Supported a)
    {x} (hx : x ∈ b.U) {y : Hy (V 4)} (hy : Near (𝓝 x) y)
    {v} (hin : Near (𝓝 v) (a (y,b.p y))) : Near (𝓝 (b.factor x • v)) (b.readout a y) := by
  have e := ((h.station x hx).stationary K_one
    (fun z hz => (hs.and (hz.ev (h.op.mem_nhds hx))).mono fun p => p.1 z p.2)
    (fun w hw t ht => ha t ⟨(x,w),⟨hx,hw⟩,ht⟩) hy 0).val
  change ‖b.readout a y - b.factor y • a (y,b.p y)‖ ≲[Budget.base] 1 / √K at e
  have he : Near (𝓝 0) (b.readout a y - b.factor y • a (y,b.p y)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr (by aprice [K_big,K_one,e]))
  have hf : Near (𝓝 (b.factor x)) (b.factor y) :=
    hy.map (h.station x hx).fre_cd.continuousAt
  simpa only [zero_add, sub_add_cancel] using he.add (hf.smul hin)

lemma pilot_info {χ : V 4 → ℝ} (hc : ContDiff ℝ ∞ χ) (hs : Function.support χ ⊆ b.S) :
    Amp b.U 1 (b.pilot χ) ∧
    ∀ x ∈ b.U, χ (b.p x) = 1 → ∀ y : Hy (V 4), Near (𝓝 x) y →
      Near (𝓝 (b.factor x)) (b.pilot χ y) := by
  have ja : Amp (b.U ×ˢ b.S) 1 (fun z => (χ z.2 : ℂ)) :=
    Amp.fixed fun _ _ => (Complex.ofRealCLM.contDiff.comp (hc.comp contDiff_snd)).contDiffAt
  have sa : b.Supported (fun z => (χ z.2 : ℂ)) :=
    Ev.of_forall fun x _ w h => hs fun e => h (by simp [e])
  refine ⟨h.amp ja sa, fun x hx hχ y hy => ?_⟩
  have hi := (hy.map (h.station x hx).graph.continuousAt).map
    (Complex.ofRealCLM.continuous.continuousAt.comp hc.continuous.continuousAt)
  have hv : Near (𝓝 (χ (b.p x) : ℂ)) (fun [_] => (χ (b.p y) : ℂ)) := hi
  simpa [hχ] using! h.near ja sa hx hy hv

lemma display_info {u : Hy (V 4 × V 4 → E)}
    (ha : Amp (b.U ×ˢ b.S) B (demod b.φ u))
    (hs : Ev (∀ x ∈ b.U, ∀ w, u (x,w) ≠ 0 → w ∈ b.S ∩ S)) :
    Amp b.U B (demod b.ψ (display S normalization u)) ∧
    (B ≲ 1 → ∀ x ∈ b.U, ∀ v, Near (𝓝 v) (demod b.φ u (x,b.p x)) →
      Near (𝓝 (b.factor x • v)) (demod b.ψ (display S normalization u) x)) := by
  have sa : b.Supported (demod b.φ u) :=
    hs.mono fun h x hx w hn => (h x hx w (fun e => hn (by simp only [demod,e,smul_zero]))).1
  have eq : Ev (∀ x ∈ b.U, demod b.ψ (display S normalization u) x =
      b.readout (demod b.φ u) x) :=
    hs.mono fun h x hx => b.read_display x u (fun w hn => (h x hx w hn).2)
  exact ⟨(h.amp ha sa).congr (fun x hx => (eq.and (hx.mem h.op)).mono fun p => p.1 x p.2),
    fun hb x hx _ hin => (h.near (ha.mono hb) sa hx (.const _) hin).congr
      (eq.mono fun h => (h x hx).symm)⟩

end SetUp
end Bench

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Waves.Focus.fadesProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus
