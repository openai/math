module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc.Quartet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveRadiationAPI
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pair symbols and volume calculation

Part of the Hl quartic computation ([V, K5/K6]).

* Plane synthesis tracking. Second order interactions have bounded pair symbols; in
  the same channel even the exchange quotient is bounded.
* Volume side of the quartic formula: cutoff limit in terms of the quartet measure.
  The 'exchange' against column two is treated differently per channel and per part,
  using phase cancellations and only L² potentials.
* Also includes a related shell calculation to dispose of the secular term in the flux.
* `form4` expresses the quartic functional (intensity output paired with a test)
  explicitly; in particular the result won't depend on choices for the second column.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set MeasureTheory EAlg EAlg.Palatini Sm
open scoped Topology ContDiff

attribute [local irreducible] Sm.toFun md

/-! Parameter calculus for integrals of smooth functions of bounded symbols. -/

section Param
variable {X E F G : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E × F → G} {p : X → F}

def dparam (f : E × F → G) (z : E × F) : E →L[ℝ] G :=
  fderiv ℝ (fun x ↦ f (x,z.2)) z.1

omit [FiniteDimensional ℝ E] in
lemma dparam_cd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dparam f) :=
  ContDiff.fderiv (f := fun z x ↦ f (x,z.2))
    (hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))) contDiff_fst (by simp)

lemma Bnd.dparam (hp : Bnd μ p) (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (fun y ↦ ∫ a, f (y, p a) ∂μ) (∫ a, dparam f (x, p a) ∂μ) x := by
  obtain ⟨K,hK,he⟩ := hp.range
  have hd := (dparam_cd hf).continuous
  obtain ⟨c,hc⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn hd.continuousOn
  have h y := ((Bnd.const y).prod hp).map hf.continuous
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y a ↦ Calc.dparam f (y,p a))
    (Metric.closedBall_mem_nhds x zero_lt_one) (Eventually.of_forall fun y ↦ (h y).meas)
    (h x).integrable (((Bnd.const x).prod hp).map hd).meas ?_ (integrable_const c) ?_
  · exact he.mono fun _ ha _ hy ↦ hc _ ⟨hy,ha⟩
  · exact ae_of_all _ fun _ y _ ↦
      ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) y).hasFDerivAt

lemma Bnd.integral_cd (hp : Bnd μ p) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ ∫ a, f (x, p a) ∂μ) := by
  refine contDiff_infty.mpr (fun n ↦ ?_)
  induction n generalizing G with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x ↦ (hp.dparam hf x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,ih (dparam_cd hf),hp.dparam hf⟩

lemma Bnd.integral_d [CompleteSpace G] (hp : Bnd μ p) (hf : ContDiff ℝ ∞ f) (x v : E) :
    fderiv ℝ (fun y ↦ ∫ a, f (y, p a) ∂μ) x v =
      ∫ a, fderiv ℝ (fun y ↦ f (y, p a)) x v ∂μ := by
  rw [(hp.dparam hf x).fderiv, ContinuousLinearMap.integral_apply
    (((Bnd.const x).prod hp).map (dparam_cd hf).continuous).integrable]
  rfl

end Param

section Secant

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def secant (f : E → F) (p : E × E) : E →L[ℝ] F :=
  ∫ t in Ioc (0:ℝ) 1, fderiv ℝ f (p.2 + t • (p.1 - p.2))

lemma secant_cd {f : E → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (secant f) := by
  have hb : Bnd (volume.restrict (Ioc (0:ℝ) 1)) id :=
    Bnd.continuousOn continuousOn_id isCompact_Icc
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Ioc_subset_Icc_self hx)
  apply hb.integral_cd (E := E × E) (f := fun z ↦ fderiv ℝ f (z.1.2 + z.2 • (z.1.1 - z.1.2)))
  exact (hf.fderiv_right (by simp)).comp
    (contDiff_fst.snd.add (contDiff_snd.smul (contDiff_fst.fst.sub contDiff_fst.snd)))

variable [CompleteSpace F]

omit [FiniteDimensional ℝ E] in
lemma secant_eq {f : E → F} (hf : ContDiff ℝ ∞ f) (x y : E) :
    secant f (x,y) (x-y) = f x - f y := by
  let p (t : ℝ) := y + t • (x-y)
  have hc : Continuous (fun t ↦ fderiv ℝ f (p t)) :=
    (hf.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hd t : HasDerivAt p (x-y) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
  rw [secant, ContinuousLinearMap.integral_apply hc.integrableOn_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ p) (fun t _ ↦
      (hf.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t (hd t))
      ((hc.clm_apply continuous_const).intervalIntegrable _ _)]
  simp [p]

/-- Mixed difference quotient of a symmetric function vanishing on the diagonal;
defined smoothly also when the two arguments coincide. The third argument is the
divided difference of the arguments. -/
def doubleLift (f : E × E → F) (v : E × E × E) : F :=
  let x := v.1; let y := v.2.1; let u := v.2.2
  (1/2 : ℝ) • secant (secant f) (((x,x),(y,x)), ((x,y),(y,y))) ((0,u),(0,u)) (u,0)

variable {f : E × E → F}

omit [CompleteSpace F] in
lemma doubleLift_cd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (doubleLift f) := by
  let x : E × E × E → E := Prod.fst
  let y : E × E × E → E := fun v ↦ v.2.1
  let z : E × E × E → E := fun v ↦ v.2.2
  have hx : ContDiff ℝ ∞ x := contDiff_fst
  have hy : ContDiff ℝ ∞ y := contDiff_snd.fst
  have hz : ContDiff ℝ ∞ z := contDiff_snd.snd
  have h0 : ContDiff ℝ ∞ (fun _ : E × E × E ↦ (0 : E)) := contDiff_const
  have h := (secant_cd (secant_cd hf)).comp (((hx.prodMk hx).prodMk (hy.prodMk hx)).prodMk
    ((hx.prodMk hy).prodMk (hy.prodMk hy)))
  exact ((h.clm_apply ((h0.prodMk hz).prodMk (h0.prodMk hz))).clm_apply (hz.prodMk h0)).const_smul _

lemma doubleLift_eq (hf : ContDiff ℝ ∞ f) {x y : E}
    (hx : f (x,x) = 0) (hy : f (y,y) = 0) (hs : f (y,x) = f (x,y)) (r : ℝ) :
    doubleLift f (x,y,r⁻¹ • (x-y)) = (-(r^2))⁻¹ • f (x,y) := by
  have e (t) : (r⁻¹ • (x-y), (0:E)) = r⁻¹ • ((x,t)-(y,t)) := by
    apply Prod.ext; exact rfl; simp
  dsimp [doubleLift]
  rw [show (((0:E), r⁻¹ • (x-y)), ((0:E), r⁻¹ • (x-y))) =
    r⁻¹ • (((x,x),(y,x)) - ((x,y),(y,y))) by
      ext <;> simp]
  rw [map_smul, secant_eq (secant_cd hf), _root_.smul_apply,
    _root_.sub_apply]
  conv_lhs =>
    arg 2; arg 2
    lhs; rw [e x, map_smul, secant_eq hf]
  rw [e y, map_smul, secant_eq hf, hx, hy, hs, inv_neg, ← inv_pow]
  module

end Secant

def qvec (k : ℤ) (p : V 3) (i : Ix) : ℂ :=
  tx k (-p) i

def iq (k : ℤ) (p : V 3) : Ix → ℂ :=
  Complex.I • qvec k p

abbrev dq (k : ℤ) (p : V 3) : Diff4 ℂ :=
  symbol (iq k p)

lemma qvec_zero (k : ℤ) (p : V 3) : qvec k p 0 = k := by simp [qvec]
lemma qvec_sp (k : ℤ) (p : V 3) (i : Fin 3) :
    qvec k p i.succ = -(p i : ℂ) := by simp [qvec]

lemma iq_zero (k : ℤ) (p : V 3) : iq k p 0 = Complex.I * k := by
  simp [iq, qvec_zero]

lemma iq_sp (k : ℤ) (p : V 3) (i : Fin 3) :
    iq k p i.succ = -Complex.I * p i := by simp [iq, qvec_sp]

lemma iq_cd (k : ℤ) : ContDiff ℝ ∞ (iq k) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [iq_zero]; exact contDiff_const
  | succ i =>
    simp only [iq_sp]
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))

lemma box_sym (k : ℤ) (p : V 3) (z : ℂ) :
    box (dq k p) z = -(↑(rad p ^ 2 - (k:ℝ) ^ 2) : ℂ) * z := by
  simp only [box_eq_spatial, dq, symbol_apply, iq_zero, iq_sp, ← mul_assoc,
    ← sq, mul_pow, neg_sq, Complex.I_sq]
  simp only [neg_mul, one_mul, neg_neg,
    Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [rad_sq]
  simp only [dotProduct, sq]
  push_cast
  ring

lemma qvec_null {p : V 3} (h : rad p = 1) : Null (qvec 1 p) := by
  simp only [Null, η, mink, apply_ite (algebraMap ℝ ℂ), map_neg, map_one, map_zero,
    ite_mul, zero_mul, neg_one_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Fin.sum_univ_succ]
  have := congrArg Complex.ofReal (rad_eq_one.mp h)
  unfold dotProduct at this
  push_cast at this
  simp [qvec_zero, qvec_sp, this]

section

private def packet (z : V 3 × V 3 × ℂ) := osc z.2.1 z.1 * z.2.2

private lemma packet_cd : ContDiff ℝ ∞ packet := by
  unfold packet osc dotProduct
  refine (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)).cexp.mul contDiff_snd.snd
  change ContDiff ℝ ∞ (fun z : V 3 × V 3 × ℂ ↦ ∑ i, z.2.1 i * z.1 i)
  fun_prop

private lemma packet_pd (k : ℤ) (i : Fin 3) (p : V 3) (z : ℂ) (x : V 3) :
    fderiv ℝ (fun y ↦ packet (y,p,z)) x (Pi.single i 1) =
      osc p x * (iq k p i.succ * z) := by
  let L := LinearMap.toContinuousLinearMap
    (show V 3 →ₗ[ℝ] ℂ from
      { toFun := fun y ↦ -Complex.I * ↑(p ⬝ᵥ y)
        map_add' := fun _ _ ↦ by rw [dotProduct_add, Complex.ofReal_add, mul_add]
        map_smul' := fun _ _ ↦ by
          rw [dotProduct_smul, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
            Complex.real_smul, mul_left_comm] })
  change fderiv ℝ (fun y ↦ Complex.exp (L y) * z) x (Pi.single i 1) = _
  rw [(L.hasFDerivAt.cexp.mul_const z).fderiv]
  change z * (osc p x * (-Complex.I * ↑(p ⬝ᵥ Pi.single i 1))) = _
  rw [dotProduct_single, mul_one, iq_sp]
  ring

/-! Tracking waves from bounded symbols. -/

variable {X : Type} [MeasurableSpace X]

structure Made (μ : Measure X) (p : X → V 3) (w : Wave) (f : X → ℂ) : Prop where
  bnd : Bnd μ f
  eq : ∀ x, w x = synth μ p f x

namespace Made

variable {μ : Measure X} {p : X → V 3} {w v : Wave} {f g : X → ℂ}

lemma congr (h : Made μ p w f) (e : f =ᵐ[μ] g) : Made μ p w g :=
  ⟨h.bnd.congr e,fun x ↦ (h.eq x).trans (integral_congr_ae (e.mono fun _ ↦ congrArg (_ * ·)))⟩

lemma uniq (h : Made μ p w f) (h' : Made μ p v f) : w = v :=
  Sm.ext fun _ ↦ (h.eq _).trans (h'.eq _).symm

lemma zero : Made μ p 0 0 :=
  ⟨Bnd.const _,fun x ↦ by simp [synth]⟩

lemma vanish (h : Made μ p w f) (e : ∀ᵐ a ∂μ, f a = 0) : w = 0 :=
  (h.congr (g := 0) e).uniq zero

lemma star (h : Made μ p w f) :
    Made μ (fun a ↦ -p a) (star w) (fun a ↦ star (f a)) :=
  ⟨h.bnd.star,fun x ↦ by rw [Sm.star_apply, h.eq, synth_star]⟩

lemma mul (h : Made μ p w f) (z : ℂ) :
    Made μ p (konst z * w) (fun a ↦ z * f a) := by
  refine ⟨(Bnd.const z).mul h.bnd,fun x ↦ ?_⟩
  rw [Sm.mul_apply, konst_apply, h.eq, synth, synth, ← integral_const_mul]
  simp only [mul_left_comm z]

lemma smul (h : Made μ p w f) (r : ℝ) :
    Made μ p (r • w) (fun a ↦ r • f a) := by
  have e : konst (r : ℂ) * w = r • w := Sm.ext fun x ↦ by simp [Complex.real_smul]
  simpa only [e, Complex.real_smul] using h.mul (r : ℂ)

variable [IsFiniteMeasure μ]

lemma add (hp : Bnd μ p) (h : Made μ p w f) (h' : Made μ p v g) :
    Made μ p (w + v) (fun a ↦ f a + g a) := by
  refine ⟨h.bnd.add h'.bnd,fun x ↦ ?_⟩
  rw [Sm.add_apply, h.eq, h'.eq]
  simp only [synth, mul_add]
  exact (integral_add ((hp.osc _).mul h.bnd).integrable
    ((hp.osc _).mul h'.bnd).integrable).symm

lemma prod {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {q : Y → V 3} {g : Y → ℂ} (h : Made μ p w f) (h' : Made ν q v g) :
    Made (μ.prod ν) (fun a ↦ p a.1 + q a.2) (w * v) (fun a ↦ f a.1 * g a.2) :=
  ⟨(h.bnd.fst _).mul (h'.bnd.snd _),fun _ ↦ by rw [Sm.mul_apply, h.eq, h'.eq, synth_mul]⟩

lemma exists_wave (hp : Bnd μ p) (hf : Bnd μ f) : ∃ w, Made μ p w f :=
  ⟨make (synth μ p f) ((hp.prod hf).integral_cd packet_cd),hf,fun _ ↦ make_apply ..⟩

def tracking (hp : Bnd μ p) : Tracking Wave ℂ X where
  rel := Made μ p
  zero := zero
  add := add hp
  smul r _ _ h := h.smul r

lemma md (hp : Bnd μ p) (h : Made μ p w f) (k : ℤ) (i : Ix) :
    Made μ p (md k i w) (fun a ↦ iq k (p a) i * f a) := by
  cases i using Fin.cases with
  | zero => simp only [iq_zero, md_zero]; exact h.mul _
  | succ i =>
    refine ⟨((hp.map (iq_cd k).continuous).coord _).mul h.bnd,fun x ↦ ?_⟩
    have e : w.toFun = fun y ↦ ∫ a, packet (y,p a,f a) ∂μ := funext h.eq
    rw [md_succ, diffOp_apply, e, pd, (hp.prod h.bnd).integral_d packet_cd]
    simp only [packet_pd k]
    rfl

lemma box (hp : Bnd μ p) (h : Made μ p w f) (k : ℤ) :
    Made μ p (box (Calc.md k) w)
      (fun a ↦ -↑(rad (p a) ^ 2 - (k:ℝ) ^ 2) * f a) := by
  have hd : (tracking hp).Diff (Calc.md k) (fun a ↦ dq k (p a)) :=
    fun i _ _ hw ↦ md hp hw k i
  have := hd.box h
  simp only [box_sym] at this
  exact this

end Made

def phase (y : ℝ) : ℂ := Complex.I * y

lemma phase_cont : Continuous phase :=
  continuous_const.mul Complex.continuous_ofReal

lemma phase_add (x y : ℝ) : phase (x + y) = phase x + phase y := by
  simp only [phase, Complex.ofReal_add, mul_add]

lemma phase_star (y : ℝ) : star (phase y) = phase (-y) := by simp [phase]

/-- Wave and variation, from a symbol and its phase variation. -/
structure MadeVar (μ : Measure X) (p : X → V 3) (y : X → ℝ) (w : DW) (f : X → ℂ) :
    Prop where
  base : Made μ p (part false w) f
  var : Made μ p (part true w) (fun a ↦ phase (y a) * f a)

namespace MadeVar
variable {μ : Measure X} {p : X → V 3} {y : X → ℝ} {w v : DW} {f g : X → ℂ}

lemma congr (h : MadeVar μ p y w f) (e : f =ᵐ[μ] g) : MadeVar μ p y w g :=
  ⟨h.base.congr e,h.var.congr (e.mono fun _ ↦ congrArg (_ * ·))⟩

lemma uniq (h : MadeVar μ p y w f) (h' : MadeVar μ p y v f) : w = v :=
  var_ext fun | false => h.base.uniq h'.base | true => h.var.uniq h'.var

lemma zero : MadeVar μ p y 0 0 := by
  constructor
  · rw [map_zero]; exact Made.zero
  · simp only [map_zero, Pi.zero_apply, mul_zero]; exact Made.zero

lemma vanish (h : MadeVar μ p y w f) (e : ∀ᵐ a ∂μ, f a = 0) : w = 0 :=
  (h.congr (g := 0) e).uniq zero

lemma star (h : MadeVar μ p y w f) :
    MadeVar μ (fun a ↦ -p a) (fun a ↦ -y a) (star w) (fun a ↦ star (f a)) := by
  constructor
  · rw [part_star]; exact h.base.star
  · rw [part_star]
    simpa only [star_mul', phase_star] using h.var.star

lemma smul (h : MadeVar μ p y w f) (r : ℝ) :
    MadeVar μ p y (r • w) (fun a ↦ r • f a) := by
  constructor
  · rw [map_smul]; exact h.base.smul r
  · simp only [map_smul, mul_smul_comm]; exact h.var.smul r

variable [IsFiniteMeasure μ]

lemma exists_wave (hp : Bnd μ p) (hy : Bnd μ y) (hf : Bnd μ f) :
    ∃ w, MadeVar μ p y w f := by
  obtain ⟨a,ha⟩ := Made.exists_wave hp hf
  obtain ⟨b,hb⟩ := Made.exists_wave hp ((hy.map phase_cont).mul hf)
  exact ⟨⟨a,b⟩,ha,hb⟩

lemma add (hp : Bnd μ p) (h : MadeVar μ p y w f) (h' : MadeVar μ p y v g) :
    MadeVar μ p y (w + v) (fun a ↦ f a + g a) := by
  constructor
  · rw [map_add]; exact Made.add hp h.base h'.base
  · simp only [map_add, mul_add]; exact Made.add hp h.var h'.var

lemma prod {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {q : Y → V 3} {g : Y → ℂ} {z : Y → ℝ} (hp : Bnd μ p) (hq : Bnd ν q)
    (h : MadeVar μ p y w f) (h' : MadeVar ν q z v g) :
    MadeVar (μ.prod ν) (fun a ↦ p a.1 + q a.2) (fun a ↦ y a.1 + z a.2)
      (w * v) (fun a ↦ f a.1 * g a.2) := by
  constructor
  · rw [base_mul]; exact h.base.prod h'.base
  · rw [var_mul]
    refine (Made.add ((hp.fst _).add (hq.snd _)) (h.base.prod h'.var)
      (h.var.prod h'.base)).congr (ae_of_all _ fun _ ↦ ?_)
    simp only [phase_add]; ring

def tracking (hp : Bnd μ p) (y : X → ℝ) : Tracking DW ℂ X where
  rel := MadeVar μ p y
  zero := zero
  add := add hp
  smul r _ _ h := h.smul r

lemma kd (hp : Bnd μ p) (h : MadeVar μ p y w f) (k : ℤ) (i : Ix) :
    MadeVar μ p y (kd k i w) (fun a ↦ iq k (p a) i * f a) := by
  constructor
  · rw [part_varDiff]
    exact Made.md hp h.base k i
  · rw [part_varDiff]
    exact (Made.md hp h.var k i).congr (ae_of_all _ fun _ ↦ mul_left_comm ..)

lemma diff (hp : Bnd μ p) (y : X → ℝ) (k : ℤ) :
    (tracking hp y).Diff (Calc.kd k) (fun a ↦ dq k (p a)) :=
  fun i _ _ h ↦ kd hp h k i

end MadeVar

end

section
variable {R S X Y : Type} [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]

def Tracking.pull (r : Tracking R S X) (p : Y → X) : Tracking R S Y where
  rel x f := ∃ g, r.rel x g ∧ f = g ∘ p
  zero := ⟨_,r.zero,rfl⟩
  add := by
    rintro _ _ _ _ ⟨_,h,rfl⟩ ⟨_,h',rfl⟩
    exact ⟨_,r.add h h',rfl⟩
  smul := by
    rintro c _ _ ⟨_,h,rfl⟩
    exact ⟨_,r.smul c h,rfl⟩

lemma Tracking.Diff.pull {r : Tracking R S X} {a b} (h : r.Diff a b) (p : Y → X) :
    (r.pull p).Diff a (fun y ↦ b (p y)) := by
  rintro i _ _ ⟨_,hx,rfl⟩
  exact ⟨_,h i hx,rfl⟩

end

/-! Unit waves. -/

lemma bnd_id_round : Bnd (roundArea 3) id := Bnd.round continuousOn_id

abbrev Plane (y : V 3 → ℝ) :=
  MadeVar (roundArea 3) id y

abbrev ray (y : V 3 → ℝ) :=
  MadeVar.tracking bnd_id_round y

abbrev ProfileFn := V 3 → Ten ℂ

abbrev PlaneField (y : V 3 → ℝ) (f : Ten DW) (b : ProfileFn) :=
  (ray y).Arr f b

namespace Plane
variable {y : V 3 → ℝ}

lemma box {w : DW} {b : V 3 → ℂ} (h : Plane y w b) :
    box (kd 1) w = 0 := by
  have := (MadeVar.diff bnd_id_round y 1).box h
  refine MadeVar.vanish this ?_
  filter_upwards [Round.ae_unit] with d hd
  simp [box_sym, hd]

lemma hdiv {f : Ten DW} {b : ProfileFn} (h : PlaneField y f b)
    (hb : ∀ d, rad d = 1 → Transverse (qvec 1 d) (b d)) :
    hdiv (kd 1) f = 0 := by
  funext j
  refine MadeVar.vanish ((MadeVar.diff bnd_id_round y 1).hdiv h j) ?_
  filter_upwards [Round.ae_unit] with d hd
  simp only [Calc.hdiv, vdiv, id_eq, dq, symbol_apply, iq, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, hb d hd j, mul_zero]

lemma exists_field (hy : RoundSm y) {b : ProfileFn} (hb : RoundSm b) :
    ∃ f, PlaneField y f b := by
  choose f hf using fun i ↦ MadeVar.exists_wave bnd_id_round
    (Bnd.round hy.continuousOn) ((Bnd.round hb.continuousOn).coord i)
  exact ⟨f,hf⟩

end Plane

/-! Smooth algebra. -/

section CD

variable {E I J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
  [Fintype K] {f : E → I → ℂ} {g : E → J → ℂ}

lemma cd_star (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x ↦ star (f x)) :=
  contDiff_pi.mpr fun i ↦ Complex.conjCLE.contDiff.comp (contDiff_pi.mp hf i)

lemma cd_lin₀ (L : I → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ lin₀ L (f x)) :=
  (lin₀L (R := ℂ) L).contDiff.comp hf

lemma cd_lin (L : K → I → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ lin L (f x)) :=
  contDiff_pi.mpr fun _ ↦ cd_lin₀ _ hf

lemma cd_bil₀ (B : I × J → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ bil₀ B (f x) (g x)) :=
  cd_lin₀ B (contDiff_pi.mpr fun _ ↦ (contDiff_pi.mp hf _).mul (contDiff_pi.mp hg _))

lemma cd_bil (B : K → I × J → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ Palatini.bil B (f x) (g x)) :=
  contDiff_pi.mpr fun _ ↦ cd_bil₀ _ hf hg

variable {u v : E → Ten ℂ} {a b : E → Conn ℂ}

lemma cd_pair (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ pair (u x) (v x)) := by
  simp only [pair_eq]; exact cd_bil₀ _ hu hv

lemma cd_pair3 (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x ↦ pair3 (a x) (b x)) := by
  simp only [pair3_eq]; exact cd_bil₀ _ ha hb

variable {p q r : E → V 3}

lemma cd_conn (k : ℤ) (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x ↦ conn (dq k (p x)) (u x)) := by
  have hg : ContDiff ℝ ∞ (fun x ↦ grade (dq k (p x)) (u x)) :=
    contDiff_pi.mpr fun _ ↦ (contDiff_pi.mp ((iq_cd k).comp hp) _).mul (contDiff_pi.mp hu _)
  exact (cd_lin invCoeff hg).neg

lemma cd_cdiv (k : ℤ) (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x ↦ cdiv (dq k (p x)) (a x)) := by
  refine contDiff_pi.mpr fun _ ↦ ?_
  simp only [cdiv, vdiv, dq, symbol_apply]
  refine ContDiff.sum fun _ _ ↦ ?_
  exact (contDiff_pi.mp ((iq_cd k).comp hp) _).mul (contDiff_pi.mp ha _)

lemma cd_N (k l : ℤ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ N (dq k (p x)) (dq l (q x)) (u x) (v x)) :=
  ((cd_bil momCoeff hu (cd_conn l hq hv)).add
    (cd_bil momCoeff hv (cd_conn k hp hu))).const_smul (1/2 : ℝ)

lemma cd_Q (k l m : ℤ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ Q (dq k (p x)) (dq l (q x)) (dq m (r x)) (u x) (v x)) := by
  simp only [Q, quad, cOp]
  exact (cd_bil quadCoeff (cd_conn k hp hu) (cd_conn l hq hv)).add
    (cd_cdiv m hr (cd_lin invCoeff (cd_N k l hp hq hu hv)))

end CD

section

variable (z w : ℂ)

lemma pair_cleft (f g : Ten ℂ) : pair (z • f) g = z * pair f g := by
  simp only [pair_eq, bil₀_smul_left, smul_eq_mul]

lemma pair_cright (f g : Ten ℂ) : pair f (z • g) = z * pair f g := by
  simp only [pair_eq, bil₀_smul_right, smul_eq_mul]

lemma pair3_cleft (a b : Conn ℂ) : pair3 (z • a) b = z * pair3 a b := by
  simp only [pair3_eq, bil₀_smul_left, smul_eq_mul]

lemma pair3_cright (a b : Conn ℂ) : pair3 a (z • b) = z * pair3 a b := by
  simp only [pair3_eq, bil₀_smul_right, smul_eq_mul]

lemma conn_c (k : ℤ) (p : V 3) (f : Ten ℂ) :
    conn (dq k p) (z • f) = z • conn (dq k p) f := by
  have e : grade (dq k p) (z • f) = z • grade (dq k p) f :=
    funext fun _ ↦ mul_left_comm ..
  simp only [conn, e, lin_smul, smul_neg]

lemma cdiv_c (k : ℤ) (p : V 3) (a : Conn ℂ) :
    cdiv (dq k p) (z • a) = z • cdiv (dq k p) a := by
  funext s
  simp only [cdiv, vdiv, dq, symbol_apply, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

lemma N_c (k l : ℤ) (p q : V 3) (f g : Ten ℂ) :
    N (dq k p) (dq l q) (z • f) (w • g) = (z*w) • N (dq k p) (dq l q) f g := by
  simp only [N, conn_c, bil_smul_left, bil_smul_right]
  rw [smul_comm w z, ← smul_add, mul_smul, ← smul_add, smul_comm _ z, smul_comm _ w]

lemma Q_c (k l m : ℤ) (p q r : V 3) (f g : Ten ℂ) :
    Q (dq k p) (dq l q) (dq m r) (z • f) (w • g) =
      (z*w) • Q (dq k p) (dq l q) (dq m r) f g := by
  simp only [Q, N_c, conn_c, bil_smul_left, bil_smul_right, lin_smul, cdiv_c]
  simp only [mul_smul, smul_comm w z, smul_add, quad]

end

/-! Circularity. -/

structure Helical (b : ProfileFn) : Prop where
  smooth : RoundSm b
  transverse (d : V 3) : rad d = 1 → Transverse (qvec 1 d) (b d)
  null (d : V 3) : rad d = 1 → pair (b d) (flipTen (b d)) = 0

lemma Helical.scale {b : ProfileFn} (hb : Helical b) {p : V 3 → ℂ} (hp : RoundSm p) :
    Helical (fun d ↦ p d • b d) where
  smooth d h := (hp d h).smul (hb.smooth d h)
  transverse d h j := by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, hb.transverse d h j, smul_zero]
  null d h := by
    rw [flipTen, lin_smul, pair_cleft, pair_cright, ← flipTen, hb.null d h, mul_zero, mul_zero]

/-! Pair symbols. -/

abbrev Datum := V 3 × Ten ℂ

def datum (b : ProfileFn) (d : V 3) : Datum := (d,b d)

def phaseDir (z : V 3 → ℝ) (b : ProfileFn) (d : V 3) := phase (z d) • b d

lemma phaseDir_sm {z : V 3 → ℝ} {b : ProfileFn} (hz : RoundSm z) (hb : RoundSm b) :
    RoundSm (phaseDir z b) :=
  fun d h ↦ (contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.comp_contDiffAt d (hz d h))).smul (hb d h)

namespace Channel
variable (s : Channel)

def rightDir (d : V 3) : V 3 := (s.sign : ℝ) • d
def rightY (y : V 3 → ℝ) (d : V 3) := (s.sign : ℝ) * y d

def beat (y : V 3 → ℝ) (a : Duo) : ℝ := y a.1 + s.rightY y a.2
def diffBeat (y : V 3 → ℝ) (q : Quartet) : ℝ := s.beat y q.1 - s.beat y q.2

lemma beat_mixed (y : V 3 → ℝ) (a : Duo) :
    mixed.beat y a = y a.1 - y a.2 := by simp [beat, rightY, sign_mixed, sub_eq_add_neg]

def qs (p : Datum × Datum) : Ten ℂ :=
  Q (dq 1 p.1.1) (dq s.sign (s.rightDir p.2.1)) (dq s.k (s.freq (p.1.1,p.2.1)))
    p.1.2 (s.mate p.2.2)

def ns (p : Datum × Datum) : Conn ℂ :=
  N (dq 1 p.1.1) (dq s.sign (s.rightDir p.2.1))
    p.1.2 (s.mate p.2.2)

def qhat (b : ProfileFn) (a : Duo) : Ten ℂ := s.qs (datum b a.1, datum b a.2)
def nhat (b : ProfileFn) (a : Duo) : Conn ℂ := s.ns (datum b a.1, datum b a.2)

lemma rightDir_cd : ContDiff ℝ ∞ s.rightDir :=
  contDiff_id.const_smul (s.sign : ℝ)

lemma cd_mate : ContDiff ℝ ∞ (s.mate : Ten ℂ → Ten ℂ) := by
  cases s
  · exact contDiff_id
  · exact cd_star contDiff_id

lemma cd_qs : ContDiff ℝ ∞ s.qs :=
  cd_Q _ _ _ contDiff_fst.fst (s.rightDir_cd.comp contDiff_snd.fst)
    (contDiff_fst.fst.add (s.rightDir_cd.comp contDiff_snd.fst)) contDiff_fst.snd
    (s.cd_mate.comp contDiff_snd.snd)

lemma cd_ns : ContDiff ℝ ∞ s.ns :=
  cd_N _ _ contDiff_fst.fst (s.rightDir_cd.comp contDiff_snd.fst) contDiff_fst.snd
    (s.cd_mate.comp contDiff_snd.snd)

lemma mate_smul (z : ℂ) (f : Ten ℂ) : s.mate (z • f) = s.mate z • s.mate f := by
  cases s
  · rfl
  · exact star_smul ..

lemma phase_beat (y : V 3 → ℝ) (a : Duo) :
    phase (s.beat y a) = phase (y a.1) + s.mate (phase (y a.2)) := by
  cases s <;> simp only [beat, rightY, sign_same, sign_mixed, Int.cast_one,
    Int.cast_neg, one_mul, neg_mul, phase_add, mate, phase_star]

lemma qs_scale (z w : ℂ) (x y : Datum) :
    s.qs ((x.1,z • x.2),(y.1,w • y.2)) = (z * s.mate w) • s.qs (x,y) := by
  simp only [qs, mate_smul, Q_c]

lemma ns_scale (z w : ℂ) (x y : Datum) :
    s.ns ((x.1,z • x.2),(y.1,w • y.2)) = (z * s.mate w) • s.ns (x,y) := by
  simp only [ns, mate_smul, N_c]

lemma qs_symm (x y : Datum) : same.qs (x,y) = same.qs (y,x) := by
  simp only [qs, rightDir, mate, sign_same, Int.cast_one, one_smul, freq_same]
  rw [Q_symm, add_comm]

lemma transverse_mate {d : V 3} {f : Ten ℂ} (h : Transverse (qvec 1 d) f) :
    Transverse (qvec 1 d) (s.mate f) := by
  cases s with
  | same => exact h
  | mixed =>
    intro j
    simpa [mate, qvec] using congrArg star (h j)

lemma iq_scale (k : ℤ) (d : V 3) :
    iq k ((k : ℝ) • d) = (Complex.I * k) • qvec 1 d := by
  funext i
  cases i using Fin.cases with
  | zero => simp [iq_zero, qvec_zero]
  | succ i =>
    simp [iq_sp, qvec_sp]
    ring

lemma qs_diag {d : V 3} (hd : rad d = 1) {f : Ten ℂ} (hf : Transverse (qvec 1 d) f)
    (i j : Ix) :
    s.qs ((d,f),(d,f)) (ix i j) =
      -(s.sign : ℂ) * ((1/4 : ℝ) •
        (qvec 1 d i * qvec 1 d j * pair f (flipTen (s.mate f)))) := by
  have e : s.freq (d,d) = (s.k : ℝ) • d := by simp [freq, k, add_smul]
  simp only [qs, dq, rightDir, e, iq_scale]
  rw [iq, Q_collinear _ _ _ (qvec_null hd) hf (s.transverse_mate hf),
    ← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul]

lemma qhat_diag {b : ProfileFn} (hb : Helical b) {d : V 3} (hd : rad d = 1) :
    same.qhat b (d,d) = 0 := by
  refine ten_ext (fun i j ↦ ?_)
  simp only [qhat, datum, qs_diag same hd (hb.transverse d hd), mate, hb.null d hd,
    mul_zero, smul_zero, Pi.zero_apply]

/-! Channel symbol calculus. -/

abbrev duoWave (y : V 3 → ℝ) :=
  MadeVar.tracking s.bnd_freq (s.beat y)

abbrev leftWave (y : V 3 → ℝ) :=
  (ray y).pull (Prod.fst : Duo → _)

lemma bnd_rightDir : Bnd (roundArea 3) s.rightDir :=
  bnd_id_round.map s.rightDir_cd.continuous

abbrev rightWave (y : V 3 → ℝ) :=
  (MadeVar.tracking s.bnd_rightDir (s.rightY y)).pull (Prod.snd : Duo → _)

lemma ray_prod (y : V 3 → ℝ) :
    (leftWave y).ProdRule (s.rightWave y) (s.duoWave y) := by
  rintro _ _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
  exact MadeVar.prod bnd_id_round s.bnd_rightDir h k

lemma left_diff (y : V 3 → ℝ) :
    (leftWave y).Diff (kd 1) (fun a ↦ dq 1 a.1) :=
  (MadeVar.diff bnd_id_round y 1).pull _

lemma right_diff (y : V 3 → ℝ) :
    (s.rightWave y).Diff (kd s.sign) (fun a ↦ dq s.sign (s.rightDir a.2)) :=
  (MadeVar.diff s.bnd_rightDir (s.rightY y) s.sign).pull _

lemma duo_diff (y : V 3 → ℝ) :
    (s.duoWave y).Diff (kd s.k) (fun a ↦ dq s.k (s.freq a)) :=
  MadeVar.diff _ _ _

variable {y z : V 3 → ℝ} {f g : Ten DW} {b c : ProfileFn}

lemma ray_left (hf : PlaneField y f b) :
    (leftWave y).Arr f (fun a ↦ b a.1) :=
  fun i ↦ ⟨_,hf i,rfl⟩

lemma ray_right (hf : PlaneField y f b) :
    (s.rightWave y).Arr (s.mate f) (fun a ↦ s.mate (b a.2)) := by
  intro i
  refine ⟨fun d ↦ s.mate (b d) i, ?_, rfl⟩
  change MadeVar _ s.rightDir (s.rightY y) _ _
  cases s <;> unfold rightDir rightY <;>
    simp only [mate, sign_same, sign_mixed, Int.cast_one, one_smul, one_mul,
      Int.cast_neg, neg_mul, neg_smul]
  · exact hf i
  · exact MadeVar.star (hf i)

lemma ray_Q (hf : PlaneField y f b) (hg : PlaneField y g c) :
    (s.duoWave y).Arr (Q (kd 1) (kd s.sign) (kd s.k) f (s.mate g))
      (fun a ↦ s.qs (datum b a.1,datum c a.2)) :=
  (s.ray_prod y).Q (left_diff y) (s.right_diff y) (s.duo_diff y)
    (ray_left hf) (s.ray_right hg)

lemma ray_N (hf : PlaneField y f b) (hg : PlaneField y g c) :
    (s.duoWave y).Arr (N (kd 1) (kd s.sign) f (s.mate g))
      (fun a ↦ s.ns (datum b a.1,datum c a.2)) :=
  (s.ray_prod y).N (left_diff y) (s.right_diff y) (ray_left hf) (s.ray_right hg)

lemma ray_Q₂ (hf : PlaneField y f b) :
    (s.duoWave y).Arr (s.Q₂ f) (s.qhat b) :=
  s.ray_Q hf hf

lemma ray_N₂ (hf : PlaneField y f b) :
    (s.duoWave y).Arr (s.N₂ f) (s.nhat b) :=
  s.ray_N hf hf

private lemma phase_law {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : Datum × Datum → E)
    (h : ∀ z w : ℂ, ∀ x y : Datum,
      m ((x.1,z • x.2),(y.1,w • y.2)) = (z * s.mate w) • m (x,y))
    (b : ProfileFn) (z : V 3 → ℝ) (a : Duo) :
    m (datum (phaseDir z b) a.1,datum b a.2) + m (datum b a.1,datum (phaseDir z b) a.2) =
      phase (s.beat z a) • m (datum b a.1,datum b a.2) := by
  have e := h (phase (z a.1)) 1 (datum b a.1) (datum b a.2)
  have e' := h 1 (phase (z a.2)) (datum b a.1) (datum b a.2)
  rw [show s.mate (1 : ℂ) = 1 by cases s <;> simp [mate], mul_one, one_smul] at e
  rw [one_smul, one_mul] at e'
  rw [phase_beat, add_smul, ← e, ← e']
  rfl

lemma ray_testQ (hf : PlaneField y f b) (hg : PlaneField y g (phaseDir z b)) :
    (s.duoWave y).Arr (s.testQ f g) (fun a ↦ phase (s.beat z a) • s.qhat b a) := by
  simp only [qhat, ← s.phase_law s.qs (qs_scale s)]
  exact (s.ray_Q hg hf).add (s.ray_Q hf hg)

lemma ray_testN (hf : PlaneField y f b) (hg : PlaneField y g (phaseDir z b)) :
    (s.duoWave y).Arr (s.testN f g) (fun a ↦ phase (s.beat z a) • s.nhat b a) := by
  simp only [nhat, ← s.phase_law s.ns (ns_scale s)]
  exact (s.ray_N hg hf).add (s.ray_N hf hg)

/-! Symbol bounds; in the same channel the quotient extends smoothly to the
lifted data including the divided difference. -/

def sep (a : Duo) := rad (a.1 - a.2)

lemma sep_cont : Continuous sep :=
  continuous_rad.comp (continuous_fst.sub continuous_snd)

lemma bnd_sec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : V 3 → E} (hv : RoundSm v) :
    Bnd pairs (fun a ↦ (sep a)⁻¹ • (v a.1 - v a.2)) := by
  obtain ⟨c,hc⟩ := hv.lip
  have h := Bnd.round hv.continuousOn
  refine Bnd.of_bound (sep_cont.measurable.inv.aestronglyMeasurable.smul
    ((h.fst _).sub (h.snd _)).meas) c ?_
  filter_upwards [ae_good] with a ha
  have hp : 0 < sep a := ha.pos
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp, mul_comm]
  exact hc _ ha.one _ ha.two

lemma datum_sm (hb : RoundSm b) : RoundSm (datum b) :=
  fun d h ↦ contDiffAt_id.prodMk (hb d h)

lemma bnd_qhat (hb : RoundSm b) : Bnd pairs (s.qhat b) :=
  have h := Bnd.round (datum_sm hb).continuousOn
  ((h.fst _).prod (h.snd _)).map s.cd_qs.continuous

lemma bnd_nhat (hb : RoundSm b) : Bnd pairs (s.nhat b) :=
  have h := Bnd.round (datum_sm hb).continuousOn
  ((h.fst _).prod (h.snd _)).map s.cd_ns.continuous

lemma lift_eq (hb : Helical b) {a : Duo} (h : Good a) :
    doubleLift same.qs (datum b a.1,datum b a.2,
      (sep a)⁻¹ • (datum b a.1 - datum b a.2)) =
    (same.lam a)⁻¹ • same.qhat b a := by
  rw [lam_same h]
  exact doubleLift_eq same.cd_qs (qhat_diag hb h.one) (qhat_diag hb h.two) (qs_symm ..) _

lemma bnd_quot (hb : Helical b) :
    Bnd pairs (fun a ↦ (same.lam a)⁻¹ • same.qhat b a) := by
  have h := Bnd.round (datum_sm hb.smooth).continuousOn
  exact (((h.fst _).prod ((h.snd _).prod (bnd_sec (datum_sm hb.smooth)))).map
    (doubleLift_cd same.cd_qs).continuous).congr (ae_good.mono fun _ ↦ lift_eq hb)

lemma bnd_beat (hy : RoundSm y) : Bnd pairs (s.beat y) :=
  have h := Bnd.round hy.continuousOn
  (h.fst _).add ((Bnd.const _).mul (h.snd _))

lemma bnd_beat_diff (hy : RoundSm y) :
    Bnd pairs (fun a ↦ (sep a)⁻¹ * mixed.beat y a) := by
  simp only [beat_mixed]; exact bnd_sec hy

lemma bnd_phaseprod (hy : RoundSm y) (hz : RoundSm z) {F : Duo → ℂ}
    (hb : Bnd pairs F) (hq : s = same → Bnd pairs (fun a ↦ (s.lam a)⁻¹ • F a)) :
    Bnd pairs (fun a ↦ (s.lam a)⁻¹ •
      (phase (s.beat y a) * (phase (s.beat z a) * F a))) := by
  cases s with
  | same =>
    simp only [← mul_smul_comm]
    exact ((same.bnd_beat hy).map phase_cont).mul
      (((same.bnd_beat hz).map phase_cont).mul (hq rfl))
  | mixed =>
    refine (((bnd_beat_diff hy).map phase_cont).mul
      (((bnd_beat_diff hz).map phase_cont).mul hb)).congr (ae_of_all _ fun _ ↦ ?_)
    simp only [phase, lam_mixed, sep, ← inv_pow, Complex.real_smul]
    push_cast
    ring

/-! Division inversion. -/

abbrev Joint := Made pairs s.freq

variable {s}

lemma joint_l2 {w : Wave} {F : Duo → ℂ} (h : s.Joint w F) : MemLp w 2 := by
  rw [funext h.eq]
  exact s.synth_l2 h.bnd

lemma joint_box {w : Wave} {F : Duo → ℂ} (h : s.Joint w F) :
    s.Joint (box (md s.k) w) (fun a ↦ -(s.lam a • F a)) := by
  simpa only [lam, Complex.real_smul, neg_mul] using Made.box s.bnd_freq h s.k

lemma potential {w : Wave} {F : Duo → ℂ} (h : s.Joint w F)
    (hb : Bnd pairs (fun a ↦ (s.lam a)⁻¹ • F a)) :
    ∃ v, s.Joint v (fun a ↦ -((s.lam a)⁻¹ • F a)) ∧ box (md s.k) v = w := by
  obtain ⟨v,hv⟩ := Made.exists_wave s.bnd_freq (hb.map continuous_neg)
  refine ⟨v,hv,Made.uniq ((joint_box hv).congr ?_) h⟩
  filter_upwards [ae_good] with a ha
  rw [smul_neg, smul_inv_smul₀ (s.lam_ne ha), neg_neg]

/-- Symbol of the right-hand side for the wave operator on column two. -/
def drive (s : Channel) (b : ProfileFn) (a : Duo) : Ten ℂ :=
  (2 * s.weight) • flipTen (s.qhat b a)

lemma driving (hf : PlaneField y f b) {h : Ten DW}
    (he : P (kd s.k) h = -(s.weight • s.Q₂ f)) :
    (s.duoWave y).Arr (box (kd s.k) ∘ h) (s.drive b) := by
  have e := congrArg flipTen (neg_inj.mp he)
  simp only [lin_smul] at e
  rw [← flipTen, flipTen_flipTen] at e
  replace e := congrArg ((2 : ℝ) • ·) e
  simp only [smul_smul, mul_one_div_cancel (two_ne_zero : (2:ℝ) ≠ 0), one_smul] at e
  rw [e]
  exact ((s.ray_Q₂ hf).lin flipCoeff).smul _

lemma bnd_drive (hb : Helical b) :
    Bnd pairs (fun a ↦ (same.lam a)⁻¹ • same.drive b a) := by
  simp only [drive, smul_comm _ (2 * same.weight), flipTen, ← lin_smul]
  exact ((Bnd.const (2 * same.weight)).smul (bnd_quot hb)).map
    (cd_lin flipCoeff contDiff_id).continuous

/-- For each component and each part (including variation), the same-frequency
field differs from a square integrable field by a homogeneous solution. -/
lemma particular (hf : PlaneField y f b) (hb : Helical b) (hy : RoundSm y)
    {h : Ten DW} (he : P (kd same.k) h = -(same.weight • same.Q₂ f))
    (i : SymIx) (j : Bool) :
    ∃ v F, same.Joint v F ∧ box (md same.k) (part j (h i) - v) = 0 := by
  have H : MadeVar _ _ _ _ _ := driving hf he i
  simp only [map_sub, sub_eq_zero, ← part_box]
  cases j
  · obtain ⟨v,hv,ev⟩ := potential H.base ((bnd_drive hb).coord i)
    exact ⟨v,_,hv,ev.symm⟩
  · have h0 : Bnd pairs (fun a ↦ (same.lam a)⁻¹ • same.drive b a i) :=
      (bnd_drive hb).coord i
    have h1 := ((same.bnd_beat hy).map phase_cont).mul h0
    simp only [mul_smul_comm] at h1
    obtain ⟨v,hv,ev⟩ := potential H.var h1
    exact ⟨v,_,hv,ev.symm⟩

end Channel

/-! ## Volume -/

lemma box_helm (k : ℤ) (w : Wave) (x : V 3) :
    box (md k) w x = Polar.helm k w x :=
  box_md ..

lemma box_opposite (k : ℤ) (w : Wave) : box (md (-k)) w = box (md k) w :=
  Sm.ext fun _ ↦ by simp [box_md]

lemma box_star (k : ℤ) (w : Wave) : box (md k) (star w) = star (box (md k) w) := by
  rw [← box_opposite]
  simp only [box_eq, md_star, star_sum, star_smul, star_trivial]

lemma box_dx (k : ℤ) (w : Wave) (i : Fin 3) :
    box (md k) (diffOp i w) = diffOp i (box (md k) w) := by
  simp only [box_eq, map_sum, map_smul]
  rw [← md_succ k]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [md_comm k l i.succ, md_comm k j i.succ]

lemma l2_star {w : Wave} (h : MemLp w 2) : MemLp (star w).toFun 2 := by
  rw [show (star w).toFun = star w.toFun from funext fun _ ↦ Sm.star_apply ..]
  exact h.star

/-- Laplace uniqueness modulo a decaying function and a square integrable one. -/
lemma lap_unique [Polar.Radiation] {u v : Wave} (hu : Decay (-1) u) (hv : MemLp v 2)
    (he : box (md 0) u = box (md 0) v) : u = v := by
  apply sub_eq_zero.mp
  have e : box (md 0) (u-v) = 0 := by rw [map_sub, he, sub_self]
  have h (x) : Polar.lap3 (u-v).toFun x = 0 := by
    have := box_helm 0 (u-v) x
    rw [e] at this
    simpa [Polar.helm] using this.symm
  refine Sm.ext fun x ↦ ?_
  rw [Sm.zero_apply]
  refine Polar.Radiation.lap_zero (u-v).smooth h hv.neg ?_ x
  simp only [Pi.neg_apply, Sm.sub_apply, sub_neg_eq_add, sub_add_cancel]
  exact (Asymptotics.isLittleO_one_iff ℝ).mpr (hu.tends (by norm_num))

namespace Channel

structure Moment (s : Channel) (w : Wave) (F : Quartet → ℂ) : Prop where
  bnd : Bnd s.quart F
  lim : Tendsto (fun n ↦ shell n [] w) atTop (𝓝 (∫ q, F q ∂s.quart))

namespace Moment
variable {s : Channel} {w v : Wave} {F G : Quartet → ℂ}

lemma congr (h : Moment s w F) (e : F =ᵐ[s.quart] G) : Moment s w G :=
  ⟨h.bnd.congr e,by rw [← integral_congr_ae e]; exact h.lim⟩

lemma eq (h : Moment s w F) (e : ∀ q, F q = G q) : Moment s w G :=
  h.congr (ae_of_all _ e)

lemma zero : Moment s 0 (fun _ ↦ 0) :=
  ⟨Bnd.const _,by simp⟩

lemma add (h : Moment s w F) (h' : Moment s v G) : Moment s (w+v) (fun q ↦ F q + G q) :=
  ⟨h.bnd.add h'.bnd,by
    rw [integral_add h.bnd.integrable h'.bnd.integrable]
    simp only [map_add]; exact h.lim.add h'.lim⟩

lemma smul (h : Moment s w F) (r : ℝ) : Moment s (r • w) (fun q ↦ r • F q) :=
  ⟨(Bnd.const _).smul h.bnd,by rw [integral_smul]; simp only [map_smul]; exact h.lim.const_smul r⟩

lemma neg (h : Moment s w F) : Moment s (-w) (fun q ↦ -F q) := by
  simpa only [neg_one_smul] using h.smul (-1)

def tracking (s : Channel) : Tracking Wave ℂ Quartet where
  rel := Moment s
  zero := zero
  add := add
  smul r _ _ h := h.smul r

end Moment

section Scalar
variable {s : Channel} {u v : Wave} {F G : Duo → ℂ}

lemma product (hu : s.Joint u F) (hv : s.Joint v G) :
    s.Moment (u * star v) (fun q ↦ F q.1 * star (G q.2)) := by
  refine ⟨(hu.bnd.comp s.quart_fst).mul (hv.bnd.comp s.quart_snd).star, ?_⟩
  have hi : Integrable (u * star v).toFun := by
    rw [show (u * star v).toFun = u.toFun * (star v).toFun from funext fun _ ↦ Sm.mul_apply ..]
    exact (joint_l2 hu).integrable_mul (l2_star (joint_l2 hv))
  have := shell_integrable hi
  simp only [Sm.mul_apply, Sm.star_apply, hu.eq, hv.eq,
    s.plancherel hu.bnd hv.bnd] at this
  exact this

lemma exchange (hu : s.Joint (box (md s.k) u) F)
    (h : Decay 0 u) (hd : ∀ i, Decay (-1) (diffOp i u))
    (hv : s.Joint v G) (hb : Bnd pairs (fun a ↦ (s.lam a)⁻¹ • G a)) :
    s.Moment (u * star v) (fun q ↦ (-((s.lam q.1)⁻¹ • F q.1)) * star (G q.2)) := by
  obtain ⟨p,hp,rfl⟩ := potential hv hb
  have hm := product hu hp
  rw [← box_star]
  refine Moment.congr ⟨hm.bnd, shell_exchange _ _ (by simpa) (by simpa)
    (l2_star (joint_l2 hp)) hm.lim⟩ ?_
  filter_upwards [s.ae_resonant] with q hq
  rw [star_neg, star_smul, star_trivial, hq.lam, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]

/-! Static (mixed-channel) exchange, for pairing the variation of column
two against a symbol with only one phase cancellation. -/

private def d (i : Fin 3) (a : Duo) := iq 0 (mixed.freq a) i.succ

private def prim (F : Duo → ℂ) (i : Fin 3) (a : Duo) :=
  -((mixed.lam a)⁻¹ • (d i a * F a))

private lemma d_star (i : Fin 3) (a : Duo) : star (d i a) = -d i a := by
  simp [d, iq_sp]

private lemma d_d (a : Duo) (z : ℂ) : ∑ i, d i a * (d i a * z) = -(mixed.lam a • z) := by
  have := box_sym 0 (mixed.freq a) z
  rw [box_eq_spatial] at this
  simpa [dq, symbol_apply, iq_zero, d, lam, k_mixed, Complex.real_smul] using this

private lemma recover {a : Duo} (ha : Good a) (F : Duo → ℂ) :
    ∑ i, d i a * prim F i a = F a := by
  simp only [prim, mul_neg, mul_smul_comm, Finset.sum_neg_distrib, ← Finset.smul_sum]
  rw [d_d, smul_neg, neg_neg, inv_smul_smul₀ (mixed.lam_ne ha)]

private lemma d_dx (hv : mixed.Joint v G) (i : Fin 3) :
    mixed.Joint (diffOp i v) (fun a ↦ d i a * G a) := by
  rw [← md_succ 0]; exact Made.md mixed.bnd_freq hv 0 i.succ

private lemma gradient [Polar.Radiation] (hu : mixed.Joint (box (md 0) u) F) (i : Fin 3)
    (hd : Decay (-1) (diffOp i u)) (hb : Bnd pairs (fun a ↦ -prim F i a)) :
    mixed.Joint (diffOp i u) (prim F i) := by
  simp only [prim, neg_neg] at hb
  obtain ⟨w,hw,h⟩ := potential (d_dx hu i) hb
  rw [k_mixed, ← box_dx] at h
  rw [lap_unique hd (joint_l2 hw) h.symm]; exact hw

private lemma shift_deriv {J : Quartet → ℂ} (i : Fin 3) (hu : Decay (-1) u)
    (hv : MemLp v 2) (h : s.Moment (diffOp i u * star v) J) :
    s.Moment (u * star (diffOp i v)) (fun q ↦ -J q) := by
  refine ⟨h.neg.bnd,?_⟩
  simp only [← diffOp_star, shell_move, integral_neg]
  have h' := shell_l2 [i] (by simp) hu (l2_star hv) (by norm_num)
  simpa only [sub_zero] using h.lim.neg.sub h'

private lemma prim_bnd {y : V 3 → ℝ} (hy : RoundSm y) (hb : Bnd pairs F) (i : Fin 3) :
    Bnd pairs (prim (fun a ↦ phase (mixed.beat y a) * F a) i) := by
  have hi : RoundSm (fun d ↦ d i) := fun _ _ ↦ (contDiff_apply ℝ ℝ i).contDiffAt
  refine (mixed.bnd_phaseprod hi hy hb (by simp)).congr (ae_of_all _ fun a ↦ ?_)
  simp only [prim, d, iq_sp, freq_mixed, phase, beat_mixed, Pi.sub_apply, neg_mul, smul_neg, neg_neg]

private lemma pair_prim (F G : Duo → ℂ) {q : Quartet} (h : mixed.Resonant q) :
    ∑ i, -(prim F i q.1 * star (prim G i q.2)) =
      (-((mixed.lam q.1)⁻¹ • F q.1)) * star (G q.2) := by
  conv => rhs; rw [← recover h.snd G, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := congrArg (fun p ↦ iq 0 p i.succ) h.freq
  change d i q.1 = d i q.2 at this
  rw [prim, this, star_mul', d_star, ← mul_smul_comm]
  ring

private lemma exchange_static [Polar.Radiation]
    (hu : mixed.Joint (box (md 0) u) F)
    (h : Decay (-1) u) (hd : ∀ i, Decay (-1) (diffOp i u))
    (hv : mixed.Joint v G)
    (hb : ∀ i, Bnd pairs (prim F i)) (hb' : ∀ i, Bnd pairs (prim G i)) :
    mixed.Moment (u * star v) (fun q ↦ (-((mixed.lam q.1)⁻¹ • F q.1)) * star (G q.2)) := by
  choose p hp using fun i ↦ Made.exists_wave mixed.bnd_freq (hb' i)
  have hs : mixed.Joint (∑ i, diffOp i (p i)) (fun a ↦ ∑ i, d i a * prim G i a) :=
    (Made.tracking mixed.bnd_freq).sum _ fun i ↦ d_dx (hp i) i
  have e := (hs.congr (ae_good.mono fun _ ha ↦ recover ha G)).uniq hv
  rw [← e, star_sum, Finset.mul_sum]
  have hm i := shift_deriv i h (joint_l2 (hp i)) (product
    (gradient hu i (hd i) ((hb i).map continuous_neg)) (hp i))
  refine Moment.congr (F := fun q ↦ ∑ i, -(prim F i q.1 * star (prim G i q.2))) ?_
    (mixed.ae_resonant.mono fun _ ↦ pair_prim F G)
  exact (Moment.tracking mixed).sum _ hm

end Scalar

/-! Limits after variation. The phase variations of the quartet product have been
collected and the test phase factored out. -/

def Tested (s : Channel) (y z : V 3 → ℝ) (u : DW) (H : Quartet → ℂ) : Prop :=
  s.Moment (part true u) (fun q ↦ (s.diffBeat y q * s.beat z q.2) • H q)

namespace Tested
variable {s : Channel} {y z : V 3 → ℝ} {u v : DW} {H K : Quartet → ℂ}

lemma eq (h : Tested s y z u H) (e : ∀ q, H q = K q) : Tested s y z u K :=
  funext e ▸ h

lemma neg (h : Tested s y z u H) : Tested s y z (-u) (fun q ↦ -H q) := by
  simp only [Tested, map_neg, smul_neg]; exact Moment.neg h

lemma add (h : Tested s y z u H) (h' : Tested s y z v K) :
    Tested s y z (u + v) (fun q ↦ H q + K q) := by
  simp only [Tested, map_add, smul_add]; exact Moment.add h h'

lemma sum {I : Type} [Fintype I] {u : I → DW} {H : Quartet → I → ℂ}
    (h : ∀ i, Tested s y z (u i) (fun q ↦ H q i)) :
    Tested s y z (∑ i, u i) (fun q ↦ ∑ i, H q i) := by
  simp only [Tested, map_sum, Finset.smul_sum]
  exact (Moment.tracking s).sum _ h

lemma lim (h : Tested s y z u H) :
    Tendsto (fun n ↦ vshell n [] u) atTop
      (𝓝 (∫ q, (s.diffBeat y q * s.beat z q.2) * (H q).re ∂s.quart)) := by
  unfold Tested at h
  have L := (Complex.continuous_re.tendsto _).comp h.lim
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm h.bnd.integrable] at L
  simp only [map_smul, Complex.reCLM_apply, smul_eq_mul] at L
  simp only [vshell_eq]; exact L

variable {F G : Duo → ℂ}

private lemma collect
    (ha : s.Moment (part false u * star (part true v))
      (fun q ↦ F q.1 * star (phase (s.beat y q.2) * (phase (s.beat z q.2) * G q.2))))
    (hb : s.Moment (part true u * star (part false v))
      (fun q ↦ (phase (s.beat y q.1) * F q.1) * star (phase (s.beat z q.2) * G q.2))) :
    Tested s y z (u * star v) (fun q ↦ F q.1 * star (G q.2)) := by
  rw [Tested, var_mul, part_star, part_star]
  refine (ha.add hb).eq fun q ↦ ?_
  simp only [phase, diffBeat, star_mul', Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  linear_combination
    ((s.beat y q.2 : ℂ) - (s.beat y q.1 : ℂ)) * (s.beat z q.2 : ℂ) *
      F q.1 * (starRingEnd ℂ) (G q.2) * Complex.I_sq

lemma contact (hu : (s.duoWave y).rel u F)
    (hv : (s.duoWave y).rel v (fun a ↦ phase (s.beat z a) * G a)) :
    Tested s y z (u * star v) (fun q ↦ F q.1 * star (G q.2)) :=
  collect (product hu.1 hv.2) (product hu.2 hv.1)

lemma off_shell [Polar.Radiation] {label : V 3 → ℝ} (hy : RoundSm y) (hz : RoundSm z)
    (hu : (s.duoWave y).rel (box (kd s.k) u) F)
    (hc : CovJet label s.k 0 u) (hd : ∀ i, Far (-1) (dx i u))
    (hv : (s.duoWave y).rel v (fun a ↦ phase (s.beat z a) * G a))
    (hG : Bnd pairs G) (hq : s = same → Bnd pairs (fun a ↦ (s.lam a)⁻¹ • G a)) :
    Tested s y z (u * star v) (fun q ↦ -((s.lam q.1)⁻¹ • F q.1) * star (G q.2)) := by
  have hu₀ := hu.1
  have hu₁ := hu.2
  rw [part_box_kd] at hu₀ hu₁
  have hd' (j i) : Decay (-1) (diffOp i (part j u)) := by
    rw [← part_dx]; exact hd i j
  refine collect (F := fun a ↦ -((s.lam a)⁻¹ • F a))
    (exchange hu₀ (hc.val.far false) (hd' false) hv.2 (s.bnd_phaseprod hy hz hG hq)) ?_
  simp only [mul_neg, mul_smul_comm]
  cases s with
  | same =>
    apply exchange hu₁ (hc.val.far true) (hd' true) hv.1
    simp only [← mul_smul_comm]
    exact ((same.bnd_beat hz).map phase_cont).mul (hq rfl)
  | mixed =>
    rw [k_mixed] at hc hu₁
    exact exchange_static hu₁ (hc.val.var.mono (by norm_num)) (hd' true) hv.1
      (prim_bnd hy hu₀.bnd) (prim_bnd hz hG)

end Tested

/-! Channel kernels. -/

def hardQ (s : Channel) (b : ProfileFn) (q : Quartet) : ℂ :=
  pair (flipTen (s.qhat b q.1)) (star (s.qhat b q.2))

def hardN (s : Channel) (b : ProfileFn) (q : Quartet) : ℂ :=
  pair3 (s.nhat b q.1) (star (cOp (s.nhat b q.2)))

def hard (s : Channel) (b : ProfileFn) (q : Quartet) : ℝ :=
  -s.weight * ((s.lam q.1)⁻¹ * (s.hardQ b q).re + (1/2) * (s.hardN b q).re)

/-- Quartic form kernel on resonant quartets. Includes sign and channel weight. -/
def kernel (s : Channel) (b : ProfileFn) (y z : V 3 → ℝ) (q : Quartet) : ℝ :=
  (s.diffBeat y q * s.diffBeat z q) * s.hard b q

def gain (s : Channel) (b : ProfileFn) (y z : V 3 → ℝ) : ℝ :=
  ∫ q, s.kernel b y z q ∂s.quart

variable {s : Channel} {y z label : V 3 → ℝ} {f g h : Ten DW} {b : ProfileFn}

lemma contact_term (s : Channel) (hf : PlaneField y f b)
    (hg : PlaneField y g (phaseDir z b)) :
    s.Tested y z (pair3 (s.n₂ f) (cOp (star (s.testN f g))))
      (fun q ↦ s.weight • s.hardN b q) := by
  have ha : (s.duoWave y).Arr (s.n₂ f) (fun a ↦ s.weight • s.nhat b a) :=
    (s.ray_N₂ hf).smul _
  have hv : (s.duoWave y).Arr (cOp (s.testN f g))
      (fun a ↦ phase (s.beat z a) • cOp (s.nhat b a)) := by
    simpa only [lin_smul] using (s.ray_testN hf hg).lin invCoeff
  simp only [hardN, ← pair3_smul_left, cOp, ← star_lin]
  unfold pair3 pair slice
  refine Tested.sum fun k ↦ Tested.sum fun i ↦ Tested.sum fun j ↦ ?_
  exact Tested.contact (ha (k,ix i j)) (hv (k,ix i j))

structure Two (label : V 3 → ℝ) (s : Channel) (f h : Ten DW) : Prop where
  eqn : P (kd s.k) h = -(s.weight • s.Q₂ f)
  cov (i : SymIx) : CovJet label s.k 0 (h i)
  grad (i : SymIx) (j : Fin 3) : Far (-1) (dx j (h i))
  real : s = mixed → star h = h

lemma exchange_term [Polar.Radiation]
    (hf : PlaneField y f b) (hg : PlaneField y g (phaseDir z b))
    (hb : Helical b) (hy : RoundSm y) (hz : RoundSm z) (ht : Two label s f h) :
    s.Tested y z (pair h (star (s.testQ f g)))
      (fun q ↦ -((s.lam q.1)⁻¹ • (2 * s.weight) • s.hardQ b q)) := by
  have H := driving hf ht.eqn
  have G := s.ray_testQ hf hg
  simp only [hardQ, ← pair_smul_left, ← pair_neg_left]
  unfold pair
  refine Tested.sum fun i ↦ Tested.sum fun j ↦ Tested.off_shell hy hz (H (ix i j))
    (ht.cov _) (ht.grad _) (G (ix i j)) ((s.bnd_qhat hb.smooth).coord _) ?_
  rintro rfl
  exact (bnd_quot hb).coord _

lemma diff_swap (s : Channel) (y : V 3 → ℝ) (q : Quartet) :
    s.diffBeat y q.swap = -s.diffBeat y q := by simp [diffBeat]

lemma hard_swap (b : ProfileFn) {q : Quartet} (h : s.Resonant q) :
    s.hard b q.swap = s.hard b q := by
  have h₁ : star (s.hardQ b q.swap) = s.hardQ b q := by
    simp only [hardQ, Prod.fst_swap, Prod.snd_swap, star_pair, star_star, star_lin]
    rw [pair_symm, ← flipTen, pair_flipTen, pair_symm]
  have h₂ : star (s.hardN b q.swap) = s.hardN b q := by
    simp only [hardN, Prod.fst_swap, Prod.snd_swap, star_pair3, star_star]
    rw [pair_cOp]; simp only [star_lin]
  simp [hard, h.lam, ← h₁, ← h₂]

/-! Bounded factorization useful also for regularity and the bump approximation.
In mixed, both beats cancel at collisions, in same the quotient is bounded by
itself. -/

def rho : Channel → Duo → ℝ
  | same, _ => 1
  | mixed, a => sep a

def block (s : Channel) (b : ProfileFn) (a : Duo) : Ten ℂ :=
  match s with
  | same => (same.lam a)⁻¹ • same.qhat b a
  | mixed => mixed.qhat b a

def coreFn (s : Channel) (p : (Ten ℂ × Ten ℂ) × ℝ × Conn ℂ × Conn ℂ) : ℝ :=
  -s.weight * ((pair (flipTen p.1.1) (star p.1.2)).re +
    1/2 * p.2.1 ^ 2 * (pair3 p.2.2.1 (star (cOp p.2.2.2))).re)

def core (s : Channel) (b : ProfileFn) (q : Quartet) : ℝ :=
  s.coreFn ((s.block b q.1,s.qhat b q.2),s.rho q.1,s.nhat b q.1,s.nhat b q.2)

def tap (s : Channel) (y : V 3 → ℝ) (a : Duo) := (s.rho a)⁻¹ * s.beat y a
def step (s : Channel) (y : V 3 → ℝ) (q : Quartet) := s.tap y q.1 - s.tap y q.2

lemma cd_coreFn (s : Channel) : ContDiff ℝ ∞ s.coreFn := by
  unfold coreFn
  have HR {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
      (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x ↦ (f x).re) :=
    Complex.reCLM.contDiff.comp hf
  refine contDiff_const.mul ((HR ?_).add ?_)
  · exact cd_pair (cd_lin _ contDiff_fst.fst) (cd_star contDiff_fst.snd)
  · exact (contDiff_const.mul (contDiff_snd.fst.pow 2)).mul
      (HR (cd_pair3 contDiff_snd.snd.fst
        (cd_star (cd_lin invCoeff contDiff_snd.snd.snd))))

lemma rho_cont (s : Channel) : Continuous s.rho := by
  cases s
  · exact continuous_const
  · exact sep_cont

lemma Resonant.rho {q : Quartet} (h : s.Resonant q) : s.rho q.1 = s.rho q.2 := by
  cases s
  · rfl
  · simpa [rho, sep, freq_mixed] using congrArg rad h.freq

lemma rho_pos (s : Channel) {a : Duo} (h : Good a) : 0 < s.rho a := by
  cases s
  · exact one_pos
  · exact h.pos

lemma core_eq (b : ProfileFn) {q : Quartet} (h : s.Resonant q) :
    s.core b q = s.rho q.1 ^ 2 * s.hard b q := by
  cases s with
  | same =>
    simp only [core, coreFn, rho, block, lin_smul, pair_smul_left, hard, hardQ, hardN,
      one_pow, one_mul, mul_one]
    rw [Complex.smul_re, smul_eq_mul]
  | mixed =>
    simp only [core, coreFn, rho, block, hard, hardQ, hardN, lam_mixed, sep]
    have := h.fst.pos
    field_simp

lemma diff_eq (y : V 3 → ℝ) {q : Quartet} (h : s.Resonant q) :
    s.diffBeat y q = s.rho q.1 * s.step y q := by
  simp only [diffBeat, step, tap, ← h.rho, ← mul_sub, mul_inv_cancel_left₀
    (s.rho_pos h.fst).ne']

lemma kernel_eq (b : ProfileFn) (y z : V 3 → ℝ) {q : Quartet} (h : s.Resonant q) :
    s.kernel b y z q = s.step y q * s.step z q * s.core b q := by
  rw [core_eq b h, kernel, diff_eq y h, diff_eq z h]
  ring

lemma bnd_core (s : Channel) (hb : Helical b) : Bnd s.quart (s.core b) := by
  have ha := s.bnd_nhat hb.smooth
  have hc := s.bnd_qhat hb.smooth
  have hk : Bnd pairs (s.block b) := by
    cases s
    · exact bnd_quot hb
    · exact hc
  have hr := bnd_id_pairs.map s.rho_cont
  exact (((hk.comp s.quart_fst).prod (hc.comp s.quart_snd)).prod
    ((hr.comp s.quart_fst).prod ((ha.comp s.quart_fst).prod
      (ha.comp s.quart_snd)))).map s.cd_coreFn.continuous

lemma bnd_tap (s : Channel) (hy : RoundSm y) : Bnd pairs (s.tap y) := by
  cases s
  · exact (Bnd.const ((1:ℝ)⁻¹)).mul (same.bnd_beat hy)
  · exact bnd_beat_diff hy

lemma bnd_step (s : Channel) (hy : RoundSm y) : Bnd s.quart (s.step y) :=
  ((s.bnd_tap hy).comp s.quart_fst).sub ((s.bnd_tap hy).comp s.quart_snd)

lemma bnd_kernel (s : Channel) (hb : Helical b) (hy : RoundSm y) (hz : RoundSm z) :
    Bnd s.quart (s.kernel b y z) :=
  (((s.bnd_step hy).mul (s.bnd_step hz)).mul (s.bnd_core hb)).congr
    (s.ae_resonant.mono fun _ h ↦ (kernel_eq _ _ _ h).symm)

private lemma Tested.symmetrize {u : DW} {H : Quartet → ℂ}
    (ht : s.Tested y z u H) (he : ∀ q, (H q).re = 2 * s.hard b q) :
    Tendsto (fun n ↦ vshell n [] u) atTop (𝓝 (-s.gain b y z)) := by
  let F (q : Quartet) := (s.diffBeat y q * s.beat z q.2) * (H q).re
  have hF : Bnd s.quart F := by
    simpa only [F, Complex.smul_re, smul_eq_mul] using (show Moment .. from ht).bnd.re
  suffices e : -s.gain b y z = ∫ q, F q ∂s.quart by rw [e]; exact ht.lim
  calc
    _ = ∫ q, (F q + F q.swap) / 2 ∂s.quart := by
      rw [gain, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [s.ae_resonant] with q hq
      simp only [kernel, F, he, hard_swap b hq, diff_swap, Prod.snd_swap]
      unfold diffBeat
      ring
    _ = _ := by
      rw [integral_div, integral_add hF.integrable
        (hF.comp s.quart_swap.quasiMeasurePreserving).integrable, s.integral_swap]
      ring

theorem volume [Polar.Radiation] (hf : PlaneField y f b) (hg : PlaneField y g (phaseDir z b))
    (hb : Helical b) (hy : RoundSm y) (hz : RoundSm z)
    (hp : ∀ i, CovJet label 1 (-1) (f i)) (hq : ∀ i, CovJet label 1 (-1) (g i))
    (ht : Two label s f h) :
    Tendsto (fun n ↦ vshell n [] (pair (star g) (s.src f h))) atTop
      (𝓝 (-s.gain b y z)) := by
  have hlim := ((exchange_term hf hg hb hy hz ht).add
    (s.contact_term hf hg).neg).symmetrize (b := b) (by
      intro q
      simp only [hard, Complex.add_re, Complex.neg_re, Complex.smul_re, smul_eq_mul]
      ring)
  have hc := s.current_limit hp hq ht.cov
  simp only [s.transfer_test _ (vshell_star _ _) f g h ht.real, sub_eq_add_neg]
  simpa only [add_zero, map_add, map_neg] using hlim.add hc

end Channel

/-! ### Flux and secular term -/

open Channel

lemma test_dx {y z : V 3 → ℝ} {b : ProfileFn} {g : Ten DW}
    (hg : PlaneField y g (phaseDir z b)) (i : Fin 3) :
    PlaneField y (dx i ∘ g) (fun d ↦ (d i * z d) • b d) := by
  intro j
  rw [← kd_succ 1]
  refine (MadeVar.kd bnd_id_round (hg j) 1 i.succ).congr (ae_of_all _ fun d ↦ ?_)
  simp only [iq_sp, phaseDir, phase, id_eq, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_mul]
  linear_combination -(d i : ℂ) * z d * b d j * Complex.I_sq

structure Secular (S : Wave) : Prop where
  imag : star S = -S
  rate : Decay 1 S
  d (i : Fin 3) : Decay 0 (diffOp i S)
  dd (i : Fin 3) : Decay (-1) (diffOp i (diffOp i S))

variable {y z label : V 3 → ℝ} {f g p : Ten DW} {b c : ProfileFn} {S : Wave}

private lemma odd_limit (h : Secular S)
    (i : Fin 3) (u : DW)
    (he : ∃ v : Wave, MemLp v 2 ∧ box (md 0) v = part true (u - star u)) :
    Tendsto (fun n ↦ vshell n [i] (rest S * u)) atTop (𝓝 0) := by
  obtain ⟨v,hv,ev⟩ := he
  have h₀ := shell_exchange_zero i h.rate h.d h.dd hv
  have er : S * box (md 0) v = part true (rest S * (u - star u)) := by
    rw [ev, var_mul, rest, part_withVar, part_withVar]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
  rw [er] at h₀
  have h₁ := (Complex.continuous_re.tendsto _).comp h₀
  simp only [Function.comp_def, ← vshell_eq, Complex.zero_re] at h₁
  have h₂ := h₁.div_const (2 : ℝ)
  rw [zero_div] at h₂
  refine h₂.congr fun n ↦ ?_
  have e : star (rest S) = -rest S := by
    apply var_ext
    intro j
    rw [part_star, map_neg, rest, part_withVar]
    split
    · rw [star_zero, neg_zero]
    · exact h.imag
  have ee : vshell n [i] (rest S * star u) = -vshell n [i] (rest S * u) := by
    rw [← vshell_star, star_mul', star_star, e, neg_mul, map_neg]
  rw [mul_sub, map_sub, ee]
  ring

private def seconds (f p : Ten DW) := pair f (flipTen (star p))
private def mat (b c : ProfileFn) (a : Duo) :=
  pair (b a.1) (flipTen (star (c a.2)))

private lemma track_seconds (hf : PlaneField y f b) (hp : PlaneField y p c) :
    (mixed.duoWave y).rel (seconds f p) (mat b c) := by
  unfold seconds mat; simp only [pair_eq]
  exact (mixed.ray_prod y).bil₀ pairCoeff (ray_left hf) ((mixed.ray_right hp).lin flipCoeff)

private lemma secular_potential {t : V 3 → ℝ} (hf : PlaneField y f b)
    (hp : PlaneField y p (fun d ↦ t d • b d)) (hy : RoundSm y) (ht : RoundSm t) :
    ∃ v : Wave, MemLp v 2 ∧ box (md 0) v =
      part true (seconds f p - star (seconds f p)) := by
  have e : star (seconds f p) = seconds p f := by
    simp only [seconds, star_pair, star_lin, star_star]
    rw [← flipTen, pair_flipTen]
  rw [e, sub_eq_add_neg]
  have h := (mixed.duoWave y).add (track_seconds hf hp)
    ((mixed.duoWave y).neg (track_seconds hp hf))
  have hv := h.2
  suffices hb : Bnd pairs (fun a ↦ (mixed.lam a)⁻¹ • (phase (mixed.beat y a) *
      (mat b (fun d ↦ t d • b d) a + -mat (fun d ↦ t d • b d) b a))) by
    obtain ⟨v,hv',ev⟩ := potential hv hb
    rw [k_mixed] at ev
    exact ⟨v,joint_l2 hv',ev⟩
  refine (mixed.bnd_phaseprod hy ht
    ((Bnd.const Complex.I).mul (track_seconds hf hf).1.bnd) (by simp)).congr
    (ae_of_all _ fun a ↦ ?_)
  refine congrArg (_ • ·) (congrArg (phase (mixed.beat y a) * ·) ?_)
  simp only [mat, star_smul, star_trivial, lin_smul, pair_smul_left, pair_smul_right,
    phase, beat_mixed, Complex.ofReal_sub, Complex.real_smul]
  rw [← flipTen]
  linear_combination ((t a.1 : ℂ) - t a.2) *
    pair (b a.1) (flipTen (star (b a.2))) * Complex.I_sq

lemma secular_limit (hf : PlaneField y f b) (hg : PlaneField y g (phaseDir z b))
    (hy : RoundSm y) (hz : RoundSm z) (hs : Secular S) (i : Fin 3) :
    Tendsto (fun n ↦ vshell n [i]
      (pair (dx i ∘ star g) (flipTen (rest S • f)))) atTop (𝓝 0) := by
  have ht : RoundSm (fun d ↦ d i * z d) :=
    fun d h ↦ (contDiff_apply ℝ ℝ i).contDiffAt.mul (hz d h)
  have e : pair (dx i ∘ star g) (flipTen (rest S • f)) =
      rest S * seconds f (dx i ∘ g) := by
    rw [pair_flipTen, show dx i ∘ star g = star (dx i ∘ g) by funext j; exact dx_star ..]
    simp only [seconds, pair_eq, bil₀_smul_left, smul_eq_mul]
  simp only [e]
  exact odd_limit hs i _ (secular_potential hf (test_dx hg i) hy ht)

lemma flux (hf : PlaneField y f b) (hg : PlaneField y g (phaseDir z b))
    (hy : RoundSm y) (hz : RoundSm z) (hs : Secular S)
    (hl : Decay 0 label)
    (cf : ∀ i, CovJet label 1 (-1) (f i)) (cg : ∀ i, CovJet label 1 (-1) (g i))
    {u : Ten DW} {R : V 3 → Ten ℂ} {G : Fin 3 → V 3 → Ten ℂ} {H : V 3 → ℝ}
    (hu : (response label 1).Arr (u - rest S • f) R)
    (hd : ∀ i, (incident label 1).Arr (dx i ∘ g) (G i))
    (hc : ∀ d, rad d = 1 → ContinuousAt H d)
    (he : ∀ i x, x ≠ 0 →
      (pair (star (G i x)) (flipTen (R x))).re = (rad x)⁻¹^2 * dir x i * H (dir x)) :
    Tendsto (fun n ↦ vshell n [] (pair (star g) (P (kd 1) u))) atTop
      (𝓝 (∫ d, H d ∂roundArea 3)) := by
  have hp i : box (kd 1) (star g i) = 0 := by
    have h := Plane.box (hg i)
    apply var_ext
    intro j
    rw [part_box_kd, Pi.star_apply, part_star, box_star, ← part_box_kd, h, map_zero]
    exact star_zero _
  have hd' i : (incident label (-1)).Arr (dx i ∘ star g) (fun x ↦ star (G i x)) := by
    intro j
    rw [Function.comp_apply, Pi.star_apply, dx_star]
    exact incident_star (hd i j)
  have hu' := hu.lin flipCoeff
  rw [show lin flipCoeff (u - rest S • f) = flipTen u - flipTen (rest S • f) by
    simp only [sub_eq_add_neg, lin_add, lin_neg, flipTen]] at hu'
  have hcov i : Cov label 1 0 ((rest S • f) i) :=
    ((Cov.fromRest hs.rate).mul (cf i).val).mono (by norm_num)
  have hq : ∀ i, Tendsto (fun n ↦ vshell n [i]
      (bil₀ pairCoeff (dx i ∘ star g) (flipTen (rest S • f)))) atTop (𝓝 0) :=
    fun i ↦ by simpa only [pair_eq] using secular_limit hf hg hy hz hs i
  have hw := response_flux pairCoeff 1 hl (star g) (flipTen u) (flipTen (rest S • f)) H
    hp (fun i ↦ (cg i).star.val) hd' hu' (fun i ↦ Cov.lin₀ hcov _) hq hc
    (by simpa only [pair_eq] using he)
  have e : flipTen (box (kd 1) ∘ u) = box (kd 1) ∘ flipTen u :=
    funext fun _ ↦ (map_lin _ _ u _).symm
  simp only [P, e, bil₀_neg_right, bil₀_smul_right, pair_eq, map_neg, map_smul, smul_eq_mul]
  have hw' := (hw.const_mul (1/2)).neg
  rwa [← mul_assoc, one_div_mul_cancel (two_ne_zero : (2:ℝ) ≠ 0), one_mul, neg_neg] at hw'

/-- Combined-channel gain functional. -/
def form4 (b : ProfileFn) (y z : V 3 → ℝ) := mixed.gain b y z + same.gain b y z

lemma volume_tot [Polar.Radiation] (hf : PlaneField y f b) (hg : PlaneField y g (phaseDir z b))
    (hb : Helical b) (hy : RoundSm y) (hz : RoundSm z)
    (cf : ∀ i, CovJet label 1 (-1) (f i)) (cg : ∀ i, CovJet label 1 (-1) (g i))
    {u h₀ h₂ : Ten DW} (h₁ : Two label mixed f h₀) (h₂' : Two label same f h₂)
    (eqn : P (kd 1) u = -(mixed.src f h₀ + same.src f h₂)) :
    Tendsto (fun n ↦ vshell n [] (pair (star g) (P (kd 1) u))) atTop (𝓝 (form4 b y z)) := by
  simp only [eqn, pair_neg_right, pair_add_right, map_neg, map_add]
  simpa only [← neg_add, neg_neg, form4] using
    ((Channel.volume hf hg hb hy hz cf cg h₁).add
      (Channel.volume hf hg hb hy hz cf cg h₂')).neg

/-! ## Functional properties -/

namespace Channel
variable (s : Channel)

def quadProd (t : V 3 → ℝ) (q : Quartet) : ℝ :=
  t q.1.1 * t q.1.2 * (t q.2.1 * t q.2.2)

lemma mate_real (x : ℝ) : s.mate (x : ℂ) = (x : ℂ) := by
  cases s <;> simp [mate]

lemma qhat_trans (t : V 3 → ℝ) {a : Duo}
    (h : c a.1 = t a.1 • b a.1) (h' : c a.2 = t a.2 • b a.2) :
    s.qhat c a = (t a.1 * t a.2) • s.qhat b a := by
  have := s.qs_scale (t a.1) (t a.2) (datum b a.1) (datum b a.2)
  rw [mate_real, ← Complex.ofReal_mul] at this
  simp only [Complex.coe_smul, datum] at this
  simp only [qhat, datum, h, h']; exact this

lemma nhat_trans (t : V 3 → ℝ) {a : Duo}
    (h : c a.1 = t a.1 • b a.1) (h' : c a.2 = t a.2 • b a.2) :
    s.nhat c a = (t a.1 * t a.2) • s.nhat b a := by
  have := s.ns_scale (t a.1) (t a.2) (datum b a.1) (datum b a.2)
  rw [mate_real, ← Complex.ofReal_mul] at this
  simp only [Complex.coe_smul, datum] at this
  simp only [nhat, datum, h, h']; exact this

def Slots (q : Quartet) (P : V 3 → Prop) : Prop :=
  P q.1.1 ∧ P q.1.2 ∧ P q.2.1 ∧ P q.2.2

lemma hard_trans (t : V 3 → ℝ) {q : Quartet} (h : Slots q (fun d ↦ c d = t d • b d)) :
    s.hard c q = quadProd t q * s.hard b q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  simp only [hard, hardQ, hardN, qhat_trans s t h₁ h₂, qhat_trans s t h₃ h₄,
    nhat_trans s t h₁ h₂, nhat_trans s t h₃ h₄, lin_smul, star_smul, star_trivial,
    pair_smul_left, pair_smul_right, pair3_smul_left, pair3_smul_right, Complex.smul_re,
    smul_eq_mul, quadProd, flipTen, cOp]
  ring

lemma hard_support {q : Quartet} (h : s.hard b q ≠ 0) : Slots q (fun d ↦ b d ≠ 0) := by
  classical
  let t (d) : ℝ := if b d = 0 then 0 else 1
  have he (d) : b d = t d • b d := by by_cases hd : b d = 0 <;> simp [t,hd]
  have hp : quadProd t q ≠ 0 := by
    intro hz
    exact h (by rw [s.hard_trans t ⟨he _,he _,he _,he _⟩, hz, zero_mul])
  have hz (d) (hne : t d ≠ 0) : b d ≠ 0 := fun hd ↦ hne (ite_eq_left hd)
  rw [quadProd, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at hp
  exact ⟨hz _ hp.1.1,hz _ hp.1.2,hz _ hp.2.1,hz _ hp.2.2⟩

lemma gain_congr_y {y' : V 3 → ℝ}
    (h : ∀ d, rad d = 1 → b d ≠ 0 → y d = y' d) :
    s.gain b y z = s.gain b y' z := by
  refine integral_congr_ae ?_
  filter_upwards [s.ae_resonant] with q hq
  by_cases e : s.hard b q = 0
  · simp [kernel, e]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.hard_support e
  simp only [kernel, diffBeat, beat, rightY, h _ hq.fst.one h₁, h _ hq.fst.two h₂,
    h _ hq.snd.one h₃, h _ hq.snd.two h₄]

lemma kernel_scale (t : V 3 → ℝ) (h : ∀ d, rad d = 1 → c d = t d • b d)
    {q : Quartet} (hq : s.Resonant q) :
    s.kernel c y z q = quadProd t q * s.kernel b y z q := by
  rw [kernel, kernel, hard_trans s t
    ⟨h _ hq.fst.one,h _ hq.fst.two,h _ hq.snd.one,h _ hq.snd.two⟩, mul_left_comm]

lemma gain_scale (r : ℝ) (h : ∀ d, rad d = 1 → c d = r • b d) :
    s.gain c y z = r^4 * s.gain b y z := by
  rw [gain, gain, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [s.ae_resonant] with q hq
  rw [s.kernel_scale (fun _ ↦ r) h hq, quadProd]
  ring

lemma gain_symm (b : ProfileFn) (y z : V 3 → ℝ) :
    s.gain b y z = s.gain b z y := by
  unfold gain kernel
  simp only [mul_comm (s.diffBeat y _) (s.diffBeat z _)]

lemma gain_zero (b : ProfileFn) (z : V 3 → ℝ) : s.gain b 0 z = 0 := by
  simp [gain, kernel, diffBeat, beat, rightY]

lemma gain_smul (r : ℝ) : s.gain b (r • y) z = r * s.gain b y z := by
  rw [gain, gain, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
  simp only [kernel, diffBeat, beat, rightY, Pi.smul_apply, smul_eq_mul]; ring

lemma gain_add {y' : V 3 → ℝ}
    (hb : Helical b) (hy : RoundSm y) (hy' : RoundSm y') (hz : RoundSm z) :
    s.gain b (y+y') z = s.gain b y z + s.gain b y' z := by
  rw [gain, gain, gain, ← integral_add (s.bnd_kernel hb hy hz).integrable
    (s.bnd_kernel hb hy' hz).integrable]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
  simp only [kernel, diffBeat, beat, rightY, Pi.add_apply]; ring

end Channel

lemma form4_scale (r : ℝ) (h : ∀ d, rad d = 1 → c d = r • b d) :
    form4 c y z = r^4 * form4 b y z := by
  rw [form4, form4, mul_add, mixed.gain_scale r h, same.gain_scale r h]

lemma form4_congr {y' : V 3 → ℝ} (h : ∀ d, rad d = 1 → b d ≠ 0 → y d = y' d) :
    form4 b y z = form4 b y' z := by
  rw [form4, form4, mixed.gain_congr_y h, same.gain_congr_y h]

lemma form4_symm (b : ProfileFn) (y z : V 3 → ℝ) : form4 b y z = form4 b z y := by
  rw [form4, form4, mixed.gain_symm, same.gain_symm]

lemma form4_zero (b : ProfileFn) (z : V 3 → ℝ) : form4 b 0 z = 0 := by
  simp only [form4, gain_zero, add_zero]

lemma form4_smul (r : ℝ) : form4 b (r • y) z = r * form4 b y z := by
  simp only [form4, gain_smul, mul_add]

lemma form4_add {y' : V 3 → ℝ}
    (hb : Helical b) (hy : RoundSm y) (hy' : RoundSm y') (hz : RoundSm z) :
    form4 b (y+y') z = form4 b y z + form4 b y' z := by
  simp only [form4, gain_add _ hb hy hy' hz]
  rw [add_add_add_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc
