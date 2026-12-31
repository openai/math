module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.CableAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

open scoped Names

open_stabilization_methods

/-!
# Exterior readings and sensor integration by parts

This file supplies CableAPI (for the exterior continuation arguments
in Hn). See `cableProvider`. We first give kernel estimates, then use them
on decks with the wiring algebra.

Consider a smooth first-order operator affine in derivatives. Its first
variation is sampled against a receiver profile. Assuming support of the
profile stays away from the boundary of the sample window, we can integrate
by parts. The result is an order-zero measurement with kernel depending
smoothly on just first jets. See `Good.reading`.

We give a few variants on value bounds for slot measurements (`Audio`),
then combine to obtain the signal estimates needed in the cable API:
* First variation and dependence on basepoint: `Console.hear`, `Console.lip`.
* Secant remainder (scalar mean value theorem): `Console.secant`.
* Resulting actuator jet bounds: `Amp.jet`.
The estimates here are on hyperfamilies; in the signal bounds, channel
indices stay standard but slab number need not.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix
section
namespace Kernel
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open _root_.Filter _root_.Set MeasureTheory
open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
local notation "M" => V 4

/-! ## Derivative sampling -/

def read (s : ℝ) (n : ℤ) (f : M → ℝ) := sample s n (Ground.curry f)

section
variable {s : ℝ} {n : ℤ} {f g : M → ℝ}

lemma sampleCont_curry (hf : ContinuousOn f (window s n)) :
    sampleCont s n (Ground.curry f) := by
  simpa only [sampleCont, Ground.uncurry_curry]

lemma read_congr (h : EqOn f g (window s n)) : read s n f = read s n g :=
  sample_congr fun _ ht _ hx => h (tx_mem_window.mpr ⟨ht,hx⟩)

lemma read_add (hf : ContinuousOn f (window s n)) (hg : ContinuousOn g (window s n)) :
    read s n (f + g) = read s n f + read s n g :=
  sample_add (sampleCont_curry hf) (sampleCont_curry hg)

structure Silent (s : ℝ) (n : ℤ) (f : M → ℝ) : Prop where
  c : ContinuousOn f (window s n)
  quiet : read s n f = 0

lemma Silent.sum {ι : Type*} {F : ι → M → ℝ} (h : ∀ i, Silent s n (F i)) (S : Finset ι) :
    Silent s n (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨continuousOn_const, sample_zero⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨(h i).c.add ih.c, ?_⟩
    rw [read_add (h i).c ih.c, (h i).quiet, ih.quiet, add_zero]

lemma silent_pd (hc : ∀ z ∈ window s n, ContDiffAt ℝ 1 f z)
    (he : ∀ z ∈ window s n, window s n ∉ 𝓝 z → f =ᶠ[𝓝 z] 0)
    (i : Fin 4) : Silent s n (pd i f) := by
  have hd : ContinuousOn (pd i f) (window s n) := fun z hz =>
    ((hc z hz).pd (m := 0) i (by simp)).continuousAt.continuousWithinAt
  refine ⟨hd, ?_⟩
  rw [read, sample_prod (sampleCont_curry hd)]

  let L := txCLE 3
  let S := first s n ×ˢ cube
  have hS : IsClosed S := (isCompact_Icc.prod isCompact_cube).isClosed
  have hp (p) : L p ∈ window s n ↔ p ∈ S := tx_mem_window
  let g := S.indicator (f ∘ L)
  let v := L.symm (Pi.single i 1)
  have hg (p) : DifferentiableAt ℝ g p ∧
      fderiv ℝ g p v = S.indicator (pd i f ∘ L) p := by
    by_cases h : p ∈ S
    · have hz := (hp p).mpr h
      have heq : g =ᶠ[𝓝 p] (f ∘ L) := by
        by_cases hn : window s n ∈ 𝓝 (L p)
        · filter_upwards [L.continuous.continuousAt hn] with q hq
          exact indicator_of_mem ((hp q).mp hq) _
        · filter_upwards [L.continuous.continuousAt.eventually (he _ hz hn)] with q hq
          by_cases hs : q ∈ S
          · exact indicator_of_mem hs _
          · exact (indicator_of_notMem hs _).trans hq.symm
      have hd' := ((((hc _ hz).differentiableAt (by simp)).hasFDerivAt.comp p
        L.hasFDerivAt).congr_of_eventuallyEq heq)
      refine ⟨hd'.differentiableAt, ?_⟩
      rw [hd'.fderiv, indicator_of_mem h]
      change fderiv ℝ f (L p) (L (L.symm _)) = _
      rw [L.apply_symm_apply]
      rfl
    · have heq : g =ᶠ[𝓝 p] fun _ => 0 :=
        (hS.isOpen_compl.eventually_mem h).mono fun _ h => indicator_of_notMem h _
      have hz := (hasFDerivAt_const (𝕜 := ℝ) ..).congr_of_eventuallyEq heq

      exact ⟨hz.differentiableAt, by rw [hz.fderiv, indicator_of_notMem h]; rfl⟩
  let μ : Measure (ℝ × V 3) := volume.prod volume
  have hg' : (fun p => fderiv ℝ g p v) = S.indicator (pd i f ∘ L) := funext fun p => (hg p).2
  change ∫ p in S, (pd i f ∘ L) p ∂μ = _
  rw [← integral_indicator hS.measurableSet, ← hg']
  have hi : Integrable g μ :=
    (integrable_indicator_iff hS.measurableSet).mpr
      (sampleCont_curry (fun z hz => (hc z hz).continuousAt.continuousWithinAt)).integrable
  have hj : Integrable (fun p => fderiv ℝ g p v) μ := by
    rw [hg']
    exact (integrable_indicator_iff hS.measurableSet).mpr (sampleCont_curry hd).integrable
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (v := v) (g := g) (f := fun _ => 1)
    (by simp) (by simpa using hj) (by simpa using hi)
    (fun _ _ => differentiableAt_const _) (fun p _ => (hg p).1)

end

/-! ## Coefficients -/

variable {P U : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

section

variable (C : P × Jet1 U → M)

structure Good : Prop where
  cd : ContDiff ℝ ∞ C
  affine (p u d) :
    C (p,u,d) = C (p,u,0) + fderiv ℝ C (p,u,0) (0,0,d)

/-- Response paired with a receiver. -/
def pre (q : M × P × Jet1 U) : Jet1 U →L[ℝ] ℝ :=
  (dotProductB q.1).comp ((fderiv ℝ C q.2).comp (.inr ℝ _ _))

def basisD (i : Fin 4) : U →L[ℝ] Jet1 U :=
  (ContinuousLinearMap.inr ℝ _ _).comp (.single ℝ (fun _ => U) i)

/-- Coefficient of the ith derivative, depending only on values. -/
def tick (i : Fin 4) (q : M × P × U) : U →L[ℝ] ℝ :=
  (pre C (q.1, q.2.1, q.2.2, 0)).comp (basisD i)

abbrev Data (P U : Type) := Jet1 M × Jet1 P × Jet1 U

/-- After integration by parts. -/
def K (q : Data P U) : U →L[ℝ] ℝ :=
  (pre C (q.1.1, q.2.1.1, q.2.2)).comp (.inl ℝ _ _) -
    ∑ i, fderiv ℝ (tick C i) (q.1.1, q.2.1.1, q.2.2.1)
      (q.1.2 i, q.2.1.2 i, q.2.2.2 i)

variable {C}

lemma Good.pre_cd (h : Good C) : ContDiff ℝ ∞ (pre C) :=
  ((dotProductB (n := Fin 4)).contDiff.comp contDiff_fst).clm_comp
    (((h.cd.fderiv_right (by simp)).comp contDiff_snd).clm_comp contDiff_const)

lemma Good.tick_cd (h : Good C) (i) : ContDiff ℝ ∞ (tick C i) :=
  (h.pre_cd.comp (contDiff_fst.prodMk
    (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_const)))).clm_comp contDiff_const

lemma Good.K_cd (h : Good C) : ContDiff ℝ ∞ (K C) := by
  unfold K
  refine ((h.pre_cd.comp (contDiff_fst.fst.prodMk (contDiff_snd.fst.fst.prodMk
    contDiff_snd.snd))).clm_comp contDiff_const).sub (ContDiff.sum fun i _ => ?_)
  exact (((h.tick_cd i).fderiv_right (by simp)).comp (contDiff_fst.fst.prodMk
    (contDiff_snd.fst.fst.prodMk contDiff_snd.snd.fst))).clm_apply
      ((contDiff_pi.mp contDiff_fst.snd i).prodMk ((contDiff_pi.mp contDiff_snd.fst.snd i).prodMk
        (contDiff_pi.mp contDiff_snd.snd.snd i)))

lemma pre_zero (p j) : pre C (0,p,j) = 0 := by
  rw [pre, map_zero]
  rfl

lemma tick_zero (i p u) : tick C i (0,p,u) = 0 := by
  rw [tick, pre_zero]
  rfl

lemma onLine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x v : E} (h : ContDiff ℝ ∞ f) {w : F} (b : F)
    (ha : ∀ t : ℝ, f (x + t • v) = b + t • w) : fderiv ℝ f x v = w := by
  apply (((h.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt v).unique
  unfold HasLineDerivAt
  rw [funext ha]
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add b)

lemma Good.dtick_zero (h : Good C) (i p u a b) :
    fderiv ℝ (tick C i) (0,p,u) (0,a,b) = 0 := by
  apply onLine (h.tick_cd i) 0
  intro t
  change tick C i (0 + t • 0, p + t • a, u + t • b) = _
  rw [smul_zero, zero_add, tick_zero, smul_zero, zero_add]

lemma Good.K_zero (h : Good C) (p u) : K C (0,p,u) = 0 := by
  simp only [K, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, pre_zero, h.dtick_zero,
    Finset.sum_const_zero, sub_zero]
  rfl

lemma Good.free (h : Good C) (p u d e) :
    fderiv ℝ C (p,u,d) (0,0,e) = fderiv ℝ C (p,u,0) (0,0,e) := by
  apply onLine h.cd (C (p,u,d))
  intro t
  change C (p + t • 0, u + t • 0, d + t • e) = _
  rw [smul_zero, smul_zero, add_zero, add_zero, h.affine, h.affine p u d]
  have hz : ((0,0,d + t • e) : P × Jet1 U) = (0,0,d) + t • (0,0,e) :=
    (Prod.ext (by simp) (Prod.ext (by simp) rfl))
  rw [hz, map_add, map_smul, add_assoc]

lemma Good.tick_term (h : Good C) (i r p u v) :
    pre C (r,p,u) (basisD i v) = tick C i (r,p,u.1) v :=
  congrArg (dotProductB r) (h.free p u.1 u.2 (Pi.single i v))

lemma Good.expand (h : Good C) (r p u v) :
    pre C (r,p,u) v =
      pre C (r,p,u) (v.1,0) + ∑ i, tick C i (r,p,u.1) (v.2 i) := by
  have e : v = (v.1,0) + ∑ i, basisD i (v.2 i) := by
    change v = (v.1,0) + ∑ i, ((0, Pi.single i (v.2 i)) : Jet1 U)
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, Finset.univ_sum_single])
  conv_lhs => rw [e]
  simp only [map_add, map_sum, h.tick_term]

/-! ## Flux -/

variable (C) (r : M → M) (p : M → P) (u v : M → U)

def data (z : M) : Data P U := (j1 r z, j1 p z, j1 u z)

/-- Order-zero measurement integrand. -/
def tone (z : M) : ℝ := K C (data r p u z) (v z)

def source (z : M) : ℝ := pre C (r z, p z, j1 u z) (j1 v z)

def flux (i : Fin 4) (z : M) : ℝ :=
  tick C i (r z, p z, u z) (v z)

variable {C r p u v}

lemma cont_j1 {f : M → U} {z} (h : ContDiffAt ℝ 1 f z) : ContinuousAt (j1 f) z :=
  h.continuousAt.prodMk (continuousAt_pi.mpr fun i =>
    (h.pd (m := 0) i (by simp)).continuousAt)

lemma jet_zero {f : M → U} {z} (h : f =ᶠ[𝓝 z] 0) : j1 f z = 0 :=
  Prod.ext h.self_of_nhds (funext fun i =>
    (h.pd i).self_of_nhds.trans (by simp [pd]))

variable (r p u v)

structure Here (z : M) : Prop where
  rcd : ContDiffAt ℝ 1 r z
  pcd : ContDiffAt ℝ 1 p z
  ucd : ContDiffAt ℝ 1 u z
  vcd : ContDiffAt ℝ 1 v z

variable (C)

structure Balance (z : M) : Prop where
  c : ContinuousAt (tone C r p u v) z
  cd (i) : ContDiffAt ℝ 1 (flux C r p u v i) z
  eq : source C r p u v z = tone C r p u v z + ∑ i, pd i (flux C r p u v i) z

variable {C r p u v} {z : M}

lemma Here.pd_flux (l : Here r p u v z) (h : Good C) (i : Fin 4) :
    pd i (flux C r p u v i) z =
      fderiv ℝ (tick C i) (r z,p z,u z) (pd i r z, pd i p z, pd i u z) (v z) +
        tick C i (r z,p z,u z) (pd i v z) := by
  have hr := l.rcd.differentiableAt (by simp)
  have hp := l.pcd.differentiableAt (by simp)
  have hu := l.ucd.differentiableAt (by simp)
  have hv := l.vcd.differentiableAt (by simp)

  have hd := hr.prodMk (hp.prodMk hu)
  have ht := (h.tick_cd i).differentiable (by simp) (r z,p z,u z)
  refine (pd_clm_apply (ht.comp z hd) hv).trans ?_
  rw [pd_comp ht hd, pd_prodMk hr (hp.prodMk hu), pd_prodMk hp hu]
  rfl

lemma Here.balance (l : Here r p u v z) (h : Good C) : Balance C r p u v z where
  c := (h.K_cd.continuous.continuousAt.comp ((cont_j1 l.rcd).prodMk
    ((cont_j1 l.pcd).prodMk (cont_j1 l.ucd)))).clm_apply l.vcd.continuousAt
  cd i := (((h.tick_cd i).of_le (by simp)).contDiffAt.comp z
    (l.rcd.prodMk (l.pcd.prodMk l.ucd))).clm_apply l.vcd
  eq := by
    rw [source, h.expand, tone, K, sub_apply, sum_apply]
    simp only [l.pd_flux h, Finset.sum_add_distrib]
    have alg (a b c : ℝ) : a - b + (b + c) = a + c := by rw [← add_assoc, sub_add_cancel]
    exact (alg _ _ _).symm

lemma flux_off (h : r =ᶠ[𝓝 z] 0) (i) : flux C r p u v i =ᶠ[𝓝 z] 0 := by
  filter_upwards [h] with y hy
  change r y = 0 at hy
  rw [flux, hy, tick_zero]
  rfl

lemma Good.tone_zero (h : Good C) (hh : r =ᶠ[𝓝 z] 0) : tone C r p u v z = 0 := by
  rw [tone, data, jet_zero hh, h.K_zero]
  rfl

lemma Good.balance_off (h : Good C) (hh : r =ᶠ[𝓝 z] 0) : Balance C r p u v z where
  c := (continuousAt_const (y := 0)).congr
    (hh.eventuallyEq_nhds.mono fun _ hz => (h.tone_zero hz).symm)
  cd i := contDiffAt_const.congr_of_eventuallyEq (flux_off hh i)
  eq := by
    have hz (i) : pd i (flux C r p u v i) z = 0 :=
      ((flux_off hh i).pd i).self_of_nhds.trans (by simp [pd])
    rw [Finset.sum_eq_zero (fun i _ => hz i), add_zero, h.tone_zero hh,
      source, show r z = 0 from hh.self_of_nhds, pre_zero]
    rfl

/-- The sensor integration by parts lemma. -/
theorem Good.reading {s : ℝ} {n : ℤ} (h : Good C)
    (hr : ∀ z ∈ window s n, z ∈ tsupport r → window s n ∈ 𝓝 z ∧ Here r p u v z) :
    ContinuousOn (tone C r p u v) (window s n) ∧
    read s n (source C r p u v) = read s n (tone C r p u v) := by
  have hb (z) (hz : z ∈ window s n) : Balance C r p u v z := by
    by_cases hh : z ∈ tsupport r
    · exact (hr z hz hh).2.balance h
    · exact h.balance_off (notMem_tsupport_iff_eventuallyEq.mp hh)
  have hc : ContinuousOn (tone C r p u v) (window s n) :=
    fun z hz => (hb z hz).c.continuousWithinAt
  let f := ∑ i, pd i (flux C r p u v i)
  have hf : Silent s n f :=
    Silent.sum (fun i => silent_pd (fun z hz => (hb z hz).cd i)
      (fun z hz he => flux_off (notMem_tsupport_iff_eventuallyEq.mp
        (fun hh => he (hr z hz hh).1)) i) i) _
  have he : EqOn (source C r p u v) (tone C r p u v + f) (window s n) := by
    intro z hz
    rw [Pi.add_apply, (hb z hz).eq]
    unfold f
    rw [Finset.sum_apply]
  exact ⟨hc, by rw [read_congr he, read_add hc hf.c, hf.quiet, add_zero]⟩

end

/-! ## A bound testing the value channel -/

open SmoothBranching.Ultra

abbrev ListensOn (s : ℝ) (n : ℤ) (A : Set M) (v : M → U) :=
  ∀ z ∈ window s n, z ∈ A → ContDiffAt ℝ 1 v z

structure Tests (s : ℝ) (n : Hy ℤ) (A : Set M) (v : Hy (M → U))
    (e : Hy ℝ) (p : Hy (M → ℝ)) : Prop where
  c : Ev (ContinuousOn p (window s n))
  zero : Ev (∀ z ∈ window s n, z ∉ A → p z = 0)
  bound (z : Hy M) : Ev (z ∈ window s n) → Ev (z ∈ A) → p z ≲ e * ‖v z‖

/-- The sensor accepts disturbances of this size. -/
structure Audio (s : ℝ) (n : Hy ℤ) (A : Set M) (B : Hy ℝ) (v : Hy (M → U)) : Prop where
  cd : Ev (ListensOn s n A v)
  test {e : Hy ℝ} {p : Hy (M → ℝ)} : Tests s n A v e p → read s n p ≲ e * B

variable {s : ℝ} {n : Hy ℤ} {A : Set M} {v : Hy (M → U)} {B e : Hy ℝ}

section

variable {α : Type} [MeasurableSpace α] [Nonempty α]
  {μ : Measure α} {S : Hy (Set α)} {p : Hy (α → ℝ)}

structure Range (μ : Measure α) (S : Hy (Set α)) : Prop where
  meas : Ev (MeasurableSet S)
  mass : ∃ c : ℝ, Ev (μ S = ENNReal.ofReal c)

omit [Nonempty α] in
lemma Range.fin (h : Range μ S) : Ev (IsFiniteMeasure (μ.restrict S)) := by
  obtain ⟨_, he⟩ := h.mass
  filter_upwards [he] with i he
  exact ⟨by rw [Measure.restrict_apply_univ, he]; exact ENNReal.ofReal_lt_top⟩

omit [Nonempty α] in
lemma Range.small (h : Range μ S) (f : ℝ → ℝ) : f ((μ.restrict S).real univ) ≲ 1 := by
  obtain ⟨c, he⟩ := h.mass
  refine (Bound.const (f (ENNReal.ofReal c).toReal)).congr ?_ (.of_forall rfl)
  filter_upwards [he] with i he
  rw [Measure.real, Measure.restrict_apply_univ, he]

lemma Range.bound (h : Range μ S) (hh : ∀ x : Hy α, Ev (x ∈ S) → p x ≲ B) :
    (∫ x in S, p x ∂μ) ≲ B := by
  apply Budget.bound_base.mp
  refine GBound.lintegral_real (R := Budget.base.Bound) (f := p) (μ := μ.restrict S) ?_
  refine (GBound.lboundOn (r := B) h.fin (· ∈ S) (h.meas.mono fun hs => ae_restrict_mem hs)
    (fun x hx => Budget.bound_base.mpr (hh x hx).abs)).trans ?_
  apply Budget.bound_base.mpr
  simpa only [mul_one] using (Bound.refl B).mul (h.small Gauge.OneTwo.one.root)

omit [NormedSpace ℝ U] in
lemma Range.dom (h : Range μ S) {g : Hy (α → U)} (hg : g ≲g[Gauge.L2 μ] B)
    (hd : ∀ x : Hy α, Ev (x ∈ S) → p x ≲ e * ‖g x‖) :
    (∫ x in S, p x ∂μ) ≲ e * B := by
  have hp : p ≲g[Gauge.L2 (μ.restrict S)] e * B :=
    hg.lrestrict.lscaleOn (· ∈ S) (h.meas.mono fun hs => ae_restrict_mem hs)
      fun x hx => Budget.bound_base.mpr (hd x hx).abs
  apply Budget.bound_base.mp
  refine ((hp.lto1 h.fin).trans ?_).lintegral_real
  apply Budget.bound_base.mpr
  simpa only [one_mul] using (h.small Real.sqrt).mul (Bound.refl (e * B))

end

lemma firstMass (s : ℝ) (n : ℤ) :
    volume (first s n) = ENNReal.ofReal (s / 2) := by
  simp [first]

lemma timeRange : Range volume (first s n) :=
  ⟨.of_forall measurableSet_Icc, _, .of_forall (firstMass ..)⟩

lemma spaceRange : Range volume cube :=
  ⟨.of_forall isCompact_cube.measurableSet, 1, .of_forall (by simp [volume_cube])⟩

lemma boxRange : Range (volume.prod volume) (first s n ×ˢ cube) :=
  ⟨.of_forall (measurableSet_Icc.prod isCompact_cube.measurableSet),
    s/2, .of_forall (by intro i; rw [Measure.prod_prod, volume_cube, mul_one, firstMass])⟩

omit [NormedSpace ℝ U] in
lemma Tests.dom {p : Hy (M → ℝ)} (h : Tests s n A v e p) (z : Hy M)
    (hz : Ev (z ∈ window s n))
    (hb : Ev (z ∈ A) → ‖v z‖ ≲ B) : p z ≲ e * B := by
  by_cases ha : Ev (z ∈ A)
  · exact (h.bound _ hz ha).trans ((Bound.refl _).mul (hb ha))
  · refine Bound.zero.congr ?_ (.of_forall rfl)
    filter_upwards [h.zero, hz, ev_not.mpr ha] with i h0 hw hn
    exact (h0 _ hw hn).symm

lemma Audio.of_sup (hc : Ev (ListensOn s n A v))
    (h : ∀ z : Hy M, Ev (z ∈ A) → ‖v z‖ ≲ B) : Audio s n A B v where
  cd := hc
  test {_ p} hp := timeRange.bound (p := fun t => ∫ y in cube, p (tx t y)) <|
    fun _ ht => spaceRange.bound fun _ hy =>
      hp.dom _ ((ht.and hy).mono fun hw => tx_mem_window.mpr hw) (h _)

lemma Audio.of_slice (hc : Ev (ListensOn s n A v))
    {S : Set (V 3)} (hs : MeasurableSet S) (ha : ∀ t y, tx t y ∈ A → y ∈ S)
    (h : ∀ t : Hy ℝ, (fun y => v (tx t y)) ≲g[Gauge.L2 (volume.restrict S)] B) :
    Audio s n A B v where
  cd := hc
  test {e p} hp := by
    refine timeRange.bound (p := fun t => ∫ y in cube, p (tx t y)) fun t ht => ?_
    refine spaceRange.dom ((h t).lindicator (.of_forall hs)) fun y hy => hp.dom _

      ((ht.and hy).mono fun hw => tx_mem_window.mpr hw) fun hz => ?_
    refine (Bound.refl _).congr (.of_forall rfl) ?_
    filter_upwards [hz] with i hw
    rw [indicator_of_mem (ha _ _ hw)]

lemma Audio.of_prod (hc : Ev (ListensOn s n A v))
    {S : Hy (Set (ℝ × V 3))} (hs : Ev (MeasurableSet S))
    (ha : Ev (∀ z : ℝ × V 3, tx z.1 z.2 ∈ window s n → tx z.1 z.2 ∈ A → z ∈ S))
    (h : (fun z => v (tx z.1 z.2)) ≲g[Gauge.L2 ((volume.prod volume).restrict S)] B) :
    Audio s n A B v where
  cd := hc
  test {e p} hp := by
    have hi := h.lindicator hs
    have he : Ev ((∫ z in first s n ×ˢ cube, p (tx z.1 z.2) ∂volume.prod volume) = read s n p) :=
      hp.c.mono fun hc => (sample_prod (sampleCont_curry hc)).symm
    refine (boxRange.dom (p := fun z => p (tx z.1 z.2)) hi ?_).congr he (.of_forall rfl)
    intro z hz
    have hw : Ev (tx z.1 z.2 ∈ window s n) := hz.mono fun h => tx_mem_window.mpr h
    refine hp.dom _ hw fun hx => (Bound.refl _).congr (.of_forall rfl) ?_
    filter_upwards [ha, hw, hx] with i ha hw hx
    rw [indicator_of_mem (ha _ hw hx)]

/-! ## Testing the kernel -/

lemma jb_cd {u : Hy (M → U)} (hu : JB A 1 B u) :
    Ev (∀ z ∈ A, ContDiffAt ℝ 1 u z) :=
  ev_forall.mpr fun z => ev_imp.mpr fun hz => (hu z hz).cd

lemma jet_bound {u : Hy (M → U)} {z : Hy M}
    (h : JetAt .base 1 B u z) : ‖j1 u z‖ ≲ B := by
  have h0 : JetAt .base 0 B (j1 u) z :=
    (h.of_le (.of_forall (Nat.zero_le _))).prodMk
      (JetAt.pi (p := fun x i => pd i u x) fun i => JetAt.pd i h)
  exact Budget.bound_base.mp h0.val

section
variable {x y : Hy U}

omit [NormedSpace ℝ U] [NormedSpace ℝ P] in
lemma pair_bound {z : Hy P} (hx : ‖x‖ ≲ B) (hz : ‖z‖ ≲ B) : ‖(x,z)‖ ≲ B :=
  (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))))).trans (hx.add hz)

lemma apply_bound {L : Hy (U →L[ℝ] P)} (hL : ‖L‖ ≲ e) (hx : ‖x‖ ≲ B) :
    ‖L x‖ ≲ e * B :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm x))).trans (hL.mul hx)

variable [FiniteDimensional ℝ U]

omit [NormedSpace ℝ P] in
lemma cont_bound {f : U → P} (hf : Continuous f) (hx : ‖x‖ ≲ 1) : ‖f x‖ ≲ 1 := by

  obtain ⟨R,hR⟩ := bound_one_iff.mp hx
  obtain ⟨C,h⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hf.continuousOn
  exact bound_one_iff.mpr ⟨C,hR.mono fun hR => (abs_norm _).le.trans
    (h _ (mem_closedBall_zero_iff.mpr ((le_abs_self _).trans hR)))⟩

lemma lip_bound {f : U → P} (hf : ContDiff ℝ ∞ f)
    (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) (he : ‖x - y‖ ≲ e) :
    ‖f x - f y‖ ≲ e := by
  obtain ⟨R,hR⟩ := bound_one_iff.mp (hx.add hy)
  obtain ⟨C,h⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : U) R) (isCompact_closedBall ..)
  refine (Bound.of_at C ?_).trans he
  filter_upwards [hR] with i hR
  have hm := (le_abs_self _).trans hR
  rw [abs_norm, abs_norm, ← dist_eq_norm, ← dist_eq_norm]
  exact h.dist_le_mul _ (mem_closedBall_zero_iff.mpr
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hm))
    _ (mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans hm))
end

structure Ear (s : ℝ) (A : Set M) (r : M → U) : Prop where
  jb : JB A 1 1 r
  place {n z} : z ∈ window s n → z ∈ tsupport r → window s n ∈ 𝓝 z ∧ z ∈ A

lemma Ear.off {r : M → U} (hr : Ear s A r) {n : ℤ} {z : M}
    (hz : z ∈ window s n) (ha : z ∉ A) : r =ᶠ[𝓝 z] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => ha (hr.place hz h).2

section

variable {r : M → M} {p : M → P} {u w : Hy (M → U)} {C : P × Jet1 U → M}

lemma Good.connect (h : Good C) (hr : Ear s A r) (hp : JB A 1 1 p)
    (hu : JB A 1 1 u) (hv : Audio s n A B v) :
    Ev (ContinuousOn (tone C r p u v) (window s n)) ∧
      Ev (read s n (source C r p u v) = read s n (tone C r p u v)) := by
  apply ev_and.mp
  filter_upwards [jb_cd hr.jb, jb_cd hp, jb_cd hu, hv.cd] with i hrc hpc huc hvc
  refine h.reading fun z hz hm => ?_
  obtain ⟨hw, ha⟩ := hr.place hz hm
  exact ⟨hw, hrc _ ha, hpc _ ha, huc _ ha, hvc _ hz ha⟩

lemma data_bound (hr : JB A 1 1 r) (hp : JB A 1 1 p)
    (hu : JB A 1 1 u) {z : Hy M} (ha : Ev (z ∈ A)) : ‖data r p u z‖ ≲ 1 :=
  pair_bound (jet_bound (hr z ha)) (pair_bound (jet_bound (hp z ha)) (jet_bound (hu z ha)))

lemma data_diff (r : M → M) (p : M → P)
    (hu : JB A 1 1 u) (hw : JB A 1 1 w) (he : JB A 1 e (u - w))
    {z : Hy M} (ha : Ev (z ∈ A)) : ‖data r p u z - data r p w z‖ ≲ e := by
  refine (jet_bound (he z ha)).congr ?_ (.of_forall rfl)
  filter_upwards [(hu z ha).cd, (hw z ha).cd] with i h g
  have eh : j1 (u - w) z = j1 u z - j1 w z :=
    Prod.ext rfl (funext fun _ => pd_sub (h.differentiableAt (by simp)) (g.differentiableAt (by simp)))
  rw [eh]
  simp [data, Prod.norm_def]

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ P]

theorem Good.bound (h : Good C) (hr : Ear s A r) (hp : JB A 1 1 p)
    (hu : JB A 1 1 u) (hv : Audio s n A B v) :
    read s n (source C r p u v) ≲ B := by
  obtain ⟨hc,he⟩ := h.connect hr hp hu hv
  have ht : Tests s n A v 1 (tone C r p u v) := by
    refine ⟨hc, .of_forall (fun _ hz ha => h.tone_zero (hr.off hz ha)),
      fun z _ ha => ?_⟩
    have hk := cont_bound h.K_cd.continuous (data_bound hr.jb hp hu ha)
    exact (Bound.of_abs_le (.of_forall (le_abs_self _))).trans
      (apply_bound hk (Bound.refl ‖v z‖))
  exact (hv.test ht).congr (he.mono Eq.symm) (.of_forall (one_mul _))

theorem Good.lip (h : Good C) (hr : Ear s A r) (hp : JB A 1 1 p)
    (hu : JB A 1 1 u) (hw : JB A 1 1 w) (he : JB A 1 e (u - w))
    (hv : Audio s n A B v) :
    read s n (source C r p u v) - read s n (source C r p w v) ≲ e * B := by
  obtain ⟨hc,hd⟩ := h.connect hr hp hu hv
  obtain ⟨hc',hd'⟩ := h.connect hr hp hw hv
  have ht : Tests s n A v e (tone C r p u v - tone C r p w v) := by
    refine ⟨(hc.and hc').mono (fun hz => hz.1.sub hz.2), .of_forall ?_, fun z _ ha => ?_⟩
    · intro i z hz ha
      rw [Pi.sub_apply, h.tone_zero (hr.off hz ha), h.tone_zero (hr.off hz ha), sub_self]
    · have hk := lip_bound h.K_cd (data_bound hr.jb hp hu ha)
        (data_bound hr.jb hp hw ha) (data_diff r p hu hw he ha)
      exact (Bound.of_abs_le (.of_forall (le_abs_self _))).trans
        (apply_bound hk (Bound.refl ‖v z‖))
  refine (hv.test ht).congr ?_ (.of_forall rfl)
  filter_upwards [hc,hc',hd,hd'] with i h1 h2 hu hw
  rw [hu, hw]
  exact sample_sub (sampleCont_curry h1) (sampleCont_curry h2)

end

/-- Easier variant for value-only sensors. -/
theorem Ear.bound_dot [FiniteDimensional ℝ U] {r : M → U}
    (hr : Ear s A r) (hv : Audio s n A B v) (dot : U →L[ℝ] U →L[ℝ] ℝ) :
    read s n (fun z => dot (r z) (v z)) ≲ B := by
  have ht : Tests s n A v 1 (fun z => dot (r z) (v z)) := by
    refine ⟨?_, .of_forall ?_, fun z _ ha => ?_⟩
    · filter_upwards [jb_cd hr.jb, hv.cd] with i hr' hv'
      intro z hz
      by_cases ha : z ∈ A
      · exact ((dot.continuous.continuousAt.comp
          (hr' _ ha).continuousAt).clm_apply (hv' z hz ha).continuousAt).continuousWithinAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
        filter_upwards [hr.off hz ha] with z hz
        rw [show r z = 0 from hz, map_zero]
        rfl
    · intro i z hz ha
      rw [show r z = 0 from (hr.off hz ha).self_of_nhds, map_zero]
      rfl
    · have hd := cont_bound dot.continuous (Budget.bound_base.mp (hr.jb z ha).val)
      exact (Bound.of_abs_le (.of_forall (le_abs_self _))).trans
        (apply_bound hd (Bound.refl ‖v z‖))
  simpa only [one_mul] using hv.test ht

/-! ## Signal estimates -/

/-- Convenience shorthand. -/
abbrev Room (A : Set M) (k : ℕ) (B : Hy ℝ) (u : Hy (Ground U)) :=
  JB A k B u.uncurry

variable {u w : Hy (Ground U)} {k : ℕ}

lemma room_congr (hu : Room A k B u) (he : Ev (w = u)) : Room A k B w :=
  fun z hz => (hu z hz).congr (he.mono fun h => EventuallyEq.of_eq (congrArg Ground.uncurry h))

lemma room_mono (hu : Room A k e u) (he : e ≲ B) : Room A k B u :=
  fun z hz => (hu z hz).mono (Budget.bound_base.mpr he)

lemma room_add (hu : Room A k B u) (hw : Room A k B w) :
    Room A k B (u + w) :=
  fun z hz => (hu z hz).add (hw z hz)

lemma room_sub (hu : Room A k B u) (hw : Room A k B w) :
    Room A k B (u - w) :=
  fun z hz => (hu z hz).sub (hw z hz)

lemma room_tilt (hw : Room A k 1 w) (hu : Room A k B (u - w)) (he : B ≲ 1) :
    Room A k 1 u :=
  room_congr (room_add (room_mono hu he) hw) (.of_forall (sub_add_cancel _ _).symm)

lemma room_segment {q : Hy (Ground U)}
    (hu : Room A k B (u - w)) (hq : Room A k B (q - w))
    {t : Hy ℝ} (ht : t ≲ 1) : Room A k B (u + t • (q - u) - w) := by
  have hd : Room A k B (q - u) :=
    room_congr (room_sub hq hu) (.of_forall (sub_sub_sub_cancel_right ..).symm)
  have hm : Room A k B (t • (q - u)) := by
    intro z hz
    have h := (hd z hz).const_smul (Budget.bound_base.mpr ht)
    simp only [one_mul] at h
    exact h
  exact room_congr (room_add hu hm) (.of_forall (add_sub_right_comm ..))

end

open SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

structure Heard (n : Hy ℤ) (B : Hy ℝ) (m : Hy (Signals ℝ)) : Prop where
  x (i : ℕ) : m.x n i ≲ B
  c (i : ℕ) : m.c n i ≲ B
  a (i : ℕ) : m.a n i ≲ B
  scale : m.scale n ≲ B

structure Console (D : Doctrine) (s : Scene) (A : Set Sp) : Prop where
  good : Good D.C
  jb : Room A 1 1 s.envBase
  x (i : ℕ) : Ear s.setup.span A (s.setup.recvX i).uncurry
  c (i : ℕ) : Ear s.setup.span A (s.setup.recvC i).uncurry
  a (i : ℕ) : Ear s.setup.span A (s.setup.recvA i).uncurry
  scale : Ear s.setup.span A s.paint.recv.uncurry

lemma read_uncurry (s n) (f : Ground ℝ) :
    read s n f.uncurry = sample s n f := by rw [read, Ground.curry_uncurry]

lemma c_source (D : Doctrine) (s : Scene) (u v : Ground G) (η : Slots ℝ) (n i) :
    read s.setup.span n (source D.C (s.setup.recvC i).uncurry s.envBase.uncurry u.uncurry v.uncurry)
      = (D.dsignalsξ s u v η).c n i := by
  unfold source
  simp only [← Ground.uncurry_j1]
  exact read_uncurry _ _ (fun t x => s.setup.recvC i t x ⬝ᵥ D.dlocalC s u v t x)

variable {D : Doctrine} {s : Scene} {A : Set Sp} {n : Hy ℤ} {B e : Hy ℝ}
  {u w v : Hy (Ground G)}

lemma Ear.sample_dot {span : ℝ} {r : Ground G} (hr : Ear span A r.uncurry)
    (hv : Audio span n A B v.uncurry) :
    sample span n (fun t x => r t x ⬝ᵥ v t x) ≲ B :=
  (hr.bound_dot hv dotProductB).congr
    (.of_forall (read_uncurry span n (fun t x => r t x ⬝ᵥ v t x))) (.of_forall rfl)

theorem Console.hear (h : Console D s A) (hu : Room A 1 1 u)
    (hv : Audio s.setup.span n A B v.uncurry)
    {η : Hy (Slots ℝ)} (hη : ∀ i : ℕ, η n i ≲ B) :
    Heard n B (D.dsignalsξ s u v η) where
  x i := (h.x i).sample_dot hv
  c i := (h.good.bound (h.c i) h.jb hu hv).congr (.of_forall (c_source ..)) (.of_forall rfl)
  a i := ((h.a i).sample_dot hv).add (hη i)
  scale := h.scale.sample_dot hv

lemma bound_sub_self (x y : Hy ℝ) : x - x ≲ y :=
  Bound.zero.congr (.of_forall (sub_self _).symm) (.of_forall rfl)

theorem Console.lip (h : Console D s A)
    (hu : Room A 1 1 u) (hw : Room A 1 1 w) (he : Room A 1 e (u - w))
    (hv : Audio s.setup.span n A B v.uncurry) (η : Hy (Slots ℝ)) :
    Heard n (e * B) (D.dsignalsξ s u v η - D.dsignalsξ s w v η) where
  x i := bound_sub_self (s.setup.readX v n i) _
  c i := (h.good.lip (h.c i) h.jb hu hw he hv).congr
    (.of_forall (congrArg₂ (· - ·) (c_source D s u v η n i) (c_source D s w v η n i))) (.of_forall rfl)
  a i := bound_sub_self (s.setup.readA v n i + η n i) _
  scale := bound_sub_self (s.readScale v n) _

structure Slope (n : ℤ) (f g : ℝ → Signals ℝ) : Prop where
  x (i t) : HasDerivAt (fun r => (f r).x n i) ((g t).x n i) t
  c (i t) : HasDerivAt (fun r => (f r).c n i) ((g t).c n i) t
  a (i t) : HasDerivAt (fun r => (f r).a n i) ((g t).a n i) t
  scale (t) : HasDerivAt (fun r => (f r).scale n) ((g t).scale n) t

lemma scalar_segment {f g : Hy (ℝ → ℝ)} {a : Hy ℝ}
    (hd : Ev (∀ r, HasDerivAt f (g r) r))
    (h : ∀ t : Hy ℝ, t ≲ 1 → g t - a ≲ B) : f 1 - f 0 - a ≲ B := by
  have he : Ev (∃ t ∈ Ioo 0 1, g t = f 1 - f 0) := by
    filter_upwards [hd] with i hd
    simpa only [sub_zero, div_one] using exists_hasDerivAt_eq_slope f g zero_lt_one
      (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  obtain ⟨t, ht⟩ := ev_exists.mp he
  exact (h t (.of_le (ht.mono fun h => h.1.1.le) (ht.mono fun h => h.1.2.le))).congr
    (ht.mono fun h => congrArg (· - _) h.2) (.of_forall rfl)

lemma sig_segment {f g : Hy (ℝ → Signals ℝ)} {a : Hy (Signals ℝ)}
    (hs : Ev (Slope n f g)) (h : ∀ t : Hy ℝ, t ≲ 1 → Heard n B (g t - a)) :
    Heard n B (f 1 - f 0 - a) where
  x i := scalar_segment (f := fun r => (f r).x n i) (g := fun r => (g r).x n i)
    (a := a.x n i) (hs.mono fun h => h.x i) fun t ht => (h t ht).x i
  c i := scalar_segment (f := fun r => (f r).c n i) (g := fun r => (g r).c n i)
    (a := a.c n i) (hs.mono fun h => h.c i) fun t ht => (h t ht).c i
  a i := scalar_segment (f := fun r => (f r).a n i) (g := fun r => (g r).a n i)
    (a := a.a n i) (hs.mono fun h => h.a i) fun t ht => (h t ht).a i
  scale := scalar_segment (f := fun r => (f r).scale n) (g := fun r => (g r).scale n)
    (a := a.scale n) (hs.mono fun h => h.scale) fun t ht => (h t ht).scale

lemma knob_id (D : Doctrine) (s : Scene) (w u v : Ground G) (ξ η : Slots ℝ) :
    D.signals s v - D.signals s u - D.dsignals s w (v - u) =
      D.signals {s with xi := η} v - D.signals {s with xi := ξ} u -
      D.dsignalsξ s w (v - u) (η - ξ) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  let f := s.setup.readA
  change f v + s.xi - (f u + s.xi) - (f (v-u) + 0) =
    f v + η - (f u + ξ) - (f (v-u) + (η - ξ))
  abel

lemma Heard.congr {m m' : Hy (Signals ℝ)} (hm : Heard n B m) (he : Ev (m = m')) :
    Heard n B m' where
  x i := (hm.x i).congr (he.mono fun h => congrArg (fun z => z.x n i) h) (.of_forall rfl)
  c i := (hm.c i).congr (he.mono fun h => congrArg (fun z => z.c n i) h) (.of_forall rfl)
  a i := (hm.a i).congr (he.mono fun h => congrArg (fun z => z.a n i) h) (.of_forall rfl)
  scale := hm.scale.congr (he.mono fun h => congrArg (fun z => z.scale n) h) (.of_forall rfl)

def Tracks (D : Doctrine) (s : Scene) (A : Set Sp) : Prop :=
  ∀ (u v : Ground G), (∀ z ∈ A, ContDiffAt ℝ 1 u.uncurry z) →
    (∀ z ∈ A, ContDiffAt ℝ 1 v.uncurry z) →
    ∀ n, Slope n (fun t => D.signals s (u + t • v)) (fun t => D.dsignals s (u + t • v) v)

theorem Console.secant (h : Console D s A) (ht : Tracks D s A)
    (hw : Room A 1 1 w) (he : e ≲ 1)
    (hu : Room A 1 e (u - w)) (hv : Room A 1 e (v - w))
    (hq : Audio s.setup.span n A B (v - u).uncurry)
    (ξ η : Hy (Slots ℝ)) :
    Heard n (e * B) (D.signals {s with xi := η} v - D.signals {s with xi := ξ} u -
      D.dsignalsξ s w (v - u) (η - ξ)) := by
  have h1 := room_tilt hw hu he
  have h2 := room_sub (room_tilt hw hv he) h1
  have hd : Ev (Slope n (fun t => D.signals s (u + t • (v - u)))
      (fun t => D.dsignals s (u + t • (v - u)) (v - u))) := by
    filter_upwards [jb_cd h1, jb_cd h2] with i hu hv
    exact ht _ _ hu hv _
  refine (sig_segment (a := D.dsignals s w (v - u)) hd ?_).congr ?_
  · intro t ht'
    have hf := room_segment hu hv ht'
    exact h.lip (room_tilt hw hf he) hw hf hq 0
  · exact .of_forall (by
      intro i
      simp only [one_smul, zero_smul, add_sub_cancel, add_zero]
      exact knob_id ..)

/-! ## Actuator estimates -/

variable {k : ℕ} {z : Hy Sp}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Wired (span : ℝ) (k : ℕ) (f : Ground E) : Prop where
  bound : Room univ k 1 f
  late : ∃ pad > 0, Late span pad f

structure Amp (s : Scene) (k : ℕ) : Prop where
  span : 0 < s.setup.span
  x (i) : Wired s.setup.span k (s.XWire i)
  c (i) : Wired s.setup.span k (s.CWire i)
  a (i) : Wired s.setup.span k (s.AWire i)
  scale : Wired s.setup.span k s.scaleWire

variable {span : ℝ}

lemma Wired.fix {f : Ground E} (hf : Wired span k f)
    (hs : 0 < span) (z : Sp) (a : ℤ → ℝ) :
    (fun y => a (slabNo span (y 0)) • f.uncurry y) =ᶠ[𝓝 z]
      (fun y => a (slabNo span (z 0)) • f.uncurry y) := by
  by_cases h : slabNo span (z 0) * span < z 0
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (eventually_slabNo hs h)] with y hy
    rw [hy]
  · obtain ⟨pad,hp,hl⟩ := hf.late
    have he := hl.eventually_zero (t := z 0) hs hp
      ((sub_nonpos.mpr (not_lt.mp h)).trans (half_pos hs).le)
    filter_upwards [(continuous_apply 0).continuousAt.eventually he] with y hy
    have he : f.uncurry y = 0 := congrFun hy _
    rw [he, smul_zero, smul_zero]

lemma Wired.term {f : Ground E} (hf : Wired span k f) (hs : 0 < span)
    {a : Hy (ℤ → ℝ)} (ha : a (slabNo span (z 0)) ≲ B) :
    JetAt .base k B (fun y => a (slabNo span (y 0)) • f.uncurry y) z := by
  have h := (hf.bound z (.of_forall (mem_univ _))).const_smul (Budget.bound_base.mpr ha)
  simp only [mul_one] at h
  exact h.congr (.of_forall (hf.fix hs z a))

lemma wired_push {f : ℕ → Ground E} (hf : ∀ i, Wired span k (f i)) (hs : 0 < span)
    (j : ℕ) {a : Hy (Slots ℝ)} (ha : ∀ i : ℕ, a (slabNo span (z 0)) i ≲ B) :
    JetAt .base k B (push span j f a).uncurry z :=
  JetAt.sum (s := Finset.range j) (f := fun i y => a (slabNo span (y 0)) i • (f i).uncurry y)
    fun i _ => (hf i).term (a := fun t => a t i) hs (ha i)

lemma ground_add {f g : Hy (Ground E)} (hf : JetAt .base k B f.uncurry z)
    (hg : JetAt .base k B g.uncurry z) : JetAt .base k B (f+g).uncurry z :=
  hf.add hg

lemma Amp.jet (h : Amp s k) {m : Hy (Signals ℝ)}
    (hm : Heard (slabNo s.setup.span (z 0)) B m) :
    JetAt .base k B (s.act m).uncurry z := by
  unfold Scene.act
  refine ground_add (ground_add (ground_add
    (wired_push h.x h.span s.setup.nx hm.x) (wired_push h.c h.span s.setup.nc hm.c))
    (wired_push h.a h.span s.setup.na hm.a)) ?_
  exact h.scale.term h.span hm.scale

lemma Amp.room (h : Amp s k) {m : Hy (Signals ℝ)} (hm : ∀ n : Hy ℤ, Heard n B m) :
    Room univ k B (s.act m) :=
  fun _ _ => h.jet (hm _)

lemma profile_room {P : ℝ} (hP : 0 < P) {f : Ground E} (hf : Profile k f)
    (hper : Function.Periodic f P) : Room univ k 1 f := by
  let S := (fun q : ℝ × V 3 => tx q.1 q.2) '' (Icc 0 P ×ˢ Icc 0 1)
  have hc : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_fst.tx continuous_snd)
  have mod (a b : ℝ) (ha : 0 < a) : ∃ n : ℤ, b + n • a ∈ Icc 0 a := by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico ha b 0
    rw [zero_add] at hn
    exact ⟨n, Ico_subset_Icc_self hn⟩
  have shift (z : Sp) :
      ∃ d, d + z ∈ S ∧ ∀ y, f.uncurry y = f.uncurry (d + y) := by
    obtain ⟨m, hm⟩ := mod P (z 0) hP
    choose l hl using fun i => mod 1 (sp z i) zero_lt_one
    have hl' (i) : sp z i + Micro.grid l i ∈ Icc 0 1 := by
      simpa [Micro.grid] using hl i
    refine ⟨tx (m • P) (Micro.grid l), ?_, ?_⟩
    · rw [add_comm (tx _ _)]
      exact ⟨(z 0 + m • P, sp z + Micro.grid l),
        ⟨hm, fun i => (hl' i).1, fun i => (hl' i).2⟩, by dsimp; rw [tx_add, tx_sp]⟩
    · intro y
      rw [add_comm (tx _ _)]
      simp only [Ground.uncurry, Pi.add_apply, sp_add, tx_zero, sp_tx, hper.zsmul m (y 0)]
      exact (hf.per _ _ _).symm

  intro z _
  choose d hd he using shift
  have h : JetAt .base k 1 f.uncurry (d z + z) :=
    JetAt.of_compact hc (fun _ _ => hf.cd.contDiffAt) (.of_forall (hd z))
  exact (h.comp_add_left (d z)).congr (.of_forall (Eventually.of_forall (he z)))

end Kernel
end

/-! ## On decks -/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next
namespace Stitch

open Branching.Ha SmoothBranching.Ha SmoothBranching.Ultra Filter Set Kernel MeasureTheory Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {d : Deck} {q b : ℕ} (h : d.Firm q b)
local notation "D" => clip d.γ
local notation "S" => d.scene 0
local notation "L" => d.setup.span

lemma open_center (d : Deck) : IsOpen d.center :=
  isOpen_lt continuous_rad continuous_const

lemma sp_cont : Continuous (sp : Sp → V 3) :=
  continuous_pi fun _ => continuous_apply _

lemma tx_center {t y} (he : tx t y ∈ d.active) : y ∈ d.center := by
  simpa only [sp_tx] using show sp (tx t y) ∈ d.center from he.1

include h

lemma regularity : 2 ≤ b :=
  (by decide : 2 ≤ 100 * W).trans (h.large.trans h.levels)

lemma span : 0 < L := h.periodic.span_pos

lemma open_active : IsOpen d.active := by
  have hc := h.height.cd.continuous
  rw [Ground.uncurry_curry] at hc
  exact ((open_center d).preimage sp_cont).inter (isOpen_lt continuous_const hc)

lemma smooth (ξ) : (d.scene ξ).Smooth b :=
  ⟨h.smooth, Paint.basic_smooth d.rate⟩

lemma timed (ξ) : ∃ pad > 0, (d.scene ξ).Timed pad := by
  obtain ⟨p,hp,ht⟩ := h.timed
  exact ⟨p,hp,ht,.zero,.zero⟩

lemma per {ξ : Dial} (hξ : d.setup.Valid d.P ξ) : (d.scene ξ).Periodic d.P :=
  ⟨h.periodic, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, hξ⟩

lemma periodic : (d.scene 0).Periodic d.P :=
  per h Setup.valid_zero

lemma locus : d.setup.locus ⊆ d.active := by
  have hd : -d.depth < 2 := by linarith only [h.deep]
  exact fun _ hz => ⟨(h.locus hz).1, hd.trans_le (h.locus hz).2⟩

lemma sensors (ξ) : (d.scene ξ).sensors ⊆ d.active := by
  apply union_subset (d.setup.sensors_subset.trans (locus h))
  change footprint (0 : State) ⊆ _
  rw [footprint_zero]
  exact empty_subset _

lemma collar_off (ξ) {z : Sp} (hz : z ∉ d.active ∨ d.h z < 2) :
    z ∉ (d.scene ξ).senders := by
  rintro (hs|hs)
  · have hl := d.setup.senders_subset hs
    exact hz.elim (· (locus h hl)) (not_lt.mpr (h.locus hl).2)
  · rw [show (d.scene ξ).paint.send = 0 from rfl, footprint_zero] at hs
    exact hs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ear {r : Ground E} (hf : Profile (↑b) r) (hp : Function.Periodic r d.P)
    (hs : footprint r ⊆ (S).sensors) : Ear L d.active r.uncurry where
  jb z _ := profile_room h.periodic.pos (hf.of_le (by
    exact_mod_cast Nat.le_trans (by decide) (regularity h))) hp z (.of_forall (mem_univ _))
  place {n z} hz ht := by
    obtain ⟨p,hp,htm⟩ := timed h 0
    have hs' := hs ⟨ht,hz.2⟩
    have ha := sensors h 0 hs'
    have hw : z 0 - slabNo L (z 0) * L ∈ Icc p (L / 2 - p) :=
      htm.sensors hp (span h) hs'
    rw [slabNo_first (span h) hz.1] at hw
    have he : first L n ∈ 𝓝 (z 0) :=
      Icc_mem_nhds (by linarith only [hp, hw.1]) (by linarith only [hp, hw.2])
    have hc : cube ∈ 𝓝 (sp z) := by
      apply Metric.closedBall_mem_nhds_of_mem
      rw [Metric.mem_ball, dist_zero_right]
      exact ((norm_le_rad _).trans_lt (show rad (sp z) < d.R from ha.1)).trans
        (h.radius.2.trans_lt (by norm_num))
    exact ⟨inter_mem ((continuous_apply _).continuousAt he) (sp_cont.continuousAt hc), ha⟩

omit h

/-! ## Sources of smallness -/

variable {u w v : Hy State} {e B : Hy ℝ}

lemma audio (hv : Ev (d.Senses v)) (hq : d.Quiet B v) (n : Hy ℤ) :
    Audio L n d.active B v.uncurry := by
  have hc : Ev (ListensOn L n d.active v.uncurry) :=
    hv.mono fun hv z _ hz => hv z hz
  rcases hq with hq | hq
  · exact .of_sup hc hq
  · refine .of_slice hc (open_center d).measurableSet (fun _ _ => tx_center) fun t => ?_
    obtain ⟨c,hv,hb⟩ := hq
    simp only [Ground.uncurry_tx]
    exact ⟨c, hv.mono (fun h => h.2 t), hb⟩

lemma quiet (hu : Room d.active 1 B u) : d.Quiet B u :=
  .inl fun z hz => Budget.bound_base.mp (hu z hz).val

lemma dial {η : Hy Dial} (hη : η ≲g[slotsGauge] B) (n : Hy ℤ) (i : ℕ) : η n i ≲ B := by
  obtain ⟨c,hη,hb⟩ := hη
  refine (Bound.of_abs_le (hη.mono fun h => le_trans ?_ (le_abs_self _))).trans
    (Budget.bound_base.mp hb)
  exact (h.2 n).2 i

def Middle (d : Deck) (t : ℝ) := t - slabNo d.setup.span t * d.setup.span ≤ d.setup.span / 2

lemma first_subset {t a} (hm : ¬Middle d t) (ha : a ≤ slabNo L t * L) :
    first L (slabNo L t) ⊆ Icc a t :=
  Icc_subset_Icc ha (by unfold Middle at hm; linarith only [hm])

lemma audio_prod {t a : Hy ℝ}
    (hm : Ev (¬Middle d t))
    (ha : Ev (a ≤ slabNo L t * L))
    (hv : Ev (∀ s ∈ Icc a t, ∀ y ∈ d.center, ContDiffAt ℝ 1 v.uncurry (tx s y)))
    (hb : Function.uncurry v ≲g[Gauge.L2
      ((volume.restrict (Icc a t)).prod (volume.restrict d.center))] B) :
    Audio L (slabNo L t) d.active B v.uncurry := by
  refine .of_prod («S» := Icc a t ×ˢ d.center) ?_
    (.of_forall (measurableSet_Icc.prod (open_center d).measurableSet)) ?_ ?_
  · filter_upwards [hm,ha,hv] with i hm ha hv
    intro z hw hz
    simpa only [tx_sp] using hv _ (first_subset hm ha hw.1) _ hz.1
  · filter_upwards [hm,ha] with i hm ha
    exact fun z hw hz => ⟨first_subset hm ha (tx_mem_window.mp hw).1, tx_center hz⟩
  · simp only [Ground.uncurry_tx, ← Measure.prod_restrict]
    exact hb

/-! ## Wiring, ordinary -/

include h

lemma shape (ξ) : Ha.Shape (↑(b-1)+1) (d.scene ξ) :=
  ⟨(smooth h ξ).of_le (by
    have := regularity h
    exact_mod_cast show b-1+1 ≤ b by omega), timed h ξ, span h⟩

lemma low : (1:ℕ∞) ≤ ↑(b-1) := by
  have := regularity h
  exact_mod_cast show 1 ≤ b-1 by omega

lemma smooth_one : (d.scene 0).Smooth 1 :=
  (shape h 0).smooth.of_le ((low h).trans le_self_add)

lemma env_profile (ξ u) : Profile (↑(b-1)) (d.env ξ u) :=
  (shape h ξ).env D u

lemma de_profile (u v η) : Profile (↑(b-1)) (d.de u v η) :=
  (shape h 0).denvξ D u v η

lemma env_collar (ξ u) {z : Sp} (hz : sp z ∈ cube) (hoff : z ∉ d.active ∨ d.h z < 2) :
    (d.env ξ u).uncurry z = (d.scene 0).envBase.uncurry z :=
  ((D).env_outside u hz (collar_off h ξ hoff)).self_of_nhds

lemma de_collar (u v η) {z : Sp} (hz : sp z ∈ cube) (hoff : z ∉ d.active ∨ d.h z < 2) :
    (d.de u v η).uncurry z = 0 := by
  by_contra hn
  exact collar_off h 0 hoff ((D).denvξ_subset S u v η (mem_footprint hz hn))

lemma de_middle {t} (hm : Middle d t) (u v η) : d.de u v η t = 0 := by
  have ht : t ∈ first L (slabNo L t) :=
    ⟨slabNo_le (span h) t, (sub_le_iff_le_add'.mp hm)⟩
  exact ((shape h 0).denvξ_off D u v η ht).self_of_nhds

lemma agree {u v : State} (he : EqOn u.uncurry v.uncurry d.active) (ξ) :
    EqOn u.j1.uncurry v.j1.uncurry ((d.scene ξ).region univ) := by
  simp only [Ground.uncurry_j1]
  intro z hz
  exact j1_congr (mem_of_superset ((open_active h).mem_nhds (sensors h ξ hz.1)) he)

lemma env_congr (ξ) {u v : State} (he : EqOn u.uncurry v.uncurry d.active) :
    d.env ξ u = d.env ξ v :=
  (eqOn_univ ..).mp ((shape h ξ).env_congr .univ D (agree h he ξ))

lemma de_congr {u u' v v' : State} (hu : EqOn u.uncurry u'.uncurry d.active)
    (hv : EqOn v.uncurry v'.uncurry d.active) (η) :
    d.de u v η = d.de u' v' η :=
  (eqOn_univ ..).mp ((shape h 0).denvξ_congr .univ D (agree h hu 0) (agree h hv 0)
    (fun _ _ => rfl))

omit h in
lemma shift {u : State} (hu : Shifts d.active (tx d.P 0) u.uncurry) :
    EqOn (Ground.uncurry fun t => u (t+d.P)) u.uncurry d.active := by
  intro z hz
  simpa only [Ground.uncurry, Pi.add_apply, sp_add, tx_zero, sp_tx, add_zero] using hu z hz

lemma env_per {ξ u} (hξ : d.setup.Valid d.P ξ) (hu : Shifts d.active (tx d.P 0) u.uncurry) :
    Function.Periodic (d.env ξ u) d.P := by
  intro t
  have hp := (per h hξ).env_shift D u 1 t
  simp only [Int.cast_one, one_mul] at hp
  exact hp.trans (congrFun (env_congr h ξ (shift hu)) t)

lemma de_per {u v : State} {η : Dial} (hη : d.setup.Valid d.P η)
    (hu : Shifts d.active (tx d.P 0) u.uncurry)
    (hv : Shifts d.active (tx d.P 0) v.uncurry) :
    Function.Periodic (d.de u v η) d.P := by
  intro t
  have hp := (periodic h).denvξ_shift D u v η 1 t
  have ht : (fun j => η (j + ((S).setup.reps d.P : ℤ))) = η := funext hη.1
  simp only [Int.cast_one, one_mul, ht] at hp
  exact hp.trans (congrFun (de_congr h (shift hu) (shift hv) η) t)

lemma baseline : Room univ (b-1) 1 (d.env 0 0) :=
  profile_room h.periodic.pos (env_profile h 0 0) (env_per h Setup.valid_zero (fun _ _ => rfl))

lemma amp : Amp S (b-1) := by
  obtain ⟨p,hp,ht⟩ := timed h 0
  have hs := (shape h 0).smooth
  have hs' := hs.of_le le_self_add
  have hr := periodic h
  have w {f : Ground Reduced.Param} (hf : Profile (↑(b-1)) f) (he : Function.Periodic f d.P)
      (hl : Late L p f) : Wired L (b-1) f :=
    ⟨profile_room h.periodic.pos hf he, p, hp, hl⟩
  exact {
    span := span h
    x i := w (hs.XWire i) (hr.XWire i) (ht.XWire (span h) hp i)
    c i := w (hs'.CWire i) (hr.CWire i) (ht.CWire i)
    a i := w (hs'.AWire i) (hr.AWire i) (ht.AWire i)
    scale := w hs.scaleWire hr.scaleWire (ht.scaleWire (span h) hp) }

variable [ClipAPI]

lemma console : Console D S d.active where
  good := ⟨ClipAPI.C_cd _, ClipAPI.C_affine _⟩
  jb z _ := profile_room h.periodic.pos
    ((shape h 0).smooth.envBase.of_le (by exact_mod_cast low h))
    (periodic h).envBase z (.of_forall (mem_univ _))
  x i := ear h (h.smooth.recvX i) (h.periodic.recvX i) fun _ hz =>
    Or.inl (d.setup.recvX_subset i hz)
  c i := ear h (h.smooth.recvC i) (h.periodic.recvC i) fun _ hz =>
    Or.inl (d.setup.recvC_subset i hz)
  a i := ear h (h.smooth.recvA i) (h.periodic.recvA i) fun _ hz =>
    Or.inl (d.setup.recvA_subset i hz)
  scale := ear h (smooth h 0).paint.recv (periodic h).recv fun _ hz => Or.inr hz

omit h in
lemma c_one : ContDiff ℝ 1 (D).C :=
  (ClipAPI.C_cd _).of_le (by simp)

lemma tracks : Tracks D S d.active := by
  intro u v hu hv n
  have hs : (S).probe n ⊆ d.active := fun _ hz => sensors h _ hz.2
  have path (r) : (D).PathOK S ((S).probe n) (fun a => u + a • v) (fun _ => v) r :=
    Doctrine.pathOK_line (OneNear.mono hu hs) (OneNear.mono hv hs)
      (fun _ _ => c_one.contDiffAt)
  have sig (r) := (path r).signals (smooth_one h)
  exact ⟨fun i r => (sig r).x i, fun i r => (sig r).c i, fun i r => (sig r).a i,
    fun r => (sig r).scale⟩

omit [ClipAPI] in
lemma near {v : State} (hv : d.Senses v) (T) : OneNear ((S).region T) v :=
  OneNear.mono hv (fun _ hz => sensors h _ hz.1)

lemma feed {u : State} (hu : d.Senses u) (T) : (D).FeedCont S u ((S).region T) :=
  Doctrine.ListenOK.feed ⟨near h hu T, fun _ _ => c_one.contDiffAt⟩ (smooth_one h)

lemma de_add_on {u v w : State} (hu : d.Senses u) {T} (hT : Listens L T)
    (hv : OneNear ((S).region T) v) (hw : OneNear ((S).region T) w) (η η') :
    EqOn (d.de u (v+w) (η+η')) (d.de u v η + d.de u w η') T :=
  (feed h hu T).denvξ_add (shape h 0) hT hv hw η η'

lemma de_add {u v w : State} (hu : d.Senses u) (hv : d.Senses v) (hw : d.Senses w) (η η') :
    d.de u (v+w) (η+η') = d.de u v η + d.de u w η' :=
  (eqOn_univ ..).mp (de_add_on h hu .univ (near h hv _) (near h hw _) η η')

lemma caught_add {u v w : State} {t} (hu : ContDiff ℝ 1 u.uncurry)
    (hv : d.Caught v t) (hw : d.Caught w t) :
    d.de u (v+w) 0 t = d.de u v 0 t + d.de u w 0 t := by
  let T := Icc (slabNo L t * L) t
  have hT : Listens L T := .Icc (span h) _ _
  have ht : t ∈ T := ⟨slabNo_le (span h) t, le_rfl⟩
  have hs {v} (hv : d.Caught v t) : OneNear ((S).region T) v := by
    intro z hz
    simpa only [tx_sp] using hv _ hz.2 _ (sensors h 0 hz.1).1
  have ha := de_add_on h (u := u) (fun _ _ => hu.contDiffAt) hT (hs hv) (hs hw) 0 0
  rw [add_zero] at ha
  exact (ha ht).trans (Pi.add_apply ..)

/-! ## Main estimates -/

variable {ξ η : Hy Dial}

lemma de_jb (hu : Room d.active 1 1 u) (hv : Ev (d.Senses v)) (hq : d.Quiet B v)
    (hη : η ≲g[slotsGauge] B) : Room univ (b-1) B (d.de u v η) :=
  (amp h).room fun n => (console h).hear hu (audio hv hq n) (dial hη n)

lemma de_lip (hu : Room d.active 1 1 u) (hw : Room d.active 1 1 w)
    (he : Room d.active 1 e (u-w)) (hv : Ev (d.Senses v)) (hq : d.Quiet B v)
    (η : Hy Dial) : Room univ (b-1) (e * B) (d.de u v η - d.de w v η) :=
  room_congr ((amp h).room fun n => (console h).lip hu hw he (audio hv hq n) η)
    (.of_forall (Scene.act_sub ..).symm)

omit h [ClipAPI] in
lemma env_act (ξ u) :
    d.env ξ u = (S).envBase + (S).act ((D).signals {S with xi := ξ} u) :=
  rfl

omit h [ClipAPI] in
lemma de_act (u v η) : d.de u v η = (S).act ((D).dsignalsξ S u v η) :=
  rfl

lemma secant (hw : Room d.active 1 1 w) (he : e ≲ 1)
    (hu : Room d.active 1 e (u-w)) (hv : Room d.active 1 e (v-w))
    (hq : d.Quiet B (v-u)) (ξ η : Hy Dial) :
    Room univ (b-1) (e * B) (d.env η v - d.env ξ u - d.de w (v-u) (η-ξ)) := by
  have hc : Ev (d.Senses (v-u)) :=
    jb_cd (room_sub (room_tilt hw hv he) (room_tilt hw hu he))
  have hm := (amp h).room fun n => (console h).secant (tracks h) hw he hu hv (audio hc hq n) ξ η
  refine room_congr hm (.of_forall ?_)
  intro
  rw [env_act, env_act, de_act, add_sub_add_left_eq_sub, Scene.act_sub, Scene.act_sub]

omit h [ClipAPI] in
lemma room_recover {a b : Hy (Ground E)} {k : ℕ}
    (h : Room univ k B (a-b)) (hb : Room univ k B b) : Room univ k B a :=
  room_congr (room_add h hb) (.of_forall (sub_add_cancel ..).symm)

lemma lip (hu : Room d.active 1 1 u) (hv : Room d.active 1 1 v)
    (hq : d.Quiet B (v-u)) (hξη : η - ξ ≲g[slotsGauge] B) :
    Room univ (b-1) B (d.env η v - d.env ξ u) := by
  have hs := secant h hu (.refl _) (room_sub hu hu) (room_sub hv hu) hq ξ η
  simp only [one_mul] at hs
  exact room_recover hs (de_jb h hu (jb_cd (room_sub hv hu)) hq hξη)

lemma env_jb (hξ : ξ ≲g[slotsGauge] 1) (hu : Room d.active 1 1 u) :
    Room univ (b-1) 1 (d.env ξ u) := by
  have hz : Room (U := Ten ℝ) d.active 1 1 0 := fun _ _ => JetAt.zero
  have hξ' : ξ - 0 ≲g[slotsGauge] 1 := by simpa only [sub_zero] using hξ
  exact room_recover (lip h hz hu (quiet (room_sub hu hz)) hξ') (baseline h)

lemma jump (hw : Room d.active 1 1 w) (he : e ≲ 1)
    (hu : Room d.active 1 e (u-w)) (hv : Room d.active 1 B v) (hle : B ≲ e)
    (ξ ζ : Hy Dial) :
    Room univ (b-1) (e * B) (d.env (ξ+ζ) (u+v) - d.env ξ u - d.de w v ζ) := by
  have hv' : Room d.active 1 e (u+v-w) :=
    room_congr (room_add hu (room_mono hv hle)) (.of_forall (add_sub_right_comm ..))
  have hq : d.Quiet B (u+v-u) := by simpa only [add_sub_cancel_left] using quiet hv
  simpa only [add_sub_cancel_left] using secant h hw he hu hv' hq ξ (ξ+ζ)

lemma mixed_le (hw : Room d.active 1 1 w) (hu : Room d.active 1 e u)
    (he : e ≲ 1) (hv : Room d.active 1 B v) (hle : B ≲ e)
    (ξ η ζ : Hy Dial) :
    Room univ (b-1) (e * B)
      (d.env (ξ+η+ζ) (w+u+v) - d.env (ξ+η) (w+u) - d.env (ξ+ζ) (w+v) + d.env ξ w) := by
  have hu' : Room d.active 1 e (w+u-w) :=
    room_congr hu (.of_forall (add_sub_cancel_left ..))
  have hw' : Room d.active 1 e (w-w) := by simp only [sub_self]; exact fun _ _ => JetAt.zero
  refine room_congr (room_sub (jump h hw he hu' hv hle (ξ+η) ζ)
    (jump h hw he hw' hv hle ξ ζ)) (.of_forall ?_)
  intro
  rw [sub_sub_sub_cancel_right, sub_sub_eq_add_sub, add_sub_right_comm]

lemma mixed (hw : Room d.active 1 1 w) (hu : Room d.active 1 e u)
    (he : e ≲ 1) (hv : Room d.active 1 B v) (hB : B ≲ 1)
    (ξ η ζ : Hy Dial) :
    Room univ (b-1) (e * B)
      (d.env (ξ+η+ζ) (w+u+v) - d.env (ξ+η) (w+u) - d.env (ξ+ζ) (w+v) + d.env ξ w) := by
  rcases bound_total B e with hle|hle
  · exact mixed_le h hw hu he hv hle ξ η ζ
  · refine room_congr (room_mono (mixed_le h hw hv hB hu hle ξ ζ η) ?_) (.of_forall ?_)
    · exact (Bound.refl (B * e)).congr (.of_forall rfl) (.of_forall (mul_comm ..))
    · intro
      rw [add_right_comm ξ, add_right_comm w, sub_right_comm]

/-! ## Delay channel

The coefficient on the environment increment in the residual involves
no Hessians: the principal part doesn't depend on the environment.
-/

omit h
open EAlg.Reduced (Param)

def seat (d : Deck) (z : Param × Jet1 (Ten ℝ)) : Param →L[ℝ] Ten ℝ :=
  (fderiv ℝ (clip d.γ).form.rhs z).comp (.inl ..)

lemma seat_cont : Continuous (seat d) :=
  ((ClipAPI.rhs_cd _).continuous_fderiv (by simp)).clm_comp continuous_const

omit [ClipAPI] in
lemma side {P U : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : P × E → U} (hf : ContDiff ℝ ∞ f) (p : P) (y : E) :
    HasFDerivAt (fun x => f (x,y)) ((fderiv ℝ f (p,y)).comp (.inl ..)) p := by
  have hi : HasFDerivAt (fun x => (x,y)) (ContinuousLinearMap.inl ℝ P E) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const ..)
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp p hi

lemma seat_eq (p j) : (D).recvLin (p,j) = seat d (p,j.1) := by
  refine (side (ClipAPI.resid_cd d.γ) p j).unique ?_
  simp only [Form.resid, neg_sub]
  exact (side (ClipAPI.rhs_cd d.γ) p j.1).sub_const (boxJet ((D).form.a (p,j.1.1)) j.2)

lemma delay_eq (ξ u v t x) : d.lag ξ u v t x =
    seat d (d.env ξ u t x, u.j1 t x) (d.de u v 0 t x) := by
  refine ((D).delay_act (d.scene ξ) u v t x).trans ?_
  change (D).recvLin (d.env ξ u t x, u.j2 t x) (d.de u v 0 t x) = _
  rw [seat_eq]
  rfl

include h

lemma delay_cont (ξ v) {u : State} (hu : ContDiff ℝ 1 u.uncurry) :
    Continuous (d.lag ξ u v).uncurry := by
  have hj : Continuous u.j1.uncurry := by
    rw [Ground.uncurry_j1]
    exact continuous_iff_continuousAt.mpr fun _ => cont_j1 hu.contDiffAt
  exact ((seat_cont.comp ((env_profile h ξ u).cd.continuous.prodMk hj)).clm_apply
    (de_profile h u v 0).cd.continuous).congr fun z => (delay_eq ..).symm

lemma delay {t a : Hy ℝ} (hξ : ξ ≲g[slotsGauge] 1)
    (hu : Room univ 1 1 u)
    (ha : Ev (a ≤ slabNo L t * L))
    (hv : Ev (∀ s ∈ Icc a t, ∀ y ∈ d.center, ContDiffAt ℝ 1 v.uncurry (tx s y)))
    (hb : Function.uncurry v ≲g[Gauge.L2
      ((volume.restrict (Icc a t)).prod (volume.restrict d.center))] B)
    (x : Hy (V 3)) : ‖d.lag ξ u v t x‖ ≲ B := by
  have hua : Room d.active 1 1 u := fun _ _ => hu _ (.of_forall (mem_univ _))
  have hz : Ev (tx t x ∈ univ) := .of_forall (mem_univ _)
  have hd : ‖d.de u v 0 t x‖ ≲ B := by
    by_cases hm : Ev (Middle d t)
    · refine Bound.zero.congr ?_ (.of_forall rfl)
      filter_upwards [hm] with i hm
      rw [de_middle h hm, Pi.zero_apply, norm_zero]
    · have hj : JetAt .base (b-1) B (d.de u v 0).uncurry (tx t x) := by
        apply (amp h).jet
        simp only [tx_zero]
        exact (console h).hear hua (audio_prod (ev_not.mpr hm) ha hv hb) (fun _ => Bound.zero)
      simpa only [Ground.uncurry_tx] using Budget.bound_base.mp hj.val
  have hp := cont_bound (seat_cont (d := d))
    (pair_bound (Budget.bound_base.mp (env_jb h hξ hua _ hz).val) (jet_bound (hu _ hz)))
  simpa only [delay_eq, ← Ground.uncurry_j1, Ground.uncurry_tx, one_mul] using apply_bound hp hd

lemma delay_add (ξ) {u v w t} (hu : ContDiff ℝ 1 u.uncurry)
    (hv : d.Caught v t) (hw : d.Caught w t) :
    d.lag ξ u (v+w) t = d.lag ξ u v t + d.lag ξ u w t := by
  funext x
  rw [Pi.add_apply, delay_eq, delay_eq, delay_eq, caught_add h hu hv hw, Pi.add_apply, map_add]

omit h [ClipAPI] in
lemma de_smul (u v : State) (η : Dial) (r : ℝ) :
    d.de u (r • v) (r • η) = r • d.de u v η :=
  (D).denvξ_smul S u r v η

omit h in
lemma delay_smul (ξ u v) (r : ℝ) :
    d.lag ξ u (r • v) = r • d.lag ξ u v := by
  have hs : d.de u (r • v) 0 = r • d.de u v 0 := by
    simpa only [smul_zero] using de_smul (d := d) u v 0 r
  funext t x
  simp only [Pi.smul_apply, delay_eq, hs, map_smul]

lemma delay_collar (ξ u v) {z : Sp} (hz : sp z ∈ cube)
    (hoff : z ∉ d.active ∨ d.h z < 2) :
    (d.lag ξ u v).uncurry z = 0 := by
  obtain ⟨t,x,rfl⟩ : ∃ t x, tx t x = z := ⟨_,_,tx_sp _⟩
  have he := de_collar h u v 0 hz hoff
  rw [Ground.uncurry_tx] at he
  rw [Ground.uncurry_tx, delay_eq, he, map_zero]

theorem cable : d.Cable b where
  de_smul := de_smul
  delay_smul := delay_smul
  env_profile := env_profile h
  de_profile := de_profile h
  env_per := env_per h
  de_per := de_per h
  env_congr := env_congr h
  de_congr := de_congr h
  env_collar := env_collar h
  de_collar := de_collar h
  de_add := de_add h
  env_jb := env_jb h
  de_jb := de_jb h
  de_lip := de_lip h
  secant := secant h
  lip := lip h
  mixed := mixed h
  delay_cont := delay_cont h
  delay_collar := delay_collar h
  delay_add := delay_add h
  delay := delay h

end Stitch

public theorem cableProvider [Ha.ClipAPI] : CableAPI :=
  ⟨fun h => Stitch.cable h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.cableProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
