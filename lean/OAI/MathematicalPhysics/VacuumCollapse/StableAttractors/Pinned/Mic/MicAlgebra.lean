module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedPristine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedChart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mic.MicBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WP
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff

/-!
# Burst algebra, activity, and characteristic localization [V M]

* The two wave operators: locality, Green, symbolic regularity.
* `Note`: a field which after modulation is clock-slow around the site,
  and supported there. Stable under application of either wave operator
  multiplied by two powers of the wavelength; `Note.fwd` goes a
  step further, subtracting the principal term to gain one power.
* The dual functional annihilates compactly supported applications of
  the direct wave operator. Off characteristic this allows replacing a
  wave front test by one with an arbitrarily large power gain, by iterating
  the `Note` algebra (elementary elliptic parametrix).
* `active`: a wave front test always gives activity, by solving from zero
  data with this forcing over a short slab shrunk infinitesimally around
  the site. Even though not constructed with localized support, the
  solution's data will be localized by known wave causality.
* Conversely `front`: near the clean locus we can copy localized data
  by mirroring the wave backwards and turning it on with a time cutoff.
  Ambient data need not be localized outside the slice. A spacetime cutoff
  inside the clean region discards this ambiguity, still solving near the
  terminal time since the cutoff change is separated from nonzero data.
  Fourier extraction on the recreated forcing gives a wave front point.
  For smooth data the slow case of extraction instead proves annihilation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mic

set_option autoImplicit false

open StableAttractors.Extensions
open scoped Dominance

open Set _root_.Filter Topology Focus Aug Wave ER Gauge
open scoped Accelerate FastAdditive
variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {p : ℋ (Play c)} {D : Shade j K p}

open MeasureTheory Operator
variable {x : X 4}

open ContinuousLinearMap in
theorem top_form (k l : Fin 4) :
    ∃ (z : ℂ) (L : Coeff IdS →L[ℝ] ℂ), ∀ A, top A k l = fun y => z + L (A y) := by
  let E : Mat 4 →L[ℝ] ℂ := Complex.ofRealCLM ∘L proj l ∘L proj k
  refine ⟨E (WP.ell 0), E ∘L WP.ellL ∘L fst .., fun A => funext fun y => ?_⟩
  change top A k l y = _ + E (WP.ellL (A y).p)
  rw [← map_add, add_comm, WP.ellL_eq]
  rfl

open ContinuousLinearMap in
def readLow (k : Option (Fin 4)) (i j : IdS) : Coeff IdS →L[ℝ] ℂ :=
  let L : Coeff IdS →L[ℝ] (Option (Fin 4) → IdS → IdS → ℝ) := .snd ..
  Neg.neg (Complex.ofRealCLM ∘L proj j ∘L proj i ∘L proj k ∘L L)

/-! ## Green's formula -/

namespace Green

structure EqI (f g : Profile) : Prop where
  left : Integrable f
  right : Integrable g
  eq : (∫ x, f x) = ∫ x, g x

variable {f g f' g' : Profile}
theorem EqI.trans (h : EqI f g) (h' : EqI g g') : EqI f g' :=
  ⟨h.left, h'.right, h.eq.trans h'.eq⟩

theorem EqI.neg (h : EqI f g) : EqI (-f) (-g) :=
  ⟨h.left.neg, h.right.neg, by simp [integral_neg, h.eq]⟩

theorem EqI.add (h : EqI f g) (h' : EqI f' g') : EqI (f+f') (g+g') :=
  ⟨h.left.add h'.left, h.right.add h'.right, by
    simp only [Pi.add_apply, integral_add h.left h'.left, integral_add h.right h'.right,
      h.eq, h'.eq]⟩

theorem EqI.sum {ι : Type} [Fintype ι] {f g : ι → Profile} (h : ∀ i, EqI (f i) (g i)) :
    EqI (∑ i, f i) (∑ i, g i) :=
  sum_induction₂ EqI EqI.add ⟨integrable_zero .., integrable_zero .., rfl⟩ fun i _ => h i

structure Wrap (k : ℕ∞) (S : Set (X 4)) (f : Profile) : Prop where
  reg : COn k f S
  supp : tsupport f ⊆ S

variable {S : Set (X 4)} {k l : ℕ∞}

theorem Wrap.all (h : Wrap k S f) (x) : CAt k f x := by
  by_cases hx : x ∈ tsupport f
  · exact h.reg x (h.supp hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem Wrap.lower (h : Wrap k S f) (hl : l ≤ k) : Wrap l S f :=
  ⟨fun _ hx => (h.reg _ hx).lower hl, h.supp⟩

theorem Wrap.mul (h : Wrap k S f) (hg : COn k g S) : Wrap k S (g*f) :=
  ⟨fun x hx => (hg x hx).mul (h.reg x hx), tsupport_mul_subset_right.trans h.supp⟩

theorem Wrap.pd (h : Wrap k S f) (i) (hl : l+1 ≤ k) : Wrap l S (pd i f) := by
  refine ⟨fun x hx => (h.reg x hx).pd i hl, subset_trans ?_ h.supp⟩
  exact tsupport_fderiv_apply_subset ℝ _

theorem Wrap.int (h : Wrap k S f) (hs : IsCompact S) : Integrable f :=
  (continuous_iff_continuousAt.mpr fun x => (h.all x).continuousAt).integrable_of_hasCompactSupport
    (hs.of_isClosed_subset isClosed_closure h.supp)

theorem shift (hs : IsCompact S) (hg : COn 1 g S) (hf : Wrap 1 S f) (i) :
    EqI (pd i g * f) (-(g * pd i f)) := by
  have h₁ := ((hf.lower (l := 0) bot_le).mul (g := pd i g)
    (fun x hx => (hg x hx).pd i le_rfl)).int hs
  have h₂ := ((hf.pd i (l := 0) le_rfl).mul (g := g)
    (fun x hx => (hg x hx).lower bot_le)).int hs
  refine ⟨h₁, h₂.neg, ?_⟩
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := g) (g := f)
    (v := axis (X 4) i) h₁ h₂ ((hf.mul hg).int hs)
    (fun x hx => (hg x (hf.supp hx)).diff1) (fun x _ => (hf.all x).diff1)
  simp only [Pi.neg_apply, Pi.mul_apply, pd, integral_neg, he, neg_neg]

theorem second (hs : IsCompact S) (hg : COn 2 g S) (hf : Wrap 2 S f) (k l) :
    EqI (pds [k, l] g * f) (g * pds [k, l] f) := by
  have hl : COn 1 (pd l g) S := fun _ hx => (hg _ hx).pd l le_rfl
  have hh := (shift hs (g := g) (fun _ hx => (hg _ hx).lower (by decide))
    (hf.pd k le_rfl) l).neg
  have he : pd l (pd k f) = pds [k, l] f := funext fun x => pd_comm _ _ (hf.all x)
  rw [neg_neg, he] at hh
  exact (shift hs hl (hf.lower (by decide)) k).trans hh

theorem first (hs : IsCompact S) (hg : COn 2 g S) (hf : Wrap 2 S f) (k) :
    EqI (pd k g * f) (-(g * pd k f)) :=
  shift hs (fun _ hx => (hg _ hx).lower (by decide)) (hf.lower (by decide)) k

theorem zeroth (hs : IsCompact S) (hg : COn 2 g S) (hf : Wrap 2 S f) :
    EqI (g*f) (g*f) :=
  ⟨(hf.mul hg).int hs, (hf.mul hg).int hs, rfl⟩

theorem principal_off (u v : Field) (A : Equation) (x : X 4)
    (h : v x ≠ 0 → CAt 2 u x) (i : IdS) :
    forward A u x i * v x i =
      (∑ k, ∑ l, pds [k, l] (part u i) x * (top A k l x * part v i x)) +
      (∑ k, ∑ j, pd k (part u j) x * (drift A k i j x * part v i x)) +
      (∑ j, part u j x * (mass A i j x * part v i x)) := by
  by_cases hx : v x = 0
  · simp [part, hx]
  rw [forward_apply (h hx)]
  change _ * part v i x = _
  simp only [add_mul, Finset.sum_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Green's formula: no regularity required where `v` is locally zero. -/
theorem ibp {A : Equation} {u v : Field}
    (hs : IsCompact S) (ha : COn 2 A S) (hu : COn 2 u S) (hv : COn 2 v S)
    (hsupp : tsupport v ⊆ S) :
    EqI (fun x => forward A u x ⬝ᵥ v x) (fun x => u x ⬝ᵥ adjoint A v x) := by
  have huu (i) : COn 2 (part u i) S := fun _ hx => (hu _ hx).clm (.proj i)
  have hvv (i) : Wrap 2 S (part v i) :=
    ⟨fun _ hx => (hv _ hx).clm (.proj i),
      (tsupport_comp_subset (g := fun z : Ten ℂ => z i) rfl v).trans hsupp⟩
  have hell (k l) : COn 2 (top A k l) S := by
    obtain ⟨z, L, hh⟩ := top_form k l
    rw [hh]
    exact fun _ hx => contDiffAt_const.add ((ha _ hx).clm L)
  have hd (k i j) : COn 2 (drift A k i j) S := fun _ hx => (ha _ hx).clm (readLow (some k) i j)
  have hm (i j) : COn 2 (mass A i j) S := fun _ hx => (ha _ hx).clm (readLow none i j)
  have h₂ := EqI.sum fun i => EqI.sum fun k => EqI.sum fun l =>
    second hs (huu i) ((hvv i).mul (hell k l)) k l
  have h₁ := EqI.sum fun i => EqI.sum fun k => EqI.sum fun j =>
    first hs (huu j) ((hvv i).mul (hd k i j)) k
  have h₀ := EqI.sum fun i => EqI.sum fun j =>
    zeroth hs (huu j) ((hvv i).mul (hm i j))
  convert (h₂.add h₁).add h₀ using 1
  · funext x
    simp only [dotProduct, principal_off u v A x
      (fun hx => hu x (hsupp (subset_closure hx))), Pi.add_apply,
      Finset.sum_add_distrib, Finset.sum_apply, Pi.mul_apply]
  · funext x
    change (∑ j, part u j x * adjoint A v x j) = _
    simp only [adjoint_apply, sub_eq_add_neg, mul_add, mul_neg, Finset.mul_sum,
      Finset.sum_add_distrib, Pi.add_apply, Finset.sum_apply, Pi.neg_apply,
      Pi.mul_apply, Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (congrArg (_ + - ·) ?_) Finset.sum_comm
    exact Finset.sum_comm.trans Finset.sum_comm_cycle
end Green

/-! ## Burst algebra -/

section Local
variable {F : Type}

theorem spot_iff [Zero F] {u : ℋ (X 4 → F)} : Spot x u ↔
    ∀ y : ℋ (X 4), ¬ Cv y x → Ev (u =ᶠ[𝓝 y] 0) := by
  simp only [← notMem_tsupport_iff_eventuallyEq, Ev.not_iff, not_imp_not, Spot]

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Slow symbolic bounds in the monad of `x`; no support assumption. -/
def Calm (K : Scale) (x : X 4) (a : ℋ (X 4 → F)) : Prop :=
  ∀ y : ℋ (X 4), Cv y x → K.g.Sym ⊤ a y 1 1

theorem Calm.const {z : ℋ F} (hz : K.g.Dom z 1) : Calm K x (fun _ => z) :=
  fun _ _ => Sym.const hz

theorem Calm.clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : ℋ (X 4 → F)} (hu : Calm K x u) (L : F →L[ℝ] G) :
    Calm K x (fun y => L (u y)) :=
  fun y hy => (hu y hy).clm L
end Local

theorem Calm.top {A : ℋ Equation} (ha : Calm K x A) (k l) : Calm K x (top A k l) := by
  obtain ⟨z, L, hh⟩ := top_form k l
  simp only [hh]
  exact fun _ hy => (Sym.fixed z).add ((ha _ hy).clm L)

theorem Calm.drift {A : ℋ Equation} (ha : Calm K x A) (k i j) : Calm K x (drift A k i j) :=
  ha.clm (readLow (some k) i j)

theorem Calm.mass {A : ℋ Equation} (ha : Calm K x A) (i j) : Calm K x (mass A i j) :=
  ha.clm (readLow none i j)

open Torus (wave)

variable {r : Burst}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

def peel (r : Burst) [Cur] (u : X 4 → F) : X 4 → F :=
  fun y => wave (-freq r) y • u y

/-- The key invariant: slow on the site *after* peeling off the oscillation;
and supported there. This makes sense whether or not `r` came with the
usual aimed hypotheses (e.g., we can change the amplitude to make a
new burst). -/
structure Note (K : Scale) (x : X 4) (r : Burst) (u : ℋ (X 4 → F)) : Prop where
  spot : Spot x u
  calm : Calm K x (peel r u)

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem rewrap (r : Burst) [Cur] (u : X 4 → F) (y) :
    wave (freq r) y • peel r u y = u y := by
  rw [peel, smul_smul, Torus.wave_mul_neg, one_smul]

namespace Note
variable {u : ℋ (X 4 → F)}

omit [IsScalarTower ℝ ℂ F] in
theorem peel_spot (hu : Note K x r u) : Spot x (peel r u) :=
  hu.spot.mono (.all fun h => tsupport_smul_subset_right (wave (-freq r)) u h)

omit [IsScalarTower ℝ ℂ F] in
theorem slow (hu : Note K x r u) : Slow K (peel r u) :=
  fun y => Gauge.Sym.of_tsupport fun hy => hu.calm y (hu.peel_spot y hy)

theorem cb (hu : Note K x r u) (n : ℕ) :
    Ev (CBd n u (2^n * (1+‖freq r‖)^n * K.val)) := by
  evt [hu.slow.cb n] with h
  rw [← funext (rewrap r u)]
  exact (carrier_cb _ n).smul h

theorem cm (hu : Note K x r u) (hr : r.Fast K) (n : ℕ) : Tail.CMod K n u :=
  ⟨_, by unfold freq; dominance only [hr.budget, hr.bounded], hu.cb n⟩

theorem map {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G]
    (hu : Note K x r u) {L : ℋ (X 4 → F →L[ℂ] G)} (hL : Calm K x L) :
    Note K x r (fun y => L y (u y)) := by
  refine ⟨hu.spot.mono (.all ?_), ?_⟩
  · intro
    apply closure_mono
    exact fun _ h hz => h (by simp only [hz, map_zero])
  · intro y hy
    unfold peel
    simp only [← map_smul]
    simpa only [mul_one] using! ((hL y hy).clm
      (ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ)).eval (hu.calm y hy)

theorem mul (hu : Note K x r u) {f : ℋ Profile} (hf : Calm K x f) :
    Note K x r (fun y => f y • u y) :=
  hu.map (hf.clm ((ContinuousLinearMap.lsmul ℂ ℂ (E := F)).restrictScalars ℝ))

end Note
end

namespace Note
variable {ξ : X 4}

theorem force_note (hr : r.Aimed K x ξ) : Note K x r r.force := by
  refine ⟨force_spot hr, ?_⟩
  unfold peel
  simp only [force, smul_smul, Torus.wave_neg_mul, one_smul]
  exact fun y _ => hr.a y

theorem burst {u : ℋ Field} (hu : Note K x r u) (hr : r.Aimed K x ξ) :
    ∃ s : Burst, s.Aimed K x ξ ∧ (∀ [Cur], s.force = u) := by
  refine ⟨⟨r.b, r.p, peel r u⟩,
    ⟨⟨hr.b, hr.wave, hr.budget, hr.bounded, hu.slow⟩, hu.peel_spot, hr.freq⟩, ?_⟩
  intro
  rw [force]
  exact funext (rewrap r u)

theorem coord {u : ℋ Field} (hu : Note K x r u) (i : IdS) :
    Note K x r (part u i) :=
  hu.map (L := fun _ => .proj i) (fun _ _ => Sym.fixed _)

theorem pi {u : ℋ Field} (hu : ∀ i, Note K x r (part u i)) : Note K x r u := by
  refine ⟨spot_iff.mpr (fun y hy => ?_), fun y hy => ?_⟩
  · have he : Ev (∀ i, part u i =ᶠ[𝓝 y] 0) :=
      Ev.forall_finite.mpr fun i => spot_iff.mp (hu i).spot y hy
    evt [he]
    exact (eventually_all.mpr he).mono fun _ h => funext h
  · exact Sym.pi fun i => (hu i).calm y hy

variable {f g : ℋ Profile}
theorem add (hf : Note K x r f) (hg : Note K x r g) : Note K x r (f+g) := by
  refine ⟨spot_iff.mpr (fun y hy => ?_), fun y hy => ?_⟩
  · evt [spot_iff.mp hf.spot y hy, spot_iff.mp hg.spot y hy] with hf hg
    simpa only [add_zero] using hf.add hg
  · unfold peel
    simp only [Pi.add_apply, smul_add]
    exact (hf.calm y hy).add (hg.calm y hy)

theorem congr (hf : Note K x r f) (he : Ev (f=g)) : Note K x r g :=
  ⟨hf.spot.mono (he.mono fun he => he ▸ subset_rfl),
    fun y hy => (hf.calm y hy).congr (he.mono fun he => he ▸ .refl ..)⟩

theorem neg (hf : Note K x r f) : Note K x r (-f) :=
  (hf.mul (f := fun _ => -1) (fun _ _ => Sym.fixed _)).congr
    (.all (funext fun _ => neg_one_smul ..))

theorem zero : Note (F := ℂ) K x r 0 := by
  refine ⟨spot_iff.mpr (fun _ _ => .all (.refl ..)), fun _ _ => ?_⟩
  unfold peel
  simp only [Pi.zero_apply, smul_zero]
  exact Sym.fixed _

theorem sum {ι : Type} [Fintype ι] {f : ℋ (ι → Profile)} (hf : ∀ i, Note K x r (f i)) :
    Note K x r (∑ i, f i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => Note.add) Note.zero fun i _ => hf i

def osc (ξ : X 4) (i : Fin 4) : ℂ := Complex.I * ξ i
def tick (r : Burst) [Cur] : ℂ := r.b

theorem error (hf : Note K x r f) (i : Fin 4) :
    Note K x r (pd i f - ((tick r)⁻¹ * osc r.p i) • f) := by
  refine ⟨spot_iff.mpr (fun y hy => ?_), fun y hy => ?_⟩
  · evt [spot_iff.mp hf.spot y hy] with h
    exact h.eventuallyEq_nhds.mono fun z hz => by
      rw [Pi.sub_apply, pd_congr i hz, Pi.smul_apply, hz.self_of_nhds, Pi.zero_apply, smul_zero,
        sub_zero]
      exact pd_const ..
  · refine (hf.slow.pd i y).congr ?_
    evt [hf.cb 1] with hf
    refine .of_forall fun z => ?_
    unfold peel
    simp only [smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
    rw [pd_mul i ((Torus.contDiff_wave_right _ (k := 1)).differentiable one_ne_zero z)
      (hf.cAt z).diff1, Torus.pd_wave]
    simp only [freq, tick, osc, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_inv, mul_neg, neg_mul]
    ring

variable (hr : r.Fast K)
include hr

theorem tick_ne : Ev (tick r ≠ 0) := hr.b.mono fun h => Complex.ofReal_ne_zero.mpr h.ne'

theorem tick_mul (hf : Note K x r f) : Note K x r (tick r • f) := by
  have h : K.g.Dom (tick r) 1 := by
    unfold tick
    dominance only [hr.wave]
  exact hf.mul (Calm.const h)

theorem osc_mul (hf : Note K x r f) (i : Fin 4) : Note K x r (osc r.p i • f) := by
  have h : K.g.Dom (osc r.p i) 1 := by
    unfold osc
    dominance only [hr.bounded, show Ev (‖r.p i‖ ≤ ‖r.p‖) from .all (norm_le_pi_norm ..)]
  exact hf.mul (Calm.const h)

theorem step (hf : Note K x r f) (i : Fin 4) : Note K x r (tick r • pd i f) :=
  ((tick_mul hr (hf.error i)).add (hf.osc_mul hr i)).congr
    ((tick_ne hr).mono fun h => by
      rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ h, one_mul, sub_add_cancel])

/-- Replace both derivatives by their phase frequencies. As usual `tick` is
the wavelength (as complex scalar): the displayed error is scaled by one power of
the wavelength so it remains a note. -/
theorem err2 (hf : Note K x r f) (k l : Fin 4) :
    Note K x r
      (tick r • pds [k, l] f - ((tick r)⁻¹ * osc r.p k * osc r.p l) • f) := by
  refine (((step hr hf l).error k).add ((hf.error l).osc_mul hr k)).congr ?_
  evt [hf.cb 2, tick_ne hr] with hf ht
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have he : pd k (tick r • pd l f) y = tick r * pds [k, l] f y := by
    change pd k (fun z => tick r * pd l f z) y = _
    rw [pd_mul _ (differentiableAt_const _) ((hf.cAt y).pd l le_rfl).diff1, pd_const,
      zero_mul, zero_add]
    rfl
  rw [he]
  field_simp
  ring

theorem pair (hf : Note K x r f) (k l : Fin 4) : Note K x r ((tick r)^2 • pds [k, l] f) := by
  refine (((hf.err2 hr k l).tick_mul hr).add ((hf.osc_mul hr l).osc_mul hr k)).congr ?_
  evt [tick_ne hr] with ht
  rw [smul_sub, smul_smul, smul_smul, smul_smul, pow_two, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ ht, one_mul, sub_add_cancel]

variable {u : ℋ Field} {A : ℋ Equation}

theorem adj (hu : Note K x r u) (ha : Calm K x A) :
    Note K x r ((tick r)^2 • adjoint A u) := by
  refine pi fun j => ?_
  have h₂ := sum fun k => sum fun l => ((hu.coord j).mul (ha.top k l)).pair hr k l
  have h₁ := sum fun k => sum fun i =>
    (((hu.coord i).mul (ha.drift k i j)).step hr k).tick_mul hr
  have h₀ := sum fun i =>
    (((hu.coord i).mul (ha.mass i j)).tick_mul hr).tick_mul hr
  refine ((h₂.add h₁.neg).add h₀).congr (.all ?_)
  intro
  funext y
  conv_rhs =>
    change (tick r)^2 * adjoint A u y j
    rw [adjoint_apply]
  simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_apply, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  rfl

def symbol (A : Equation) (ξ y : X 4) : ℂ :=
  ∑ k, ∑ l, top A k l y * osc ξ k * osc ξ l

theorem fwd (hu : Note K x r u) (ha : Calm K x A) :
    Note K x r (fun y =>
      tick r • forward A u y - ((tick r)⁻¹ * symbol A r.p y) • u y) := by
  refine pi fun i => ?_
  have h₂ := sum fun k => sum fun l => ((hu.coord i).err2 hr k l).mul (ha.top k l)
  have h₁ := sum fun k => sum fun j =>
    ((hu.coord j).step hr k).mul (ha.drift k i j)
  have h₀ := sum fun j => ((hu.coord j).tick_mul hr).mul (ha.mass i j)
  refine ((h₂.add h₁).add h₀).congr ?_
  evt [hu.cb 2] with h
  funext y
  conv_rhs =>
    change tick r * forward A u y i - ((tick r)⁻¹ * symbol A r.p y) * part u i y
    rw [forward_apply (h.cAt y)]
  simp only [symbol, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_sub, mul_add, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  abel

end Note

/-! ## Crude estimates on waves with tame coefficients -/

section
variable {A : ℋ Equation} {y : ℋ (X 4)} {u : ℋ Field} {d : ℋ ℝ} {n : ℕ∞}

theorem smult {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R F]
    [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    {f : ℋ (X 4 → R)} {g : ℋ (X 4 → F)}
    (hf : K.g.Sym n f y 1 1) (hg : K.g.Sym n g y 1 d) :
    K.g.Sym n (fun z => f z • g z) y 1 d := by
  simpa only [one_mul] using hf.smul hg

theorem sym_forward (ha : K.g.Sym n A y 1 1) (hu : K.g.Sym (n+2) u y 1 d) :
    K.g.Sym n (forward A u) y 1 d := by
  have h (w : List (Fin 4)) (hw : w.length ≤ 2) : K.g.Sym n (pds w u) y 1 d := by
    have e : (w.map (1 : Fin 4 → ℝ)).prod = 1 := List.prod_map_one
    simpa only [e, mul_one] using hu.pds (l := n) w (by gcongr; exact_mod_cast hw)
  unfold forward
  simp only [Coeff.acc_slots]
  refine (h [0, 0] le_rfl).sub (.sum _ fun s _ => ?_)
  simpa only [one_mul] using ha.bilinear (h _ s.length_part) s.form
end

open Wedge

theorem snap_congr {u w : Field} {b : ℝ} (he : ∀ y, u =ᶠ[𝓝 (X.cons b y)] w) :
    Snap.fromPair (c := c) 0 u b = Snap.fromPair 0 w b := by
  refine Prod.ext rfl ?_
  funext y
  exact Prod.ext (he y).self_of_nhds (pd_congr _ (he y))

theorem snap_void {u : Field} {t : ℝ} (he : ∀ y, X.cons t y ∉ tsupport u) :
    Snap.fromPair (c := c) 0 u t = 0 := by
  rw [snap_congr (fun y => notMem_tsupport_iff_eventuallyEq.mp (he y)), snap_zero]

theorem axis_not (j : Job c) (t : ℝ) : j.D.axis t ∉ j.arena :=
  fun h => h.2 (X.tail_cons ..)

section
variable [c.Ready] (h : D.Valid v)
include h

theorem null_wave {a b : ℋ ℝ} (hab : Span j a b) (e : Ear D a b)
    {u : ℋ Field}
    (hf : Ev (∃ r, CBd (height c) (forward p.alignedEqn u) r))
    (hu : Ev (COn c.W u univ))
    (hs : Ev (∀ y ∈ tsupport u, y ∈ j.arena ∧ y 0 ∈ Ioo a b)) :
    Ev (e.L (forward p.alignedEqn u) = 0) := by
  have hm := stage_wave h work_working hab hf hu (.all (fun _ => rfl))
    (hs.mono fun hs t _ ht => axis_not j t (hs _ (closure_mono inter_subset_right ht)).1)
    (hs.mono fun hs => by
      rw [snap_void (fun _ hy => (hs _ hy).2.1.ne (X.cons_zero ..).symm)]
      exact .refl ..)
  evt [e.spec, hf, hm, hs] with he hf hm hs
  rw [snap_void (fun _ hy => (hs _ hy).2.2.ne (X.cons_zero ..))] at hm
  obtain ⟨r, hf⟩ := hf
  rw [(he _ _ hf).1, Shade.listen, hm.unique h.valid five_work (.zero h.valid), map_zero]

theorem clean_cv (hx : x ∈ clean j) {y : ℋ (X 4)} (hy : Cv y x) :
    CvJet ⊤ p.alignedEqn y j.base.alignedEqn x :=
  h.clean_aligned (hy.ev (mem_interior_iff_mem_nhds.mp hx.1)) hy
    (interior_subset hx.1).2 hx.2

theorem clean_calm (hx : x ∈ clean j) : Calm K x p.alignedEqn :=
  fun _ hy => (clean_cv h hx hy).sym.of_ordinary
end

/-! ## Characteristic set -/

open Note Pinned.Track

variable {ξ : X 4}

theorem symbol_cv {A : ℋ Equation} {A₀ : Equation} {y η : ℋ (X 4)} (hr : Cv η ξ)
    (ha : CvJet ⊤ A y A₀ x) :
    CvJet ⊤ (symbol A η) y (symbol A₀ ξ) x := by
  have he (k l) : CvJet ⊤ (top A k l) y (top A₀ k l) x := by
    obtain ⟨z, L, hh⟩ := top_form k l
    simp only [hh]
    exact (.const cv_const : CvJet _ (fun _ => z) _ (fun _ => z) _).add (ha.clm L)
  have ho (k) : CvJet ⊤ (fun _ => osc η k) y (fun _ => osc ξ k) x :=
    .const (hr.post (f := fun z => osc z k) ((continuous_const.mul
      (Complex.ofRealCLM.continuous.comp (continuous_apply k))).continuousAt))
  exact .sum _ fun k _ => .sum _ fun l _ => ((he k l).mul (ho k)).mul (ho l)

section
variable [c.Ready] (h : D.Valid v) (hx : x ∈ clean j) (hr : r.Aimed K x ξ)
  (hoff : symbol j.base.alignedEqn ξ x ≠ 0)
include h hx hr hoff

theorem parametrix {f : ℋ Field} (hf : Note K x r f) :
    ∃ w : ℋ Field, Note K x r w ∧
      Ev (∀ y, symbol p.alignedEqn r.p y • w y = f y) := by
  have hc {y : ℋ (X 4)} (hy : Cv y x) := symbol_cv hr.freq (clean_cv h hx hy)
  have hs : Calm K x (fun y => (symbol p.alignedEqn r.p y)⁻¹) :=
    fun _ hy => ((hc hy).smooth (contDiffAt_id.inv hoff)).sym.of_ordinary
  refine ⟨fun y => (symbol p.alignedEqn r.p y)⁻¹ • f y, hf.mul hs, ?_⟩
  have he : Ev (∀ y, f y ≠ 0 → symbol p.alignedEqn r.p y ≠ 0) :=
    Ev.forall_imp.mpr fun y hy =>
      (hc (hf.spot y (hy.mono fun h => subset_closure h))).val.ev (eventually_ne_nhds hoff)
  evt [he]
  intro y
  by_cases h : f y = 0
  · simp [h]
  exact smul_inv_smul₀ (he y h) _

variable {a b : ℝ} (ht : x 0 ∈ Ioo a b) (hb : b < a+j.root.L) (e : Ear D a b)
include ht hb

/-- Undoing the principal symbol improves the reading by one wavelength:
`f` becomes an application of the wave operator (zero reading) plus a
wavelength times another note. Thus the process can iterate with no
differentiability loss to worry about. -/
theorem iterate_off {f : ℋ Field} (hf : Note K x r f) :
    ∃ g : ℋ Field, Note K x r g ∧ Ev (‖e.L f‖ = r.b * ‖e.L g‖) := by
  obtain ⟨w, hw, he⟩ := parametrix h hx hr hoff hf
  let g : ℋ Field := fun y => tick r • forward p.alignedEqn w y -
    ((tick r)⁻¹ * symbol p.alignedEqn r.p y) • w y
  have hg : Note K x r g := fwd hr.toFast hw (clean_calm h hx)
  have he' : Ev (tick r • forward p.alignedEqn w = g + (tick r)⁻¹ • f) := by
    evt [he]
    funext y
    simp only [g, Pi.smul_apply, Pi.add_apply, mul_smul, he, sub_add_cancel]
  have hc : Ev (∃ r, CBd (height c) (forward p.alignedEqn w) r) := by
    evt [hf.cb (height c), hg.cb (height c), he', tick_ne hr.toFast] with hf hg he ht
    rw [← inv_smul_smul₀ ht (forward p.alignedEqn w), he]
    exact ⟨_, (hg.add (hf.const_smul (tick r)⁻¹)).const_smul (tick r)⁻¹⟩
  have hs : {y | y ∈ j.arena ∧ y 0 ∈ Ioo a b} ∈ 𝓝 x :=
    inter_mem (mem_interior_iff_mem_nhds.mp hx.1)
      ((continuous_apply (0 : Fin 4)).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht))
  have hz := null_wave h (fixed (ht.1.trans ht.2) hb) e hc
    ((hw.cb c.W).mono fun hw y _ => hw.cAt y)
    (hw.spot.subset hs)
  refine ⟨g, hg, ?_⟩
  evt [he', hz, tick_ne hr.toFast, hr.b] with he hz ht hb
  replace he := congrArg e.L he
  rw [map_smul, hz, smul_zero, map_add, map_smul] at he
  have hh := congrArg (tick r • ·) ((eq_neg_of_add_eq_zero_left he.symm))
  rw [smul_neg, smul_inv_smul₀ ht] at hh
  replace hh := congrArg norm hh
  rwa [norm_neg, norm_smul, tick, Complex.norm_real, Real.norm_of_nonneg hb.le, eq_comm] at hh

/-- Arbitrarily many powers against a fixed moderate loss (the cost
of evaluating an arbitrary note, given a fixed site and frequency data). -/
theorem elliptic_off {f : ℋ Field} (hf : Note K x r f) : K.Negl (e.L f) := by
  let M : ℋ ℝ := e.M * (2^(height c) * (1+‖freq r‖)^(height c) * K.val)
  have hm : K.Modt M := by
    unfold M freq
    dominance only [e.cost, hr.budget, hr.bounded]
  have hn (n : ℕ) : Ev (‖e.L f‖ ≤ r.b ^ n * M) := by
    induction n generalizing f with
    | zero =>
      simp only [pow_zero, one_mul]
      exact (e.spec.and (hf.cb _)).mono fun h => (h.1 _ _ h.2).2
    | succ n ih =>
      obtain ⟨g, hg, he⟩ := iterate_off h hx hr hoff ht hb e hf
      evt [he, ih hg, hr.b] with he ih hb
      rw [he, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hb.le
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := not_forall.mp hr.wave
  obtain ⟨hv', hz⟩ := Classical.not_imp.mp hv
  intro b
  obtain ⟨n, hn'⟩ := exists_nat_gt ((u-b)/(-v))
  replace hn' := (div_lt_iff₀ (neg_pos.mpr hv')).mp hn'
  dominance only [hn n, hr.b, hu, hv', hz, hn']
end

theorem symbolic (A : Equation) (ξ y : X 4) :
    symbol A ξ y = -(((A y).p.ell.bil ξ ξ : ℝ) : ℂ) := by
  simp only [symbol, osc, top, Mat.bil, Complex.ofReal_sum, Complex.ofReal_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  linear_combination
    ((((A y).p.ell k l : ℝ) : ℂ) * ξ k * ξ l) * Complex.I_sq

theorem characteristic [c.Ready] (h : D.Valid v) (hx : x ∈ clean j) (hw : D.WF x ξ) :
    ∃ (σ : ℝ) (z : Ray.Phase 3), σ ≠ 0 ∧ z.2 ≠ 0 ∧
      finger j.G σ (x 0) z = (x, ξ) := by
  obtain ⟨hx', hne, a, b, r, ha, hb, hL, hr, hn⟩ := hw
  obtain ⟨e⟩ := ear h (fixed (ha.trans hb) hL)
  have hs : symbol j.base.alignedEqn ξ x = 0 := by
    by_contra hoff
    exact hn ((elliptic_off h hx hr hoff ⟨ha, hb⟩ hL e (force_note hr)).congr
      (e.eq (force_cm hr.toFast _)))
  have hpr : (j.base.alignedEqn x).p = wpOf (j.G x) := by
    have he := h.house.solves.aligned_prin (x := x) hx'.1
    rw [← Play.tensor_pull] at he
    exact he
  have ht : Temporal (j.G x) := (h.temporal (h.inside hx'.1)).eventually_temporal.self_of_nhds
  rw [symbolic, hpr, ht.ell_wpOf, Mat.smul_bil, smul_eq_mul, neg_eq_zero,
    Complex.ofReal_eq_zero, mul_eq_zero] at hs
  obtain ⟨z, hz, σ, hσ, rfl⟩ :=
    Ray.exists_cov_null ht hne (hs.resolve_left (inv_ne_zero ht.inv_zero_neg.ne))
  exact ⟨σ, (x.tail, z), hσ, hz, by simp [finger, Ray.event]⟩

/-! ## Wave front projected to activity -/

theorem cv_mid {m a b : ℋ ℝ} {t : ℝ} (ha : Cv a t) (hb : Cv b t)
    (hm : Ev (m ∈ Icc a b)) : Cv m t :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb (hm.mono And.left) (hm.mono And.right)

theorem Spot.narrow {f : ℋ Field} (hf : Spot x f) {l r : ℝ} (ht : x 0 ∈ Ioo l r) :
    ∃ a b : ℋ ℝ, Cv a (x 0) ∧ Cv b (x 0) ∧ Ev (l < a ∧ a < b ∧ b < r) ∧
      Ev (∀ y, f y ≠ 0 → y 0 ∈ Ioo a b) := by
  have hw : ∀ᶠ z in 𝓝[<] (x 0) ×ˢ 𝓝[>] (x 0), x 0 ∈ Ioo z.1 z.2 :=
    eventually_mem_nhdsWithin.prod_mk eventually_mem_nhdsWithin
  obtain ⟨z, hz, he⟩ := Spillover.extract _
    (fun z : ℝ × ℝ => ∀ y, f y ≠ 0 → y 0 ∈ Ioo z.1 z.2)
    (hw.mono fun _ h => hf.times h).frequently
  obtain ⟨ha, h₁⟩ := tendsto_nhdsWithin_iff.mp hz.fst
  obtain ⟨hb, h₂⟩ := tendsto_nhdsWithin_iff.mp hz.snd
  refine ⟨_, _, ha, hb, ?_, he⟩
  filter_upwards [ha.eventually (lt_mem_nhds ht.1), hb.eventually (gt_mem_nhds ht.2), h₁, h₂]
    with i hl hr hl' hr'
  exact ⟨hl, lt_trans hl' hr', hr⟩

section
variable [c.Ready] (h : D.Valid v)
include h

theorem solver (a b : ℋ ℝ) {f : ℋ Field} (hf : Tail.CMod K (4*c.W) f) :
    Ev (∃ u : Field, COn c.W u univ ∧
      EqOn (forward p.alignedEqn u) f (j.base.slab (Icc a b)) ∧
      Snap.Agree (j.base.slice a) (Snap.fromPair (c := c) 0 u a) 0) := by
  obtain ⟨_, -, hf⟩ := hf
  evt [h.host, h.stage, hf] with hp hs hf
  rw [← hs]
  have hd := hp.stage.compact_slab (isCompact_Icc (a := a) (b := b))
  have hd' {x} (hx : x ∈ p.D) : ‖x.tail‖ ≤ 1 := (norm_le_len _).trans (hp.stage.small hx)
  have hw := c.wave_sizes.1
  obtain ⟨u, hu, he, hz⟩ := cauchy (n := 4*c.W) (by omega) hd
    (fun _ hx => hd' hx.1)
    (fun _ hx => hp.solves.alignedEqn_reg hp.stage hp.settings _ hx.1)
    (fun _ hx => hp.solves.alignedEqn_good hp.stage hp.settings hx.1)
    (fun _ _ => hf.cAt _) (v := 0) (fun _ _ => contDiffAt_const) a
  refine ⟨u, fun _ _ => (hu _ trivial).lower (by norm_cast; omega),
    fun x hx => by rw [forward, he _ hx, add_sub_cancel_left], rfl, fun y hy => ?_⟩
  exact hz y (by simpa using hd' (x := X.cons a y) hy)

/-- No growth of the visible spatial support over this infinitesimal
slab: the given causality hypothesis produces a limiting point of origin in
the source's support, and speed control equates it with the point of observation. -/
theorem short_support {a b : ℋ ℝ} (ha : Cv a (x 0)) (hb : Cv b (x 0)) (hab : Span j a b)
    {u f : ℋ Field} (hf : Spot x f)
    (hu : Ev (COn c.W u univ))
    (he : Ev (EqOn (forward p.alignedEqn u) f (j.base.slab (Icc a b))))
    (hz : Ev (Snap.Agree (j.base.slice a) (Snap.fromPair (c := c) 0 u a) 0))
    (y : ℋ (X 4)) (hy : Ev (y ∈ j.base.slab (Icc a b)))
    (hn : Ev ((u y, pd 0 u y) ≠ 0)) :
    Cv y x := by
  have ht : Cv (y 0) (x 0) := cv_mid ha hb (hy.mono fun h => h.2)
  obtain ⟨l, r, hl, hr⟩ := around h.positive (x 0)
  have hyy : Ev (y ∈ j.base.slab (Icc l r)) :=
    (hy.and (ht.ev (Icc_mem_nhds hl.1 hl.2))).mono fun h => ⟨h.1.1, h.2⟩
  obtain ⟨z, -, hz'⟩ := exists_cv_mem (h.valid.compact_slab isCompact_Icc) hyy
  obtain ⟨p, q, hpq, hq, hq', hqn⟩ := h.origin ha.dom hb.dom (hab.ab.mono And.left)
    (hu.mono fun hu _ _ => (hu _ trivial).lower c.two_W) he hy hz' hn
  rcases hqn with hqn | hqn
  · exfalso
    apply Ev.const_iff.mp
    evt [hqn, hz, hq']
    have he : X.cons a q.tail = q := by rw [← hqn.1, X.cons_tail]
    have hm : q.tail ∈ j.base.slice a := by
      change X.cons a q.tail ∈ j.base.D
      rw [he]
      exact hq'.1
    have hh : (u (X.cons a q.tail), pd 0 u (X.cons a q.tail)) = 0 := hz.2 hm
    rw [he] at hh
    exact hqn.2 hh
  · have he := tendsto_nhds_unique hq (hf q (hqn.mono fun h => subset_closure h))
    subst p
    obtain ⟨C, -, hC⟩ := h.speed
    have hd := hC _ _ hpq
    have he := tendsto_nhds_unique (tendsto_pi_nhds.mp hz' 0) ht
    rw [he, sub_self, mul_zero, dist_le_zero] at hd
    exact hd ▸ hz'

theorem active (hw : D.WF x ξ) : D.Active x := by
  obtain ⟨hx, -, l, r, w, hl, hr, hL, hw, hn⟩ := hw
  obtain ⟨a, b, ha, hb, hab, hs⟩ := (force_spot hw).narrow ⟨hl, hr⟩
  have hsp := fixed (hl.trans hr) hL
  rw [negl_iff (nest h hsp (force_cm hw.toFast _) hab hs)] at hn
  have hab' : Span j a b := hsp.mono (hab.mono fun h => ⟨h.1.le, h.2.1, h.2.2.le⟩)
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp (solver h a b (force_cm hw.toFast _))
  obtain ⟨hu, hu'⟩ := Ev.and_iff.mp hu
  obtain ⟨he, hz⟩ := Ev.and_iff.mp hu'
  have hm := short_support h ha hb hab' (force_spot hw) hu he hz
  have haxis : Ev (∀ t ∈ Icc a b, j.D.axis t ∉
      closure (j.base.slab (Icc a b) ∩ Function.support u)) := by
    have ho : IsOpen j.D.punct := isOpen_ne_fun X.continuous_tail continuous_const
    obtain ⟨U, hU, hUc, hUs⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx.2)
    have hh : Ev (j.base.slab (Icc a b) ∩ Function.support u ⊆ U) :=
      Ev.forall_imp.mpr fun y hy =>
        (hm y (hy.mono fun h => h.1)
          (hy.mono fun h he => h.2 (congrArg Prod.fst he))).ev hU
    exact hh.mono fun hh _ _ h => hUs (closure_minimal hh hUc h) (X.tail_cons ..)
  have hf := force_cm hw.toFast (workHi c + 500)
  have hy := h.prop workHi_working hf Test.zero hab'.short
  obtain ⟨_, -, hf⟩ := hf
  have hy' := stage_wave h workHi_working hab' (hf.mono fun h => ⟨_, h⟩) hu he haxis hz
  refine ⟨hx, b, _, hb, hy, hy'.mono (fun h => h.agree.1.symm), ?_, hn⟩
  intro z hz
  have hs' : Ev (X.cons b z ∈ j.base.slab (Icc a b)) := by
    evt [hz, hab]
    exact ⟨hz.1, by rw [X.cons_zero]; exact right_mem_Icc.mpr hab.2.1.le⟩
  have hn' : Ev ((u (X.cons b z), pd 0 u (X.cons b z)) ≠ 0) :=
    (hz.and hy').mono fun h he => h.1.2 ((h.2.agree.2 h.1.1).symm.trans he)
  simpa only [X.tail_cons] using (hm _ hs' hn').xtail
end

/-! ## Recreating short waves by commutators -/

/-- Slow cutoff switching on over a short interval. -/
structure Rise (K : Scale) (a b : ℋ ℝ) (g : ℋ Cut) : Prop where
  early : Ev (∀ y, y 0 ≤ a → g =ᶠ[𝓝 y] 0)
  late : Ev (∀ y, b ≤ y 0 → g =ᶠ[𝓝 y] 1)
  slow : Slow K g

open Real

theorem rise (K : Scale) {b : ℋ ℝ} {t : ℝ} (hb : Cv b t) :
    ∃ (a : ℋ ℝ) (g : ℋ Cut), Cv a t ∧ Ev (a < b) ∧ Rise K a b g := by
  let N : ℋ ℝ := log K.val
  let f : ℋ Cut := fun y => N * y 0 + (2 - N*b)
  have hc : ∀ [Cur], Continuous f := by intro; unfold f; fun_prop
  have hn : Ev (0 < N) := K.log_tendsto.eventually (eventually_gt_atTop _)
  have hn' : Cv (3 / N) 0 := tendsto_const_nhds.div_atTop K.log_tendsto
  refine ⟨b - 3 / N, smoothTransition ∘ f, by simpa using hb.sub hn',
    hn.mono (fun hn => sub_lt_self _ (by positivity)), ?_, ?_, ?_⟩
  · evt [hn]
    intro y hy
    have hz : N * (3 / N) = 3 := by field_simp
    have h : f y < 0 := by unfold f; nlinarith only [hn, hy, hz]
    exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ hz => smoothTransition.zero_of_nonpos hz.le
  · evt [hn]
    intro y hy
    have h : 1 < f y := by unfold f; nlinarith only [hn, hy]
    exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono
      fun _ hz => smoothTransition.one_of_one_le hz.le
  · intro y
    have h : K.g.Drift ⊤ (fun z => N * z 0) y 1 1 :=
      Drift.of_linear (N • (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ)) fun i => by
        change K.g.Dom (N * axis (X 4) i 0) (1*1)
        unfold N
        dominance only [K.log_mag]
    exact (h.add (.const _)).smoothTransition

section

def comm (A : Equation) (g : Cut) (w : Field) : Field :=
  forward A (g • w) - g • forward A w

variable {A : Equation} {g : Cut} {w : Field}

theorem fwd_supp (A : Equation) (u : Field) : tsupport (forward A u) ⊆ tsupport u :=
  closure_minimal (fun _ hy => by_contra fun hn =>
    hy (forward_local (notMem_tsupport_iff_eventuallyEq.mp hn))) (isClosed_tsupport _)

theorem cut_supp (g : Cut) (u : Field) : tsupport (g • u) ⊆ tsupport g ∩ tsupport u :=
  fun _ h => ⟨tsupport_smul_subset_left g u h, tsupport_smul_subset_right g u h⟩

theorem cut_done (he : g =ᶠ[𝓝 x] 1) : g • w =ᶠ[𝓝 x] w :=
  he.mono fun _ h => show g _ • w _ = _ from by rw [h, Pi.one_apply, one_smul]

theorem comm_done (he : g =ᶠ[𝓝 x] 1) : comm A g w x = 0 := by
  change forward A (g • w) x - g x • _ = _
  rw [forward_congr (cut_done he), he.self_of_nhds, Pi.one_apply, one_smul, sub_self]

theorem comm_supp (hx : x ∈ tsupport (comm A g w)) :
    x ∈ tsupport g ∧ x ∈ tsupport w ∧ ¬ g =ᶠ[𝓝 x] 1 := by
  have h : x ∈ tsupport g ∩ tsupport w := by
    rcases tsupport_sub (forward A (g • w)) (g • forward A w) hx with h | h
    · exact cut_supp g w (fwd_supp _ _ h)
    · obtain ⟨a, b⟩ := cut_supp _ _ h
      exact ⟨a, fwd_supp _ _ b⟩
  exact ⟨h.1, h.2, fun he => notMem_tsupport_iff_eventuallyEq.mpr
    (he.eventuallyEq_nhds.mono fun _ e => comm_done e) hx⟩
end

theorem sym_comm {A : ℋ Equation} {w : ℋ Field} {g : ℋ Cut} {d : ℋ ℝ} {y : ℋ (X 4)} {n : ℕ∞}
    (ha : K.g.Sym n A y 1 1) (hg : Slow K g) (hw : K.g.Sym (n+2) w y 1 d) :
    K.g.Sym n (comm A g w) y 1 d :=
  (sym_forward ha (smult ((hg y).lower le_top) hw)).sub
    (smult ((hg y).lower le_top) (sym_forward ha hw))

/-- The localized data can be mirrored by a regular field,
solving the homogeneous equation just at times near the terminal time. -/
structure Copy (D : Shade j K p) (t : ℝ) (b : ℋ ℝ) (z : ℋ (Aug.State c))
    (T : Set (X 4)) (w : ℋ Field) : Prop where
  site : T ⊆ clean j
  away : Ev (tsupport w ⊆ j.arena)
  solves {y : ℋ (X 4)} : Cv (y 0) t → Ev (forward p.alignedEqn w y = 0)
  near {y : ℋ (X 4)} : Cv (y 0) t → Ev (y ∈ tsupport w) → ∃ x ∈ T, Cv y x
  agree : Ev (Snap.Agree (j.base.slice b) (.fromPair 0 w b) z.decode)
  cm : Tail.CMod K (bar c + 2) w

def AllTest (K : Scale) (z : ℋ (Aug.State c)) : Prop :=
  ∀ n, Ev (z.Has n) ∧ K.g.Dom (z.norm n) 1

section
open scoped Source.Config
variable [c.Ready] (h : D.Valid v)
include h
variable {t : ℝ} {b : ℋ ℝ} {z : ℋ (Aug.State c)} {T : Set (X 4)} {w : ℋ Field}

/-- With a rising cutoff the commutator regenerates exactly
the final data of the mirrored homogeneous wave. -/
theorem Copy.listen (hb : Cv b t) (hz : Test K (workHi c) z)
    (hc : Copy D t b z T w) {a : ℋ ℝ} (ha : Cv a t) (sp : Span j a b)
    {g : ℋ Cut} (hg : Rise K a b g)
    (hf : Tail.CMod K (height c) (comm p.alignedEqn g w)) :
    Ev (D.listen a b (comm p.alignedEqn g w) = D.ℓ b z) := by
  let u : ℋ Field := g • w
  have hu : Ev (COn c.W u univ) := by
    have hW : c.W ≤ bar c + 2 := by budget c [] [bar]
    obtain ⟨_, -, hh⟩ := cm_smul (hg.slow.cm _) (cm_lower hc.cm hW)
    exact hh.mono fun h _ _ => h.cAt _
  have he : Ev (EqOn (forward p.alignedEqn u) (comm p.alignedEqn g w)
      (j.base.slab (Icc a b))) := by
    refine Ev.forall_imp.mpr fun y hy => ?_
    evt [hc.solves (cv_mid ha hb (hy.mono fun h => h.2))] with hh
    change forward p.alignedEqn u y = forward p.alignedEqn u y - g y • forward p.alignedEqn w y
    rw [hh, smul_zero, sub_zero]
  have haxis : Ev (∀ t ∈ Icc a b, j.D.axis t ∉
      closure (j.base.slab (Icc a b) ∩ Function.support u)) :=
    hc.away.mono fun hw _ _ ht => axis_not j _
      (hw (tsupport_smul_subset_right g w (closure_mono inter_subset_right ht)))
  have ha0 : Ev (Snap.Agree (j.base.slice a) (Snap.fromPair (c := c) 0 u a) 0) := by
    evt [hg.early] with he
    rw [snap_void (fun y hy => notMem_tsupport_iff_eventuallyEq.mpr
      (he _ (X.cons_zero ..).le) ((cut_supp g w hy).1))]
    exact .refl ..
  have hy := stage_wave h work_working sp (cm_exists hf) hu he haxis ha0
  evt [hg.late, hc.agree, h.agree, hy, (hz.lower work_working.2).has] with hh hc h hy hz
  rw [snap_congr (fun _ => cut_done (hh _ (X.cons_zero ..).ge))] at hy
  exact h _ _ _ hy.has hz (hy.agree.symm.trans hc)

/-- The recreated forcing, with Fourier extraction. -/
theorem recreate (hb : Cv b t) (hz : Test K (workHi c) z)
    (hc : Copy D t b z T w) (hn : ¬ K.Negl (D.ℓ b z)) :
    ¬ Slow K w ∧ ∃ x ∈ T, ∃ ξ, D.WF x ξ := by
  obtain ⟨a, g, ha, hab, hg⟩ := rise K hb
  obtain ⟨l, r, ht, hL⟩ := around h.positive t
  have ht' : Ev (l < a ∧ a < b ∧ b < r) :=
    (ha.ev (lt_mem_nhds ht.1)).and (hab.and (hb.ev (gt_mem_nhds ht.2)))
  have sp := fixed (ht.1.trans ht.2) hL
  have sp' := sp.mono (ht'.mono fun h => ⟨h.1.le, h.2.1, h.2.2.le⟩)
  let f : ℋ Field := comm p.alignedEqn g w
  have htf : Ev (∀ y ∈ tsupport f, y 0 ∈ Ioo a b) := by
    evt [hg.early, hg.late] with h₁ h₂
    intro y hy
    obtain ⟨hy, -, hn⟩ := comm_supp hy
    exact ⟨not_le.mp fun h => notMem_tsupport_iff_eventuallyEq.mpr (h₁ _ h) hy,
      not_le.mp fun h => hn (h₂ _ h)⟩
  have horig {y : ℋ (X 4)} (hy : Ev (y ∈ tsupport f)) : Cv (y 0) t ∧ ∃ x ∈ T, Cv y x :=
    let hh := cv_mid ha hb ((htf.and hy).mono fun h => Ioo_subset_Icc_self (h.1 _ h.2))
    ⟨hh, hc.near hh (hy.mono fun h => (comm_supp h).2.1)⟩
  have hsym {n : ℕ∞} {d : ℋ ℝ} (hw : ∀ y : ℋ (X 4), K.g.Sym (n+2) w y 1 d)
      (y : ℋ (X 4)) : K.g.Sym n f y 1 d := by
    refine Gauge.Sym.of_tsupport fun hy => ?_
    obtain ⟨x, hx, hxy⟩ := (horig hy).2
    exact sym_comm ((clean_calm h (hc.site hx) y hxy).lower le_top) hg.slow (hw y)
  have hf : Tail.CMod K (bar c) f := by
    obtain ⟨d, hd, hw⟩ := hc.cm
    refine ⟨_, by dominance only [hd], cb_sym (hsym (d := d) ?_) (hw.mono fun h => h.nonneg)⟩
    simpa only [Nat.cast_add, Nat.cast_ofNat] using Sym.of_cb (G := K.g) hw
  have hf' := cm_lower hf ((Nat.le_add_right ..).trans height_bar)
  have hn' : ¬ K.Negl (D.listen l r f) := by
    rw [negl_iff (nest h sp hf' ht' (htf.mono fun h y hy => h y (subset_closure hy)))]
    exact fun hh => hn (hh.congr (hc.listen h hb hz ha sp' hg hf'))
  obtain ⟨hfast, y, x, ξ, hy, hxy, hw, -⟩ := extract_strong h cv_const cv_const sp hf
    (fun y hy => by
      obtain ⟨hty, x, hx, hxy⟩ := horig (hy.mono fun h => subset_closure h)
      have ht' := tendsto_nhds_unique (tendsto_pi_nhds.mp hxy 0) hty
      exact ⟨x, interior_subset (hc.site hx).1, hxy, by rwa [ht']⟩)
    hn'
  obtain ⟨x', hx, hx'⟩ := (horig (hy.mono fun h => subset_closure h)).2
  cases tendsto_nhds_unique hxy hx'
  exact ⟨fun hs => hfast (hsym (fun z => (hs z).lower le_top)), x, hx, ξ, hw⟩

end

section Mirror

theorem support_lift {w : ℋ Field} {y : ℋ (X 4)} (hy : Cv y x)
    (hs : Ev (y ∈ tsupport w)) :
    ∃ z : ℋ (X 4), Cv z x ∧ Ev (w z ≠ 0) := by
  by_contra! h
  have he := Spillover.germ (p := fun z => w z = 0)
    (fun z hz => by_contra fun hz' => h z hz (Ev.not_iff.mpr hz')) hy
  exact Ev.not_iff.mp (he.mono fun h => notMem_tsupport_iff_eventuallyEq.mpr h) hs

theorem test_slow {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι] [Fintype ι]
    {g : E → F} {S : Set E} (hg : Weak.Test S g) : Slow K g := by
  refine slow_of_cb fun n => ?_
  obtain ⟨r, hr⟩ := hg.cBd n
  exact ⟨r, by dominance, .all hr⟩

variable {t : ℝ} {b : ℋ ℝ} {z : ℋ (Aug.State c)}
  {A : ℋ Equation} {B : Equation}

theorem relayized {n : ℕ} (hm : Mirror A B) (hn : 10 ≤ n) (hz : Ev (z.Has n)) :
    Ev (Relay n A b z.wave) :=
  ((hm.closed n).and hz).mono fun h => h.1.relay hn (Aug.State.has_wave h.2)

theorem flight_sym (hb : Cv b t) {y : ℋ (X 4)} (hy : Cv y x) {k n : ℕ}
    (hn : 10 ≤ n) (hk : k + 3 ≤ n)
    (hm : Mirror A B) (hz : Ev (z.Has n)) :
    K.g.Sym k (flight A b z.wave) y 1 (z.norm n) := by
  obtain ⟨I, hIc, hI⟩ := exists_compact_superset ((finite_singleton (x 0)).insert t).isCompact
  have hb' : Ev (b ∈ I) := hb.ev (mem_interior_iff_mem_nhds.mp (hI (Or.inl rfl)))
  have hy' : Ev (y 0 ∈ I) :=
    Cv.ev (tendsto_pi_nhds.mp hy 0) (mem_interior_iff_mem_nhds.mp (hI (Or.inr rfl)))
  have hr := relayized (b := b) hm hn hz
  obtain ⟨C, hC, hf⟩ := hm.fare hn hIc
  obtain ⟨C', hC'⟩ := Aug.State.slot_wave_le c n
  refine Sym.along_mk (.of_ev (hr.mono fun hr => (hr.reg y trivial).lower
    (by norm_cast; omega))) fun w hw => ?_
  have he : Ev (‖pds w (flight A b z.wave) y‖ ≤ C * (C' * z.norm n)) := by
    evt [hb', hy', hf, hz]
    exact (hf.bound (Aug.State.has_wave hz) hb' hy' (by norm_cast at hw; omega)).trans
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
        (norm_nonneg _)).trans (hC' _ hz).1) hC.le)
  dominance only [he]

/-- Localization of the data *on the slice*. -/
def Hits (j : Job c) (b : ℋ ℝ) (z : ℋ (Aug.State c)) (T : Set (X 4)) : Prop :=
  ∀ y : ℋ (X 3), Ev (y ∈ j.base.slice b ∧ z.decode.pair y ≠ 0) →
    ∃ x ∈ T, Cv (X.cons b y) x

variable {T : Set (X 4)}

theorem back_hit (hx : x ∈ clean j) (hb : Cv b (x 0))
    (hm : Mirror A B) (hz : Test K (workHi c) z)
    (hh : Hits j b z T)
    {y : ℋ (X 4)} (hy : Cv y x) (hs : Ev (y ∈ tsupport (flight A b z.wave))) :
    x ∈ T := by
  obtain ⟨y, hy, hny⟩ := support_lift hy hs
  have ht : Cv (y 0) (x 0) := tendsto_pi_nhds.mp hy 0
  have hr := hz.lower (show 10 ≤ workHi c from by unfold workHi; omega)
  have hv := relayized (b := b) hm le_rfl hr.has
  obtain ⟨I, hIc, hI⟩ := exists_compact_mem_nhds (x 0)
  obtain ⟨C, -, hR⟩ := hm.range hIc
  have he : Ev (∃ q, dist y.tail q ≤ C * |y 0 - b| ∧ z.decode.pair q ≠ 0) := by
    evt [hR, hv, hny, hr.has, ht.ev hI, hb.ev hI] with hR hv hny hz ht hb
    have hn : (relay A b (y 0) z.wave).value y.tail ≠ 0 := by
      rw [hv.value, X.cons_tail]
      exact fun h => hny (congrArg Prod.fst h)
    obtain ⟨q, hq, hqn⟩ := hR (Aug.State.has_wave hz) hb ht hn
    exact ⟨q, by rwa [dist_comm, dist_eq_norm], hqn⟩
  obtain ⟨q, hq⟩ := Ev.exists_iff.mp he
  have hd : Cv (dist y.tail q) 0 :=
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (hq.mono fun h => h.1)
      (by simpa using ((ht.sub hb).abs.const_mul C))
  have hc : Cv q x.tail := hy.xtail.congr_dist hd
  have hc' : Cv (X.cons b q) x := by
    simpa using hb.xcons hc
  have hmem := hc'.ev (mem_interior_iff_mem_nhds.mp hx.1)
  obtain ⟨x', hx', hc''⟩ := hh q ((hmem.and hq).mono fun h => ⟨h.1.1, h.2.2⟩)
  exact tendsto_nhds_unique hc'' hc' ▸ hx'

variable [c.Ready] (h : D.Valid v)
include h

/-- Producing a copy. Use the mirror for the homogeneous solution `u`,
then cut it to `w` in a compact neighborhood in the clean region. Near final
time the transition doesn't matter: wherever `u` can be seen in the compact
region we are already near `T` (`back_hit`, finite speed), so `w = u` locally.
Agreement of data: on the site, by this equality; off, by vanishing of both. -/
theorem copy (ht : IsCompact T) (htc : T ⊆ clean j)
    (hb : Cv b t) (hz : Test K (workHi c) z) (hz0 : Ev (z.slots = 0))
    (hh : Hits j b z T) :
    ∃ w, Copy D t b z T w ∧ (AllTest K z → Slow K w) := by
  obtain ⟨S, hS, hTS, hSc⟩ := exists_compact_between ht h.clean_open htc
  obtain ⟨χ, hχ, h1⟩ := Weak.exists_test_one ht hTS
  obtain ⟨A, B, hm, he, -⟩ := h.mirror_aligned hS hSc
  let u : ℋ Field := flight A b z.wave
  let w : ℋ Field := χ • u
  have hwχ : Ev (tsupport w ⊆ S) :=
    .all fun h => hχ.supp (tsupport_smul_subset_left χ u h)
  have hv := relayized (b := b) hm (by unfold workHi; omega) hz.has
  have hnear {y : ℋ (X 4)} (ht : Cv (y 0) t) (hs : Ev (y ∈ tsupport w)) :
      ∃ x ∈ T, Cv y x := by
    obtain ⟨x, hx, hxy⟩ := exists_cv_mem hS ((hwχ.and hs).mono fun h => h.1 h.2)
    cases tendsto_nhds_unique ht (tendsto_pi_nhds.mp hxy 0)
    exact ⟨x, back_hit (hSc hx) hb hm hz hh hxy (hs.mono fun h => (cut_supp χ u h).2), hxy⟩
  have hg {y : ℋ (X 4)} (hy : ∃ x ∈ T, Cv y x) :
      Ev (w =ᶠ[𝓝 y] u) := by
    obtain ⟨x, hx, hxy⟩ := hy
    evt [hxy.ev ((h1 x hx).eventually_nhds)] with he
    exact cut_done he
  have hw {k n : ℕ} (hn : 10 ≤ n) (hk : k+3 ≤ n) (hz : Ev (z.Has n))
      (y : ℋ (X 4)) : K.g.Sym k w y 1 (z.norm n) := by
    refine Gauge.Sym.of_tsupport fun hs => ?_
    obtain ⟨x, -, hxy⟩ := exists_cv_mem hS ((hwχ.and hs).mono fun h => h.1 h.2)
    exact smult ((test_slow hχ y).lower le_top) (flight_sym hb hxy hn hk hm hz)
  have hwa : Ev (tsupport w ⊆ j.arena) :=
    hwχ.mono fun hw _ hy => interior_subset (hSc (hw hy)).1
  refine ⟨w, ⟨htc, hwa, ?_, hnear, ?_, ?_⟩, ?_⟩
  · intro y ht
    by_cases hs : Ev (y ∈ tsupport w)
    · evt [hs, hwχ, he, hg (hnear ht hs), hv] with hs hwχ he hg hv
      rw [forward_congr hg, forward, ← he (hwχ hs)]
      exact sub_eq_zero.mpr (hv.wave y)
    · evt [Ev.not_iff.mpr hs] with hs
      rw [forward_local (notMem_tsupport_iff_eventuallyEq.mp hs)]
  · refine (hz0.mono fun h => h.symm).and ?_
    refine Ev.forall_imp.mpr fun y hy => ?_
    by_cases hx : ∃ x ∈ T, Cv (X.cons b y) x
    · evt [hv, hg hx] with hv hg
      have he := hv.value b y
      rw [hv.self] at he
      exact (Prod.ext hg.self_of_nhds (pd_congr _ hg)).trans he.symm
    · have h₁ : Ev (X.cons b y ∉ tsupport w) :=
        Ev.not_iff.mpr fun h => hx (hnear (by simpa) h)
      have h₂ : Ev (z.decode.pair y = 0) :=
        by_contra fun h => hx (hh y (hy.and (Ev.not_iff.mpr h)))
      evt [h₁, h₂]
      rw [h₂]
      have he := notMem_tsupport_iff_eventuallyEq.mp h₁
      exact Prod.ext he.self_of_nhds ((pd_congr _ he).trans (pd_const ..))
  · refine ⟨_, by dominance only [hz.norm],
      cb_sym (hw (by unfold workHi; omega) (by unfold workHi bar; omega) hz.has)
        (.all ((Aug.level c).norm_nonneg _ _))⟩
  · intro hall y
    refine Sym.of_fin fun k _ => ?_
    obtain ⟨hz, hn⟩ := hall (k+10)
    exact (hw (by omega) (by omega) hz y).mono hn

theorem front (hx : x ∈ clean j) (ha : D.Active x) : ∃ ξ, D.WF x ξ := by
  obtain ⟨-, b, z, hb, hz, hz0, hs, hn⟩ := ha
  have hh : Hits j b z {x} := by
    intro y hy
    exact ⟨x, rfl, by simpa using hb.xcons (hs y hy)⟩
  obtain ⟨w, hw, -⟩ := copy h isCompact_singleton (singleton_subset_iff.mpr hx) hb hz hz0 hh
  obtain ⟨-, y, hy, hw⟩ := recreate h hb hz hw hn
  cases mem_singleton_iff.mp hy
  exact hw

theorem smooth_at_zero {y : X 3} (hy : X.cons 0 y ∈ clean j) :
    ∃ U ∈ 𝓝 y, ∀ x : Aug.State c, (∀ k, x.Has k) → x.slots = 0 →
      (∀ z ∈ j.base.slice 0, z ∉ U → x.decode.pair z = 0) →
      K.Negl (D.ℓ 0 x) := by
  obtain ⟨T, hT, hyt, htc⟩ :=
    exists_compact_between isCompact_singleton h.clean_open (singleton_subset_iff.mpr hy)
  let U := X.cons (0 : ℝ) ⁻¹' T
  refine ⟨U, (continuous_const.xcons continuous_id).continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (hyt rfl)), ?_⟩
  intro z hz hz0 hs
  have ht : Test K (workHi c) z := ⟨.all (hz _), by dominance⟩
  have hh : Hits j 0 z T := fun q hq => exists_cv_mem hT (hq.mono fun hq =>
    show q ∈ U from by_contra fun h => hq.2 (hs q hq.1 h))
  obtain ⟨w, hw, hslow⟩ := copy h hT htc cv_const ht (.all hz0) hh
  exact by_contra fun hn => (recreate h cv_const ht hw hn).1
    (hslow (fun _ => ⟨.all (hz _), by dominance⟩))

end Mirror

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mic
