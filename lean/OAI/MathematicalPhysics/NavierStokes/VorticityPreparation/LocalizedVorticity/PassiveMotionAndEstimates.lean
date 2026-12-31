module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PathBasic
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.Analysis.VectorCalculus.Complex
import OAI.Analysis.Fourier.RectangularTorus.Integral

/-! # Passive motion and estimates for emissions

Tools for working with passive vorticity (evolving in a fixed velocity),
and for combining the contributions of many packets to the velocity.
`smooth` means in space here; velocities may have jumps in time.
We use the passive motion both inside activated arrays and in
justifying changes to the vorticity (such as paying for cuts).

* `Advects`: smooth periodic solenoidal transport-diffusion.
* `Transport.Course`, `Ride`: setting and evolution from initial data;
  existence, uniqueness and linearity.
* `RunPrefix`: superposition of probes on an interval of successful evolution.
* `Through`: weak bounds on vorticity, including through limits.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity
open Chamber (ViscousTheory)
open scoped FastVector FastVorticity

/-! ## Passive motion -/

namespace Advects

variable {L : ℝ} {ν : ℝ → ℂ} {v v' w w' : ℝ → VF} {I : Set ℝ} {a b : ℝ}

theorem replace (h : Advects L ν v w (Icc a b)) (hv : EqOn v' v (Ico a b)) :
    Advects L ν v' w (Icc a b) :=
  h.congr_Ico (fun _ _ => rfl) hv (fun _ _ => rfl)

theorem zero : Advects L ν v 0 I :=
  ⟨CxPer.zero, fun _ _ => Sol.zero.div, VorticityEquation.zero⟩

theorem add (h : Advects L ν v w I) (h' : Advects L ν v w' I) : Advects L ν v (w + w') I :=
  ⟨h.reg.add h'.reg, fun _ ht => ((h.slice ht).add (h'.slice ht)).div,
    h.pde.add_hom h'.pde h.smooth₂ h'.smooth₂⟩

theorem sub (h : Advects L ν v w I) (h' : Advects L ν v w' I) : Advects L ν v (w - w') I :=
  ⟨h.reg.sub h'.reg, fun _ ht => ((h.slice ht).sub (h'.slice ht)).div,
    h.pde.sub_hom h'.pde h.smooth₂ h'.smooth₂⟩

theorem smul (h : Advects L ν v w I) (c : ℂ) : Advects L ν v (c • w) I :=
  ⟨h.reg.smul_time (c := fun _ => c) continuousOn_const,
    fun _ ht => ((h.slice ht).smul c).div,
    h.pde.const_smul_hom c⟩

theorem sum {ι : Type*} {D : Finset ι} {w : ι → ℝ → VF}
    (h : ∀ i ∈ D, Advects L ν v (w i) I) :
    Advects L ν v (∑ i ∈ D, w i) I :=
  Finset.sum_induction w (Advects L ν v · I) (fun _ _ => add) zero h

end Advects

theorem WellField.size {L : ℝ} {u : VF} (hu : WellField L u) (hL : 0 < L) :
    SupLe u (size u) :=
  SupLe.tight <| (perX_infty_iff.mp hu.perX 0).norm_le hL

namespace Transport

abbrev move (L : ℝ) (ν : ℝ → ℂ) (v : ℝ → VF) (a : ℝ) (u : VF) :=
  vorts L ν v 0 a u

/-- Interval with a smooth periodic velocity, and structured viscosity
(on the whole line, for compatibility with `Flux`). -/
structure Course (L : ℝ) (ν : ℝ → ℂ) (v : ℝ → VF) (a b : ℝ) : Prop where
  pos : 0 < L
  le : a ≤ b
  visc : Chamber.Visc ν univ
  reg : CxRPer ∞ L v (Icc a b)

/-- Evolution on a course from a given datum. -/
structure Ride (L : ℝ) (ν : ℝ → ℂ) (v : ℝ → VF) (a b : ℝ) (u : VF)
    (w : ℝ → VF) : Prop extends Advects L ν v w (Icc a b) where
  course : Course L ν v a b
  start : w a = u

variable {L a b s t : ℝ} {ν : ℝ → ℂ} {v v' w w' : ℝ → VF} {u u' : VF}
variable {ι : Type*}

namespace Course

variable (h : Course L ν v a b)
include h

theorem mono (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : Course L ν v s t :=
  ⟨h.pos, hst, h.visc, h.reg.mono (Icc_subset_Icc hs ht)⟩

theorem left : a ∈ Icc a b := ⟨le_rfl, h.le⟩
theorem right : b ∈ Icc a b := ⟨h.le, le_rfl⟩
theorem vis : Chamber.Visc ν (Icc a b) := h.visc.mono (subset_univ _)

theorem meas : MeasPer 0 L v (Icc a b) :=
  (cxRPer_infty_iff.mp h.reg 0).measPer h.pos measurableSet_Icc

theorem bdd : ∃ A, ∀ t ∈ Icc a b, SupLe (v t) A :=
  h.meas.bdd.imp fun _ he t ht x => ((h.meas.slice t ht).norm_le h.pos x).trans (he t ht)

theorem induced' [KernelTheory] (hw : CxRPer ∞ L w (Icc a b)) :
    Course L ν (induced L v w) a b :=
  ⟨h.pos, h.le, h.visc, h.reg.induced hw h.pos⟩

theorem with_solution [KernelTheory] (hw : CxPer ∞ L w (Icc a b)) :
    Course L ν (induced L v w) a b :=
  h.induced' (hw.cxRPer h.pos isCompact_Icc)

variable [Chamber.ViscousTheory]

theorem of_solution (hw : CxPer ∞ L w (Icc a b)) (he : VorticityEquation ν v 0 w (Icc a b))
    (ha : w a = u) (hs : coordDivergence u = 0) : Ride L ν v a b u w :=
  ⟨⟨hw, (Chamber.preserve h.pos h.le h.vis (h.reg.of_le (by decide)) .zero
    (hw.of_le (by decide)) he (ha ▸ hs) (fun _ _ => coordDivergence_op.zero)).1, he⟩, h, ha⟩

theorem ride (hu : WellField L u) : Ride L ν v a b u (move L ν v a u) :=
  have hw := Chamber.solve_vorts (by decide) le_rfl h.pos h.le h.vis h.reg .zero hu.perX
  h.of_solution hw.1 hw.2 vorts_initial hu.div

/-- Continue the active vorticity in the chamber by checking a sup
bound on successful prefixes. -/
theorem chamber_ride [KernelTheory] (hu : WellField L u) (A : ℝ) :
    let z := chamber L ν v 0 a u
    (∀ t ∈ Icc a b, Ride L ν (induced L v z) a t u z → SupLe (z t) A) →
      Ride L ν (induced L v z) a b u z := by
  intro z hbound
  have hr {t} (ht : t ∈ Icc a b) (hz : Chamber.Regular ∞ L ν v 0 a u t) :
      Ride L ν (induced L v z) a t u z :=
    ((h.mono le_rfl ht.1 ht.2).with_solution hz.cx).of_solution hz.cx hz.eqn
      chamber_initial hu.div
  refine hr h.right (Chamber.regular_of_bound (by decide) le_rfl h.pos h.le h.vis h.reg .zero
    hu.perX A fun t ht hz => ?_)
  have ht' := Ico_subset_Icc_self ht
  exact hbound t ht' (hr ht' hz)

end Course

namespace Ride

variable (h : Ride L ν v a b u w)
include h

theorem mono (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : Ride L ν v s t (w s) w :=
  ⟨h.restrict hs ht, h.course.mono hs hst ht, rfl⟩

theorem prefix' (ht : t ∈ Icc a b) : Ride L ν v a t u w :=
  h.start ▸ h.mono le_rfl ht.1 ht.2

theorem congr (hc : EqOn v' v (Icc a b)) : Ride L ν v' a b u w :=
  ⟨h.toAdvects.congr (eqOn_refl ..) hc (eqOn_refl ..),
    { h.course with reg := h.course.reg.congr hc }, h.start⟩

theorem smul (z : ℂ) : Ride L ν v a b (z • u) (z • w) :=
  ⟨h.toAdvects.smul z, h.course, congrArg (z • ·) h.start⟩

theorem add (h' : Ride L ν v a b u' w') : Ride L ν v a b (u + u') (w + w') :=
  ⟨h.toAdvects.add h'.toAdvects, h.course, congrArg₂ (· + ·) h.start h'.start⟩

theorem sub (h' : Ride L ν v a b u' w') : Ride L ν v a b (u - u') (w - w') :=
  ⟨h.toAdvects.sub h'.toAdvects, h.course, congrArg₂ (· - ·) h.start h'.start⟩

theorem eq_move [Chamber.ViscousTheory] : EqOn w (move L ν v a u) (Icc a b) :=
  Chamber.eq_vorts h.course.pos h.course.le h.course.vis (h.course.reg.of_le (by decide))
    .zero h.reg₂ h.pde h.start

end Ride

theorem Course.sum (h : Course L ν v a b)
    {D : Finset ι} {u : ι → VF} {w : ι → ℝ → VF}
    (hw : ∀ i ∈ D, Ride L ν v a b (u i) (w i)) :
    Ride L ν v a b (∑ i ∈ D, u i) (∑ i ∈ D, w i) :=
  ⟨.sum (fun i hi => (hw i hi).toAdvects), h,
    (Finset.sum_apply ..).trans (Finset.sum_congr rfl fun i hi => (hw i hi).start)⟩

theorem Course.move_sum [Chamber.ViscousTheory] (h : Course L ν v a b)
    {D : Finset ι} {f : ι → VF} (hf : ∀ i ∈ D, WellField L (f i)) (ht : t ∈ Icc a b) :
    move L ν v a (∑ i ∈ D, f i) t = ∑ i ∈ D, move L ν v a (f i) t :=
  ((h.sum fun i hi => h.ride (hf i hi)).eq_move ht).symm.trans (Finset.sum_apply ..)

end Transport

/-! ## Probing a chamber evolution -/

open Transport

theorem well_bs [KernelTheory] {L : ℝ} {f : VF} (hf : SpatiallyPeriodic ∞ L f) (hL : 0 < L) :
    WellField L (biotSavart L f) :=
  .of_perX (hf.biotSavart hL) (coordDivergence_biotSavart (hf.smooth.of_le (by decide)) (.inl hL))

section

theorem MotionSchedule.drift_reg {L : ℝ} (hL : 0 < L) {S : MotionSchedule} {e : Env} {I}
    (h : CxRPer ∞ L S.H I) (he : CxRPer ∞ L e.w I) :
    CxRPer ∞ L (S.drift e) I :=
  (h.lin0 hL (.map (ofRealVec ℂ))).add he hL

variable {I : Set ℝ} {r : Room} {S : MotionSchedule} {e : Env}

theorem MotionSchedule.drift_regular (hL : 0 < r.L)
    (hH : CxRPer ∞ r.L S.H I) (he : e.Regular r I) :
    CxRPer ∞ r.L (S.drift e) I :=
  S.drift_reg hL hH he.reg

theorem MotionSchedule.drift_sol (hH : CxRPer ∞ r.L S.H I)
    (hd : ∀ t ∈ I, coordDivergence (S.H t) = 0) (he : e.Regular r I) (s) (hs : s ∈ I) :
    Sol (S.drift e s) :=
  have h₁ : Sol (fun x => ofRealVec ℂ (S.H s x)) :=
    ⟨(ofRealVec ℂ).contDiff.comp (hH.slice s hs).smooth, by
      ext x
      simp [coordDivergence_ofRealVec, hd s hs]⟩
  have h₂ : Sol (e.w s) := ⟨(he.reg.slice s hs).smooth, he.div s hs⟩
  h₁.add h₂

end

namespace RunPrefix

variable {r : Room} {S : MotionSchedule} {e : Env} {F f g : VF} {s t : ℝ} {ι : Type*} {D : Finset ι}

variable [KernelTheory]

section
variable (h : RunPrefix r S e F t)
include h

theorem course : Course r.L e.ν (wind r S e F) S.a t :=
  ⟨h.L, h.time.1, h.visc,
    (S.drift_regular h.L h.H h.env).induced_of_cxPer h.reg h.L isCompact_Icc⟩

theorem div_wind (s) (hs : s ∈ Icc S.a t) : coordDivergence (wind r S e F s) = 0 :=
  ((S.drift_sol h.H h.div_H h.env s hs).add
    (well_bs (h.reg.slice s hs) h.L).toSol).div

theorem ride : Ride r.L e.ν (wind r S e F) S.a t F (run r S e F) :=
  ⟨h.toAdvects, h.course, run_start ..⟩

variable [Chamber.ViscousTheory]

theorem agree (hs : s ∈ Icc S.a t) : run r S e F s = probe r S e F F s :=
  h.ride.eq_move hs

theorem test (hf : WellField r.L f) :
    Ride r.L e.ν (wind r S e F) S.a t f (probe r S e F f) :=
  h.course.ride hf

theorem probe_well (hf : WellField r.L f) (hs : s ∈ Icc S.a t) :
    WellField r.L (probe r S e F f s) :=
  (h.test hf).slice hs

theorem probe_smul (hf : WellField r.L f) (c : ℂ) (hs : s ∈ Icc S.a t) :
    probe r S e F (c • f) s = c • probe r S e F f s :=
  (((h.test hf).smul c).eq_move hs).symm

theorem probe_zero (hs : s ∈ Icc S.a t) : probe r S e F 0 s = 0 := by
  simpa only [zero_smul] using h.probe_smul .zero 0 hs

theorem probe_add (hf : WellField r.L f) (hg : WellField r.L g) (hs : s ∈ Icc S.a t) :
    probe r S e F (f + g) s = probe r S e F f s + probe r S e F g s :=
  (((h.test hf).add (h.test hg)).eq_move hs).symm

theorem probe_sub (hf : WellField r.L f) (hg : WellField r.L g) (hs : s ∈ Icc S.a t) :
    probe r S e F (f - g) s = probe r S e F f s - probe r S e F g s :=
  (((h.test hf).sub (h.test hg)).eq_move hs).symm

theorem probe_sum {f : ι → VF}
    (hf : ∀ i ∈ D, WellField r.L (f i)) (hs : s ∈ Icc S.a t) :
    probe r S e F (∑ i ∈ D, f i) s = ∑ i ∈ D, probe r S e F (f i) s :=
  h.course.move_sum hf hs

theorem probe_weighted (c : ι → ℂ) {f : ι → VF}
    (hf : ∀ i ∈ D, WellField r.L (f i)) (hs : s ∈ Icc S.a t) :
    probe r S e F (∑ i ∈ D, c i • f i) s = ∑ i ∈ D, c i • probe r S e F (f i) s :=
  (h.probe_sum (fun i hi => (hf i hi).smul (c i)) hs).trans
    (Finset.sum_congr rfl fun i hi => h.probe_smul (hf i hi) (c i) hs)

end

theorem total [Chamber.ViscousTheory] [Fintype ι] {w : Wire ι} (h : RunPrefix r S e w.total t)
    (hw : ∀ i, WellField r.L (w.f i)) (hs : s ∈ Icc S.a t) :
    run r S e w.total s = ∑ i, w.c i • tested r S e w i s :=
  (h.agree hs).trans (h.probe_weighted w.c (fun i _ => hw i) hs)

end RunPrefix

/-! ## Emission estimates (sup, speed, and weak) -/

open _root_.MeasureTheory Filter
open scoped Topology

variable {L w w' A A' s s' : ℝ} {f g : VF}

theorem sup_change {ι : Type*} [TopologicalSpace ι] {S : Set ι} {u : ι → VF} {k}
    (hL : 0 < L) (hu : CxPer k L u S) {i} (hi : i ∈ S) :
    ∃ d, Tendsto d (𝓝[S] i) (𝓝 (0 : ℝ)) ∧ ∀ j ∈ S, SupLe (u i - u j) (d j) := by
  have h : CxPer ((0 : ℕ) : WithTop ℕ∞) L (fun j => u i - u j) S :=
    ((hu.slice i hi).cxPer.sub hu).of_le bot_le
  refine ⟨fun j => bcNorm 0 (u i - u j), ?_, fun _ hj => (h.slice _ hj).norm_le hL⟩
  have zero : bcNorm 0 (0 : VF) = 0 := by simp [bcNorm, jetSupNorm]
  simpa only [sub_self, zero] using (h.continuousOn_bcNorm hL i hi).tendsto

namespace WeakSize

theorem mono (h : WeakSize L f w) (hw : w ≤ w') : WeakSize L f w' := by
  intro _ _ _ _ φ hp hc M hM hd
  exact (h hp hc hM hd).trans (mul_le_mul_of_nonneg_left hw ((norm_nonneg _).trans (hM 0)))

theorem add (h : WeakSize L f w) (k : WeakSize L g w')
    (hf : Continuous f) (hg : Continuous g) : WeakSize L (f + g) (w + w') := by
  intro _ _ _ _ φ hp hc M hM hd
  simp only [Pi.add_apply, map_add]
  rw [integral_add (continuous_integrableOn_perBox (hf := (hc.continuous.clm_apply hf)) _)
    (continuous_integrableOn_perBox (hf := (hc.continuous.clm_apply hg)) _), mul_add]
  exact (norm_add_le ..).trans (add_le_add (h hp hc hM hd) (k hp hc hM hd))

theorem of_sup (hL : 0 < L) (h : SupLe f A) : WeakSize L f (A * L ^ 3) := by
  intro _ _ _ _ φ _ _ M hM _
  have b (x) : ‖φ x (f x)‖ ≤ M * A :=
    ((φ x).le_opNorm _).trans
      (mul_le_mul (hM x) (h x) (norm_nonneg _) ((norm_nonneg _).trans (hM x)))
  rw [← mul_assoc, ← real_volume_perBox hL]
  exact norm_setIntegral_le_of_norm_le_const (volume_perBox_lt_top _) (fun x _ => b x)

theorem sum {ι : Type*} {s : Finset ι} {F : ι → VF} {B : ι → ℝ}
    (h : ∀ i ∈ s, WeakSize L (F i) (B i)) (hc : ∀ i ∈ s, Continuous (F i)) :
    WeakSize L (∑ i ∈ s, F i) (∑ i ∈ s, B i) := by
  intro _ _ _ _ φ hp hd M hM hder
  simp only [Finset.sum_apply, map_sum, Finset.mul_sum]
  rw [integral_finsetSum s (fun i hi => continuous_integrableOn_perBox
    (hf := (hd.continuous.clm_apply (hc i hi))) L)]
  exact norm_sum_le_of_le _ (fun i hi => h i hi hp hd hM hder)

theorem of_pd (hL : 0 < L) (hp : IsPer L f) (hf : ContDiff ℝ 1 f) (i) :
    WeakSize L (partialDeriv i f) (∫ x in perBox L, ‖f x‖) := by
  intro Y _ _ _ φ hφ h M _ hd
  have eq := integral_perBox_partialDeriv_bil hL (ContinuousLinearMap.apply ℝ Y) hf h hp hφ i
  change (∫ x in perBox L, φ x (partialDeriv i f x)) =
    -(∫ x in perBox L, partialDeriv i φ x (f x)) at eq
  rw [eq, norm_neg, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((continuous_integrableOn_perBox (hf := hf.continuous.norm) L).const_mul M)
    (.of_forall fun x => ?_)
  exact ((partialDeriv i φ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((norm_partialDeriv_le i).trans (hd x)) (norm_nonneg _))

/-- Elementary weak estimate via a potential. -/
theorem of_curl (hL : 0 < L) (hp : IsPer L f) (hf : ContDiff ℝ 1 f) :
    WeakSize L (curl f) (3 * ∫ x in perBox L, ‖f x‖) := by
  let a (i) := fun x => curlCoeff i (f x)
  have ha (i) : ContDiff ℝ 1 (a i) :=
    ((curlCoeff (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hf
  rw [show curl f = ∑ i, partialDeriv i (a i) by
    funext x
    rw [curl_op.apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      (partialDeriv_clm i _ (hf.differentiable one_ne_zero x)).symm]
  have h (i) : WeakSize L (partialDeriv i (a i)) (∫ x in perBox L, ‖f x‖) := by
    refine (of_pd hL (hp.comp _) (ha i) i).mono (integral_mono
      (continuous_integrableOn_perBox (hf := (ha i).continuous.norm) L)
      (continuous_integrableOn_perBox (hf := hf.continuous.norm) L) ?_)
    intro x
    simpa [a] using norm_cross_le (unitVec i) (f x)
  simpa using sum (s := Finset.univ) (fun i _ => h i)
    (fun i _ => continuous_partialDeriv_of_contDiff (ha i) i)

end WeakSize

namespace Through

theorem mono (h : Through L A s w f) (ha : A ≤ A') (hs : s ≤ s') (hw : w ≤ w') :
    Through L A' s' w' f where
  size := h.size.mono ha
  speed := h.speed.mono hs
  weak := h.weak.mono hw

variable [KernelTheory]

theorem add (h : Through L A s w f) (k : Through L A' s' w' g)
    (hL : 0 < L) (hf : Continuous f) (hg : Continuous g) :
    Through L (A + A') (s + s') (w + w') (f + g) where
  size := h.size.add k.size
  speed := by rw [biotSavart_add hf hg (.inl hL)]; exact h.speed.add k.speed
  weak := h.weak.add k.weak hf hg

theorem of_sup (hL : 0 < L) (h : SupLe f A) :
    Through L A (shellC 3 * newtonC * L * A) (A * L ^ 3) f where
  size := h
  speed _ := norm_biotSavart_local hL fun y _ => h y
  weak := WeakSize.of_sup hL h

theorem zero (hL : 0 < L) : Through L 0 0 0 0 := by
  simpa using of_sup hL SupLe.zero

omit [KernelTheory] in
theorem limits {ι : Type*} {l : Filter ι} [l.NeBot] {a v b : ι → ℝ}
    (ha : Tendsto a l (𝓝 A)) (hv : Tendsto v l (𝓝 s)) (hb : Tendsto b l (𝓝 w))
    (h : ∀ᶠ i in l, Through L (a i) (v i) (b i) f) :
    Through L A s w f where
  size x := ge_of_tendsto ha (h.mono fun _ hi => hi.size x)
  speed x := ge_of_tendsto hv (h.mono fun _ hi => hi.speed x)
  weak := by
    intro _ _ _ _ φ hp hc M hM hd
    exact ge_of_tendsto (hb.const_mul M) (h.mono fun _ hi => hi.weak hp hc hM hd)

theorem perturb (h : Through L A s w g) (hL : 0 < L)
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (hd : SupLe (f - g) ε) :
    Through L (ε + A) (shellC 3 * newtonC * L * ε + s) (ε * L ^ 3 + w) f := by
  simpa only [sub_add_cancel] using (of_sup hL hd).add h hL (hf.sub hg) hg

theorem on_closure {ι : Type*} [TopologicalSpace ι] {S : Set ι} {u : ι → VF} {k}
    (hL : 0 < L) (hu : CxPer k L u (closure S))
    (h : ∀ i ∈ S, Through L A s w (u i)) : ∀ i ∈ closure S, Through L A s w (u i) := by
  intro i hi
  have : (𝓝[S] i).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hi
  obtain ⟨d, hd, hb⟩ := sup_change hL hu hi
  replace hd := hd.mono_left (nhdsWithin_mono i subset_closure)
  suffices Through L (0 + A) (shellC 3 * newtonC * L * 0 + s) (0 * L ^ 3 + w) (u i) by
    simpa using this
  refine limits (hd.add_const _) ((hd.const_mul _).add_const _) ((hd.mul_const _).add_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with j hj
  exact (h j hj).perturb hL (hu.slice i hi).smooth.continuous
    (hu.slice j (subset_closure hj)).smooth.continuous (hb j (subset_closure hj))

end Through
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
