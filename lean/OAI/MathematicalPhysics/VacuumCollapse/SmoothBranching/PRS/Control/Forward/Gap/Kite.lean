module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gap propagation on a ray tube — the transport argument

The goal of the gap argument is to show negligible pairing of solutions with
certain oscillatory carriers (PRS III.H). For propagation along a long packet
we work in ray coordinates and test against backward transported amplitudes.
Our auxiliary transport parameter is elapsed time *back from the test*; not
necessarily back from a single time slice. This results in an eikonal-type
equation. Here we solve it to sufficient precision via a fixed number of
Duhamel integrals along straight rays, without perturbing the tube or needing
infinite-time PDE existence.

Main result: `Signal.gap`. It only asks for a weak equation (`Signal.wave`)
and an a priori polynomial bound on the unknown. Test class: `Amp` and `Tone`.
Geometry hypothesis `Cruise`: the Hamilton direction is vertical and the
half-transport has controlled cost, allowing power-small errors even in the
principal symbol. We solve for the phase (`Tuned.fly`), then compute the
spacetime wave operator on transported amplitudes (`step_algebra`),
closing on the **same test class** up to a small factor (`Cruise.board`).
Pair with the unknown throughout the tube and integrate over the parameter;
the pairing costs improve by the same factor, giving negligibility by finite
iteration.

See PRS III.H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll Ultra.Grow

open Ultra WJ Stab.Laser Stab.Laser.Focus
open _root_.Set _root_.Filter MeasureTheory
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I : Type} [Fintype I]
variable {W : Scale}
variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev SJ := @SmoothJetAt E F _ _ _ _
abbrev Sm (f : Hy (E → F)) := Ev (ContDiff ℝ ∞ f)
abbrev Joint (f : Hy (ℝ → E → F)) := Sm (Function.uncurry f)
abbrev U (I : Type) := I → ℝ

lemma Joint.slice {f : Hy (ℝ → E → F)} (h : Joint f) (t : Hy ℝ) : Sm (f t) :=
  h.mono fun d => d.comp (contDiff_const.prodMk contDiff_id)

namespace SJ

variable {b : Budget} {A B : Hy ℝ} {f : Hy (X → F)} {x : Hy X}

lemma grad (h : SJ b A f x) : SJ b A (SmoothBranching.grad f) x :=
  .pi fun i => h.pd i

lemma hess (h : SJ b A f x) : SJ b A (WJ.hess f) x :=
  .pi fun i => .pi fun j => (h.pd j).pd i

lemma j2 (h : SJ b A f x) : SJ b A (WJ.j2 f) x :=
  (h.prodMk h.grad).prodMk h.hess

lemma center {f : Hy (E → F)} {x : Hy E} {g : Hy (F → G)}
    (hf : SJ b 1 (fun y => f y - f x) x) (hg : SJ b A g (f x)) :
    SJ b A (fun y => g (f y)) x := by
  simpa only [add_sub_cancel] using hf.comp_left (JAt.comp_add_left (f x) (hg.congr_point (by
    exact .of_forall (add_sub_cancel _ _).symm)))

end SJ

/-! ## Duhamel integrals -/

def tick : X := Pi.single 0 1

def slide (t : ℝ) (x : X) := t • tick + x

lemma slide_slide (s t : ℝ) (x : X) :
    slide s (slide t x) = slide (s + t) x := by
  simp only [slide, add_smul, add_assoc]

lemma slide_time (s : ℝ) (x : X) : slide s x 0 = s + x 0 := by
  simp [slide, tick]

lemma slide_sp (s : ℝ) (x : X) : sp (slide s x) = sp x := by
  ext i
  change _ + x i.succ = _
  simp [tick, sp]

lemma slide_zero (x : X) : slide 0 x = x := by simp [slide]

lemma sj_slide {b : Budget} {A : Hy ℝ} {f : Hy (X → F)} {s : Hy ℝ} {x : Hy X}
    (h : SJ b A f (slide s x)) : SJ b A (fun y => f (slide s y)) x :=
  JAt.comp_add_left _ h

def sweep (f : ℝ → X → E) (r : ℝ) (x : X) : E :=
  ∫ s in (0:ℝ)..r, f s (slide (r - s) x)

lemma sweep_zero (f : ℝ → X → E) (x : X) : sweep f 0 x = 0 := by
  rw [sweep, intervalIntegral.integral_same]

lemma sweep_sm {f : ℝ → X → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (sweep f)) := by
  have e : Function.uncurry (sweep f) =
      fun p => p.1 • ∫ t in Icc (0:ℝ) 1, f (p.1*t) (slide (p.1 - p.1*t) p.2) := by
    ext p
    unfold Function.uncurry sweep
    simpa only [integral_Icc_eq_integral_Ioc, mul_zero, mul_one,
      intervalIntegral.integral_of_le zero_le_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun t => f t (slide (p.1 - t) p.2)) p.1).symm
  rw [e]
  refine contDiff_fst.smul (contDiff_iff_contDiffAt.mpr fun p =>
    contDiffAt_setIntegral_compact isCompact_Icc (fun t _ => ?_) (by decide))
  exact hf.comp_contDiffAt (p, t) ((contDiffAt_fst.fst.mul contDiffAt_snd).prodMk
    (((contDiffAt_fst.fst.sub (contDiffAt_fst.fst.mul contDiffAt_snd)).smul
      contDiffAt_const).add contDiffAt_fst.snd))

lemma Joint.sweep {f : Hy (ℝ → X → E)} (hf : Joint f) : Joint (Gap.sweep f) :=
  hf.mono fun h => sweep_sm h

lemma sj_sweep {b : Budget} {A : Hy ℝ} {f : Hy (ℝ → X → E)} (hf : Joint f)
    {r : Hy ℝ} {x : Hy X} (hr : Ev (0 ≤ r)) (hr' : r ≲[b] 1)
    (h : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 r) → SJ b A (f s) (slide (r-s) x)) :
    SJ b A (sweep f r) x := by
  refine ⟨fun k => ?_, fun _ => (hf.sweep.slice r).mono fun h => h.contDiffAt⟩
  refine ((JetAt.setIntegral_compact' (μ := volume) (K := Icc 0 r) (k := k)
    (f := fun y s => f s (slide (r-s) y))
    (.of_forall fun [_] => isCompact_Icc) ?_ (fun s hs => (sj_slide (h s hs)).jet k)).mono ?_).congr ?_
  · exact fun s _ => hf.mono fun h => (h.comp_contDiffAt (x, s)
      (contDiffAt_snd.prodMk (((contDiffAt_const.sub contDiffAt_snd).smul
        contDiffAt_const).add contDiffAt_fst))).of_le (WithTop.coe_le_coe.mpr le_top)
  · have e : Ev (volume.real (Icc 0 r) = r) := by
      filter_upwards [hr] with i p
      rw [Real.volume_real_Icc_of_le p, sub_zero]
    ugrow [hr', e]
  · filter_upwards [hr] with i p
    exact Eventually.of_forall fun y => by
      rw [sweep, intervalIntegral.integral_of_le p, ← integral_Icc_eq_integral_Ioc]

/-- Backward transport derivative written along a line (r goes up, t goes down). -/
def HasStep (f : ℝ → X → E) (r : ℝ) (x : X) (v : E) :=
  HasDerivAt (fun s => f s (slide (r-s) x)) v r

theorem step_sweep [CompleteSpace E] {f : ℝ → X → E}
    (hf : Continuous (Function.uncurry f)) (r : ℝ) (x : X) :
    HasStep (sweep f) r x (f r x) := by
  have h : Continuous (fun s => f s (slide (r-s) x)) :=
    hf.comp (continuous_id.prodMk (((continuous_const.sub continuous_id).smul
      continuous_const).add continuous_const))
  unfold HasStep sweep
  simp only [slide_slide, show ∀ s t : ℝ, s-t+(r-s) = r-t from fun _ _ => by abel]
  simpa only [sub_self, slide_zero] using intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable 0 r) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

lemma step_carry (u : X → E) (r : ℝ) (x : X) :
    HasStep (fun s y => u (slide s y)) r x 0 := by
  unfold HasStep
  simpa only [slide_slide, add_sub_cancel] using hasDerivAt_const r (u (slide r x))

lemma HasStep.add {f g : ℝ → X → E} {r : ℝ} {x : X} {v w : E}
    (hf : HasStep f r x v) (hg : HasStep g r x w) :
    HasStep (fun s y => f s y + g s y) r x (v+w) :=
  HasDerivAt.add hf hg

lemma HasStep.deriv {f : ℝ → X → E} {r : ℝ} {x : X} {v : E}
    (h : HasStep f r x v) (hf : DifferentiableAt ℝ (Function.uncurry f) (r, x)) :
    HasDerivAt (fun s => f s x) (v + grad (f r) x 0) r := by
  let L := fderiv ℝ (Function.uncurry f) (r, x)
  have t : HasDerivAt (fun s => (s, slide (r-s) x)) (1, -tick) r := by
    refine (hasDerivAt_id' _).prodMk ?_
    simpa [slide] using (((hasDerivAt_id' r).const_sub r).smul_const tick).add_const x
  have hf' : HasFDerivAt (Function.uncurry f) L (r, slide (r-r) x) := by
    rw [sub_self, slide_zero]; exact hf.hasFDerivAt
  have e : v = L (1, -tick) := HasDerivAt.unique h (hf'.comp_hasDerivAt
    (f := fun s => (s, slide (r-s) x)) r t)
  have d := hf.hasFDerivAt.comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
  have p : grad (f r) x 0 = L (0, tick) :=
    congrArg (fun A : X →L[ℝ] E => A tick) d.fderiv
  rw [e, p, ← map_add, Prod.mk_add_mk, add_zero, neg_add_cancel]
  exact hf.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, x)) r
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ x))

/-! ## Tube geometry -/

structure Tube (W : Scale) where
  lo : Hy ℝ
  hi : Hy ℝ
  aperture : Hy (Set (V 3))
  le : Ev (lo ≤ hi)
  size : hi - lo ≲[W.sub] 1
  rad : Hy ℝ
  rad_size : rad ≲[W.sub] 1
  closed : Ev (IsClosed aperture)
  bounded : Ev (∀ y ∈ aperture, ‖y‖ ≤ rad)

namespace Tube

variable {T : Tube W}

/-- The tube below a terminal time. -/
def zone (T : Tube W) : Hy (ℝ → Set X) :=
  fun t => {x | T.lo ≤ x 0 ∧ x 0 ≤ t ∧ sp x ∈ T.aperture}

abbrev box (T : Tube W) : Hy (Set X) := T.zone T.hi

structure Slice (T : Tube W) (t r : Hy ℝ) (x : Hy X) : Prop where
  lo : Ev (0 ≤ r)
  hi : Ev (t ≤ T.hi)
  mem : Ev (x ∈ T.zone (t - r))

variable {x : Hy X} {t r s : Hy ℝ}

lemma zone_mono (h : Ev (x ∈ T.zone s)) (l : Ev (s ≤ t)) : Ev (x ∈ T.zone t) :=
  filter_all _ => ⟨(¡h).1, (¡h).2.1.trans ¡l, (¡h).2.2⟩

lemma Slice.box (h : T.Slice t r x) : Ev (x ∈ T.box) :=
  zone_mono h.mem (filter_all _ => (sub_le_self _ ¡h.lo).trans ¡h.hi)

lemma Slice.endpt (h : T.Slice t r x) : Ev (slide r x ∈ T.zone t) := by
  filter_upwards [h.mem, h.lo] with i ⟨k, m, n⟩ l
  exact ⟨by rw [slide_time]; linarith, by rw [slide_time]; linarith, by rwa [slide_sp]⟩

lemma Slice.earlier (h : T.Slice t r x) (l : Ev (s ∈ Icc 0 r)) :
    T.Slice t s (slide (r-s) x) := by
  refine ⟨l.mono (fun m => m.1), h.hi, ?_⟩
  filter_upwards [h.mem, l] with i ⟨k, m, n⟩ ⟨_, l⟩
  exact ⟨by rw [slide_time]; linarith, by rw [slide_time]; linarith, by rwa [slide_sp]⟩

lemma Slice.size (h : T.Slice t r x) : r ≲[W.sub] 1 := by
  refine (.trans (.of_le h.lo ?_) T.size)
  filter_upwards [h.mem, h.hi] with i ⟨k, m, n⟩ l
  linarith

end Tube

/-! ## Picard -/

/-- Linear phase vector `p`, principal matrix `a`, such that `a p = q ∂t`
up to an error small like `d`. `iq` is reciprocal to `2q`. -/
structure RayData where
  a : Hy (X → Mat 4 4)
  p : Hy X
  q : Hy (X → ℝ)
  iq : Hy (X → ℝ)

namespace RayData

def off (R : RayData) : Hy (X → X) :=
  fun x => R.a x *ᵥ R.p - R.q x • tick

def velocity (R : RayData) : Hy ((X → ℝ) → X → X) :=
  fun f x => R.off x + R.a x *ᵥ grad f x

def H (R : RayData) : Hy ((X → ℝ) → X → ℝ) :=
  fun f x => R.iq x * (R.velocity f x ⬝ᵥ grad f x + R.off x ⬝ᵥ (R.p + grad f x))

end RayData

structure OnRay (R : RayData) (W : Scale) (d : Hy ℝ) (x : Hy X) : Prop where
  a : SJ W.sub 1 R.a x
  symm : Ev (R.a x).IsSymm
  q : SJ W.sub 1 R.q x
  iq : SJ W.sub 1 R.iq x
  inv : Ev (2 * R.q x * R.iq x = 1)
  off : SJ W.sub d R.off x

structure Tuned (R : RayData) (T : Tube W) (d : Hy ℝ) : Prop where
  a_sm : Sm R.a
  q_sm : Sm R.q
  iq_sm : Sm R.iq
  p_time : Ev (R.p 0 = 0)
  p : ‖R.p‖ ≲[W.sub] 1
  tiny : d ≺[W.sub] 1
  lower : W.K⁻¹ ≲[W.sub] d
  good (x : Hy X) : Ev (x ∈ T.box) → OnRay R W d x

variable {T : Tube W} {d : Hy ℝ} {R : RayData}

lemma OnRay.velocity {x : Hy X} {f : Hy (X → ℝ)} (h : OnRay R W d x)
    (hf : SJ W.sub d f x) : SJ W.sub d (R.velocity f) x := by
  unfold RayData.velocity
  fjgrow [h.off, h.a, hf.grad]

lemma cd_slice_grad {f : ℝ → X → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun z : ℝ × X => grad (f z.1) z.2) :=
  contDiff_pi.mpr fun _ => (ContDiff.fderiv (f := fun z : ℝ × X => f z.1)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd))
    contDiff_snd (by decide)).clm_apply contDiff_const

lemma cd_bil {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : E →L[ℝ] F →L[ℝ] G) {f : D → E} {g : D → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => L (f x) (g x)) :=
  (L.contDiff.comp hf).clm_apply hg

lemma Tuned.off_sm (h : Tuned R T d) : Sm R.off :=
  filter_all _ => (cd_bil FCalc.mulVec ¡h.a_sm contDiff_const).sub
    ((¡h.q_sm).smul contDiff_const)

lemma Tuned.H_joint (h : Tuned R T d) {f : Hy (ℝ → X → ℝ)} (hf : Joint f) :
    Joint (fun r => R.H (f r)) := by
  filter_upwards [hf, h.a_sm, h.off_sm, h.iq_sm] with i k a o q
  have j := cd_slice_grad k
  have s := o.comp (contDiff_snd (E := ℝ))
  have v := s.add (cd_bil FCalc.mulVec (a.comp contDiff_snd) j)
  exact (q.comp contDiff_snd).mul ((cd_bil FCalc.dot v j).add
    (cd_bil FCalc.dot s (contDiff_const.add j)))

/-- Phase correction f(r, x) approximately solves (∂r−∂t)f = H(f),
with actual RHS `v` and defect `v-H` of size m. -/
structure Kite (R : RayData) (T : Tube W) (d t m : Hy ℝ)
    (a : Hy (X → ℝ)) (f v : Hy (ℝ → X → ℝ)) : Prop where
  sm : Joint f
  v_sm : Joint v
  step : Ev (∀ r x, HasStep f r x (v r x))
  init : Ev (f 0 = a)
  bound {r : Hy ℝ} {x : Hy X} : T.Slice t r x →
    SJ W.sub d (f r) x ∧ SJ W.sub m (fun y => R.H (f r) y - v r y) x

namespace Kite

variable {t m : Hy ℝ} {a : Hy (X → ℝ)} {f v : Hy (ℝ → X → ℝ)}

theorem start (h : Tuned R T d) (ha : Sm a)
    (ba : ∀ x : Hy X, Ev (x ∈ T.zone t) → SJ W.sub d a x) :
    Kite R T d t d a (fun r x => a (slide r x)) (fun _ _ => 0) where
  sm := ha.mono fun k => k.comp ((contDiff_fst.smul contDiff_const).add contDiff_snd)
  v_sm := .of_forall contDiff_const
  step := .of_forall (step_carry _)
  init := .of_forall (by simp [slide_zero])
  bound {r x} hx := by
    have b := sj_slide (ba _ hx.endpt)
    refine ⟨b, ?_⟩
    simp only [sub_zero, RayData.H]
    have j := h.good x hx.box
    fjgrow [h.p, h.tiny, j.iq, j.velocity b, j.off, b.grad]

theorem improve (h : Tuned R T d) (k : Kite R T d t m a f v) (hm : m ≲[W.sub] d) :
    ∃ f' v' : Hy (ℝ → X → ℝ), Kite R T d t (d * m) a f' v' := by
  let e : Hy (ℝ → X → ℝ) := fun r x => R.H (f r) x - v r x
  have je : Joint e := filter_all _ => (¡(h.H_joint k.sm)).sub ¡k.v_sm
  let g : Hy (ℝ → X → ℝ) := sweep e
  have jg : Joint g := je.sweep
  refine ⟨fun r y => f r y + g r y, _, ?_, h.H_joint k.sm, ?_, ?_, ?_⟩
  · exact filter_all _ => (¡k.sm).add ¡jg
  · filter_upwards [k.step, je] with i l se r x
    have z := (l r x).add (step_sweep se.continuous r x)
    dsimp only [e] at z
    rwa [add_sub_cancel] at z
  · filter_upwards [k.init] with i l
    funext x; simp [l, g, sweep_zero]
  · intro r x hx
    have b := (k.bound hx).1
    have c : SJ W.sub m (g r) x :=
      sj_sweep je hx.lo hx.size fun s hs => (k.bound (hx.earlier hs)).2
    have j := h.good x hx.box
    refine ⟨b.add (c.mono hm), ?_⟩
    let D : Hy (X → ℝ) := fun y => R.iq y * (
      R.velocity (f r) y ⬝ᵥ grad (g r) y +
      (R.a y *ᵥ grad (g r) y) ⬝ᵥ (grad (f r) y + grad (g r) y) +
      R.off y ⬝ᵥ grad (g r) y)
    have z : SJ W.sub (d*m) D x := by
      unfold D
      fjgrow [j.iq, j.velocity b, j.a, b.grad, c.grad, j.off, hm]
    apply z.congr
    filter_upwards [k.sm.slice r, jg.slice r] with i s u
    refine Eventually.of_forall fun y => ?_
    have p := grad_add (s.differentiable (by decide) y) (u.differentiable (by decide) y)
    simp only [RayData.H, D, RayData.velocity, p, Matrix.mulVec_add, add_dotProduct,
      dotProduct_add]
    ring

theorem mono {n : Hy ℝ} (k : Kite R T d t m a f v) (l : m ≲[W.sub] n) :
    Kite R T d t n a f v :=
  { k with bound := fun hx => ⟨(k.bound hx).1, (k.bound hx).2.mono l⟩ }

end Kite

lemma power_gain {x y : Hy ℝ} (h : d ≺[W.sub] 1) (p : x ≲[W.poly] y)
    (yn : Ev (y ≠ 0)) : ∃ n : ℕ, d^n * x ≺[W.sub] y := by
  obtain ⟨k, hk⟩ := W.poly_iff.mp p
  obtain ⟨ε, s, l, he⟩ := W.huge.strict_subpow_iff.mp h
  obtain ⟨a, e⟩ := std_zero_iff.mp s
  have al : 0 < a := ev_const.mp (filter_all _ => (¡l).trans_eq ¡e)
  obtain ⟨n, hn⟩ := exists_nat_gt (k/a)
  have f : W.K^k ≺[W.sub] (W.K^a)^n := by
    have eq : Ev (W.K^(a*n:ℝ) = (W.K^a)^n) :=
      W.K_pos.mono fun k => Real.rpow_mul_natCast k.le ..
    have g := W.Krpow_sub ((div_lt_iff₀' al).mp hn)
    simp only [Real.rpow_natCast] at g
    ugrow [eq, g]
  have le : W.K^a * d ≲[W.sub] 1 := by
    have eq : Ev (W.K ^ ε = W.K ^ a) := e.mono fun l => by rw [l]
    ugrow [eq, he, W.huge.rpow_pos a]
  have le' := le.pow n
  simp only [mul_pow, one_pow] at le'
  exact ⟨n, by ugrow [hk, f, le', yn]⟩

lemma all_power {x y : Hy ℝ} (h : d ≺[W.sub] 1) (p : y ≲[W.poly] 1)
    (u : ∀ n : ℕ, x ≲[W.sub] d^n * y) : x ≺[W.poly] 1 := by
  intro bad
  obtain ⟨n, k⟩ := power_gain h (p.trans bad) (by ugrow [bad])
  exact k (u n)

lemma subpower (h : d ≲[W.sub] 1) (n : ℕ) : d^n ≲[W.sub] 1 := by
  simpa using h.pow n

theorem Tuned.fly (h : Tuned R T d) {t : Hy ℝ} {a : Hy (X → ℝ)} (ha : Sm a)
    (ba : ∀ x : Hy X, Ev (x ∈ T.zone t) → SJ W.sub d a x) :
    ∃ f v : Hy (ℝ → X → ℝ), Kite R T d t (W.K⁻¹ * d) a f v := by
  obtain ⟨n, s⟩ := power_gain h.tiny (x := 1) (y := W.K⁻¹)
    (by ugrow [W.K_poly]) (by ugrow [W.K_pos])
  have p (n : ℕ) : ∃ f v : Hy (ℝ → X → ℝ), Kite R T d t (d^n * d) a f v := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      exact ⟨_, _, Kite.start h ha ba⟩
    | succ n ih =>
      obtain ⟨_, _, k⟩ := ih
      simpa only [pow_succ', mul_assoc] using k.improve h (by ugrow [subpower h.tiny.bound n])
  obtain ⟨_, _, k⟩ := p n
  exact ⟨_, _, k.mono (by ugrow [s])⟩

/-! ## Wave commutator with a scalar -/

section

variable [FiniteDimensional ℝ E]

def hit : X →L[ℝ] (Fin 4 → E) →L[ℝ] E :=
  bundle₂ (fun x y => ∑ i, x i • y i)
    (fun _ _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum])
    (fun _ _ _ => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib])
    (fun _ r _ => by simp only [Pi.smul_apply, smul_comm _ r, Finset.smul_sum])

theorem hit_eq (x : X) (y : Fin 4 → E) : hit x y = ∑ i, x i • y i := rfl

theorem hit_tick (y : Fin 4 → E) : hit tick y = y 0 := by
  simp [hit_eq, tick, Pi.single_apply]

theorem hit_smul (x : X) (r : ℝ) (y : Fin 4 → E) :
    hit (r • x) y = r • hit x y := by
  rw [map_smul]; rfl

theorem hit_add (x z : X) (y : Fin 4 → E) :
    hit (x + z) y = hit x y + hit z y := by
  rw [map_add]; rfl

theorem hit_sub (x z : X) (y : Fin 4 → E) :
    hit (x - z) y = hit x y - hit z y := by
  rw [map_sub]; rfl

end

/-- First-order part generated by commuting wave with multiplication, with
the non-residual sign. -/
def split (l : LC I ℝ) (g : X) (h : Hess ℝ) (v : U I) (dv : Fin 4 → U I) : U I :=
  boxJet l.a h • v + (hit g l.b) *ᵥ v + (2:ℝ) • hit (l.a *ᵥ g) dv

lemma resid_comm (l : LC I ℝ) (symm : l.a.IsSymm) (c : ℝ) (g : X)
    (h : Hess ℝ) (v : U I) (dv : Fin 4 → U I) :
    l.resid (jcomm ((c, g), h) (v, dv)) = -split l g h v dv := by
  have e : hit (l.a *ᵥ g) dv =
      ∑ i, ∑ j, l.a i j • g j • dv i := by
    simp only [hit_eq, Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]
  have e' : (∑ i, ∑ j, l.a i j • g i • dv j) = hit (l.a *ᵥ g) dv := by
    rw [e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [symm.apply]
  have e'' : hit g l.b *ᵥ v = ∑ i, l.b i *ᵥ g i • v := by
    simp only [hit_eq, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]
  simp only [LC.resid, boxJet, jcomm, LC.lower, split, smul_add, Finset.sum_add_distrib,
    Matrix.mulVec_zero, add_zero, e'', ← e, e', two_smul, Finset.sum_smul, smul_assoc]
  abel

lemma wc_split (L : X → LC I ℝ) (x : X) (symm : (L x).a.IsSymm)
    {m : X → ℝ} {b : X → U I}
    (hm : ContDiffAt ℝ 2 m x) (hb : ContDiffAt ℝ 2 b x) :
    wc L (fun y => m y • b y) x =
      -(split (L x) (grad m x) (hess m x) (b x) (grad b x)) +
      m x • wc L b x :=
  (wc_smul L hm hb).trans (congrArg (· + _) (resid_comm _ symm _ _ _ _ _))

/-- Modulation angle. -/
def tip (K : ℝ) (p : X) (f : X → ℝ) (z : ℝ) (x : X) :=
  K * (p ⬝ᵥ x + f x) + z

def flag (K : ℝ) (p : X) (f : X → ℝ) (z : ℝ) (x : X) :=
  Real.sin (tip K p f z x)

section
variable (K : ℝ) (p : X) {f : X → ℝ} (z : ℝ)

lemma tip_sm (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (tip K p f z) :=
  (contDiff_const.mul ((FCalc.dot p).contDiff.add hf)).add contDiff_const

lemma flag_sm (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (flag K p f z) :=
  (tip_sm K p z hf).sin

lemma tip_grad (hf : ContDiff ℝ ∞ f) (x : X) (i : Fin 4) :
    pd i (tip K p f z) x = K * (p i + pd i f x) := by
  unfold tip
  rw [pd_add_const, pd_const_mul]
  change K * pd i (⇑(FCalc.dot p) + f) x = _
  rw [pd_add (FCalc.dot p).differentiableAt (hf.differentiable (by decide) x), pd_clm]
  rw [← FCalc.r_dot, dotProduct_single, mul_one]

lemma flag_grad (hf : ContDiff ℝ ∞ f) (x : X) (i : Fin 4) :
    pd i (flag K p f z) x =
      K * Real.cos (tip K p f z x) * (p i + pd i f x) := by
  rw [pd]
  unfold flag
  rw [fderiv_sin ((tip_sm K p z hf).differentiable (by decide) x)]
  change _ * pd i (tip K p f z) x = _
  rw [tip_grad K p z hf]; ring

lemma flag_hess (hf : ContDiff ℝ ∞ f) (x : X) (i j : Fin 4) :
    hess (flag K p f z) x i j =
      K * Real.cos (tip K p f z x) * hess f x i j -
      (K^2 * flag K p f z x) * (p i + pd i f x) * (p j + pd j f x) := by
  have hd := (tip_sm K p z hf).differentiable (by decide) x
  have v := ((hf.contDiffAt (x := x)).pd j (m := 1)
    (by decide)).differentiableAt (by decide)
  have e : pd j (flag K p f z) =
      (fun y => K * Real.cos (tip K p f z y)) * (fun y => p j + pd j f y) :=
    funext fun _ => flag_grad K p z hf _ _
  unfold hess
  rw [e, pd_mul (hd.cos.const_mul K) (v.const_add _), pd_const_add, pd_const_mul]
  have ec : pd i (fun y => Real.cos (tip K p f z y)) x =
      -flag K p f z x * pd i (tip K p f z) x := by
    rw [pd, fderiv_cos hd]; rfl
  rw [ec, tip_grad K p z hf]; ring

lemma flag_box (hf : ContDiff ℝ ∞ f) (a : Mat 4 4) (x : X) :
    boxJet a (hess (flag K p f z) x) =
      K * Real.cos (tip K p f z x) * boxJet a (hess f x) -
      (K^2 * flag K p f z x) * ((a *ᵥ (p + grad f x)) ⬝ᵥ (p + grad f x)) := by
  simp only [boxJet, Matrix.mulVec, dotProduct, flag_hess K p z hf, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.add_apply, grad, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma wc_flag (L : X → LC I ℝ) (x : X) (ha : (L x).a.IsSymm)
    (hf : ContDiff ℝ ∞ f) {b : X → U I} (hb : ContDiff ℝ ∞ b) :
    wc L (fun y => flag K p f z y • b y) x =
      flag K p f z x • wc L b x -
      (K * Real.cos (tip K p f z x)) •
        split (L x) (p + grad f x) (hess f x) (b x) (grad b x) +
      ((K^2 * flag K p f z x) * (((L x).a *ᵥ (p + grad f x)) ⬝ᵥ
        (p + grad f x))) • b x := by
  rw [wc_split _ _ ha ((flag_sm K p z hf).contDiffAt.of_le (by decide))
    (hb.contDiffAt.of_le (by decide))]
  have e : grad (flag K p f z) x =
      (K * Real.cos (tip K p f z x)) • (p + grad f x) :=
    funext fun _ => flag_grad K p z hf x _
  unfold split
  rw [e, flag_box K p z hf]
  rw [hit_smul, Matrix.mulVec_smul, hit_smul, Matrix.smul_mulVec]
  module

end

/-! ## Pairing evolution algebra -/

section

/-- Cosine transport defect (to be *subtracted*). `g` gradient of the phase
correction; `m` the mismatch in vertical transport; `u` the velocity error. -/
def snag (l : LC I ℝ) (m : Matrix I I ℝ) (g : X) (h : Hess ℝ) (u : X)
    (b : U I) (db : Fin 4 → U I) : U I :=
  boxJet l.a h • b + (m + hit g l.b) *ᵥ b + (2:ℝ) • hit u db

lemma split_snag (l : LC I ℝ) (p : X) (q : ℝ) (g : X) (h : Hess ℝ)
    (D : Matrix I I ℝ) (b : U I) (db : Fin 4 → U I) :
    split l (p+g) h b db =
      (D *ᵥ b + (2*q) • db 0) +
      snag l (hit p l.b - D) g h ((l.a *ᵥ p - q • tick) + l.a *ᵥ g) b db := by
  unfold snag split
  rw [hit_add, Matrix.mulVec_add, hit_add, hit_add, hit_sub, hit_smul, hit_tick]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, mul_smul, smul_add, smul_sub]
  abel

lemma split_phase {a : Mat 4 4} (ha : a.IsSymm) (p g : X) (hp : p 0 = 0)
    {q iq : ℝ} (e : 2*q*iq = 1) :
    ((a *ᵥ (p+g)) ⬝ᵥ (p+g)) =
      (2*q) * (iq * (((a *ᵥ p - q • tick) + a *ᵥ g) ⬝ᵥ g +
        (a *ᵥ p - q • tick) ⬝ᵥ (p + g)) + g 0) := by
  have s : a *ᵥ g ⬝ᵥ p = a *ᵥ p ⬝ᵥ g := by
    have k := Matrix.vecMul_transpose a p
    rw [ha.eq] at k
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, k]
  rw [mul_add, ← mul_assoc, e, one_mul]
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, tick, single_dotProduct, hp, s]
  ring

/-- The pointwise algebra on the derivative of the transported test. -/
lemma step_algebra {L : X → LC I ℝ} {x : X} (ha : (L x).a.IsSymm)
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    {b : X → U I} (hb : ContDiff ℝ ∞ b)
    {K : ℝ} (hK : K ≠ 0)
    (p : X) (hp : p 0 = 0) (z : ℝ)
    {q iq : ℝ} (e : 2*q*iq = 1)
    (v : ℝ) (D : Matrix I I ℝ) :
    let g := grad f x
    let off := (L x).a *ᵥ p - q • tick
    let vel := off + (L x).a *ᵥ g
    let H := iq * (vel ⬝ᵥ g + off ⬝ᵥ (p + g))
    let cos := Real.cos (tip K p f z x)
    let sin := flag K p f z x
    (2*q) •
      ((-sin * (K*(v + g 0))) • b x +
        cos • (iq • (D *ᵥ b x) + grad b x 0)) =
    -(K⁻¹ • wc L (fun y => flag K p f z y • b y) x) +
      sin • ((K * (2*q) * (H - v)) • b x + K⁻¹ • wc L b x) -
      cos • snag (L x) (hit p (L x).b - D) g (hess f x) vel (b x) (grad b x) := by
  dsimp only
  rw [wc_flag K p z _ x ha hf hb, split_snag _ _ q _ _ D, split_phase ha _ _ hp e]
  rw [smul_add K⁻¹, smul_sub, smul_smul K⁻¹ (K*_),
      ← mul_assoc K⁻¹, inv_mul_cancel₀ hK, one_mul,
      smul_smul K⁻¹ (_ * (_ * _)), ← mul_assoc K⁻¹, ← mul_assoc K⁻¹,
      sq, ← mul_assoc K⁻¹, inv_mul_cancel₀ hK, one_mul]
  rw [smul_add (2*q), smul_comm (2*q) (Real.cos _),
    smul_add (2*q), smul_smul (2*q) iq, e]
  module

end

/-! ## Amplitude transport -/

/-- Smooth reduced representation of the wave and backward transport. All
fields are allowed to be arbitrary smooth extensions off the tube. -/
structure CruiseData (I : Type) extends RayData where
  L : Hy (X → LC I ℝ)
  /-- Matrix seen in transport. Close to `hit p L.b`. -/
  D : Hy (X → Matrix I I ℝ)
  /-- Vertical propagator from `x+r` back, times reciprocal of `2q` there. -/
  F : Hy (ℝ → X → Matrix I I ℝ)

structure Cruise (C : CruiseData I) (T : Tube W) (d : Hy ℝ) : Prop
    extends Tuned C.toRayData T d where
  principal : Ev (∀ x, (C.L x).a = C.a x)
  L_sm : Sm C.L
  D_sm : Sm C.D
  F_sm : Joint C.F
  coef {x : Hy X} : Ev (x ∈ T.box) → SJ W.sub 1 C.L x
  match_dir {x : Hy X} : Ev (x ∈ T.box) →
    SJ W.sub d (fun y => hit C.p (C.L y).b - C.D y) x
  path {r : Hy ℝ} {x : Hy X} : Ev (x ∈ T.box) → Ev (0 ≤ r) →
    Ev (slide r x ∈ T.box) →
    SJ W.sub 1 (C.F r) x ∧ Ev (HasStep C.F r x (C.iq x • (C.D x * C.F r x)))
  start {x : Hy X} : Ev (x ∈ T.box) →
    Ev (∀ v, C.F 0 x *ᵥ v = C.iq x • v)

/-- Test amplitudes. No cutoff needed at the lower edge of the tube.
The terminal time `t` will be ≤ hi but may even be below lo. -/
structure Amp (T : Tube W) (t m : Hy ℝ) (a : Hy (X → E)) : Prop where
  sm : Sm a
  quiet : Ev (∀ x, ¬ (x 0 ≤ t ∧ sp x ∈ T.aperture) → a =ᶠ[𝓝 x] 0)
  jet {x : Hy X} : Ev (x ∈ T.zone t) → SJ W.sub m a x

structure Tone (T : Tube W) (t d : Hy ℝ) (φ : Hy (X → ℝ)) : Prop where
  sm : Sm φ
  jet {x : Hy X} : Ev (x ∈ T.zone t) → SJ W.sub d φ x

variable {t r : Hy ℝ} {x : Hy X} {C : CruiseData I} {a : Hy (X → U I)}

lemma Amp.mem {m : Hy ℝ} (h : Amp T t m a) (hx : Ev (a x ≠ 0)) :
    Ev (x 0 ≤ t ∧ sp x ∈ T.aperture) :=
  filter_all _ => by_contra fun n => (¡hx) ((¡h.quiet) _ n).eq_of_nhds

def CruiseData.carry (C : CruiseData I) (a : Hy (X → U I)) : Hy (ℝ → X → U I) :=
  fun r y => C.F r y *ᵥ a (slide r y)

lemma Cruise.carry_sm (h : Cruise C T d) (ha : Sm a) : Joint (C.carry a) :=
  filter_all _ => cd_bil FCalc.mulVec ¡h.F_sm
    ((¡ha).comp ((contDiff_fst.smul contDiff_const).add contDiff_snd))

lemma Cruise.carry (h : Cruise C T d) (ht : Ev (t ≤ T.hi))
    (ha : Amp T t 1 a) (hr : Ev (0 ≤ r)) :
    Amp T (t-r) 1 (C.carry a r) where
  sm := (h.carry_sm ha.sm).slice r
  quiet := by
    filter_upwards [ha.quiet] with i q x hx
    have g : ¬ ((slide r x) 0 ≤ t ∧ sp (slide r x) ∈ T.aperture) := by
      rwa [slide_time, slide_sp, ← le_sub_iff_add_le']
    have p : ContinuousAt (slide r) x := continuousAt_const.add continuousAt_id
    filter_upwards [p.eventually (q _ g)] with y e
    change _ *ᵥ a (slide r y) = 0
    rw [e, Pi.zero_apply, Matrix.mulVec_zero]
  jet {x} hx := by
    have s : T.Slice t r x := ⟨hr, ht, hx⟩
    have j := (h.path s.box hr (Tube.zone_mono s.endpt ht)).1
    unfold CruiseData.carry
    fjgrow [j, sj_slide (ha.jet s.endpt)]

lemma Cruise.carry_step (h : Cruise C T d) (ht : Ev (t ≤ T.hi))
    (ha : Amp T t 1 a) (hr : Ev (0 ≤ r)) (hx : Ev (x ∈ T.box)) :
    Ev (HasStep (C.carry a) r x (C.iq x • (C.D x *ᵥ C.carry a r x))) := by
  unfold HasStep CruiseData.carry
  simp only [slide_slide, add_sub_cancel]
  by_cases z : Ev (a (slide r x) = 0)
  · filter_upwards [z] with i e
    simp only [e, Matrix.mulVec_zero, smul_zero]
    exact hasDerivAt_const r _
  have b : Ev (slide r x ∈ T.box) := by
    filter_upwards [hx, hr, ha.mem (ev_not.mpr z), ht] with i ⟨p, _, _⟩ r ⟨q, w⟩ t
    exact ⟨by rw [slide_time]; linarith, q.trans t, w⟩
  filter_upwards [(h.path hx hr b).2] with i k
  rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec]
  unfold HasStep at k
  exact (FCalc.mulVec.flip (a (slide r x))).hasFDerivAt.comp_hasDerivAt r k

def banner (K : ℝ) (p : X) (φ : X → ℝ) (z : ℝ) (b : X → E) (x : X) : E :=
  Real.cos (tip K p φ z x) • b x

lemma banner_lag (K : ℝ) (p : X) (φ : X → ℝ) (z : ℝ) (b : X → E) :
    banner K p φ (z-π/2) b = fun x => flag K p φ z x • b x := by
  funext x
  rw [banner, tip, ← add_sub_assoc, Real.cos_sub_pi_div_two]; rfl

lemma banner_sm {b : X → E} {φ : X → ℝ} (sb : ContDiff ℝ ∞ b)
    (sφ : ContDiff ℝ ∞ φ) (K : ℝ) (p : X) (z : ℝ) :
    ContDiff ℝ ∞ (banner K p φ z b) :=
  (tip_sm K p z sφ).cos.smul sb

lemma Sm.grad {g : Hy (X → E)} (h : Sm g) : Sm (SmoothBranching.grad g) :=
  h.mono fun s => contDiff_iff_contDiffAt.mpr fun _ => s.contDiffAt.grad (by decide)

lemma Sm.hess {g : Hy (X → E)} (h : Sm g) : Sm (WJ.hess g) :=
  h.mono fun s => contDiff_iff_contDiffAt.mpr fun _ => hess_cd s.contDiffAt (by decide)

lemma sm_wc {L : Hy (X → LC I ℝ)} (s : Sm L) (g : Sm a) : Sm (wc L a) :=
  filter_all _ => contDiff_iff_contDiffAt.mpr fun _ =>
    wc_cd (¡s).contDiffAt (¡g).contDiffAt (by decide)

namespace CruiseData

def eve (C : CruiseData I) (W : Scale) (φ v : Hy (X → ℝ))
    (b : Hy (X → U I)) : Hy (X → U I) :=
  fun x => (W.K * (2*C.q x) * (C.H φ x - v x)) • b x + W.K⁻¹ • wc C.L b x

def morn (C : CruiseData I) (φ : Hy (X → ℝ)) (b : Hy (X → U I)) :
    Hy (X → U I) :=
  fun x => snag (C.L x) (hit C.p (C.L x).b - C.D x)
    (grad φ x) (hess φ x) (C.velocity φ x) (b x) (grad b x)

end CruiseData

lemma wc_silent {u : X → U I} {x : X} (hu : u =ᶠ[𝓝 x] 0)
    (L : X → LC I ℝ) : wc L u =ᶠ[𝓝 x] 0 :=
  hu.eventuallyEq_nhds.mono fun _ e => (wc_congr rfl e).trans (wc_zero _)

lemma grad_silent {u : X → E} {x : X} (hu : u =ᶠ[𝓝 x] 0) :
    grad u =ᶠ[𝓝 x] 0 :=
  hu.eventuallyEq_nhds.mono fun _ e => (grad_congr e).trans (funext fun _ => pd_zero)

variable {φ : Hy (X → ℝ)} {f v : Hy (ℝ → X → ℝ)}
variable {b : Hy (X → U I)}

lemma Cruise.eve (h : Cruise C T d) (ht : Ev (t ≤ T.hi)) (hr : Ev (0 ≤ r))
    (k : Kite C.toRayData T d t (W.K⁻¹*d) φ f v) (hb : Amp T (t-r) 1 b) :
    Amp T (t-r) d (C.eve W (f r) (v r) b) where
  sm := by
    filter_upwards [hb.sm, sm_wc h.L_sm hb.sm, h.q_sm,
      (h.toTuned.H_joint k.sm).slice r, k.v_sm.slice r] with i sb sw sq sh sv
    exact (((contDiff_const.mul (contDiff_const.mul sq)).mul (sh.sub sv)).smul sb).add
      ((contDiff_const (c := (W.K:ℝ)⁻¹)).smul sw)
  quiet := by
    filter_upwards [hb.quiet] with i g x hx
    filter_upwards [g x hx, wc_silent (g x hx) C.L] with y e e'
    simp only [CruiseData.eve, e, e', Pi.zero_apply, smul_zero, add_zero]
  jet {x} hx := by
    have s : T.Slice t r x := ⟨hr, ht, hx⟩
    unfold CruiseData.eve wc
    fjgrow [(h.good x s.box).q, (k.bound s).2, hb.jet hx, (hb.jet hx).j2,
      h.coef s.box, W.K_pos, h.lower]

lemma Cruise.morn (h : Cruise C T d) (ht : Ev (t ≤ T.hi))
    (p : Tone T t d φ) (hb : Amp T t 1 b) :
    Amp T t d (C.morn φ b) where
  sm := by
    filter_upwards [h.L_sm, h.a_sm, h.D_sm, h.toTuned.off_sm,
      p.sm.grad, p.sm.hess, hb.sm, hb.sm.grad] with i l a d o v w b g
    have s := l.snd.fst
    have vel := o.add (cd_bil FCalc.mulVec a v)
    exact (((cd_bil (boxJetL ℝ) l.fst w).smul b).add
      (cd_bil FCalc.mulVec (((cd_bil hit contDiff_const s).sub d).add
        (cd_bil hit v s)) b)).add
      ((contDiff_const (c := (2:ℝ))).smul (cd_bil hit vel g))
  quiet := by
    filter_upwards [hb.quiet] with i q x hx
    filter_upwards [q x hx, grad_silent (q x hx)] with y e e'
    simp only [CruiseData.morn, snag, e, e', Pi.zero_apply, smul_zero,
      Matrix.mulVec_zero, map_zero, add_zero]
  jet {x} hx := by
    have s : Ev (x ∈ T.box) := Tube.zone_mono hx ht
    unfold CruiseData.morn snag
    fjgrow [h.match_dir s, h.coef s, (p.jet hx).grad, (p.jet hx).hess, hb.jet hx,
      (hb.jet hx).grad, (h.good x s).velocity (p.jet hx)]

/-- A backward transport cylinder, relating hyperbolic differentiation
to the derivative in an extra elapsed-time parameter r. -/
structure Shuttle (C : CruiseData I) (T : Tube W) (d t : Hy ℝ)
    (φ : Hy (X → ℝ)) (a : Hy (X → U I)) (z : Hy ℝ)
    (g : Hy (ℝ → X → U I)) : Prop where
  sm : Joint g
  init : Ev (∀ x ∈ T.box, g 0 x = banner W.K C.p φ z a x)
  halt : Ev (∀ x ∈ T.box, g (T.hi - T.lo + 1) x = 0)
  step {r : Hy ℝ} : Ev (0 ≤ r) →
    ∃ (f : Hy (X → ℝ)) (b c e : Hy (X → U I)), Tone T (t-r) d f ∧ Amp T (t-r) 1 b ∧
      Amp T (t-r) d c ∧ Amp T (t-r) d e ∧
      Ev (∀ x ∈ T.box, HasDerivAt (fun s => g s x)
        (-(W.K⁻¹ • wc C.L (banner W.K C.p f (z-π/2) b) x) +
          banner W.K C.p f (z-π/2) c x - banner W.K C.p f z e x) r)

def CruiseData.ship (C : CruiseData I) (W : Scale)
    (a : Hy (X → U I)) (f : Hy (ℝ → X → ℝ)) (z : Hy ℝ) :
    Hy (ℝ → X → U I) :=
  fun s x => (2*C.q x) • banner W.K C.p (f s) z (C.carry a s) x

theorem Cruise.deriv (h : Cruise C T d) (ht : Ev (t ≤ T.hi))
    (ha : Amp T t 1 a) (z : Hy ℝ)
    (k : Kite C.toRayData T d t (W.K⁻¹*d) φ f v)
    (hr : Ev (0 ≤ r)) (hx : Ev (x ∈ T.box)) :
    Ev (let b := C.carry a r
        HasDerivAt (fun s => C.ship W a f z s x)
          (-(W.K⁻¹ • wc C.L (banner W.K C.p (f r) (z-π/2) b) x) +
            banner W.K C.p (f r) (z-π/2) (C.eve W (f r) (v r) b) x -
            banner W.K C.p (f r) z (C.morn (f r) b) x) r) := by
  have s := h.good x hx
  have sm := h.carry_sm ha.sm
  filter_upwards [h.carry_step ht ha hr hx, k.step, k.sm, sm, s.inv, s.symm,
    h.p_time, h.principal, W.K_pos, k.sm.slice r, sm.slice r]
    with i lb lf df db inv sym t eq kp sf sb
  have p := (lf r x).deriv (df.differentiable (by decide) _)
  have q := lb.deriv (db.differentiable (by decide) _)
  dsimp only
  rw [banner_lag, banner_lag]
  have j := (((p.const_add (C.p ⬝ᵥ x)).const_mul W.K).add_const z).cos
  have D := (j.smul q).const_smul (2*C.q x)
  have sym' : (C.L x).a.IsSymm := (eq x).symm ▸ sym
  have E := step_algebra sym' sf sb kp.ne' C.p t z inv (v r x) (C.D x)
  rw [eq x] at E
  apply D.congr_deriv
  rw [add_comm]
  exact E

theorem Cruise.board (h : Cruise C T d) (ht : Ev (t ≤ T.hi))
    (p : Tone T t d φ) (ha : Amp T t 1 a) (z : Hy ℝ) :
    ∃ g : Hy (ℝ → X → U I), Shuttle C T d t φ a z g := by
  obtain ⟨f, v, k⟩ := h.toTuned.fly p.sm (fun _ => p.jet)
  refine ⟨C.ship W a f z, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.q_sm, k.sm, h.carry_sm ha.sm] with i q s c
    have b := (FCalc.dot C.p).contDiff.comp (contDiff_snd (E := ℝ) (n := ∞))
    have u := ((((contDiff_const (c := (W.K:ℝ))).mul (b.add s)).add
      (contDiff_const (c := (z:ℝ)))).cos).smul c
    exact ((contDiff_const (c := (2:ℝ))).mul (q.comp contDiff_snd)).smul u
  · refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [k.init, h.start hx, (h.good x hx).inv] with i p m e
    rw [CruiseData.ship, p, banner, CruiseData.carry, slide_zero, m, smul_comm,
      smul_smul (2*_ : ℝ), e, one_smul]
    rfl
  · filter_upwards [ha.quiet, ht] with i q l x hx
    have e : ¬ (slide (T.hi - T.lo + 1) x 0 ≤ t) := by
      rw [slide_time]
      linarith [hx.1]
    rw [CruiseData.ship, banner, CruiseData.carry,
      (q _ fun n => e n.1).eq_of_nhds, Pi.zero_apply, Matrix.mulVec_zero, smul_zero, smul_zero]
  · intro r hr
    have s : Tone T (t-r) d (f r) :=
      ⟨k.sm.slice _, fun hx => (k.bound ⟨hr, ht, hx⟩).1⟩
    have c := h.carry ht ha hr
    have le : Ev (t - r ≤ T.hi) :=
      filter_all _ => (sub_le_self _ ¡hr).trans ¡ht
    refine ⟨_, _, _, _, s, c, h.eve ht hr k c, h.morn le s c,
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_⟩
    exact h.deriv ht ha z k hr hx

/-! ## Against a solution -/

lemma Tube.bound (T : Tube W) :
    Ev (T.box ⊆ Metric.closedBall (tx T.lo 0) (T.hi - T.lo + |T.rad|)) := by
  filter_upwards [T.bounded] with i h x hx
  obtain ⟨k, m, n⟩ := hx
  rw [Metric.mem_closedBall, dist_eq_norm, ← tx_sp x, ← tx_sub, norm_tx,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr k), sub_zero]
  exact max_le (by linarith [abs_nonneg (T.rad:ℝ)])
    (by linarith [h _ n, le_abs_self (T.rad:ℝ)])

lemma Tube.compact (T : Tube W) : Ev (IsCompact T.box) := by
  filter_upwards [T.bound, T.closed] with i b c
  have p : Continuous (fun x:X => x 0) := continuous_apply _
  exact (isCompact_closedBall _ _).of_isClosed_subset
    ((isClosed_le continuous_const p).inter ((isClosed_le p continuous_const).inter
      (c.preimage (spCLM _).continuous))) b

lemma Tube.vol (T : Tube W) : volume.real T.box ≲[W.sub] 1 := by
  have e : Ev (volume.real T.box ≤ (2*(T.hi - T.lo + |T.rad|))^4) := by
    filter_upwards [T.bound, T.le] with i b l
    refine (measureReal_mono b (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq ?_
    rw [measureReal_def, Real.volume_pi_closedBall _
      (add_nonneg (sub_nonneg.mpr l) (abs_nonneg _)), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  have n : Ev (0 ≤ volume.real T.box) := .of_forall measureReal_nonneg
  ugrow [n, e, T.size, T.rad_size]

variable {A : Hy ℝ}

lemma over_box {g : Hy (X → E)}
    (h : ∀ x : Hy X, Ev (x ∈ T.box) → ‖g x‖ ≲[W.sub] A) :
    ‖∫ x in T.box, g x‖ ≲[W.sub] A := by
  obtain ⟨b, k, _, l⟩ := W.sub.uniform (· ∈ T.box) (fun x => ‖g x‖) (fun _ => A) h
  have e : Ev (‖∫ x in T.box, g x‖ ≤ b * |A| * volume.real T.box) :=
    filter_all _ => norm_setIntegral_le_of_norm_le_const (¡T.compact).measure_lt_top fun x hx =>
      (le_abs_self _).trans ((¡l) _ hx)
  ugrow [W.sub.bound_one.mpr k, e, T.vol]

lemma back_gain {g : Hy (ℝ → ℝ)} {r : Hy ℝ}
    (l : Ev (0 ≤ r)) (size : r ≲[W.sub] 1) (halt : Ev (g r = 0))
    (h : ∀ s : Hy ℝ, Ev (0 ≤ s) → Ev (DifferentiableAt ℝ g s) ∧ deriv g s ≲[W.sub] A) :
    g 0 ≲[W.sub] A := by
  obtain ⟨b, k, _, p⟩ := W.sub.uniform (0 ≤ ·) (deriv g) (fun _ => A) (fun s hs => (h s hs).2)
  have d : Ev (∀ s, 0 ≤ s → DifferentiableAt ℝ g s) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hs => (h _ hs).1
  have e : Ev (‖g 0‖ ≤ b * |A| * ‖r‖) := by
    filter_upwards [l, d, p, halt] with i l d p z
    simpa only [z, zero_sub, norm_neg, sub_zero] using
      (convex_Ici 0).norm_image_sub_le_of_norm_deriv_le d p (le_refl (0:ℝ)) l
  ugrow [size, W.sub.bound_one.mpr k, e]

def pair (s : Set X) (u v : X → U I) :=
  ∫ x in s, u x ⬝ᵥ v x

lemma pair_smul (s : Set X) (u v : X → U I) (c : ℝ) :
    pair s u (fun x => c • v x) = c • pair s u v := by
  simp only [pair, dotProduct_smul, integral_smul]

lemma pair_derive {s : Set X} {g : ℝ → X → U I} {u a b c : X → U I} {r K : ℝ}
    (hs : IsCompact s) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (e : ∀ x ∈ s, HasDerivAt (fun t => g t x) (-(K • a x) + b x - c x) r) :
    HasDerivAt (fun t => pair s u (g t))
      (-(K * pair s u a) + pair s u b - pair s u c) r := by
  have int {v : X → U I} (hv : ContDiff ℝ ∞ v) :
      IntegrableOn (fun x => u x ⬝ᵥ v x) s :=
    (cd_bil FCalc.dot hu hv).continuous.continuousOn.integrableOn_compact hs
  have d := hasDerivAt_setIntegral_compact (μ := volume) (x := r)
    (f := fun t x => u x ⬝ᵥ g t x) hs
    (fun _ _ => (cd_bil FCalc.dot (hu.comp contDiff_snd) hg).contDiffAt.of_le (by decide))
  unfold pair
  apply d.congr_deriv
  rw [← integral_const_mul, ← integral_neg,
    ← integral_add _ (int hb), ← integral_sub _ (int hc)]
  rotate_left
  · exact (((int ha).const_mul K).neg).add (int hb)
  · exact ((int ha).const_mul K).neg
  refine setIntegral_congr_fun hs.measurableSet fun x hx => ?_
  simpa only [Function.comp_def, smul_eq_mul, ← FCalc.r_dot, dotProduct_sub, dotProduct_add,
    dotProduct_neg, dotProduct_smul] using
    ((FCalc.dot (u x)).hasFDerivAt.comp_hasDerivAt r (e x hx)).deriv

variable {u : Hy (X → U I)}

lemma Amp.scale (h : Amp T t A a) {M N : Hy ℝ} (p : M*A ≲[W.sub] N) :
    Amp T t N (fun x => M • a x) where
  sm := h.sm.mono fun s => (contDiff_const (c := (M:ℝ))).smul s
  quiet := h.quiet.mono fun q x hx =>
    (q x hx).mono fun y e => (congrArg (M • ·) e).trans (smul_zero _)
  jet hx := by fjgrow [h.jet hx, p]

structure Signal (C : CruiseData I) (T : Tube W) (d A : Hy ℝ)
    (u : Hy (X → U I)) : Prop where
  sm : Sm u
  bound {x : Hy X} : Ev (x ∈ T.box) → ‖u x‖ ≲[W.sub] A
  price : A ≐[W.poly] 1
  wave {t : Hy ℝ} {φ : Hy (X → ℝ)} {a : Hy (X → U I)} :
    Ev (t ≤ T.hi) → Tone T t d φ → Amp T t 1 a → ∀ z : Hy ℝ,
    pair T.box u (wc C.L (banner W.K C.p φ z a)) ≺[W.poly] 1

def Cost (C : CruiseData I) (T : Tube W) (d : Hy ℝ)
    (u : Hy (X → U I)) (A : Hy ℝ) : Prop :=
  ∀ {t : Hy ℝ} {φ : Hy (X → ℝ)} {a : Hy (X → U I)},
    Ev (t ≤ T.hi) → Tone T t d φ → Amp T t 1 a → ∀ z : Hy ℝ,
    pair T.box u (banner W.K C.p φ z a) ≲[W.sub] A

lemma Amp.box {m : Hy ℝ} (ha : Amp T t m a) (hx : Ev (x ∈ T.box)) :
    ‖a x‖ ≲[W.sub] m := by
  by_cases z : Ev (a x = 0)
  · vgrow [z]
  exact (ha.jet (x := x) (filter_all _ => ⟨(¡hx).1, ¡(ha.mem (ev_not.mpr z))⟩)).val

lemma banner_bound (ha : Amp T t A a) (z : Hy ℝ) (hx : Ev (x ∈ T.box)) :
    ‖banner W.K C.p φ z a x‖ ≲[W.sub] A := by
  have b : Ev (|Real.cos (tip W.K C.p φ z x)| ≤ 1) := .of_forall (Real.abs_cos_le_one _)
  unfold banner
  vgrow [b, ha.box hx]

lemma Signal.start (s : Signal C T d A u) : Cost C T d u A := by
  intro _ φ a _ _ ha z
  have j : ‖pair T.box u (banner W.K C.p φ z a)‖ ≲[W.sub] A := by
    apply over_box
    intro x hx
    fvgrow [s.bound hx, banner_bound (C := C) (φ := φ) ha z hx]
  ugrow [j]

variable {M : Hy ℝ}

lemma Cost.test (h : Cost C T d u A) (ht : Ev (t ≤ T.hi))
    (p : Tone T t d φ) (ha : Amp T t M a) (n : Ev (M ≠ 0)) (z : Hy ℝ) :
    pair T.box u (banner W.K C.p φ z a) ≲[W.sub] M*A := by
  have j := h ht p (ha.scale (M := M⁻¹) (by ugrow [])) z
  have e : Ev (pair T.box u (banner W.K C.p φ z (fun x => M⁻¹ • a x)) =
      M⁻¹ * pair T.box u (banner W.K C.p φ z a)) := by
    filter_upwards with i
    rw [← smul_eq_mul, ← pair_smul]
    exact congrArg _ (funext fun _ => smul_comm ..)
  ugrow [e, j, n]

lemma Sm.banner (p : Sm φ) (ha : Sm a) (z : Hy ℝ) :
    Sm (Gap.banner W.K C.p φ z a) :=
  filter_all _ => banner_sm ¡ha ¡p _ _ _

variable {z : Hy ℝ} {g : Hy (ℝ → X → U I)}

lemma Shuttle.paired_step (s : Shuttle C T d t φ a z g) (ht : Ev (t ≤ T.hi))
    (k : Signal C T d A u) (h : Cost C T d u M) (m : M ≐[W.poly] 1)
    (l : Cruise C T d) (hr : Ev (0 ≤ r)) :
    Ev (DifferentiableAt ℝ (fun t => pair T.box u (g t)) r) ∧
    deriv (fun t => pair T.box u (g t)) r ≲[W.sub] d * M := by
  obtain ⟨f, b, c, e, p, hb, hc, he, v⟩ := s.step hr
  let y : Hy ℝ := z - π/2
  have j : Ev (HasDerivAt (fun t => pair T.box u (g t))
      (-(W.K⁻¹ * pair T.box u (wc C.L (banner W.K C.p f y b))) +
        pair T.box u (banner W.K C.p f y c) -
        pair T.box u (banner W.K C.p f z e)) r) := by
    have sb := sm_wc l.L_sm (p.sm.banner (C := C) (W := W) hb.sm y)
    exact filter_all _ => pair_derive ¡T.compact ¡s.sm ¡k.sm ¡sb
      (banner_sm ¡hc.sm ¡p.sm _ _ _) (banner_sm ¡he.sm ¡p.sm _ _ _) ¡v
  refine ⟨j.mono (fun h => h.differentiableAt), ?_⟩
  have t' : Ev (t-r ≤ T.hi) := filter_all _ => (sub_le_self _ ¡hr).trans ¡ht
  have n : Ev (d ≠ 0) := by ugrow [l.lower, W.K_pos]
  ugrow [j.mono (fun h => h.deriv), k.wave t' p hb y, h.test t' p hc n y, h.test t' p he n z,
    l.lower, W.sub_le, m]

lemma Signal.improve (s : Signal C T d A u) (l : Cruise C T d)
    (h : Cost C T d u M) (m : M ≐[W.poly] 1) :
    Cost C T d u (d*M) := by
  intro t φ a ht p ha z
  obtain ⟨g, k⟩ := l.board ht p ha z
  have e : Ev (pair T.box u (banner W.K C.p φ z a) = pair T.box u (g 0)) := by
    filter_upwards [k.init, T.compact] with i e c
    exact setIntegral_congr_fun c.measurableSet (fun x hx => congrArg _ (e x hx).symm)
  have f : Ev (pair T.box u (g (T.hi-T.lo+1)) = 0) := by
    filter_upwards [k.halt, T.compact] with i e c
    refine (setIntegral_congr_fun c.measurableSet (g := fun _ => 0) ?_).trans (integral_zero _ _)
    intro x hx
    exact (congrArg _ (e x hx)).trans (dotProduct_zero _)
  have b := back_gain (W := W) (r := T.hi - T.lo + 1)
    (by ugrow [T.le]) (by ugrow [T.size])
    (g := fun r => pair T.box u (g r)) f (fun _ => k.paired_step ht s h m l)
  ugrow [e, b]

/-- Modulated-test version of exterior gap propagation.

If pairing `u` against the wave operator applied to modulated tests
has negligible result (the `Signal.wave` hypothesis), then pairing
against the tests themselves has negligible result as well.
See `Shuttle` for the intermediate identity.
-/
theorem Signal.gap (s : Signal C T d A u) (l : Cruise C T d)
    (ht : Ev (t ≤ T.hi)) (p : Tone T t d φ) (ha : Amp T t 1 a) (z : Hy ℝ) :
    pair T.box u (banner W.K C.p φ z a) ≺[W.poly] 1 := by
  have j (n : ℕ) : Cost C T d u (d^n * A) ∧ d^n * A ≐[W.poly] 1 := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      exact ⟨s.start, s.price⟩
    | succ n ih =>
      simp only [pow_succ', mul_assoc]
      exact ⟨s.improve l ih.1 ih.2, by ugrow [ih.2, l.lower, W.K_poly, l.tiny, W.sub_le]⟩
  exact all_power l.tiny s.price.1 (fun n => (j n).1 ht p ha z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap
