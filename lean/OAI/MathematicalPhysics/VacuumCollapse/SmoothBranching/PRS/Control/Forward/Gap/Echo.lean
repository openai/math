module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap.Kite
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Gap propagation: getting the weak equation

We switch the signal on via a smooth multiplier with derivative supported
in a collar. The initial gap is given there. Use Green's identity to verify
`Signal.wave` in `Microphone.signal`. Sources with tame jets are invisible
by elementary integration by parts.

Also defines the broad test class `Note` (with derivatives priced at a
frequency a power gain below carrier). A small tilt in the oscillation
can be absorbed by a test in this class.

See PRS III.H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap

open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll Ultra.Grow

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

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

variable {b : Budget} {h A B d : Hy ℝ} {x : Hy X}

/-! ## Broad tests -/

lemma diff_near {f : E → F} {z : E} (h : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
  ((h.of_le (m := 1) (by decide)).eventually (by decide)).mono
    fun _ k => k.differentiableAt (by decide)

lemma SJ.gain {z : Hy E} {f : Hy (E → F)} {g : Hy (F → G)}
    (hf : SJ b A (fun y => f y - f z) z) (k : A ≲[b] 1)
    (hg : SJ b B g (f z)) :
    SJ b (B*A) (fun y => g (f y) - g (f z)) z := by
  have s : Ev (ContDiffAt ℝ ∞ f z) :=
    hf.sm.mono fun h => by simpa using h.add (contDiffAt_const (c := f z))
  have t : Ev (ContDiffAt ℝ ∞ (fun y => g (f y) - g (f z)) z) :=
    filter_all _ => ((¡hg.sm).comp z ¡s).sub contDiffAt_const
  refine ⟨?_, fun _ => t⟩
  rintro (_|n)
  · exact .of_order_zero (t.mono fun h => h.of_le (by decide)) (by simp; ugrow [])
  have j := JAt.bilinear (ContinuousLinearMap.compL ℝ E F G)
    (hg.fderiv.comp_centered (hf.mono k)) hf.fderiv
  refine JetAt.of_hasFDerivAt (j.jet n) (by simp; ugrow []) ?_
  filter_upwards [s, hg.sm] with i a c
  filter_upwards [diff_near a, a.continuousAt.eventually (diff_near c)] with y u v
  rw [fderiv_sub_const]
  exact (v.hasFDerivAt.comp _ u.hasFDerivAt).sub_const _

lemma mag_gain {f : Hy (X → E)} (hf : SJ b A f x) (hh : h ≲[b] 1) :
    Magnify b h h x (A*h) (fun y => f y - f x) := by
  have j := SJ.gain (f := zoom h h x) (z := 0) (by
    simp only [zoom_zero]; exact Magnify.centered x (.refl _) (.refl _)) hh
    (g := f) (by simpa only [zoom_zero])
  simpa only [zoom_zero] using j

lemma mag_twist {φ : Hy (X → ℝ)} (p : SJ b d φ x)
    (hh : h ≲[b] 1) {K : Hy ℝ} (k : K*(d*h) ≲[b] 1) (z : Hy ℝ) :
    Magnify b h h x 1 (fun y => Real.cos (K * φ y + z)) := by
  apply ((sj_trig _).1.mono_budget (Budget.base_le b)).comp_centered
  simp only [add_sub_add_right_eq_sub, ← mul_sub, zoom_zero]
  fjgrow [mag_gain p hh, k]

structure Pitch (W : Scale) (h : Hy ℝ) : Prop where
  small : h ≲[W.sub] 1
  large : W.K⁻¹ ≺[W.sub] h

lemma Pitch.ne (p : Pitch W h) : Ev (h ≠ 0) := by ugrow [p.large]

lemma Pitch.poly (p : Pitch W h) : h ≐[W.poly] 1 := by
  ugrow [p.large, p.small, W.sub_le, W.K_poly]

/-- Smooth test supported in s with amplitude ≤ A and derivatives
allowed at frequency 1/h (typically below carrier as in `Pitch`). -/
structure Note (W : Scale) (s : Hy (Set X)) (h A : Hy ℝ) (a : Hy (X → E)) : Prop where
  sm : Sm a
  supp : Ev (tsupport a ⊆ s)
  jet (x : Hy X) : Magnify W.sub h h x A a

lemma tsupp {D R : Type} [TopologicalSpace D] [Zero R] {f : D → R} {s : Set D}
    (h : ∀ x ∉ s, f =ᶠ[𝓝 x] 0) : tsupport f ⊆ s :=
  fun x hx => by_contra fun n => notMem_tsupport_iff_eventuallyEq.mpr (h x n) hx

lemma cast_off {D R : Type} [TopologicalSpace D] [Zero R] {f : D → R} {s : Set D}
    (h : tsupport f ⊆ s) {x : D} (k : x ∉ s) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun t => k (h t)

lemma cast_pd {f : X → E} {s : Set X} (h : tsupport f ⊆ s) (i : Fin 4) :
    tsupport (pd i f) ⊆ s :=
  tsupp fun _ hx => (grad_silent (cast_off h hx)).mono fun _ e => congrFun e i

variable {s : Hy (Set X)} {T : Tube W} {a : Hy (X → E)}

lemma Note.make (sa : Sm a) (ta : Ev (tsupport a ⊆ s))
    (j : ∀ x : Hy X, Ev (x ∈ tsupport a) → Magnify W.sub h h x A a) :
    Note W s h A a where
  sm := sa
  supp := ta
  jet x := by
    by_cases e : Ev (x ∈ tsupport a)
    · exact j _ e
    have z : Magnify W.sub h h x A (fun _ => (0:E)) := .zero
    exact z.local_eq ((ev_not.mpr e).mono fun n => notMem_tsupport_iff_eventuallyEq.mp n)

lemma Note.deriv (ha : Note W s h A a) (n : Ev (h ≠ 0)) (i : Fin 4) :
    Note W s h (A/h) (pd i a) where
  sm := ha.sm.mono fun f => contDiff_iff_contDiffAt.mpr fun _ =>
    f.contDiffAt.pd i (by decide)
  supp := ha.supp.mono fun t => cast_pd t i
  jet x := (ha.jet x).pd_le n n (.refl _) i

lemma Note.map (ha : Note W s h A a) (L : E →L[ℝ] F) :
    Note W s h A (fun x => L (a x)) where
  sm := ha.sm.mono fun f => L.contDiff.comp f
  supp := ha.supp.mono fun t => tsupp fun _ hx =>
    (cast_off t hx).mono fun _ e => (congrArg L e).trans (map_zero _)
  jet x := (ha.jet x).map L

lemma supported_int {f : X → E} {s : Set X} (h : tsupport f ⊆ s) :
    (∫ x, f x) = ∫ x in s, f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => (cast_off h hx).eq_of_nhds)).symm

/-! ## Linear modulation and decay -/

def hum (ξ : X) (z : ℝ) (x : X) := Real.cos (ξ ⬝ᵥ x + z)

def hum_int (ξ : X) (z : ℝ) (f : X → ℝ) := ∫ x, hum ξ z x * f x

lemma hum_sm (ξ : X) (z : ℝ) : ContDiff ℝ ∞ (hum ξ z) :=
  ((FCalc.dot ξ).contDiff.add contDiff_const).cos

lemma hum_lag (ξ : X) (z : ℝ) (x : X) :
    hum ξ (z-π/2) x = Real.sin (ξ ⬝ᵥ x + z) := by
  rw [hum, ← add_sub_assoc, Real.cos_sub_pi_div_two]

lemma hum_pd (ξ : X) (z : ℝ) (x : X) (i : Fin 4) :
    pd i (hum ξ (z-π/2)) x = ξ i * hum ξ z x := by
  rw [funext (hum_lag ξ z)]
  change pd i (fun y => Real.sin (FCalc.dot ξ y + z)) x = _
  rw [pd, fderiv_sin ((FCalc.dot ξ).differentiableAt.add_const z)]
  change hum ξ z x * pd i (fun y => FCalc.dot ξ y + z) x = _
  rw [pd_add_const, pd_clm, ← FCalc.r_dot, dotProduct_single, mul_one, mul_comm]

lemma hum_ibp {f : X → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (ξ : X) (z : ℝ) (i : Fin 4) :
    ξ i * hum_int ξ z f = -hum_int ξ (z-π/2) (pd i f) := by
  have cp : HasCompactSupport (pd i f) :=
    cf.of_isClosed_subset (isClosed_tsupport _) (cast_pd (Subset.refl _) i)
  have sp : ContDiff ℝ ∞ (pd i f) :=
    contDiff_iff_contDiffAt.mpr fun _ => sf.contDiffAt.pd i (by decide)
  have int {g : X → ℝ} (sg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) (w : ℝ) :
      Integrable (fun x => hum ξ w x * g x) :=
    ((hum_sm ξ w).continuous.mul sg.continuous).integrable_of_hasCompactSupport cg.mul_left
  let k := z-π/2
  have e := integral_pd (((hum_sm ξ k).mul sf).of_le (by decide)) cf.mul_left i
  rw [eq_neg_iff_add_eq_zero, hum_int, hum_int, ← integral_const_mul,
    ← integral_add ((int sf cf z).const_mul _) (int sp cp _), ← e]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rw [pd_fun_mul ((hum_sm ξ k).differentiable (by decide) x)
    (sf.differentiable (by decide) x), hum_pd, mul_assoc]

variable {f : Hy (X → ℝ)}

lemma hum_bound (s : Ev (tsupport f ⊆ T.box))
    (b : ∀ x : Hy X, Ev (x ∈ T.box) → f x ≲[W.sub] A)
    (ξ : Hy X) (z : Hy ℝ) :
    hum_int ξ z f ≲[W.sub] A := by
  have e : Ev (hum_int ξ z f = ∫ x in T.box, hum ξ z x * f x) :=
    s.mono fun h => supported_int (tsupport_mul_subset_right.trans h)
  have j : ‖∫ x in T.box, hum ξ z x * f x‖ ≲[W.sub] A := by
    apply over_box
    intro x hx
    have c : Ev (|hum ξ z x| ≤ 1) := .of_forall (Real.abs_cos_le_one _)
    ugrow [c, b x hx]
  ugrow [e, j]

lemma principal_component (ξ : Hy X) : ∃ i : Fin 4, Ev (‖ξ‖ ≤ ‖ξ i‖) := by
  by_contra! n
  have a : Ev (∀ i, ¬ ‖ξ‖ ≤ ‖ξ i‖) := eventually_all.mpr (fun i => ev_not.mpr (n i))
  apply ev_const.mp
  filter_upwards [a] with k a
  obtain ⟨i, h⟩ := Finite.exists_max (fun i => ‖ξ i‖)
  exact a i ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr h)

lemma Note.cp (ha : Note W T.box h A a) : Ev (HasCompactSupport a) :=
  filter_all _ => (¡T.compact).of_isClosed_subset (isClosed_tsupport _) ¡ha.supp

lemma Note.hum (hf : Note W T.box h A f) (ξ : Hy X) (z : Hy ℝ) :
    hum_int ξ z f ≲[W.sub] A :=
  hum_bound hf.supp (fun x _ => by ugrow [(hf.jet x).value]) ξ z

lemma Note.hum_decay (hf : Note W T.box h A f) (l : Ev (h ≠ 0))
    (ξ : Hy X) (z : Hy ℝ) (n : ℕ) :
    (h * ‖ξ‖)^n * hum_int ξ z f ≲[W.sub] A := by
  induction n generalizing f z A with
  | zero => simpa using hf.hum ξ z
  | succ n ih =>
    obtain ⟨i, c⟩ := principal_component ξ
    have k := ih (hf.deriv l i) (z-π/2)
    have e : Ev (ξ i * hum_int ξ z f = -hum_int ξ (z-π/2) (pd i f)) :=
      filter_all _ => hum_ibp ¡hf.sm ¡hf.cp _ _ _
    simp only [pow_succ]
    ugrow [k, c, e]

lemma Note.hum_tail (hf : Note W T.box h A f)
    (p : Pitch W h) (b : A ≲[W.poly] 1)
    (ξ : Hy X) (l : 1 ≺[W.sub] h * ‖ξ‖)
    (z : Hy ℝ) (m : ℕ) :
    ‖ξ‖^m * hum_int ξ z f ≺[W.poly] 1 := by
  have k : (h * ‖ξ‖)⁻¹ ≺[W.sub] 1 := by ugrow [l]
  have g := p.poly.2.pow m
  simp only [one_pow] at g
  have b' : A / h^m ≲[W.poly] 1 := by ugrow [g, b]
  apply all_power k b'
  intro n
  have j := hf.hum_decay p.ne ξ z (n+m)
  have hm : Ev (h^m ≠ 0) := p.ne.mono fun n => pow_ne_zero _ n
  have lp : Ev (h * ‖ξ‖ ≠ 0) := by ugrow [l]
  have ln : Ev ((h * ‖ξ‖)^n ≠ 0) := lp.mono fun n => pow_ne_zero _ n
  simp only [pow_add] at j
  simp only [inv_pow]
  have e : Ev ((h*‖ξ‖)^m = h^m * ‖ξ‖^m) := .of_forall (mul_pow ..)
  ugrow [j, e, hm, ln]

/-! ## Silence tests -/

/-- Negligible pairing at frequency ξ on s (usually s ⊆ box). -/
def Deaf (T : Tube W) (s : Hy (Set X)) (ξ : Hy X) (u : Hy (X → U I)) : Prop :=
  ∀ {h A : Hy ℝ} {a : Hy (X → U I)}, Pitch W h → A ≲[W.poly] 1 →
    Note W s h A a → ∀ z : Hy ℝ,
    pair T.box u (fun x => hum ξ z x • a x) ≺[W.poly] 1

variable {ξ : Hy X} {u v : Hy (X → U I)}

lemma supported_mul {s : Set X} {f g : X → ℝ} (h : tsupport g ⊆ s) :
    (∫ x, f x * g x) = ∫ x in s, f x * g x :=
  supported_int (tsupport_mul_subset_right.trans h)

lemma Deaf.slow (su : Sm u)
    (j : ∀ x : Hy X, Ev (x ∈ T.box) → SJ W.sub B u x)
    (b : B ≲[W.poly] 1) (l : W.K ≲[W.sub] ‖ξ‖) :
    Deaf T T.box ξ u := by
  intro h A v p a hv z
  let g : Hy (X → ℝ) := fun x => u x ⬝ᵥ v x
  have s : Ev (tsupport g ⊆ T.box) :=
    hv.supp.mono fun t => tsupp fun _ hx =>
      (cast_off t hx).mono fun y e => (congrArg (dotProduct (u y)) e).trans (dotProduct_zero _)
  have m : Note W T.box h (B*A) g := by
    refine .make (filter_all _ => cd_bil FCalc.dot ¡su ¡hv.sm) s fun x hx => ?_
    have n := j x (filter_all _ => (¡s) ¡hx)
    exact JAt.bilinear FCalc.dot (Magnify.of_sj n p.small p.small) (hv.jet x)

  have e : Ev (pair T.box u (fun x => hum ξ z x • v x) = hum_int ξ z g) := by
    filter_upwards [s] with i t
    simp only [pair, dotProduct_smul, smul_eq_mul]
    exact (supported_mul t).symm
  ugrow [e, m.hum_tail p (by ugrow [b, a]) ξ (by ugrow [p.large, l, W.K_pos]) z 0]

lemma pair_int {u a : X → U I} {s : Set X} (k : IsCompact s)
    (su : ContDiff ℝ ∞ u) (sa : ContDiff ℝ ∞ a) :
    IntegrableOn (fun x => u x ⬝ᵥ a x) s :=
  (cd_bil FCalc.dot su sa).continuous.continuousOn.integrableOn_compact k

lemma pair_sub {u a b : X → U I} {s : Set X} (k : IsCompact s)
    (su : ContDiff ℝ ∞ u) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) :
    pair s u (fun x => a x - b x) = pair s u a - pair s u b := by
  simp only [pair, dotProduct_sub]
  exact integral_sub (pair_int k su sa) (pair_int k su sb)

variable {t : Hy ℝ} {φ : Hy (X → ℝ)} {C : CruiseData I}

def CruiseData.freq (C : CruiseData I) (W : Scale) : Hy X := W.K • C.p

/-- If a small tilt is added to the phase, we can keep silence by
turning it into amplitude. -/
lemma Deaf.tilt (want : Deaf T s (C.freq W) u) (su : Sm u)
    (l : Cruise C T d)
    (p : Tone T t d φ)
    (sv : Sm v)
    (supp : Ev (tsupport v ⊆ s ∩ T.zone t))
    (j : ∀ x : Hy X, Ev (x ∈ T.zone t) → SJ W.sub A v x)
    (b : A ≲[W.poly] 1) (z : Hy ℝ) :
    pair T.box u (banner W.K C.p φ z v) ≺[W.poly] 1 := by
  let h : Hy ℝ := (W.K * d)⁻¹
  have pitch : Pitch W h :=
    ⟨by unfold h; ugrow [l.lower, W.K_pos], by unfold h; ugrow [l.tiny, l.lower, W.K_pos]⟩
  let a : Hy (ℝ → X → U I) :=
    fun r x => Real.cos (W.K * φ x + r) • v x
  have sa (r : Hy ℝ) : Sm (a r) :=
    filter_all _ => (((contDiff_const.mul ¡p.sm).add contDiff_const).cos).smul ¡sv
  have n (r : Hy ℝ) : Note W s h A (a r) := by
    have t' : Ev (tsupport (a r) ⊆ s ∩ T.zone t) :=
      supp.mono fun t => (tsupport_smul_subset_right _ _).trans t
    refine .make (sa r) (t'.mono fun t => t.trans inter_subset_left) fun x hx => ?_
    have k : Ev (x ∈ T.zone t) := filter_all _ => ((¡t') ¡hx).2
    exact ((mag_twist (K := W.K) (p.jet k) pitch.small (by unfold h; ugrow []) r).smul
      (Magnify.of_sj (j x k) pitch.small pitch.small)).mono (by ugrow [])
  have e : Ev (pair T.box u (banner W.K C.p φ z v) =
      pair T.box u (fun x => hum (C.freq W) 0 x • a z x) -
      pair T.box u (fun x => hum (C.freq W) (0-π/2) x • a (z-π/2) x)) := by
    filter_upwards [T.compact, su, sa z, sa (z-π/2)] with i k s f g
    refine Eq.trans ?_ (pair_sub k s (by exact (hum_sm _ _).smul f) (by exact (hum_sm _ _).smul g))
    refine congrArg _ (funext fun x => ?_)
    rw [hum_lag, hum, add_zero, banner, tip, mul_add, add_assoc, Real.cos_add]
    simp only [a, CruiseData.freq, smul_dotProduct, smul_eq_mul, sub_smul, mul_smul,
      ← add_sub_assoc, Real.cos_sub_pi_div_two]
  ugrow [e, want pitch b (n z) 0, want pitch b (n (z-π/2)) (0-π/2)]

/-! ## Switch-on -/

section

variable {a : X → Mat 4 4} {b : X → Drift I} {c : X → Square I}
    {u v : X → I → ℝ} {J : X → Current ℝ} {s : Set X}

lemma support_flux (supp : tsupport J ⊆ s) : tsupport (flux J) ⊆ s := by
  refine tsupp fun x hx => ?_
  filter_upwards [(cast_off supp hx).eventuallyEq_nhds] with y e
  exact (flux_congr e).trans flux_zero

lemma support_green (supp : tsupport v ⊆ s) :
    tsupport (green a b u v) ⊆ s := by
  refine tsupp fun x hx => ?_
  filter_upwards [cast_off supp hx, grad_silent (cast_off supp hx)] with y e g
  simp [green, momentum, e, g]

lemma cd_grad {f : X → E} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (grad f) :=
  contDiff_iff_contDiffAt.mpr fun _ => h.contDiffAt.grad (by decide)

lemma cd_sub_add {f g h : X → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (fun x => f x - g x + h x) :=
  (hf.sub hg).add hh

lemma cd_mom (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (momentum a u) :=
  cd_bil (raise (I := I)) ha (cd_grad hu)

lemma cd_mark {p : X → Current (I → ℝ)} (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => mark (p x) (u x)) :=
  cd_bil (mark (I := I)) hp hu

lemma cd_dual (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (fun x => dualize (b x)) :=
  (dualize (I := I)).contDiff.fun_comp hb

lemma cd_transfer (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => transfer (b x) (u x)) :=
  cd_bil (transfer (I := I)) hb hu

lemma cd_green (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (green a b u v) := by
  exact cd_sub_add (cd_mark (cd_mom ha hu) hv) (cd_mark (cd_mom ha hv) hu)
    (cd_mark (cd_transfer (cd_dual hb) hv) hu)

lemma cd_wc {L : X → LC I ℝ} (l : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (wc L u) :=
  contDiff_iff_contDiffAt.mpr fun _ => wc_cd l.contDiffAt hu.contDiffAt (by decide)

variable [DecidableEq I]

/-- Green identity; it suffices for symmetry and the source equation
to hold on the compact set. No need to know u compactly supported. -/
lemma pair_green (k : IsCompact s) {g : X → I → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hl : ContDiff ℝ ∞ (adjointForm a b c))
    (hu : ContDiff ℝ ∞ u) (hg : ContDiff ℝ ∞ g)
    (hs : ∀ x ∈ s, (a x).IsSymm)
    (eqn : ∀ x ∈ s, wc (divergenceForm a b c) u x = g x)
    (hv : ContDiff ℝ ∞ v) (supp : tsupport v ⊆ s) :
    pair s u (wc (adjointForm a b c) v) = pair s g v := by
  have t : tsupport (green a b u v) ⊆ s := support_green supp
  apply sub_eq_zero.mp
  rw [pair, pair, ← integral_sub (pair_int k hu (cd_wc hl hv)) (pair_int k hg hv),
    ← integral_flux ((cd_green ha hb hu hv).of_le (by decide))
      (k.of_isClosed_subset (isClosed_tsupport _) t),
    supported_int (support_flux t)]
  refine setIntegral_congr_fun k.measurableSet fun x hx => ?_
  rw [flux_green (c := c) (ha.differentiable (by decide) x)
    (hb.differentiable (by decide) x) (hs x hx)
    (hu.contDiffAt.of_le (by decide)) (hv.contDiffAt.of_le (by decide)), eqn x hx,
    dotProduct_comm]

end

section
variable (L : X → LC I ℝ) (K : ℝ) (p : X) (φ : X → ℝ) (z : ℝ)
    (m : X → ℝ) (v : X → U I)

def tickle (x : X) : U I :=
  split (L x) (grad m x) (hess m x) (v x) (grad v x)

def kick (x : X) : U I :=
  (K * 2 * (((L x).a *ᵥ grad m x) ⬝ᵥ (p + grad φ x))) • v x

lemma split_flag (x : X) (sv : ContDiff ℝ ∞ v) (sp : ContDiff ℝ ∞ φ) :
    let b := banner K p φ (z-π/2) v
    split (L x) (grad m x) (hess m x) (b x) (grad b x) =
      banner K p φ (z-π/2) (tickle L m v) x +
      banner K p φ z (kick L K p φ m v) x := by
  dsimp only
  rw [banner_lag, banner_lag]
  have e (h : X) :
      hit h (grad (fun y => flag K p φ z y • v y) x) =
        flag K p φ z x • hit h (grad v x) +
        (K * Real.cos (tip K p φ z x) * (h ⬝ᵥ (p + grad φ x))) • v x := by
    simp only [hit_eq, grad, pd_fun_smul ((flag_sm K p z sp).differentiable (by decide) x)
      (sv.differentiable (by decide) x), flag_grad K p z sp, dotProduct, Finset.mul_sum,
      Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun _ _ => by module
  unfold tickle split banner kick
  rw [e, Matrix.mulVec_smul]
  module

variable {L φ m v}

lemma tickle_sm (l : ContDiff ℝ ∞ L) (dm : ContDiff ℝ ∞ (grad m))
    (hm : ContDiff ℝ ∞ (hess m)) (sv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (tickle L m v) :=
  (((cd_bil (boxJetL ℝ) l.fst hm).smul sv).add
    (cd_bil FCalc.mulVec (cd_bil hit dm l.snd.fst) sv)).add
    ((contDiff_const (c := (2:ℝ))).smul
      (cd_bil hit (cd_bil FCalc.mulVec l.fst dm) (cd_grad sv)))

lemma kick_sm (l : ContDiff ℝ ∞ L) (df : ContDiff ℝ ∞ (grad φ))
    (dm : ContDiff ℝ ∞ (grad m)) (sv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (kick L K p φ m v) :=
  (contDiff_const.mul (cd_bil FCalc.dot (cd_bil FCalc.mulVec l.fst dm)
    (contDiff_const.add df))).smul sv

lemma pair_flag {s : Set X} (k : IsCompact s)
    (l : ContDiff ℝ ∞ L) (sym : ∀ x ∈ s, (L x).a.IsSymm)
    (sp : ContDiff ℝ ∞ φ) (sm : ContDiff ℝ ∞ m) (sv : ContDiff ℝ ∞ v)
    {u : X → U I} (su : ContDiff ℝ ∞ u)
    (st : ContDiff ℝ ∞ (tickle L m v)) (sk : ContDiff ℝ ∞ (kick L K p φ m v)) :
    pair s (fun x => m x • u x) (wc L (banner K p φ (z-π/2) v)) =
      pair s u (wc L (banner K p φ (z-π/2) (fun x => m x • v x))) +
      (pair s u (banner K p φ (z-π/2) (tickle L m v)) +
        pair s u (banner K p φ z (kick L K p φ m v))) := by
  let b := banner K p φ (z-π/2) v
  have e : banner K p φ (z-π/2) (fun x => m x • v x) = fun x => m x • b x :=
    funext fun _ => smul_comm ..
  have sb : ContDiff ℝ ∞ b := banner_sm sv sp _ _ _
  have a := pair_int k su (banner_sm st sp K p (z-π/2))
  have c := pair_int k su (banner_sm sk sp K p z)
  have d : ContDiff ℝ ∞ (fun x => m x • b x) := sm.smul sb
  unfold pair
  rw [e, ← integral_add a c, ← integral_add (pair_int k su (cd_wc l d)) _]
  swap
  · exact a.add c
  refine setIntegral_congr_fun k.measurableSet fun x hx => ?_
  rw [wc_split _ _ (sym x hx) (sm.contDiffAt.of_le (by decide))
    (sb.contDiffAt.of_le (by decide)), smul_dotProduct, ← dotProduct_add,
    ← split_flag L K p φ z m v x sv sp, ← dotProduct_add, neg_add_cancel_comm,
    dotProduct_smul]

end

lemma hess_silent {m : X → E} {x : X} (h : grad m =ᶠ[𝓝 x] 0) :
    hess m =ᶠ[𝓝 x] 0 :=
  h.eventuallyEq_nhds.mono fun y e =>
    funext fun i => funext fun j =>
      let a : pd j m =ᶠ[𝓝 y] 0 := e.mono fun _ e => congrFun e j
      (congrFun (grad_congr a) i).trans pd_zero

lemma tickle_silent {m : X → ℝ} {L : X → LC I ℝ} {v : X → U I} {x : X}
    (h : grad m =ᶠ[𝓝 x] 0 ∨ v =ᶠ[𝓝 x] 0) :
    tickle L m v =ᶠ[𝓝 x] 0 := by
  rcases h with h | h
  · filter_upwards [h, hess_silent h] with y e g
    simp [tickle, split, e, g, boxJet]
  · filter_upwards [h, grad_silent h] with y e g
    simp [tickle, split, e, g]

lemma kick_silent {m : X → ℝ} {L : X → LC I ℝ} {v : X → U I} {x : X}
    {K : ℝ} {p : X} {φ : X → ℝ}
    (h : grad m =ᶠ[𝓝 x] 0 ∨ v =ᶠ[𝓝 x] 0) :
    kick L K p φ m v =ᶠ[𝓝 x] 0 := by
  rcases h with h | h <;>
    filter_upwards [h] with y e <;> simp [kick, e]

/-- Green's identity on compactly supported tests, and silence hypotheses
before switching on the signal. `m` switches on, `s` is the collar (need not
be contained in the box), `g` the source. -/
structure Microphone (C : CruiseData I) (T : Tube W)
    (s : Hy (Set X)) (m : Hy (X → ℝ)) (A : Hy ℝ)
    (u g : Hy (X → U I)) : Prop where
  sm : Sm u
  bound {x : Hy X} : Ev (x ∈ T.box) → ‖u x‖ ≲[W.sub] A
  price : A ≐[W.poly] 1
  g_sm : Sm g
  green : Ev (∀ v : X → U I, ContDiff ℝ ∞ v → tsupport v ⊆ T.box →
    pair T.box u (wc C.L v) = pair T.box g v)
  m_sm : Sm m
  m_jet {x : Hy X} : Ev (x ∈ T.box) → SJ W.sub 1 m x
  cutoff : Ev (tsupport m ⊆ {x | T.lo ≤ x 0})
  collar : Ev (tsupport (grad m) ⊆ s)
  initial : Deaf T (s ∩ T.box) (C.freq W) u
  clean : Deaf T T.box (C.freq W) g

namespace Microphone

variable {m : Hy (X → ℝ)} {g : Hy (X → U I)}

lemma src (r : Microphone C T s m A u g) (l : Cruise C T d)
    (ht : Ev (t ≤ T.hi)) (p : Tone T t d φ) (hv : Amp T t 1 v) (z : Hy ℝ) :
    pair T.box u (wc C.L (banner W.K C.p φ z (fun x => m x • v x))) ≺[W.poly] 1 := by
  let a : Hy (X → U I) := fun x => m x • v x
  have sa : Sm a := filter_all _ => (¡r.m_sm).smul ¡hv.sm
  have ta : Ev (tsupport a ⊆ T.box ∩ T.zone t) := by
    filter_upwards [r.cutoff, hv.quiet, ht] with i c q h x hx
    have w : T.lo ≤ x 0 := c (tsupport_smul_subset_left m v hx)
    have ⟨b, k⟩ : x 0 ≤ t ∧ sp x ∈ T.aperture := by_contra fun n =>
      notMem_tsupport_iff_eventuallyEq.mpr (q x n) (tsupport_smul_subset_right m v hx)
    exact ⟨⟨w, b.trans h, k⟩, w, b, k⟩
  have n := Deaf.tilt r.clean (A := 1) r.g_sm l p sa ta
    (fun _ hx => ((r.m_jet (Tube.zone_mono hx ht)).smul (hv.jet hx)).mono (by ugrow []))
    (.refl _) z
  have e : Ev (pair T.box u (wc C.L (banner W.K C.p φ z a)) =
      pair T.box g (banner W.K C.p φ z a)) :=
    filter_all _ => (¡r.green) _ (banner_sm ¡sa ¡p.sm _ _ _)
      ((tsupport_smul_subset_right _ _).trans ((¡ta).trans inter_subset_left))
  change pair T.box u (wc C.L (banner W.K C.p φ z a)) ≺[W.poly] 1
  ugrow [e, n]

lemma hush (r : Microphone C T s m A u g)
    (ht : Ev (t ≤ T.hi)) (hv : Amp T t 1 v) :
    Ev (∀ x ∉ (s ∩ T.box) ∩ T.zone t,
      grad m =ᶠ[𝓝 x] 0 ∨ v =ᶠ[𝓝 x] 0) := by
  filter_upwards [r.cutoff, r.collar, hv.quiet, ht] with i c d q h x n
  by_cases a : T.lo ≤ x 0
  · by_cases e : x ∈ s
    · exact Or.inr (q x fun ⟨b, k⟩ => n ⟨⟨e, a, b.trans h, k⟩, a, b, k⟩)
    exact Or.inl (cast_off d e)
  exact Or.inl (grad_silent (cast_off c a))

lemma wave_lag (r : Microphone C T s m A u g) (l : Cruise C T d)
    (ht : Ev (t ≤ T.hi)) (p : Tone T t d φ) (hv : Amp T t 1 v) (z : Hy ℝ) :
    pair T.box (fun x => m x • u x)
      (wc C.L (banner W.K C.p φ (z-π/2) v)) ≺[W.poly] 1 := by
  let y : Hy ℝ := z-π/2
  let a : Hy (X → U I) := tickle C.L m v
  let k : Hy (X → U I) := kick C.L W.K C.p φ m v
  have sa : Sm a := filter_all _ =>
    tickle_sm ¡l.L_sm ¡r.m_sm.grad ¡r.m_sm.hess ¡hv.sm
  have sk : Sm k := filter_all _ =>
    kick_sm _ _ ¡l.L_sm ¡p.sm.grad ¡r.m_sm.grad ¡hv.sm
  have na : pair T.box u (banner W.K C.p φ y a) ≺[W.poly] 1 := by
    refine Deaf.tilt (A := 1) r.initial r.sm l p sa
      ((r.hush ht hv).mono fun h => tsupp fun x n => tickle_silent (h x n)) ?_ (.refl _) _
    intro x hx
    have e := Tube.zone_mono hx ht
    unfold a tickle split
    fjgrow [l.coef e, (r.m_jet e).grad, (r.m_jet e).hess, hv.jet hx, (hv.jet hx).grad]
  have nk : pair T.box u (banner W.K C.p φ z k) ≺[W.poly] 1 := by
    refine Deaf.tilt r.initial r.sm l p sk
      ((r.hush ht hv).mono fun h => tsupp fun x n => kick_silent (h x n)) ?_ W.K_poly.1 _
    intro x hx
    have e := Tube.zone_mono hx ht
    unfold k kick
    fjgrow [l.coef e, (r.m_jet e).grad, l.p, (p.jet hx).grad, l.tiny, hv.jet hx]
  have s : Ev (∀ x ∈ T.box, (C.L x).a.IsSymm) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => filter_all _ => by
      rw [¡l.principal]; exact ¡(l.good x hx).symm
  have e : Ev (pair T.box (fun x => m x • u x) (wc C.L (banner W.K C.p φ (z-π/2) v)) =
      pair T.box u (wc C.L (banner W.K C.p φ y (fun x => m x • v x))) +
      (pair T.box u (banner W.K C.p φ y a) + pair T.box u (banner W.K C.p φ z k))) :=
    filter_all _ => pair_flag _ _ _ ¡T.compact ¡l.L_sm ¡s ¡p.sm ¡r.m_sm ¡hv.sm ¡r.sm ¡sa ¡sk
  ugrow [e, na, nk, r.src l ht p hv y]

theorem signal (r : Microphone C T s m A u g) (l : Cruise C T d) :
    Signal C T d A (fun x => m x • u x) where
  sm := filter_all _ => (¡r.m_sm).smul ¡r.sm
  bound hx := by vgrow [(r.m_jet hx).val, r.bound hx]
  price := r.price
  wave ht p hv z := by
    simpa only [add_sub_cancel_right] using r.wave_lag l ht p hv (z+π/2)

end Microphone

/-! ## Fourier broadening

So far we can use gap propagation on tests with slow amplitude,
making small changes in phase. Here we allow the amplitude to oscillate
on a slightly slower scale than carrier, as in `Note`.
We use the Euclidean space Parseval formula in mathlib and spell it
back out in sup coordinates.
-/

def spectrum (ξ : X) (f : X → ℝ) : ℂ :=
  (hum_int ξ 0 f : ℂ) + (hum_int ξ (0-π/2) f : ℂ) * Complex.I

end
end

noncomputable section

open MeasureTheory Stab.Laser Stab.Laser.Focus
open scoped Real _root_.ContDiff FourierTransform SchwartzMap

abbrev Hil := EuclideanSpace ℝ (Fin 4)

def cart : Hil ≃L[ℝ] X := PiLp.continuousLinearEquiv 2 ℝ _

lemma cart_int (f : X → ℂ) : (∫ w, f (cart w)) = ∫ x, f x :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).integral_comp' f

def sch {f : X → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) :
    𝓢(Hil, ℂ) :=
  ((cf.comp_homeomorph cart.toHomeomorph).comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  |>.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (sf.comp cart.contDiff))

lemma sch_pair (x y : Hil) :
    inner ℝ x y = cart y ⬝ᵥ cart x := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rfl

lemma sch_hat {f : X → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (w : Hil) :
    𝓕 (sch sf cf) w = spectrum ((-2*π) • cart w) f := by
  let ξ := (-2*π) • cart w
  have e : spectrum ξ f =
      ∫ x, (hum ξ 0 x * f x : ℝ) + (hum ξ (0-π/2) x * f x : ℝ) * Complex.I := by
    have int (z : ℝ) : Integrable (fun x => (hum ξ z x * f x : ℝ) : X → ℂ) :=
      (((hum_sm ξ z).continuous.mul sf.continuous).integrable_of_hasCompactSupport
        cf.mul_left).ofReal
    rw [integral_add (int _) ((int _).mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
    rfl
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', e, ← cart_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [ξ]
  rw [sch_pair, hum_lag, hum, smul_dotProduct, smul_eq_mul, add_zero,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [show sch sf cf x = f (cart x) from rfl, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_mul]
  ring

public theorem spectrum_parseval {f g : X → ℝ}
    (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (sg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    ((∫ x, f x * g x : ℝ) : ℂ) =
      ∫ y, inner ℂ (spectrum ((-2*π) • y) f) (spectrum ((-2*π) • y) g) := by
  have e := SchwartzMap.integral_inner_fourier_fourier (sch sf cf) (sch sg cg)
  rw [← cart_int]
  simp only [← sch_hat sf cf, ← sch_hat sg cg, e]
  rw [← integral_complex_ofReal, ← cart_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ((f (cart x) * g (cart x) : ℝ) : ℂ) =
    inner ℂ (f (cart x) : ℂ) (g (cart x) : ℂ)
  simp [mul_comm]

end

public section
noncomputable section

open Ultra Stab.Laser Stab.Laser.Focus
open _root_.Set _root_.Filter MeasureTheory
open scoped Real _root_.ContDiff Topology
open scoped FastInstances FastInstances.Normed

variable {W : Scale} {T : Tube W}

lemma tiny_integral {f : Hy (X → ℂ)}
    (h : ∀ x : Hy X, (1+‖x‖)^5 * ‖f x‖ ≺[W.poly] 1) :
    ‖∫ x, f x‖ ≺[W.poly] 1 := by
  let d (x : X) := ((1+‖x‖)^5)⁻¹
  have id : Integrable d := by
    have p : (Module.finrank ℝ X : ℝ) < 5 := by
      simp [X, V]; norm_num
    convert! integrable_one_add_norm (μ := volume) p using 1
    funext x
    rw [Real.rpow_neg (by positivity)]
    norm_num [d]
  let r : Hy ℝ := ‖∫ x, f x‖ / W.K
  intro bad
  have e : Ev (∀ x, (1+‖x‖)^5 * ‖f x‖ < r) := by
    refine ev_forall.mpr fun x => ?_
    unfold r
    ugrow [bad, W.K_pos, W.K_poly, h x]
  have b : Ev (‖∫ x, f x‖ ≤ r * ∫ x, d x) := by
    filter_upwards [e] with i k
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (id.const_mul _) (Eventually.of_forall fun x => ?_)
    unfold d; rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact (k x).le
  unfold r at b
  have k : ‖∫ x, f x‖ ≺ ‖∫ x, f x‖ := by ugrow [b, bad, W.K_pos, W.K_sub]
  exact k (.refl _)

variable {f g : Hy (X → ℝ)} {A B h : Hy ℝ}

lemma spectrum_bound (ξ : Hy X) (f : Hy (X → ℝ)) :
    ‖spectrum ξ f‖ ≲ |hum_int ξ 0 f| + |hum_int ξ (0-π/2) f| := by
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  refine (norm_add_le _ _).trans ?_
  simp

/-- A gap about frequency zero. -/
structure Rest (T : Tube W) (A : Hy ℝ) (f : Hy (X → ℝ)) : Prop where
  sm : Sm f
  supp : Ev (tsupport f ⊆ T.box)
  bound (x : Hy X) : Ev (x ∈ T.box) → f x ≲[W.sub] A
  price : A ≲[W.poly] 1
  quiet (ξ : Hy X) : ‖ξ‖ ≺[W.sub] W.K → ∀ z : Hy ℝ, hum_int ξ z f ≺[W.poly] 1

lemma Rest.cross (hf : Rest T A f) (hg : Note W T.box h B g)
    (p : Pitch W h) (b : B ≲[W.poly] 1) (ξ : Hy X) :
    (1+‖ξ‖)^5 * (‖spectrum ξ f‖ * ‖spectrum ξ g‖) ≺[W.poly] 1 := by
  have sf := spectrum_bound ξ f
  have sg := spectrum_bound ξ g
  by_cases k : W.K ≲[W.sub] ‖ξ‖
  · have i := hum_bound hf.supp hf.bound ξ
    have ff : ‖spectrum ξ f‖ ≲[W.poly] 1 := by
      ugrow [sf, i 0, i (0-π/2), W.sub_le, hf.price]
    have tail := hg.hum_tail p b ξ (by ugrow [p.large, k, W.K_pos])
    ugrow [ff, sg, tail 0 5, tail (0-π/2) 5, k, W.K_sub, W.sub_le]
  · have j : ‖ξ‖ ≺[W.sub] W.K := k
    have i := hf.quiet ξ j
    ugrow [sf, i 0, i (0-π/2), j, W.sub_le, W.K_poly, sg, hg.hum ξ 0, hg.hum ξ (0-π/2), b]

lemma Rest.test (hf : Rest T A f) (hg : Note W T.box h B g)
    (p : Pitch W h) (b : B ≲[W.poly] 1) :
    (∫ x, f x * g x) ≺[W.poly] 1 := by
  let F : Hy (X → ℂ) := fun y =>
    inner ℂ (spectrum ((-2*π) • y) f) (spectrum ((-2*π) • y) g)
  have e : Ev (‖∫ x, f x * g x‖ = ‖∫ y, F y‖) := by
    filter_upwards [T.compact, hf.sm, hf.supp, hg.sm, hg.cp] with i k s c s' c'
    rw [← Complex.norm_real, spectrum_parseval s
      (k.of_isClosed_subset (isClosed_tsupport _) c) s' c']
  have t : ‖∫ y, F y‖ ≺[W.poly] 1 := by
    apply tiny_integral
    intro y
    let ξ : Hy X := (-2 * π) • y
    have c : Ev (‖F y‖ ≤ ‖spectrum ξ f‖ * ‖spectrum ξ g‖) :=
      .of_forall (norm_inner_le_norm ..)
    have l : Ev (‖ξ‖ = |-2 * π| * ‖y‖) := .of_forall (norm_smul ..)
    have w : (|-2*π| : Hy ℝ) ≐ 1 := by
      have p : (-2 * π : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      ugrow [p]
    ugrow [c, l, w, hf.cross hg p b ξ]
  ugrow [t, e]

/-! ## Conclusion on smaller tubes -/
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {I : Type} [Fintype I] {C : CruiseData I} {d : Hy ℝ}

lemma Cruise.relax (l : Cruise C T d)
    {d' : Hy ℝ} (le : d ≲[W.sub] d') (p : d' ≺[W.sub] 1) :
    Cruise C T d' :=
  { l with
    tiny := p
    lower := l.lower.trans le
    good := fun x hx =>
      { l.good x hx with off := (l.good x hx).off.mono le }
    match_dir := fun h => (l.match_dir h).mono le }

variable {u g' a : Hy (X → U I)} {s : Hy (Set X)} {m : Hy (X → ℝ)}
    {ξ : Hy X}

lemma Microphone.weak (r : Microphone C T s m A u g') (l : Cruise C T d)
    (ha : Amp T T.hi 1 a)
    (k : ‖ξ‖ ≺[W.sub] W.K) (z : Hy ℝ) :
    pair T.box (fun x => m x • u x)
      (fun x => hum (C.freq W + ξ) z x • a x) ≺[W.poly] 1 := by
  let o : Hy X := tx T.lo 0
  let f : Hy (X → ℝ) := fun x => W.K⁻¹ * (ξ ⬝ᵥ (x-o))
  let e : Hy ℝ := |d| + |W.K⁻¹| * ‖ξ‖
  have n : Cruise C T e := l.relax (by unfold e; ugrow [])
    (by unfold e; ugrow [k, l.tiny])
  have p : Tone T T.hi e f := by
    refine ⟨.of_forall (contDiff_const.mul ((FCalc.dot ξ).contDiff.comp
      (contDiff_id.sub contDiff_const))), ?_⟩
    intro x hx
    have m : SJ W.sub 1 (fun y => y-o) x := by
      simp only [sub_eq_neg_add]
      exact JAt.comp_add_left _ (.id (by
        have t : Ev (‖-o+x‖ ≤ T.hi - T.lo + |T.rad|) := by
          filter_upwards [T.bound, hx] with i h hx
          rw [add_comm, ← sub_eq_add_neg, ← dist_eq_norm]
          exact h hx
        ugrow [t, T.size, T.rad_size]))
    unfold f e
    fjgrow [m]
  let y : Hy ℝ := z + ξ ⬝ᵥ o
  have eq : Ev (pair T.box (fun x => m x • u x)
      (fun x => hum (C.freq W + ξ) z x • a x) =
        pair T.box (fun x => m x • u x) (banner W.K C.p f y a)) := by
    filter_upwards [W.K_pos] with i h
    refine congrArg _ (funext fun x => ?_)
    simp only [y, f, banner, tip, hum, CruiseData.freq, add_dotProduct, smul_dotProduct,
      smul_eq_mul, mul_add, dotProduct_sub, mul_inv_cancel_left₀ h.ne']
    congr 2
    ring
  ugrow [eq, (r.signal n).gap n (.of_forall le_rfl) p ha y]

lemma hum_twice (p q : X) (w z : ℝ) (x : X) :
    2 * (hum q z x * hum p w x) =
    hum (p+q) (w+z) x + hum (p+ -q) (w-z) x := by
  simp only [hum, add_dotProduct, neg_dotProduct]
  rw [add_add_add_comm (p ⬝ᵥ x), sub_eq_add_neg w,
    add_add_add_comm (p ⬝ᵥ x) (-(q ⬝ᵥ x)), ← neg_add, ← sub_eq_add_neg,
    Real.cos_add (p ⬝ᵥ x + w), Real.cos_sub]
  ring

lemma hum_pair {u a : X → U I} {s : Set X} (k : IsCompact s)
    (su : ContDiff ℝ ∞ u) (sa : ContDiff ℝ ∞ a)
    (t : tsupport (fun x => u x ⬝ᵥ a x) ⊆ s)
    (p q : X) (w z : ℝ) :
    2 * hum_int q z (fun x => hum p w x * (u x ⬝ᵥ a x)) =
      pair s u (fun x => hum (p+q) (w+z) x • a x) +
      pair s u (fun x => hum (p+ -q) (w-z) x • a x) := by
  have int (r : X) (y : ℝ) : IntegrableOn (fun x => u x ⬝ᵥ hum r y x • a x) s :=
    pair_int k su ((hum_sm _ _).smul sa)
  rw [pair, pair, ← integral_add (int _ _) (int _ _), hum_int,
    supported_mul (tsupport_mul_subset_right.trans t),
    ← integral_const_mul]
  refine setIntegral_congr_fun k.measurableSet fun x _ => ?_
  simp only [dotProduct_smul, smul_eq_mul, ← add_mul, ← hum_twice, mul_assoc]

lemma Microphone.rest (r : Microphone C T s m A u g') (l : Cruise C T d)
    (ha : Amp T T.hi 1 a) (supp : Ev (tsupport a ⊆ T.box)) (w : Hy ℝ) :
    Rest T A (fun x => hum (C.freq W) w x * ((m x • u x) ⬝ᵥ a x)) := by
  let v : Hy (X → U I) := fun x => m x • u x
  have h : Signal C T d A v := r.signal l
  have t : Ev (tsupport (fun x => v x ⬝ᵥ a x) ⊆ T.box) :=
    supp.mono fun k => tsupp fun _ hx => (cast_off k hx).mono fun y e =>
      (congrArg (dotProduct (v y)) e).trans (dotProduct_zero _)
  refine ⟨filter_all _ => (hum_sm _ _).mul (cd_bil FCalc.dot ¡h.sm ¡ha.sm),
    t.mono (fun k => tsupport_mul_subset_right.trans k), ?_, r.price.1, ?_⟩
  · intro x hx
    have k : Ev (|hum (C.freq W) w x| ≤ 1) := .of_forall (Real.abs_cos_le_one _)
    have p : ‖v x ⬝ᵥ a x‖ ≲[W.sub] A := by fvgrow [h.bound hx, ha.box hx]
    unfold v at p
    ugrow [p, k]
  · intro ξ k z
    let p : Hy X := C.freq W
    have e : Ev (2 * hum_int ξ z (fun x => hum p w x * (v x ⬝ᵥ a x)) =
      pair T.box v (fun x => hum (p+ξ) (w+z) x • a x) +
      pair T.box v (fun x => hum (p+ -ξ) (w-z) x • a x)) :=
      filter_all _ => hum_pair ¡T.compact ¡h.sm ¡ha.sm ¡t _ _ _ _
    unfold v p at e
    have n : ‖-ξ‖ ≺[W.sub] W.K := by simpa only [norm_neg]
    ugrow [e, r.weak l ha k (w+z), r.weak l ha n (w-z)]

lemma Note.toAmp (ha : Note W T.box 1 1 a) : Amp T T.hi 1 a where
  sm := ha.sm
  quiet := ha.supp.mono fun s _ n => cast_off s fun p => n p.2
  jet {x} _ := (ha.jet x).sj (.refl _) (.refl _)

/-- Gap along a packet: silence at the carrier against broad tests,
in any single component. Use `e` as an auxiliary cutoff, with `m * e = 1`
on the test support (in particular the signal has switched on). -/
theorem Microphone.gap (r : Microphone C T s m A u g') (l : Cruise C T d)
    (p : Pitch W h)
    (hf : Note W T.box h B f) (b : B ≲[W.poly] 1)
    {e : Hy (X → ℝ)} (he : Note W T.box 1 1 e)
    (one : Ev (∀ x, f x ≠ 0 → m x * e x = 1)) (z : Hy ℝ) (i : I) :
    (∫ x, hum (C.freq W) z x * u x i * f x) ≺[W.poly] 1 := by
  classical
  let a : Hy (X → U I) := fun x => Pi.single i (e x)
  have ha : Note W T.box 1 1 a := he.map (ContinuousLinearMap.single ℝ (fun _ => ℝ) i)
  have k := (r.rest l ha.toAmp ha.supp z).test hf p b
  have t : Ev ((∫ x, hum (C.freq W) z x * ((m x • u x) ⬝ᵥ a x) * f x) =
      ∫ x, hum (C.freq W) z x * u x i * f x) := by
    filter_upwards [one] with j h
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases n : f x = 0
    · simp [n]
    simp only [a, dotProduct_single, Pi.smul_apply, smul_eq_mul]
    rw [mul_right_comm (m x), h x n, one_mul]
  ugrow [k, t]

end
end

/-! ## Propulsion by divergence form

Here we supply `Cruise` from a divergence-form operator near the tube and
a vertical propagation matrix (for the drift part of transport). We
recover adjoint transport by transposing and attaching a scalar
square-root density. Only the principal matrix needs to be symmetric.
Everything is allowed to be localized; smooth extensions are bookkeeping.
-/

@[expose] public section
noncomputable section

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

abbrev Soft (f : E → F) (x : E) := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

section
variable [FiniteDimensional ℝ E]

lemma stretch_exists {f : E → F} {s : Set E} (hs : IsClosed s)
    (h : ∀ x ∈ s, Soft f x) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ s, g =ᶠ[𝓝 x] f := by
  let U := interior {x | ContDiffAt ℝ ∞ f x}
  have i : s ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨a, ta, sa, ra⟩ := (show IsOpen U from isOpen_interior).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨b, tb, sb, rb⟩ := hs.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have p (x : E) : a x + b x ≠ 0 := by
    intro e
    have ⟨e₁, e₂⟩ := (add_eq_zero_iff_of_nonneg
      (ra (mem_range_self x)).1 (rb (mem_range_self x)).1).mp e
    have hx : x ∈ s := by_contra fun n =>
      (show x ∈ Function.support b by rw [tb]; exact n) e₂
    exact (show x ∈ Function.support a by rw [ta]; exact i hx) e₁
  let r := fun x => 3 * (a x / (a x + b x)) - 1
  have d : ContDiff ℝ ∞ r :=
    (contDiff_const.mul (sa.div (sa.add sb) p)).sub contDiff_const
  refine ⟨fun x => Real.smoothTransition (r x) • f x,
    contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact (Real.smoothTransition.contDiff.comp d).contDiffAt.smul (interior_subset hx)
    have e : a x = 0 := by_contra fun n => hx (by rw [← ta]; exact n)
    have k : r x < 0 := by simp [r, e]
    refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
    filter_upwards [d.continuous.continuousAt.eventually (gt_mem_nhds k)] with y hy
    rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hy), zero_smul]
  · have e : b x = 0 := by_contra fun n =>
      (show x ∈ sᶜ by rw [← tb]; exact n) hx
    have k : 1 < r x := by
      have n := p x
      rw [e, add_zero] at n
      unfold r
      rw [e, add_zero, div_self n]
      norm_num
    filter_upwards [d.continuous.continuousAt.eventually (lt_mem_nhds k)] with y hy
    rw [Real.smoothTransition.one_of_one_le (le_of_lt hy), one_smul]

end

def stretch (s : Set E) (f : E → F) : E → F :=
  Classical.epsilon (fun g => ContDiff ℝ ∞ g ∧ ∀ x ∈ s, g =ᶠ[𝓝 x] f)

lemma stretches [FiniteDimensional ℝ E] {s : Hy (Set E)} {f : Hy (E → F)}
    (hs : Ev (IsClosed s))
    (h : ∀ x : Hy E, Ev (x ∈ s) → Ev (Soft f x)) :
    Sm (stretch s f) ∧ ∀ x : Hy E, Ev (x ∈ s) → Ev (stretch s f =ᶠ[𝓝 x] f) := by
  have a : Ev (∀ x ∈ s, Soft f x) :=
    ev_forall.mpr fun x => ev_imp.mpr (h x)
  have b : Ev (ContDiff ℝ ∞ (stretch s f) ∧ ∀ x ∈ s, stretch s f =ᶠ[𝓝 x] f) :=
    filter_all _ => Classical.epsilon_spec (stretch_exists ¡hs ¡a)
  exact ⟨b.mono (fun k => k.1), fun _ hx => filter_all _ => (¡b).2 _ ¡hx⟩

def thread (q : ℝ) := √√(q^2)

lemma thread_pos {q : ℝ} (n : q ≠ 0) : 0 < thread q := by
  unfold thread
  positivity

lemma thread_cd {q : ℝ} (n : q ≠ 0) : ContDiffAt ℝ ∞ thread q :=
  ((contDiffAt_id.pow 2).sqrt (by simp [n])).sqrt (by dsimp; positivity)

lemma thread_deriv {q : ℝ} (n : q ≠ 0) :
    HasDerivAt thread ((2*q)⁻¹ * thread q) q := by
  refine ((((hasDerivAt_id' q).pow 2).sqrt (by dsimp; positivity)).sqrt
    (by dsimp; positivity)).congr_deriv ?_
  dsimp [thread]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity), ← sq, Real.sq_sqrt (by positivity)]

lemma thread_mul (x y : ℝ) : thread (x*y) = thread x * thread y := by
  rw [thread, mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)]
  rfl

lemma thread_sj {f : Hy (E → ℝ)} {x : Hy E} {b : Budget}
    (hf : SJ b 1 f x) (n : 1 ≲[b] f x) :
    SJ b 1 (fun y => thread (f y)) x := by
  have g : SJ b 1 (fun y => f y / f x) x := by fjgrow [hf, n]
  have e : Ev (f x ≠ 0) := by ugrow [n]
  have t : SJ b 1 thread (f x / f x) := .of_compact
    (isCompact_singleton (x := (1:ℝ))) (by rintro _ rfl; exact thread_cd one_ne_zero)
    (e.mono fun k => div_self k)
  have k : thread (f x) ≲[b] 1 := by
    unfold thread
    ugrow [hf.val]
  have z : SJ b 1 (fun y => thread (f y / f x) * thread (f x)) x := by
    fjgrow [g.comp_left t, k]
  apply z.congr
  filter_upwards [e] with i h
  exact Eventually.of_forall fun y => by dsimp only; rw [← thread_mul, div_mul_cancel₀ _ h]

structure EngineData (I : Type) where
  a : Hy (X → Mat 4 4)
  b : Hy (X → Drift I)
  p : Hy X
  q : Hy (X → ℝ)
  /-- Transposed propagator for the drift part of half-density transport. -/
  H : Hy (ℝ → X → Square I)

namespace EngineData

variable (D : EngineData I)

def inv : Hy (X → ℝ) := fun x => (2*D.q x)⁻¹

def off : Hy (X → X) := fun x => D.a x *ᵥ D.p - D.q x • tick

def B : Hy (X → Square I) :=
  fun x => hit D.p (-dualize (D.b x))

def rawF : Hy (ℝ → X → Square I) :=
  fun r x => (thread (D.q (slide r x) / D.q x) * D.inv (slide r x)) • D.H r x

end EngineData

def Tube.start (T : Tube W) : Hy (Set (ℝ × X)) :=
  {p | p.2 ∈ T.box ∧ 0 ≤ p.1 ∧ slide p.1 p.2 ∈ T.box}

lemma Tube.start_closed (T : Tube W) : Ev (IsClosed T.start) :=
  T.compact.mono fun k => (k.isClosed.preimage continuous_snd).inter
    ((isClosed_le continuous_const continuous_fst).inter
      (k.isClosed.preimage ((continuous_fst.smul continuous_const).add continuous_snd)))

structure Thrust (D : EngineData I) (W : Scale) (d : Hy ℝ) (x : Hy X) : Prop where
  a : SJ W.sub 1 D.a x
  sym : Ev (D.a x).IsSymm
  b : SJ W.sub 1 D.b x
  q : SJ W.sub 1 D.q x
  base : 1 ≲[W.sub] D.q x
  off : SJ W.sub d D.off x

variable [DecidableEq I]

structure Engine (D : EngineData I) (T : Tube W) (d : Hy ℝ) : Prop where
  a_sm : Sm D.a
  b_sm : Sm D.b
  q_sm : Sm D.q
  p_zero : Ev (D.p 0 = 0)
  p_size : ‖D.p‖ ≐[W.sub] 1
  tiny : d ≺[W.sub] 1
  lower : W.K⁻¹ ≲[W.sub] d
  point {x : Hy X} : Ev (x ∈ T.box) → Thrust D W d x
  flow {r : Hy ℝ} {x : Hy X} : Ev ((r, x) ∈ T.start) →
    Ev (Soft (Function.uncurry D.H) (r, x)) ∧ SJ W.sub 1 (D.H r) x ∧
    Ev (HasStep D.H r x (D.inv x • (D.B x * D.H r x)))
  init {x : Hy X} : Ev (x ∈ T.box) → Ev (D.H 0 x = 1)

namespace EngineData

variable (D : EngineData I)

def rate : Hy (X → Square I) :=
  fun x => pd 0 D.q x • (1 : Square I) + D.B x

def trip (T : Tube W) : CruiseData I where
  a := D.a
  p := D.p
  q := D.q
  iq := stretch T.box D.inv
  L := adjointForm D.a D.b 0
  D := D.rate
  F := Function.curry (stretch T.start (Function.uncurry D.rawF))

end EngineData

namespace Engine

variable {D : EngineData I} {T : Tube W} {d r : Hy ℝ} {x : Hy X}

lemma ne (k : Engine D T d) (h : Ev (x ∈ T.box)) : Ev (D.q x ≠ 0) := by
  ugrow [(k.point h).base]

lemma iq (k : Engine D T d) :
    Sm (D.trip T).iq ∧ ∀ x : Hy X, Ev (x ∈ T.box) → Ev ((D.trip T).iq =ᶠ[𝓝 x] D.inv) := by
  apply stretches (T.compact.mono fun c => c.isClosed)
  intro y h
  filter_upwards [k.ne h, k.q_sm] with i n s
  exact (s.continuous.continuousAt.eventually_ne n).mono fun _ z =>
    (contDiffAt_const.mul s.contDiffAt).inv (mul_ne_zero two_ne_zero z)

lemma lift (k : Engine D T d) :
    Joint (D.trip T).F ∧ ∀ z : Hy (ℝ × X), Ev (z ∈ T.start) →
      Ev (Function.uncurry (D.trip T).F =ᶠ[𝓝 z] Function.uncurry D.rawF) := by
  apply stretches T.start_closed
  intro z h
  have n := k.ne (h.mono fun m => m.1)
  have n' := k.ne (h.mono fun m => m.2.2)
  filter_upwards [n, n', k.q_sm, (k.flow (r := z.1) (x := z.2) h).1] with i n n' s m
  have a : ContDiff ℝ ∞ (fun p : ℝ × X => D.q p.2) := s.comp contDiff_snd
  have b := s.comp (f := fun p : ℝ × X => slide p.1 p.2)
    ((contDiff_fst.smul contDiff_const).add contDiff_snd)
  filter_upwards [a.continuous.continuousAt.eventually_ne n,
    b.continuous.continuousAt.eventually_ne n', m] with y e e' g
  have t := (thread_cd (div_ne_zero e' e)).comp y (b.contDiffAt.div a.contDiffAt e)
  exact (t.mul ((contDiffAt_const.mul b.contDiffAt).inv (mul_ne_zero two_ne_zero e'))).smul g

lemma fjet (k : Engine D T d) (h : Ev ((r, x) ∈ T.start)) :
    SJ W.sub 1 ((D.trip T).F r) x := by
  have a := k.point (h.mono fun m => m.1)
  have b := k.point (h.mono fun m => m.2.2)
  have s : SJ W.sub 1 (fun y => D.q (slide r y) / D.q y) x := by
    fjgrow [sj_slide b.q, a.q, a.base]
  have t := thread_sj s (by ugrow [a.q.val, a.base, b.base])
  have j : SJ W.sub 1 (D.rawF r) x := by
    unfold EngineData.rawF EngineData.inv
    fjgrow [sj_slide b.q, b.base, t, (k.flow h).2.1]
  apply j.congr
  filter_upwards [k.lift.2 _ h] with i e
  exact e.comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)

lemma slide_deriv (r : ℝ) (x : X) {q : X → ℝ} (sq : ContDiff ℝ ∞ q) :
    HasDerivAt (fun s => q (slide (r-s) x)) (-pd 0 q x) r := by
  have p : HasDerivAt (fun s => slide (r-s) x) (-tick) r := by
    simpa [slide] using (((hasDerivAt_id' r).const_sub r).smul_const tick).add_const x
  simpa only [map_neg, sub_self, slide_zero] using!
    (sq.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt
      (f := fun s => slide (r-s) x) r p

lemma thread_slide (r : ℝ) (x : X) {q : X → ℝ} (sq : ContDiff ℝ ∞ q)
    (n : q x ≠ 0) {c : ℝ} (m : c ≠ 0) :
    HasDerivAt (fun s => thread (c / q (slide (r-s) x)))
      ((2*q x)⁻¹ * pd 0 q x * thread (c / q x)) r := by
  have nz : q (slide (r-r) x) ≠ 0 := by simpa only [sub_self, slide_zero]
  refine ((thread_deriv (div_ne_zero m nz)).comp (h := fun s => c / q (slide (r-s) x)) r
    ((hasDerivAt_const r c).div (slide_deriv r x sq) nz)).congr_deriv ?_
  simp only [sub_self, slide_zero]
  field_simp
  ring

lemma fstep (k : Engine D T d) (h : Ev ((r, x) ∈ T.start)) :
    Ev (HasStep (D.trip T).F r x
      ((D.trip T).iq x • (D.rate x * (D.trip T).F r x))) := by
  have a := h.mono fun m => m.1
  filter_upwards [k.lift.2 _ h, k.iq.2 _ a, k.ne a, k.ne (h.mono fun m => m.2.2),
    k.q_sm, (k.flow h).2.2] with i fe e n m sq g
  have t : Tendsto (fun s => (s, slide (r-s) x)) (𝓝 r) (𝓝 (r, x)) :=
    tendsto_id.prodMk_nhds (by
      have j : ContinuousAt (fun s => slide (r-s) x) r :=
        ((continuousAt_const.sub continuousAt_id).smul continuousAt_const).add continuousAt_const
      simpa only [ContinuousAt, sub_self, slide_zero] using j)
  rw [e.eq_of_nhds, show (D.trip T).F r x = D.rawF r x from fe.eq_of_nhds]
  unfold HasStep at *
  suffices j : HasDerivAt (fun s => D.rawF s (slide (r-s) x))
      (D.inv x • (D.rate x * D.rawF r x)) r from
    j.congr_of_eventuallyEq (fe.comp_tendsto t)
  simp only [EngineData.rawF, slide_slide, add_sub_cancel]
  refine (((thread_slide r x sq n m).mul_const _).smul g).congr_deriv ?_
  simp only [sub_self, slide_zero, EngineData.inv, EngineData.rate, Matrix.mul_smul, add_mul,
    Matrix.smul_mul, one_mul]
  module

lemma hit_div {a : X → Mat 4 4} {q : X → ℝ} {x : X}
    (ha : DifferentiableAt ℝ a x) (hq : DifferentiableAt ℝ q x) (p : X) :
    hit p (divPrincipal I (grad a x)) - pd 0 q x • (1 : Square I) =
      flux (fun y => a y *ᵥ p - q y • tick) x • (1 : Square I) := by
  have ta : DifferentiableAt ℝ (fun y => a y *ᵥ p) x :=
    diff_bil (FCalc.mulVec : Mat 4 4 →L[ℝ] X →L[ℝ] X) ha (differentiableAt_const p)
  have t : flux (fun y => q y • tick) x = pd 0 q x := by
    simp [flux_eq, pd_smul_const hq, tick, Pi.single_apply]
  rw [flux_sub ta (hq.smul_const _), t, sub_smul]
  congr 1
  have g (i : Fin 4) : pd i (fun y => a y *ᵥ p) x = pd i a x *ᵥ p :=
    pd_clm_comp (FCalc.mulVec.flip p) ha
  change (∑ j, p j • (∑ i, pd i a x i j) • (1 : Square I)) = _
  simp only [flux_eq, g, Matrix.mulVec, dotProduct, smul_smul, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

lemma match_dir (k : Engine D T d) (h : Ev (x ∈ T.box)) :
    SJ W.sub d (fun y => hit D.p ((D.trip T).L y).b - D.rate y) x := by
  have z : SJ W.sub d (fun y => flux D.off y • (1 : Square I)) x := by
    unfold flux
    fjgrow [(k.point h).off.grad]
  apply z.congr
  filter_upwards [k.a_sm, k.q_sm] with i a q
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [show ((D.trip T).L y).b =
    divPrincipal I (grad D.a y) + -dualize (D.b y) from rfl]
  rw [EngineData.rate, EngineData.B, map_add, add_sub_add_right_eq_sub]
  exact hit_div (a.differentiable (by decide) y) (q.differentiable (by decide) y) _

lemma adj_sj {a : Hy (X → Mat 4 4)} {b : Hy (X → Drift I)}
    (ha : SJ W.sub 1 a x) (hb : SJ W.sub 1 b x) :
    SJ W.sub 1 (adjointForm a b 0) x := by
  have t := hb.map dualize
  unfold adjointForm divergenceForm adjPotential flux
  simp only [Pi.zero_apply]
  fjgrow [ha, ha.grad, t, SJ.grad t]

lemma adj_sm {a : X → Mat 4 4} {b : X → Drift I}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (adjointForm a b 0) := by
  have t := cd_dual hb
  have g := (divPrincipal I).contDiff.comp (cd_grad ha)
  have p := (divFlux (E := Square I)).contDiff.comp (cd_grad t)
  unfold adjointForm divergenceForm adjPotential
  simp only [Pi.zero_apply]
  exact ha.prodMk ((g.add t.neg).prodMk (contDiff_const.sub p))

theorem cruise (k : Engine D T d) : Cruise (D.trip T) T d where
  a_sm := k.a_sm
  q_sm := k.q_sm
  iq_sm := k.iq.1
  p_time := k.p_zero
  p := k.p_size.1
  tiny := k.tiny
  lower := k.lower
  good x hx := by
    have j := k.point hx
    have e := k.iq.2 _ hx
    have z : SJ W.sub 1 D.inv x := by
      unfold EngineData.inv
      fjgrow [j.q, j.base]
    refine ⟨j.a, j.sym, j.q, z.congr e, ?_, j.off⟩
    filter_upwards [e, k.ne hx] with i e n
    rw [e.eq_of_nhds]
    exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero n)
  principal := .of_forall fun _ => rfl
  L_sm := filter_all _ => adj_sm ¡k.a_sm ¡k.b_sm
  D_sm := by
    filter_upwards [k.q_sm, k.b_sm] with i q b
    have t := cd_dual b
    have p : ContDiff ℝ ∞ (pd 0 D.q) :=
      contDiff_iff_contDiffAt.mpr fun _ => q.contDiffAt.pd 0 (by decide)
    have v := (hit (E := Square I) D.p).contDiff.comp t.neg
    exact (p.smul (contDiff_const (c := (1 : Square I)))).add v
  F_sm := k.lift.1
  coef h := adj_sj (k.point h).a (k.point h).b
  match_dir h := k.match_dir h
  path {r x} a b c := by
    have j : Ev ((r, x) ∈ T.start) := filter_all _ => ⟨¡a, ¡b, ¡c⟩
    exact ⟨k.fjet j, k.fstep j⟩
  start {x} h := by
    have j : Ev ((0, x) ∈ T.start) :=
      h.mono fun m => ⟨m, le_rfl, by simpa only [slide_zero]⟩
    filter_upwards [k.lift.2 _ j, k.init h, k.ne h, k.iq.2 _ h] with i e a n p v
    rw [show (D.trip T).F 0 x = D.rawF 0 x from e.eq_of_nhds,
      p.eq_of_nhds, EngineData.rawF, a, slide_zero, div_self n]
    simp [thread, Matrix.smul_mulVec]

theorem green (k : Engine D T d) {u g : Hy (X → U I)} (su : Sm u) (sg : Sm g)
    (eqn : Ev (∀ x ∈ T.box, wc (divergenceForm D.a D.b 0) u x = g x)) :
    Ev (∀ v : X → U I, ContDiff ℝ ∞ v → tsupport v ⊆ T.box →
      pair T.box u (wc (D.trip T).L v) = pair T.box g v) := by
  have hy : Ev (∀ x ∈ T.box, (D.a x).IsSymm) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => (k.point h).sym
  exact filter_all _ => fun _ hv t => pair_green ¡T.compact ¡k.a_sm ¡k.b_sm
    ¡k.cruise.L_sm ¡su ¡sg ¡hy ¡eqn hv t

lemma clean (k : Engine D T d) {g : Hy (X → U I)} (sg : Sm g) {B : Hy ℝ}
    (j : ∀ x : Hy X, Ev (x ∈ T.box) → SJ W.sub B g x)
    (b : B ≲[W.poly] 1) :
    Deaf T T.box ((D.trip T).freq W) g :=
  Deaf.slow sg j b (by
    change W.K ≲[W.sub] ‖W.K • D.p‖
    simp only [norm_smul]
    ugrow [k.p_size])

end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap
