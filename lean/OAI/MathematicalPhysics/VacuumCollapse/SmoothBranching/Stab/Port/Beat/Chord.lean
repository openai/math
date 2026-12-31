module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortBeatReed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Challenge
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The resonance identity determines the field

Implements ChallengeAPI. A key use of flexibility of waves: we
can tune **on an interval**, not just at a point. Combined with
Euler homogeneity (on the probe graphs themselves), this enables
linear algebra on a shared distributional chord.

* `scale_curve`: use pullback on the whole radial sweep over the chord.
* `tune`: probe reparameterization.
* `matches_of_offers`: chordwise linear algebra applying OnPath.
* `Frame.line`: four reference directions definitively pin one field;
  now use chord comparison on all visible directions.
* `Window.germ`: a.e. chord misses the exceptional set, on which
  availability can fail. Use transverse slicing to conclude.
* `unique` and gluing: works even with disconnected visibility fibers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Topology
open Ultra Distr EAlg
open Generic (K K_poly poly step step_tiny)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

open scoped FastMeasure Probes

open Bichar hiding Weak
open MeasureTheory
open scoped ContDiff

namespace Chord
open SmoothBranching.Extensions

/-! ## Homogeneity on curves -/

lemma transverse_avg {u : Sq (ℝ × ℝ → ℝ)} {c : ℝ}
    (h : ∀ s : ℝ, Transverse u (fun t => (t,s)) c) :
    Averageable u (Icc 0 1) c where
  compact := isCompact_Icc
  weak s _ := (h s).weak
  vertical s _ η hn := by
    apply (h s).vertical
    · exact fun he => hn (ContinuousLinearMap.ext fun y => by simpa using DFunLike.congr_fun he (0,y))
    · have hh : HasFDerivAt (fun t => t) (.id ℝ ℝ) c := hasFDerivAt_id c
      rw [(hh.prodMk (hasFDerivAt_const ..)).fderiv]
      ext; simp

lemma constant [Calculus] {u : Sq (ℝ × ℝ → ℝ)} {c : ℝ}
    (h : ∀ s : ℝ, Transverse u (fun t => (t,s)) c)
    (hd : ∀ s : ℝ, (fun z => fderiv ℝ u z (0,1)) =ᵈ[(c,s)] 0) :
    (fun t => u (t,1)) =ᵈ[c] (fun t => u (t,0)) := by
  let d : Sq (ℝ × ℝ → ℝ) := fun z => fderiv ℝ u z (0,1)
  have ht (s : ℝ) : Transverse d (fun t => (t,s)) c := (h s).beat_dir (.const _)
  apply (Calculus.avg_same (transverse_avg ht)
    (transverse_avg fun s => Sm.zero.beat_trans (h s).sm) (fun s _ => hd s)).congr_sub
  have hr : ∀ᶠ t in 𝓝 c, ∀ s ∈ uIcc (0:ℝ) 1, Weak u (t,s) ∧ Weak d (t,s) :=
    eventually_forall_compact isCompact_uIcc fun s _ => by
      rw [← nhds_prod_eq]
      exact (h s).weak.eventually.and (ht s).weak.eventually
  filter_upwards [hr] with t hh
  intro _
  simp only [avg, Pi.zero_apply, integral_zero, sub_zero]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => u (t,s))
    (fun s hs => ?_) (ContinuousOn.intervalIntegrable fun s hs => ?_)).symm
  · exact ((hh s hs).1.reps.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id _))
  · exact ((hh s hs).2.reps.cd.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

variable {a : Shade} {c : ℝ} {L : ℝ → V 4}

/-- Nonstationary against every nonzero null covector. -/
def Deep (a : Shade) (L : ℝ → V 4) (c : ℝ) : Prop :=
  ∀ k, bil (a.g (L c))⁻¹ k k = 0 → k ⬝ᵥ fderiv ℝ L c 1 = 0 → k = 0

def OpenAt (a : Shade) (z : Sky) := a.Good z ∧ a.Clear z

lemma fst_vel {z : ℝ → Sky} (hz : Sm z c) :
    (fderiv ℝ z c 1).1 = fderiv ℝ (Prod.fst ∘ z) c 1 := by
  rw [(hasFDerivAt_fst.comp c hz.diff.hasFDerivAt).fderiv]
  rfl

lemma Deep.transverse {z : ℝ → Sky} (h : Deep a (Prod.fst ∘ z) c) (hz : Sm z c)
    (ha : OpenAt a (z c)) : Transverse a.y z c := by
  refine ⟨hz, ha.1.weak_y, fun ξ hn he => ha.2.self_of_nhds _ hn ?_⟩
  rintro ⟨k,hk,hξ⟩
  obtain rfl : k = 0 := h k hk (by
    rw [← fst_vel hz, ← hξ]
    exact DFunLike.congr_fun he 1)
  exact hn (ContinuousLinearMap.ext fun t => (hξ t).trans (zero_dotProduct _))

lemma pull_euler [Calculus] {D : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
    {z : D → Sky} {x : D}
    (ha : OpenAt a (z x)) (ht : Transverse a.y z x) :
    euler a.y ∘ z =ᵈ[x] a.y ∘ z :=
  (ht.beat_dir (Sm.zero.prodMk sm_snd)).pull_same ht ha.1.euler

section

open Real

variable {p : ℝ → V 3} {d : ℝ → ℝ}

def push (d : ℝ → ℝ) (w : ℝ × ℝ) := exp (d w.1 * w.2)

lemma sm_push {w : ℝ × ℝ} (hd : Sm d w.1) : Sm (push d) w :=
  ((hd.comp sm_fst).smul sm_snd).beat_post
    (Eventually.of_forall fun _ => contDiff_exp.contDiffAt)

lemma has_push (d : ℝ → ℝ) (t s : ℝ) :
    HasDerivAt (fun r => push d (t,r)) (push d (t,s) * d t) s := by
  simpa only [push, mul_one] using! ((hasDerivAt_id s).const_mul (d t)).exp

def lift (L : ℝ → V 4) (p : ℝ → V 3) (d : ℝ → ℝ) (w : ℝ × ℝ) : Sky :=
  (L w.1, push d w • p w.1)

lemma lift_d {f : Sky → ℝ} {w : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (lift L p d w))
    (hz : Sm (lift L p d) w) (hd : Sm d w.1) :
    fderiv ℝ (fun y => push (-d) y * f (lift L p d y)) w (0,1) =
      (push (-d) w * d w.1) * euler f (lift L p d w) -
      (push (-d) w * d w.1) * f (lift L p d w) := by
  obtain ⟨t,s⟩ := w
  have h : HasDerivAt (fun r => lift L p d (t,r))
      (d t • ((0, (lift L p d (t,s)).2) : Sky)) s := by
    simp only [lift, Prod.smul_mk, smul_zero, smul_smul, mul_comm (d t)]
    exact (hasDerivAt_const s _).prodMk ((has_push d t s).smul_const (p t))
  have h' := (has_push (-d) t s).mul (hf.hasFDerivAt.comp_hasDerivAt s h)
  have hj : DifferentiableAt ℝ (fun w => push (-d) w * f (lift L p d w)) (t,s) :=
    (sm_push hd.neg).diff.mul (hf.comp _ hz.diff)
  refine ((hj.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))).unique h').trans ?_
  simp only [Function.comp_apply, Pi.neg_apply, map_smul, smul_eq_mul, euler]
  ring

lemma lift_constant [Calculus]
    (h : Deep a L c) (hL : Sm L c) (hp : Sm p c) (hd : Sm d c)
    (ha : ∀ r : ℝ, 0 < r → OpenAt a (L c, r • p c)) :
    let u : Sq (ℝ × ℝ → ℝ) := fun w => push (-d) w * a.y (lift L p d w)
    (fun t => u (t,1)) =ᵈ[c] (fun t => u (t,0)) := by
  let z := lift L p d
  have hz s : Sm z (c,s) :=
    (hL.comp sm_fst).prodMk ((sm_push hd).smul (hp.comp sm_fst))
  have ho s : OpenAt a (z (c,s)) := ha _ (exp_pos _)
  have ht s : Transverse a.y (z ∘ (fun t => (t,s))) c :=
    Deep.transverse h ((sm_id.prodMk (.const s)).beat_post (hz s)) (ho s)
  intro u
  apply constant (u := u)
  · intro s
    exact ((ht s).beat_inner (sm_id.prodMk (.const s)) (hz s)).beat_clm
      ((sm_push hd.neg).clm (ContinuousLinearMap.mul ℝ ℝ))
  intro s
  have ht' := (ht s).beat_outer (sm_id.prodMk (.const s)) (hz s)
  apply ((pull_euler (ho s) ht').beat_smul
    ((sm_push hd.neg).smul (hd.comp sm_fst))).congr_sub
  filter_upwards [ht'.eventually, continuousAt_fst.eventually hd.eventually] with w htw hdw
  intro _
  rw [Pi.zero_apply, sub_zero]
  exact lift_d (htw.weak.reps.cd.differentiableAt (by decide)) htw.sm hdw

/-- Euler homogeneity along a transverse curve, also for varying scales. -/
lemma scale_curve [Calculus] {r : ℝ → ℝ}
    (h : Deep a L c) (hL : Sm L c) (hp : Sm p c)
    (ha : ∀ b : ℝ, 0 < b → OpenAt a (L c, b • p c))
    (hr : Sm r c) (hn : 0 < r c) :
    (fun t => a.y (L t, r t • p t)) =ᵈ[c] (fun t => r t * a.y (L t, p t)) := by
  have he := hr.beat_cont.eventually (lt_mem_nhds hn)
  have hd : Sm (fun t => log (r t)) c :=
    (hr.eventually.and he).mono fun _ ht => ht.1.cd.log (ne_of_gt ht.2)
  apply ((lift_constant h hL hp hd ha).beat_smul hr).congr_sub
  filter_upwards [he] with t ht
  intro _
  simp [lift, push, exp_neg, exp_log (show 0 < r t from ht), ne_of_gt ht]

end

/-! ## Solving linear systems -/

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K : D → Fin 4 → V 4} {t : D}

def BasisAt (K : D → Fin 4 → V 4) (t : D) : Prop :=
  (∀ i, Sm (fun y => K y i) t) ∧ (Matrix.of (K t)).det ≠ 0

def solve {D' : Type} (K : D' → Fin 4 → V 4) (b : D' → V 4) (y : D') : V 4 :=
  (Matrix.of (K y))⁻¹ *ᵥ b y

lemma BasisAt.solve_eq (h : BasisAt K t) :
    ∀ᶠ y in 𝓝 t, ∀ b i, K y i ⬝ᵥ solve K b y = b y i := by
  filter_upwards [(sm_rows h.1).beat_det h.2] with y hy
  intro b i
  change (Matrix.of (K y) *ᵥ (Matrix.of (K y))⁻¹ *ᵥ b y) i = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy),
      Matrix.one_mulVec]

lemma BasisAt.separates (h : BasisAt K t) (v : V 4) (hv : ∀ i, K t i ⬝ᵥ v = 0) : v = 0 := by
  have he : Matrix.of (K t) *ᵥ v = 0 := funext hv
  rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.2),
    ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]

lemma BasisAt.sm (h : BasisAt K t) :
    Sm (fun y => mulVecB (Matrix.of (K y))⁻¹) t :=
  ((sm_rows h.1).beat_matrix_inv h.2).clm mulVecB

variable [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
  [FiniteDimensional ℝ D]

omit [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)] [FiniteDimensional ℝ D] in
lemma BasisAt.solve (h : BasisAt K t) (b : Sq (D → V 4)) (i : Fin 4) :
    (fun y => K y i ⬝ᵥ Chord.solve K b y) =ᵈ[t] (fun y => b y i) :=
  .of_eq (h.solve_eq.mono fun _ hy _ => hy b i)

lemma BasisAt.unique (h : BasisAt K t) {u v : Sq (D → V 4)}
    (he : ∀ i, (fun y => K y i ⬝ᵥ u y) =ᵈ[t] (fun y => K y i ⬝ᵥ v y)) :
    u =ᵈ[t] v :=
  same_of_rows fun w hw => h.separates w fun i => hw _ (h.1 i) (he i)

lemma dot {u v : Sq (D → V 4)} {k : D → V 4}
    (he : u =ᵈ[t] v) (hk : Sm k t) :
    (fun y => k y ⬝ᵥ u y) =ᵈ[t] (fun y => k y ⬝ᵥ v y) :=
  he.clm_apply (hk.clm dotDual.toContinuousLinearMap)
end

/-! ## Tuning

Given the deep chord L and an arc direction z(t) along it,
reparameterize each probe phase so its derivative along the
**arc direction** equals one, throughout a subchord about c.
-/

lemma primitive_of_cd {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ deriv f = g := by
  let f := fun t => ∫ s in (0:ℝ)..t, g s
  have hf (t) : HasDerivAt f (g t) t :=
    (hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have he : deriv f = g := funext fun t => (hf t).deriv
  exact ⟨f, contDiff_infty_iff_deriv.mpr ⟨fun t => (hf t).differentiableAt, he.symm ▸ hg⟩, he⟩

lemma primitive {g : ℝ → ℝ} (hg : Sm g c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ deriv f =ᶠ[𝓝 c] g := by
  obtain ⟨χ,hχ,e⟩ := exists_bump hg.eventually
  obtain ⟨f,hf,hd⟩ := primitive_of_cd (hχ.smul_right fun _ h => h).cd
  refine ⟨f,hf, ?_⟩
  rw [hd]
  filter_upwards [e] with t ht
  rw [ht, Pi.one_apply, one_smul]

lemma tune_fn {q r : ℝ → ℝ} (hq : Sm q c) (hr : Sm r c) (hn : fderiv ℝ q c 1 ≠ 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ deriv f ∘ q =ᶠ[𝓝 c] r := by
  have hi : (fderiv ℝ q c).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hn), ?_⟩
    ext
    simp
  obtain ⟨l,hl,he,-⟩ := beat_inverse hq hi
  have he' : l (q c) = c := he.eq_of_nhds
  obtain ⟨f,hf,hd⟩ := primitive (hl.beat_post (v := r) (by rwa [he']))
  exact ⟨f,hf,(hd.comp_tendsto hq.beat_cont).trans (he.fun_comp r)⟩

lemma grad_after {x : V 4} {φ : V 4 → ℝ} {f : ℝ → ℝ}
    (hφ : Sm φ x) (hf : ContDiff ℝ ∞ f) :
    grad (f ∘ φ) x = deriv f (φ x) • grad φ x := by
  refine (grad_comp (hf.differentiable (by decide) _) hφ.diff).trans ?_
  rw [← toSpanSingleton_deriv]
  exact funext fun _ => mul_comm _ _

section
variable {p : V 3} {X : Sq (ℝ → V 4)}

def arc (L : ℝ → V 4) (p : V 3) (t : ℝ) : Sky := (L t,p)

def v (a : Shade) (L : ℝ → V 4) (p : V 3) (t : ℝ) :=
  ((arc L p t).rayGen a.g).1

def k (L : ℝ → V 4) (φ : V 4 → ℝ) (t : ℝ) := grad φ (L t)

def fits (a : Shade) (L : ℝ → V 4) (c : ℝ) (X : Sq (ℝ → V 4)) (φ : V 4 → ℝ) : Prop :=
  (fun t => k L φ t ⬝ᵥ X t) =ᵈ[c] (fun t => a.y (graph φ (L t)))

structure Tuned (a : Shade) (L : ℝ → V 4) (c : ℝ) (X : Sq (ℝ → V 4))
    (p : V 3) (ψ : V 4 → ℝ) : Prop where
  sm : Sm ψ (L c)
  speed : ∀ᶠ t in 𝓝 c, k L ψ t ⬝ᵥ v a L p t = 1
  fit : fits a L c X ψ

structure Nice (φ : V 4 → ℝ) (f : ℝ → ℝ) (x : V 4) : Prop where
  sm : Sm φ x
  cd : ContDiff ℝ ∞ f
  pos : 0 < deriv f (φ x)

variable {φ : V 4 → ℝ}

lemma fits.tune [Calculus] {f : ℝ → ℝ} (hX : fits a L c X φ)
    (h : Deep a L c) (hL : Sm L c)
    (ho : ∀ r : ℝ, 0 < r → OpenAt a ((graph φ (L c)).dilate r))
    (hf : Nice φ f (L c)) :
    fits a L c X (f ∘ φ) := by
  let r t := deriv f (φ (L t))
  have hr : Sm r c :=
    (hf.sm.comp hL).beat_post (Eventually.of_forall fun _ =>
      (contDiff_infty_iff_deriv.mp hf.cd).2.contDiffAt)
  have he := scale_curve h hL ((hf.sm.beat_grad.comp hL).clm (spCLM 3)) ho hr hf.pos
  apply ((Same.beat_smul hX hr).trans he.symm).congr_sub
  filter_upwards [hL.beat_cont.eventually hf.sm.eventually] with t ht
  intro _
  dsimp [graph, k]
  rw [grad_after ht hf.cd, smul_dotProduct, sp_smul]
  rfl

lemma tune [Calculus]
    (h : Deep a L c) (hL : Sm L c) (ha : OpenAt a (arc L p c))
    (hφ : Eik a.g φ (L c))
    (ho : ∀ r : ℝ, 0 < r → OpenAt a ((graph φ (L c)).dilate r))
    (hX : fits a L c X φ) (hs : 0 < speed a.g φ (arc L p c)) :
    ∃ f, Nice φ f (L c) ∧ Tuned a L c X p (f ∘ φ) := by
  let s t := k L φ t ⬝ᵥ v a L p t
  have hn : fderiv ℝ (φ ∘ L) c 1 ≠ 0 := by
    rw [fderiv_comp c hφ.sm.diff hL.diff, ContinuousLinearMap.comp_apply, ← grad_dot]
    exact fun he => hφ.here.ne (h _ hφ.here.null he)
  have hpos : 0 < s c := by
    unfold s k
    rw [grad_dot]
    exact hs
  have hv : Sm (v a L p) c :=
    ((hL.prodMk (.const p)).beat_post ha.1.sm_gen).beat_post sm_fst
  have hsm : Sm s c :=
    ((hφ.sm.beat_grad.comp hL).clm dotDual.toContinuousLinearMap).clm_apply hv
  obtain ⟨f,hf,he⟩ := tune_fn (hφ.sm.comp hL) (hsm.beat_inv hpos.ne') hn
  have hg : Nice φ f (L c) :=
    ⟨hφ.sm,hf, lt_of_lt_of_eq (inv_pos.mpr hpos) he.eq_of_nhds.symm⟩
  refine ⟨f,hg,hφ.sm.beat_post (Eventually.of_forall fun _ => hf.contDiffAt), ?_,
    hX.tune h hL ho hg⟩
  filter_upwards [he, hL.beat_cont.eventually hφ.sm.eventually,
    hsm.beat_cont.eventually_ne hpos.ne'] with t he' hφ' hn'
  change deriv f (φ (L t)) = (s t)⁻¹ at he'
  rw [k, grad_after hφ' hf, he', smul_dotProduct]
  exact inv_mul_cancel₀ hn'

/-! ## Chord comparison -/

/-- Write the vertical derivative, as tested on a spatial wave vector. -/
def W (a : Shade) (L : ℝ → V 4) (p : V 3) [RIdx] (t : ℝ) : V 4 :=
  dotDual.symm ((fderiv ℝ a.y (arc L p t)).comp (.prod 0 (spCLM 3)))

lemma W_dot [RIdx] (m : V 4) (t : ℝ) :
    m ⬝ᵥ W a L p t = fderiv ℝ a.y (arc L p t) (0, sp m) := by
  rw [dotProduct_comm]
  exact DFunLike.congr_fun (dotDual.apply_symm_apply _) m

/-- Discrepancy on this probe gradient. -/
def error (a : Shade) (L : ℝ → V 4) (p : V 3) (φ : V 4 → ℝ) (X : Sq (ℝ → V 4))
    [RIdx] (t : ℝ) :=
  k L φ t ⬝ᵥ X t - k L φ t ⬝ᵥ W a L p t

lemma pair_error {ψ : Phases} (h : Deep a L c) (hL : Sm L c)
    (ht : ∀ b, Tuned a L c X p (ψ b))
    (hp : speed a.g (diff ψ) (arc L p c) = 0 → OnPath a ψ (arc L p c)) :
    error a L p (ψ false) X =ᵈ[c] error a L p (ψ true) X := by
  have hg : ∀ᶠ t in 𝓝 c, grad (diff ψ) (L t) = k L (ψ false) t - k L (ψ true) t :=
    hL.beat_cont.eventually ((eventually_all.mpr fun b => (ht b).sm.eventually).mono
      fun _ h => grad_diff h)
  have hs : ∀ᶠ t in 𝓝 c, speed a.g (diff ψ) (arc L p t) = 0 := by
    filter_upwards [hg,(ht false).speed,(ht true).speed] with t he hf ht'
    rw [speed, ← grad_dot]
    change grad (diff ψ) (L t) ⬝ᵥ v a L p t = 0
    rw [he, sub_dotProduct, hf, ht', sub_self]
  have hz : Sm (arc L p) c := hL.prodMk (.const p)
  have hi := hp hs.self_of_nhds _ c rfl hz hs (by rw [fst_vel hz]; exact h)
  apply ((Same.sub (ht false).fit (ht true).fit).trans hi.symm).congr_sub
  filter_upwards [hg] with t he
  intro _
  simp only [error, vdiff, verticalOf, Pi.sub_apply, ← W_dot]
  change (grad (diff ψ) (arc L p t).1) = _ at he
  rw [he, sub_dotProduct]
  abel

/-- If all discrepancies agree, the difference between X and W must
be purely in the ray direction, by our unit speed normalization. -/
lemma compare {ψ : Fin 4 → V 4 → ℝ} {d : Sq (ℝ → ℝ)}
    (hL : Sm L c) (ht : ∀ i, Tuned a L c X p (ψ i))
    (hsep : ∀ w, (∀ i, k L (ψ i) c ⬝ᵥ w = 0) → w = 0)
    (he : ∀ i, error a L p (ψ i) X =ᵈ[c] d) :
    X =ᵈ[c] (fun t => W a L p t + d t • v a L p t) := by
  refine same_of_rows fun w hw => hsep _ fun i =>
    hw (k L (ψ i)) ((ht i).sm.beat_grad.comp hL) ((he i).congr_sub ?_)
  filter_upwards [(ht i).speed] with t hit
  intro _
  rw [error, dotProduct_add, dotProduct_smul, hit, smul_eq_mul, mul_one, ← sub_sub]

def Matches (a : Shade) (L : ℝ → V 4) (c : ℝ) (X : Sq (ℝ → V 4)) (p : V 3) : Prop :=
  (fun t => (arc L p t).cov a.g ⬝ᵥ X t) =ᵈ[c] a.y ∘ arc L p

lemma matches_of_compare [Calculus] {d : Sq (ℝ → ℝ)}
    (h : Deep a L c) (hL : Sm L c) (ha : OpenAt a (arc L p c))
    (he : X =ᵈ[c] (fun t => W a L p t + d t • v a L p t)) :
    Matches a L c X p := by
  have hz : Sm (arc L p) c := hL.prodMk (.const p)
  refine ((dot he (ha.1.sm_cov.comp hz)).trans (.of_eq ?_)).trans
    (pull_euler ha (Deep.transverse h hz ha))
  filter_upwards [hz.beat_cont.eventually ha.1.eventually] with t ht
  intro _
  simp only [Function.comp_apply]
  rw [dotProduct_add, dotProduct_smul, v, Sky.cov_dot_gen ht.slice ht.ne, smul_zero, add_zero,
    W_dot, Sky.sp_cov]
  rfl

/-- The pointwise challenge achieves matches on a deep chord. -/
lemma matches_of_challenge [Calculus] {arcs}
    (h : Deep a L c) (hL : Sm L c)
    (ho : ∀ p ∈ arcs, OpenAt a (arc L p c))
    (hc : Challenge a (L c) arcs) :
    ∃ X : Sq (ℝ → V 4), ∀ p ∈ arcs, Matches a L c X p := by
  obtain ⟨φ,hφ,ha,hd,hp⟩ := hc
  let K t i := k L (φ i) t
  let b : Sq (ℝ → V 4) := fun t i => a.y (graph (φ i) (L t))
  let X : Sq (ℝ → V 4) := solve K b
  have hb : BasisAt K c := ⟨fun i => (hφ i).2.sm.beat_grad.comp hL, hd⟩
  have hf (i) : fits a L c X (φ i) := hb.solve b i
  refine ⟨X, ?_⟩
  intro p hm
  obtain ⟨hs,hpair⟩ := hp p hm
  choose f hn ht using fun i => tune h hL (ho p hm) (hφ i).2 (ha i) (hf i) (hs i)
  let ψ i := f i ∘ φ i
  refine matches_of_compare h hL (ho p hm)
    (compare (d := error a L p (ψ 0) X) hL ht ?_ ?_)
  · intro w hw
    refine hb.separates w fun i => ?_
    have hw' := hw i
    rw [k, grad_after (hn i).sm (hn i).cd, smul_dotProduct, smul_eq_mul] at hw'
    exact (mul_eq_zero.mp hw').resolve_left (hn i).pos.ne'
  · intro i
    by_cases hi : i = 0
    · subst i; exact Same.rfl
    let j := fun b : Bool => if b then 0 else i
    have hf' r : ContDiff ℝ ∞ (f r) ∧ 0 < deriv (f r) 0 :=
      ⟨(hn r).cd, (hφ r).1 ▸ (hn r).pos⟩
    exact pair_error (ψ := ψ ∘ j) h hL (fun b => ht (j b))
      (hpair j hi (fun b => f (j b)) (fun b => hf' _))

end

variable {vis bad : Set Sky} {x : V 4} {p : V 3}

lemma matches_of_offers [Calculus] {arcs : Finset (V 3)}
    (ho : Offers a vis bad) (h : Deep a L c) (hL : Sm L c)
    (hn : arcs.Nonempty) (ha : ∀ p ∈ arcs, arc L p c ∈ vis \ bad)
    (hd : Dense {p | (L c,p) ∉ bad}) :
    ∃ X : Sq (ℝ → V 4), ∀ p ∈ arcs, Matches a L c X p := by
  have hg (p) (hm : p ∈ arcs) : OpenAt a (arc L p c) := ho.good _ (ha p hm).1
  obtain ⟨p₀,h₀⟩ := hn
  rcases ho.challenge _ ⟨p₀,(ha p₀ h₀).1⟩ hd with hz | hc
  · refine ⟨0, fun p hm => ?_⟩
    have ht := Deep.transverse (z := arc L p) h (hL.prodMk (.const p)) (hg p hm)
    have he : a.y ∘ arc L p =ᵈ[c] 0 := Same.beat_pull_zero (hz p (ha p hm).1) ht
    refine Same.trans ?_ he.symm
    exact .of_eq (Eventually.of_forall fun _ _ => dotProduct_zero _)
  · exact matches_of_challenge h hL hg (hc arcs ha)

/-! ## Reference frame

Pin the solution X to four fixed visible references.
-/

abbrev Refs := Fin 4 → V 3

def rows (a : Shade) (r : Refs) (x : V 4) (i : Fin 4) :=
  Sky.cov a.g (x, r i)

def Frame (a : Shade) (vis : Set Sky) (r : Refs) (x : V 4) : Prop :=
  (∀ i, (x, r i) ∈ vis) ∧ (Matrix.of (rows a r x)).det ≠ 0

def tones (a : Shade) (r : Refs) [RIdx] (x : V 4) (i : Fin 4) :=
  a.y (x, r i)

def field (a : Shade) (r : Refs) [RIdx] :=
  solve (rows a r) (tones a r)

variable {r : Refs}

namespace Frame
variable (hf : Frame a vis r x) (ho : Offers a vis bad)
include hf ho

lemma good (i) : OpenAt a (x,r i) := ho.good _ (hf.1 i)

lemma basis : BasisAt (rows a r) x :=
  ⟨fun i => (sm_id.prodMk (.const (r i))).beat_post (hf.good ho i).1.sm_cov,hf.2⟩

lemma eventually : ∀ᶠ y in 𝓝 x, Frame a vis r y := by
  have hb := hf.basis ho
  exact (eventually_all.mpr fun i => (continuousAt_id.prodMk continuousAt_const).eventually
    (ho.open_vis.mem_nhds (hf.1 i))).and ((sm_rows hb.1).beat_det hb.2)

variable [Calculus]

lemma weak : Weak (field a r) x := by
  have hw : Weak (tones a r) x := by
    apply Weak.pi
    intro i
    have hg := hf.good ho i
    exact ((hg.1.high hg.2).section_trans (f := fun y => (y,r i))
      (sm_id.prodMk (.const _)) rfl).pull_weak
  exact hw.clm_apply (hf.basis ho).sm

omit hf in
lemma transverse (hf : Frame a vis r (L c)) (h : Deep a L c) (hL : Sm L c) :
    Transverse (field a r) L c := by
  have ht (i) : Transverse (a.y ∘ fun x => (x,r i)) L c := by
    apply Transverse.beat_inner _ hL (sm_id.prodMk (.const _))
    exact Deep.transverse (z := arc L (r i)) h (hL.prodMk (.const _)) (hf.good ho i)
  have hu : Transverse (tones a r) L c :=
    ⟨hL,.pi fun i => (ht i).weak,fun _ hn he => .pi hn fun i => (ht i).vertical _ hn he⟩
  exact hu.beat_clm (hf.basis ho).sm

end Frame

lemma Frame.line [Calculus] (hf : Frame a vis r (L c)) (ho : Offers a vis bad)
    (h : Deep a L c) (hL : Sm L c) (hp : (L c,p) ∈ vis \ bad)
    (hr : ∀ i, (L c,r i) ∉ bad) (hd : Dense {p | (L c,p) ∉ bad}) :
    a.y ∘ arc L p =ᵈ[c] qdot a.g (field a r) ∘ arc L p := by
  classical
  let arcs := insert p (Finset.univ.image r)
  have hm : p ∈ arcs := Finset.mem_insert_self ..
  have ha : ∀ v ∈ arcs, arc L v c ∈ vis \ bad := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|h'
    · exact hp
    · obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h'
      exact ⟨hf.1 i, hr i⟩
  obtain ⟨X,hX⟩ := matches_of_offers ho h hL ⟨p,hm⟩ ha hd
  have hb : BasisAt (rows a r ∘ L) c :=
    ⟨fun i => ((hf.basis ho).1 i).comp hL,hf.2⟩
  have he : X =ᵈ[c] field a r ∘ L := by
    apply hb.unique
    intro i
    exact Same.trans (hX _ (by simp [arcs])) (hb.solve (tones a r ∘ L) i).symm
  have hg := (ho.good _ hp.1).1
  exact (Same.symm (hX p hm)).trans
    (dot he ((hL.prodMk (.const p)).beat_post hg.sm_cov))

lemma frame_open (ho : Offers a vis bad) (x) :
    IsOpen {r | Frame a vis r x} := by
  refine isOpen_iff_mem_nhds.mpr fun r (hr : Frame a vis r x) => ?_
  have hs (i) : Sm (fun q : Refs => (x,q i)) r := (Sm.const x).prodMk (sm_id.beat_pi i)
  have hg : Sm (fun q => Matrix.of (rows a q x)) r :=
    sm_rows fun i => (hs i).beat_post (hr.good ho i).1.sm_cov
  exact (eventually_all.mpr fun i =>
    (hs i).beat_cont.eventually (ho.open_vis.mem_nhds (hr.1 i))).and (hg.beat_det hr.2)

lemma frame_dense (ho : Offers a vis bad) (hp : (x,p) ∈ vis) {S : Set (V 3)} (hd : Dense S) :
    ∃ r, Frame a vis r x ∧ ∀ i, r i ∈ S := by
  have hn : {r | Frame a vis r x}.Nonempty :=
    wav_basis (ho.good _ hp).1.slice
      (ho.open_vis.preimage (continuous_const.prodMk continuous_id)) ⟨p,hp⟩
  obtain ⟨r,hr,hm⟩ := (dense_pi univ fun _ _ => hd).inter_open_nonempty _ (frame_open ho x) hn
  exact ⟨r,hr,fun i => hm i trivial⟩

/-! ## Slicing -/

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
    [FiniteDimensional ℝ D] [Calculus]
    {u v : Sq (ℝ × D → ℝ)} {s : Set (ℝ × D)}

lemma same_slices {x : ℝ × D} (hs : s ∈ 𝓝 x)
    (hu : ∀ w ∈ s, Transverse u (fun t => (t,w.2)) w.1)
    (hv : ∀ w ∈ s, Transverse v (fun t => (t,w.2)) w.1)
    (he : ∀ᵐ d ∂volume, ∀ t : ℝ, (t,d) ∈ s →
      (fun y => u (y,d)) =ᵈ[t] (fun y => v (y,d))) :
    u =ᵈ[x] v := by
  have hx := mem_of_mem_nhds hs
  refine Same.of_pair hs (hu x hx).weak (hv x hx).weak (fun f hf => ?_)
  rw [(Calculus.pair_slice hf hu).2, (Calculus.pair_slice hf hv).2]
  apply integral_congr_ae
  filter_upwards [he] with d hd
  have hj : ContDiff ℝ ∞ (fun t : ℝ => (t,d)) :=
    contDiff_id.prodMk contDiff_const
  have hj' : IsClosedEmbedding (fun t : ℝ => (t,d)) := by
    apply Isometry.isClosedEmbedding
    intro t u
    simp [Prod.edist_eq]
  exact pair_congr (s := {t | (t,d) ∈ s}) hd (fun t ht => (hv (t,d) ht).pull_weak)
    ⟨hf.cd.comp hj,hf.compact.comp_isClosedEmbedding hj',
      fun _ ht => hf.support (tsupport_comp_subset_preimage f hj.continuous ht)⟩

end

abbrev Slice := V 3 × V 3

lemma haar_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [FiniteDimensional ℝ E] :
    Measure.IsAddHaarMeasure (volume : Measure (E × E)) :=
  inferInstance

local instance : Measure.IsAddHaarMeasure (volume : Measure Slice) :=
  haar_prod (E := V 3)

lemma same_section [Calculus] {u v : Sq (Sky → ℝ)}
    {F : ℝ × Slice → Sky} {J : Sky → ℝ × Slice} {z : Sky}
    (hf : Sm F (J z)) (hj : Sm J z) (he : F ∘ J = id)
    (hu : Weak u z) (hv : Weak v z)
    (hs : u ∘ F =ᵈ[J z] v ∘ F) :
    u =ᵈ[z] v := by
  have ht {b : Sq (Sky → ℝ)} (hb : Weak b z) : Transverse (b ∘ F) J z := by
    refine Transverse.beat_inner ?_ hj hf
    rw [he]
    exact hb.beat_surj sm_id (by rw [fderiv_id]; exact Function.surjective_id)
  have hi : u ∘ (F ∘ J) =ᵈ[z] v ∘ (F ∘ J) := (ht hu).pull_same (ht hv) hs
  rw [he] at hi
  exact hi

/-! ## Chord coordinates and the exceptional set -/

def line (u b : V 3) (t : ℝ) : V 4 :=
  tx t (b + t • u)

def chart (u : V 3) (w : ℝ × Slice) : Sky :=
  (line u w.2.1 w.1,w.2.2)

def foot (u : V 3) (z : Sky) : Slice :=
  (sp z.1 - z.1 0 • u, z.2)

def readout (u : V 3) (z : Sky) :=
  (z.1 0, foot u z)

variable {u b : V 3} {z : Sky}

lemma sm_chart {w} : Sm (chart u) w :=
  let hb := sm_snd.beat_post sm_fst (x := w)
  let h := sm_fst.prodMk (hb.add (sm_fst.smul (.const u)))
  (h.clm (txCLE 3).toContinuousLinearMap).prodMk (sm_snd.beat_post sm_snd)

lemma sm_line : Sm (line u b) c :=
  ((sm_id.prodMk (.const ((b,0) : Slice))).beat_post (sm_chart (u := u))).beat_post sm_fst

lemma sm_foot : Sm (foot u) z :=
  ((sm_fst.clm (spCLM 3)).sub ((sm_fst.beat_pi 0).smul (.const u))).prodMk sm_snd

lemma sm_readout : Sm (readout u) z :=
  (sm_fst.beat_pi 0).prodMk sm_foot

lemma chart_readout : chart u ∘ readout u = id := by
  funext z
  simp [chart, readout, line, foot]

lemma foot_chart (t : ℝ) (d : Slice) : foot u (chart u (t,d)) = d := by
  simp [chart, line, foot]

def Warm (a : Shade) (u : V 3) (x : V 4) : Prop :=
  (Cone.ofSlice (a.g x)).time (tx 1 u)

lemma Warm.deep (h : Warm a u (line u b c)) (hs : Sliced (a.g (line u b c))) :
    Deep a (line u b) c := by
  have hd : HasDerivAt (line u b) (tx 1 u) c := by
    have hh : HasDerivAt (fun t => b + t • u) u c := by
      simpa using! ((hasDerivAt_id c).smul_const u).const_add b
    exact (txCLE 3).hasFDerivAt.comp_hasDerivAt c ((hasDerivAt_id c).prodMk hh)
  intro k hk he
  rw [fderiv_apply_one_eq_deriv, hd.deriv] at he
  by_contra hn
  rcases hs.good.mono_or_neg hk.le with hm|hm
  · exact (hs.good.mono_dot_pos hm hn h).ne' he
  · exact (hs.good.mono_dot_pos hm (neg_ne_zero.mpr hn) h).ne'
      (by rw [neg_dotProduct, he, neg_zero])

lemma warm_exists (ha : a.Vacuum x) : ∃ u, Warm a u x := by
  refine ⟨sp (sliceFlow (a.g x)), ?_⟩
  rw [Warm, ← ha.slice.sliceFlow_zero, tx_sp]
  exact ha.slice.sliceFlow_time

lemma Warm.eventually (h : Warm a u x) (ha : a.Vacuum x) : ∀ᶠ y in 𝓝 x, Warm a u y := by
  obtain ⟨hn,hp⟩ := (Cone.ofSlice_time _ _).mp h
  filter_upwards [(ha.sm.beat_cont.bil continuousAt_const continuousAt_const).eventually
    (gt_mem_nhds hn)] with _ hy using (Cone.ofSlice_time _ _).mpr ⟨hy,hp⟩

lemma null_small {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
    [FiniteDimensional ℝ D] {s : Set D} (h : dimH s < Module.finrank ℝ D) :
    volume s = 0 := by
  apply measure_zero_of_dimH_lt (d := Module.finrank ℝ D)
  · push_cast
    exact Measure.absolutelyContinuous_isAddHaarMeasure ..
  · simpa

lemma ae_clear (ho : Offers a vis bad) (u : V 3) :
    ∀ᵐ d ∂volume, ∀ t, chart u (t,d) ∉ bad := by
  have hs : ContDiff ℝ 1 (foot u) :=
    contDiff_iff_contDiffAt.mpr fun _ => sm_foot.cd.of_le (by decide)
  have hi : dimH (foot u '' bad) ≤ 5 :=
    (hs.differentiable one_ne_zero).differentiableOn.dimH_image_le.trans ho.thin
  have hn := null_small (hi.trans_lt (by norm_num [Slice, V]))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with d hd
  exact fun t hm => hd ⟨_, hm, foot_chart t d⟩

def Reliable (bad : Set Sky) (u p : V 3) : Prop :=
  ∀ᵐ b ∂volume, ∀ t, (line u b t,p) ∉ bad

lemma reliable_dense (ho : Offers a vis bad) (u) :
    Dense {p | Reliable bad u p} :=
  Measure.dense_of_ae (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ae_clear ho u)))

def Window (a : Shade) (vis : Set Sky) (u : V 3) (r : Refs) (x : V 4) : Prop :=
  Warm a u x ∧ Frame a vis r x

lemma Window.eventually (h : Window a vis u r x) (ho : Offers a vis bad) :
    ∀ᶠ y in 𝓝 x, Window a vis u r y :=
  (h.1.eventually (h.2.good ho 0).1.vacuum).and (h.2.eventually ho)

variable [Calculus]

lemma ae_matches (ho : Offers a vis bad) (hr : ∀ i, Reliable bad u (r i)) :
    ∀ᵐ d ∂volume, ∀ c : ℝ,
      chart u (c,d) ∈ vis → Window a vis u r (line u d.1 c) →
      a.y ∘ arc (line u d.1) d.2 =ᵈ[c] qdot a.g (field a r) ∘ arc (line u d.1) d.2 := by
  have he : ∀ᵐ b ∂volume,
      (∀ᵐ p ∂volume, ∀ t, (line u b t,p) ∉ bad) ∧
      (∀ i t, (line u b t,r i) ∉ bad) :=
    (Measure.ae_ae_of_ae_prod (ae_clear ho u)).and (eventually_all.mpr hr)
  have hf : Measure.QuasiMeasurePreserving Prod.fst (volume : Measure Slice) volume :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [ae_clear ho u, hf.ae he] with d hd he'
  intro c hv hw
  exact hw.2.line ho (hw.1.deep (ho.good _ hv).1.slice) sm_line ⟨hv,hd c⟩
    (fun i => he'.2 i c) (Measure.dense_of_ae (he'.1.mono fun _ h => h c))

/-- Local solution, on all visible patches over this window. -/
lemma Window.germ (h : Window a vis u r z.1) (ho : Offers a vis bad)
    (hr : ∀ i, Reliable bad u (r i)) (hz : z ∈ vis) :
    a.y =ᵈ[z] qdot a.g (field a r) := by
  let S := {w : ℝ × Slice |
    chart u w ∈ vis ∧ Window a vis u r (chart u w).1}
  have hs : S ∈ 𝓝 (readout u z) := by
    have hU : {z : Sky | z ∈ vis ∧ Window a vis u r z.1} ∈ 𝓝 z :=
      inter_mem (ho.open_vis.mem_nhds hz) (continuousAt_fst.eventually (h.eventually ho))
    apply ((sm_chart (u := u)).beat_cont.eventually
      (p := fun z => z ∈ vis ∧ Window a vis u r z.1))
    rw [show chart u (readout u z) = z from congrFun chart_readout z]
    exact hU
  have ha := (ho.good _ hz).1
  apply same_section (F := chart u) sm_chart sm_readout chart_readout
    ha.weak_y (ha.high_qdot (h.2.weak ho)).weak
  apply same_slices hs
  · rintro ⟨t,b,p⟩ ⟨hv,hw⟩
    refine Transverse.beat_inner ?_ (sm_id.prodMk (.const (b,p))) sm_chart
    exact Deep.transverse (z := arc (line u b) p)
      (hw.1.deep (ho.good _ hv).1.slice) (sm_line.prodMk (.const p)) (ho.good _ hv)
  · rintro ⟨t,b,p⟩ ⟨hv,hw⟩
    refine Transverse.beat_inner ?_ (sm_id.prodMk (.const (b,p))) sm_chart
    have hg := (ho.good _ hv).1
    have ht : Transverse (field a r ∘ Prod.fst) (arc (line u b) p) t := by
      refine Transverse.beat_inner ?_ (sm_line.prodMk (.const p)) sm_fst
      exact hw.2.transverse ho (hw.1.deep hg.slice) sm_line
    exact ht.beat_clm (hg.sm_cov.clm dotDual.toContinuousLinearMap)
  · exact (ae_matches ho hr).mono fun d hd t hm => hd t hm.1 hm.2

/-! ## Uniqueness and gluing -/

variable {X Y : Sq (V 4 → V 4)}

lemma unique (ha : a.Good z) (hx : Weak X z.1) (hy : Weak Y z.1)
    (he : qdot a.g X =ᵈ[z] qdot a.g Y) :
    X =ᵈ[z.1] Y := by
  refine same_of_rows fun w hw => wav_detect ha.slice ha.ne ?_
  have hs : ContinuousAt (fun p => (z.1,p)) z.2 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hs.eventually ha.eventually, hs.eventually he.eventually] with p hg he'
  have hs' : Sm (fun x => (x,p)) z.1 := sm_id.prodMk (.const p)
  exact hw _ (hs'.beat_post hg.sm_cov)
    (((hg.high_qdot hx).section_trans hs' rfl).pull_same
      ((hg.high_qdot hy).section_trans hs' rfl) he')

def Fits (a : Shade) (vis : Set Sky) (X : Sq (V 4 → V 4)) (x : V 4) : Prop :=
  Weak X x ∧ ∀ p, (x,p) ∈ vis → a.y =ᵈ[(x,p)] qdot a.g X

lemma local_solution (ho : Offers a vis bad) (hx : x ∈ Prod.fst '' vis) :
    ∃ X : Sq (V 4 → V 4), ∀ᶠ y in 𝓝 x, Fits a vis X y := by
  obtain ⟨⟨x,p⟩,hp,rfl⟩ := hx
  obtain ⟨u,hu⟩ := warm_exists (ho.good _ hp).1.vacuum
  obtain ⟨r,hf,hr⟩ := frame_dense ho hp (reliable_dense ho u)
  refine ⟨field a r, (Window.eventually ⟨hu,hf⟩ ho).mono fun y hw => ?_⟩
  exact ⟨hw.2.weak ho, fun q hq => Window.germ (z := (y,q)) hw ho hr hq⟩

end Chord

open Chord

lemma challengeAPI [Calculus] : ChallengeAPI where
  rigid {a vis bad} ho := by
    classical
    let S := Prod.fst '' vis
    have hs : IsOpen S := isOpenMap_fst _ ho.open_vis
    have hex (x) : ∃ X : Sq (V 4 → V 4), x ∈ S → ∀ᶠ y in 𝓝 x, Fits a vis X y := by
      by_cases h : x ∈ S
      · obtain ⟨X,hX⟩ := local_solution ho h
        exact ⟨X,fun _ => hX⟩
      · exact ⟨0, fun hx => (h hx).elim⟩
    choose F hF using hex
    have he : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, F x =ᵈ[y] F y := by
      intro x hx
      filter_upwards [hF x hx, hs.mem_nhds hx] with y hf hy
      have hg := (hF y hy).self_of_nhds
      obtain ⟨⟨y,p⟩,hp,rfl⟩ := hy
      exact unique (ho.good _ hp).1 hf.1 hg.1 ((hf.2 p hp).symm.trans (hg.2 p hp))
    obtain ⟨X,hX⟩ := Calculus.glue hs F (fun x hx => (hF x hx).self_of_nhds.1) he
    refine ⟨X,fun z hz => ?_⟩
    have hx : z.1 ∈ S := ⟨z,hz,rfl⟩
    have hf := (hF _ hx).self_of_nhds
    have ha := (ho.good _ hz).1
    have hw := (hX _ hx).weak hf.1
    have he' : a.y =ᵈ[z] qdot a.g X :=
      (hf.2 z.2 hz).trans
        (dot ((hw.beat_fst (z := z)).pull_same hf.1.beat_fst (hX _ hx)).symm ha.sm_cov)
    exact ⟨hw,he',fun ht => unique ha hw .zero
      ((he'.symm.trans ht).trans
        (.of_eq (Eventually.of_forall fun _ _ => (dotProduct_zero _).symm)))⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Port.Beat.challengeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat
