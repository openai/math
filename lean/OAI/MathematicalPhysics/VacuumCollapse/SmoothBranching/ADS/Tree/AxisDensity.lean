module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec.Crossings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIAlg
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Axis density and vector fields

On the good crossing region the main minus cone kernel is a sum
over signs of axis densities. Those are distributions on the fault
sheet (pulled by the appropriate sign flips). Here we convert the Haar
description to a delta distribution with explicit coefficients.

`Sheet`: disintegration identifying unitary fiber measure with
the pullback delta up to a universal positive constant.
`Axis`: the coefficients and formula (`axis_formula`), followed
by vector field geometry on the fault sheet (normal/tangent decomposition
of the axis Laplacian) and parity identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Matrix Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix

open scoped FastComplex FastInstances.Normed
open Spec

attribute [local irreducible] spn

namespace Sheet

/-! ## Orbit geometry -/

def step (x : Gate) (D : Pr) : Pr := mix D (unitary x.1 x.2)

theorem visit_eq (x D) : Gate.visit x D = (step x D, D) := by
  rw [Gate.visit, step, mix_unitary, rot_turn]
  rfl

theorem step_in (x D) : bothMom (step x D) = bothMom D :=
  sub_eq_zero.mp ((uni_unitary ..).fault D)

theorem step_mul (x y D) : step (Gate.mul x y) D = step y (step x D) := by
  simp only [step, Gate.mul]
  rw [unitary_mul, mix_mul]

theorem step_period (a p D) : step (a + 2*π, p) D = step (a,p) D := by
  simp only [step, unitary, periodic_cis a]

theorem ortho_step (x) : Ortho (step x) := (uni_unitary ..).ortho

private theorem glue {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] {f : X → A → X} {g : Y → A}
    (hf : Continuous (uncurry f)) (hg : Continuous g) :
    Continuous (uncurry (fun y x ↦ f x (g y))) :=
  hf.comp (continuous_snd.prodMk (hg.comp continuous_fst))

theorem continuous_step : Continuous (uncurry step) := by
  have h : Continuous (fun x : Gate ↦ unitary x.1 x.2) := continuous_unitary
  exact glue (bil_mix.contDiff (n := ∞)).continuous h

theorem continuous_go (D) : Continuous (fun x ↦ step x D) :=
  continuous_step.uncurry_right _

def big : Set Pr := {D | (asPairMat D).det ≠ 0}

theorem isOpen_big : IsOpen big :=
  isOpen_ne_fun lin_asPairMat.continuous.matrix_det continuous_const

theorem one_mem : ofPairMat 1 ∈ big := by simp [big]

theorem smooth_mom : ContDiff ℝ ∞ bothMom := qua_bothMom.contDiff

theorem sub_mom : Submerses big bothMom :=
  ⟨isOpen_big, smooth_mom.contDiffOn, fun _ ↦ surj_bothMom⟩

open Polynomial in
theorem connected : IsPreconnected big := by
  apply isPreconnected_of_forall (ofPairMat 1)
  intro D hD
  let N := asPairMat D - 1
  let p : Polynomial ℂ := 1 + X * C N.trace + X ^ 2 * C N.det
  have hp (z) : p.eval z = (1 + z • N).det := by
    simp [p, trace_fin_two, det_fin_two]
    ring
  have h0 : ¬ p.IsRoot 0 := by simp [IsRoot, hp]
  have hp0 : p ≠ 0 := fun h ↦ h0 (by simp [h])
  let S : Set ℂ := {z | p.IsRoot z}ᶜ
  have hS : IsConnected S :=
    (finite_setOfPred_isRoot hp0).countable.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])
  let k (z : ℂ) := ofPairMat (1 + z • N)
  have hc : Continuous k :=
    lin_ofPairMat.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have m z : k z ∈ big ↔ z ∈ S := by simp [k, big, S, IsRoot, hp]
  have a : k 0 = ofPairMat 1 := by simp [k]
  have b : k 1 = D := by simp [k, N]
  exact ⟨k '' S, Set.image_subset_iff.mpr fun z hz ↦ (m z).mpr hz,
    ⟨0, h0, a⟩, ⟨1, (m _).mp (b.symm ▸ hD), b⟩, hS.isPreconnected.image k hc.continuousOn⟩

variable {C D : Pr}

def gates : Set Gate := Set.Icc (-π) π ×ˢ Set.univ

theorem compact_gates : IsCompact gates := isCompact_Icc.prod isCompact_univ

theorem fiber (h : D ∈ big) (e : bothMom C = bothMom D) :
    ∃ x ∈ gates, C = step x D := by
  have hb : (asPairMat (C,D).2).det ≠ 0 := h
  obtain ⟨a,p,he⟩ := (uni_via hb (sub_eq_zero.mpr e)).repr
  have hf := mix_via hb
  rw [he] at hf
  exact ⟨((cis a).arg,p),
    ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, Set.mem_univ _⟩,
    by simpa [step, unitary, cis_arg (norm_cis _)] using hf.symm⟩

theorem active (h : D ∈ big) (x) : step x D ∈ big := by
  rw [big, Set.mem_ofPred, step, asPairMat_mix, det_mul]
  exact mul_ne_zero h (uni_unitary ..).det_ne

def spanOf (K : Set Pr) : Set Pr := bothMom ⁻¹' (bothMom '' K)

theorem active_span {K} (hb : K ⊆ big) : spanOf K ⊆ big := by
  rintro C ⟨D,hD,e⟩
  obtain ⟨x,_,rfl⟩ := fiber (hb hD) e.symm
  exact active (hb hD) x

theorem compact_span {K} (hc : IsCompact K) (hb : K ⊆ big) : IsCompact (spanOf K) := by
  refine (compact_gates.prod hc |>.image continuous_step).of_isClosed_subset
    ((hc.image smooth_mom.continuous).isClosed.preimage smooth_mom.continuous) ?_
  rintro C ⟨D,hD,e⟩
  obtain ⟨x,hx,rfl⟩ := fiber (hb hD) e.symm
  exact ⟨(x,D), ⟨hx,hD⟩, rfl⟩

end Sheet

/-! ## A transport lemma -/

section

variable {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem Lin.divD {v : E → E} (h : Lin v) (x : E) :
    Tree.divD v x = h.tr := divD_clm h.clm x

variable [SchAPI] [DistAPI]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

theorem Submerses.push_vector {U} {p : E → G} {f : E → F} {v : E → E} {w : G → G}
    (hp : Submerses U p) (hf : Test U f) (hv : Lin v) (hw : Lin w)
    (e : ∀ x ∈ U, fderiv ℝ p x (v x) = w (p x)) (y : G) :
    pushD p (fun x ↦ fderiv ℝ f x (v x)) y =
      fderiv ℝ (pushD p f) y (w y) + (hw.tr - hv.tr) • pushD p f y := by
  apply add_right_cancel (b := hv.tr • pushD p f y)
  rw [add_assoc, ← add_smul, sub_add_cancel, ← Pi.smul_apply, ← hp.push_smul hf,
    ← Pi.add_apply, ← hp.push_add (hf.vf fun _ _ ↦ hv.contDiff.contDiffAt) (hf.smul _)]
  have t := congrFun (hp.push_ibp hf hv.contDiff.contDiffOn hw.contDiff e) y
  unfold transD at t
  simp only [hv.divD, hw.divD] at t
  exact t

end

namespace Sheet

/-! ## Fiber mass

Test with 1 near the fiber. The mass has derivative zero: the
infinitesimal change in volume from simultaneous left action on the
two columns agrees with that on their total moment.
-/

def UnitNear (D : Pr) (b : Pr → ℝ) : Prop :=
  ∀ C, bothMom C = bothMom D → b =ᶠ[𝓝 C] 1

theorem mass_cut {D} (h : D ∈ big) :
    ∃ b, Test big b ∧ (∀ C, 0 ≤ b C) ∧ ∀ᶠ E in 𝓝 D, UnitNear E b := by
  obtain ⟨K,hc,hK,hb⟩ := exists_compact_subset isOpen_big h
  rw [mem_interior_iff_mem_nhds] at hK
  obtain ⟨b,t,h0,h1⟩ := test_cutoff (compact_span hc hb) isOpen_big (active_span hb)
  exact ⟨b,t,fun C ↦ (h0 C).1, eventually_of_mem hK fun E he C e ↦ h1 C ⟨E,he,e.symm⟩⟩

def mass (D : Pr) : ℝ :=
  open Classical in
  if h : D ∈ big then pushD bothMom (mass_cut h).choose (bothMom D) else 0

variable {D : Pr} {b : Pr → ℝ} [SchAPI]

theorem mass_eq (h : D ∈ big) (hb : Test big b) (h1 : UnitNear D b) :
    mass D = pushD bothMom b (bothMom D) := by
  rw [mass, dite_eq_left h]
  obtain ⟨ht,_,hu⟩ := (mass_cut h).choose_spec
  exact sub_mom.push_congr ht hb fun C e ↦
    (hu.self_of_nhds _ e).eq_of_nhds.trans (h1 _ e).eq_of_nhds.symm

def content : ℝ := mass (ofPairMat 1)

theorem content_pos : 0 < content := by
  obtain ⟨a,t,h0,h1⟩ := mass_cut one_mem
  rw [content, mass_eq one_mem t h1.self_of_nhds]
  apply sub_mom.push_pos t h0
  rw [(h1.self_of_nhds _ rfl).eq_of_nhds]
  exact zero_lt_one

theorem deriv_mass [DistAPI] (h : D ∈ big) : HasFDerivAt mass (0 : Pr →L[ℝ] ℝ) D := by
  obtain ⟨b,t,_,hu⟩ := mass_cut h
  have dm := ((sub_mom.test_push t).differentiable _).hasFDerivAt.comp D
    ((smooth_mom.differentiable (by simp)) D).hasFDerivAt
  have e : mass =ᶠ[𝓝 D] pushD bothMom b ∘ bothMom := by
    filter_upwards [isOpen_big.mem_nhds h, hu] with E he hw
    exact mass_eq he t hw
  convert! dm.congr_of_eventuallyEq e using 1
  symm
  refine ContinuousLinearMap.ext fun W ↦ ?_
  rw [← cpair_between W h, ContinuousLinearMap.comp_apply, Lor.d_bothMom_cpair]
  set M := asPairMat W * (asPairMat D)⁻¹
  have hv := bil_cpair.right M
  have dg := sub_mom.push_vector t hv (Lor.bil_out.right M)
    (fun C _ ↦ Lor.d_bothMom_cpair M C) (bothMom D)
  rw [Lor.trace_out, trace_cpair, sub_self, zero_smul, add_zero] at dg
  rw [← dg]
  refine sub_mom.push_vanish (t.vf fun _ _ ↦ hv.contDiff.contDiffAt) fun C hc ↦ ?_
  rw [(hu.self_of_nhds C hc).fderiv_eq]
  simp

theorem mass_const [DistAPI] (h : D ∈ big) : mass D = content :=
  isOpen_big.is_const_of_fderiv_eq_zero connected
    (fun _ hd ↦ (deriv_mass hd).differentiableAt.differentiableWithinAt)
    (fun _ hd ↦ (deriv_mass hd).fderiv) h one_mem

/-! ## Fiber probability -/

def average (f : PairFn) (C : Pr) : ℂ :=
  ∫ x, f (step x C) ∂Gate.haar

variable {f : PairFn}

theorem rapInt_avg (t : Rapid f) :
    RapInt (fun x D ↦ f (step x D)) Gate.haar :=
  ((uTame_ortho ortho_step).fam_apply t).rapInt fun D ↦
    (t.continuous.comp (continuous_go D)).aestronglyMeasurable

theorem test_avg (t : Test big f) : Test big (average f) := by
  have hc := compact_span t.compact t.sub
  refine (Test.of_compact hc (rapInt_avg t.rapid).rapid_integral.smooth
    (fun D h ↦ ?_)).mono (active_span t.sub)
  have z x : f (step x D) = 0 :=
    t.on_tsupport.out fun hn ↦ h ⟨_, hn, step_in ..⟩
  simp [z]

theorem integral_avg (t : Rapid f) : (∫ C, average f C) = ∫ C, f C := by
  calc
    _ = ∫ x, ∫ C, f (step x C) ∂volume ∂Gate.haar :=
      rapObs_integral.integral (rapInt_avg t)
    _ = _ := by simp [fun x ↦ (ortho_step x).integral f]

theorem push_avg (t : Test big f) : pushD bothMom (average f) = pushD bothMom f := by
  refine sub_mom.push_eq (test_avg t) (sub_mom.test_push t).continuous fun w tw ↦ ?_
  rw [← (sub_mom.push t).dual w tw.continuous]
  refine Eq.trans ?_ (integral_avg (t.smul_left (fun _ _ ↦
    (tw.smooth.comp smooth_mom).contDiffAt)).rapid)
  simp only [average, step_in, integral_smul]

omit [SchAPI] in
theorem average_step (hc : Continuous f) (x D) :
    average f (step x D) = average f D := by
  simp_rw [average, ← step_mul]
  exact Gate.integral_left (hc.comp' (continuous_go D)) (fun _ _ ↦ by rw [step_period]) x

theorem fiber_density [DistAPI] (t : Test big f) (h : D ∈ big) :
    pushD bothMom f (bothMom D) = (content : ℂ) * average f D := by
  obtain ⟨b,btest,_,hu⟩ := mass_cut h
  have hb := hu.self_of_nhds
  rw [← push_avg t, ← mass_const h, mass_eq h btest hb]
  apply sub_mom.push_fiber btest (test_avg t)
    (ContinuousLinearMap.toSpanSingleton ℝ (average f D))
  intro C e
  obtain ⟨x,_,rfl⟩ := fiber h e
  rw [average_step t.continuous, (hb _ e).eq_of_nhds]
  simp

variable {φ : Quad → ℂ}

omit [SchAPI] in
theorem integrable_trace (t : Test good φ) {k : Gate → Pr → Pr}
    (hk : Continuous (uncurry k)) :
    Integrable (uncurry (fun x D ↦ φ (k x D, D))) (Gate.haar.prod volume) := by
  have hc : IsCompact (tsupport φ) := t.compact
  obtain ⟨b,tb,_,e⟩ := test_cutoff (hc.image continuous_snd) isOpen_univ (Set.subset_univ _)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn t.continuous.continuousOn
  refine ((tb.integrable.const_mul A).comp_snd _).mono
    (t.continuous.comp (hk.prodMk continuous_snd)).aestronglyMeasurable ?_
  refine Eventually.of_forall ?_
  rintro ⟨x,D⟩
  change ‖φ (k x D, D)‖ ≤ ‖A * b D‖
  by_cases h : (k x D, D) ∈ tsupport φ
  · rw [(e D ⟨_,h,rfl⟩).self_of_nhds, Pi.one_apply, mul_one]
    exact (hA _ h).trans (le_abs_self _)
  · rw [t.on_tsupport.out h, norm_zero]
    exact norm_nonneg _

theorem disintegrate [DistAPI] (t : Test good φ) (v) :
    deltaD fault v 0 φ =
      (content : ℂ) * ∫ x, (∫ D, φ (Gate.visit x D)) ∂Gate.haar := by
  have h : Test (big ×ˢ big) φ :=
    t.mono fun X hx ↦ ⟨Good.det_fst hx, Good.det_snd hx⟩
  refine (sub_mom.delta_zero_fubini isOpen_big smooth_mom.contDiffOn h v).trans ?_
  simp_rw [visit_eq]
  rw [integral_integral_swap (integrable_trace t continuous_step), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun D ↦ ?_)
  by_cases hd : D ∈ big
  · exact fiber_density ((h.slice' D).mono fun _ hx ↦ hx.1) hd
  have e C : φ (C, D) = 0 := h.out fun h' ↦ hd h'.2
  simp only [e, integral_zero, mul_zero]
  exact congrFun sub_mom.push_zero _

end Sheet

namespace Axis
open Sheet Spin

attribute [local simp] mat2_00 mat2_01 mat2_10 mat2_11

/-! ## Axis coefficients

We need extensions away from the fault sheet; these are chosen to
simplify continuation. In particular `weight` is polynomial in the
entries (and conjugates) of the matrix relating the two pairs.
-/

def z (X : Quad) : ℝ :=
  4 * Complex.normSq (via X 0 0) * Complex.normSq (via X 1 0)

def highSpin (U : CM 2) (i j : Fin 2) : ℂ :=
  (U i j * conj (U i.rev j.rev)) ^ 4

def lowSpin (U : CM 2) (i j : Fin 2) : ℂ :=
  if i = j then (if j = 0 then U.det else conj U.det) ^ 4 else 0

def weight (U : CM 2) (s : Branch) : ℂ :=
  if sector s.2 = sector s.1 then
    (if sector s.2 then highSpin U else lowSpin U) (pole s.2) (pole s.1)
  else 0

def w (s : Branch) (X : Quad) : ℂ := 2 / z X * weight (via X) s

def pot (s : Branch) (X : Quad) : ℂ :=
  16 / z X - 16 * Gate.spinOffset s.1

variable {X : Quad}

theorem z_pos (h : Good X) : 0 < z X := by
  unfold z
  exact mul_pos (mul_pos (by norm_num) (Complex.normSq_pos.mpr (via_ne h _ _)))
    (Complex.normSq_pos.mpr (via_ne h _ _))

theorem via_visit (x D) (h : Good (Gate.visit x D)) :
    via (Gate.visit x D) = unitary x.1 x.2 := by
  rw [visit_eq]
  exact via_mix h.det_snd _

theorem z_visit (x D) (h : Good (Gate.visit x D)) : z (Gate.visit x D) = Gate.z x := by
  rw [z, via_visit _ _ h, Sheet.unitary, qmat_ab, Gate.z, height]
  simp [Complex.normSq_eq_norm_sq]
  linear_combination congrArg (· ^ 2) (norm_ab x.2)

theorem highSpin_cis (t U i j) : highSpin (cis t • U) i j = highSpin U i j := by
  simp only [highSpin, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [mul_mul_mul_comm, conj_cis, ← cis_add, add_neg_cancel, cis_zero, one_mul]

theorem highSpin_unitary (t p i j) :
    highSpin (unitary t p) i j = qmat p.1 i j ^ 8 := by
  rw [Sheet.unitary, highSpin_cis, qmat_ab, highSpin]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem lowSpin_unitary (t p i j) :
    lowSpin (unitary t p) i j = qmat (turn t).1 i j ^ 8 := by
  rw [qmat_turn, lowSpin, det_unitary]
  fin_cases i <;> fin_cases j <;> simp [conj_cis] <;> ring

theorem weight_visit (x D s) (h : Good (Gate.visit x D)) :
    weight (via (Gate.visit x D)) s = Gate.entry x s := by
  rw [via_visit _ _ h, weight, Gate.entry, repWeight]
  split
  · split
    · exact highSpin_unitary ..
    · exact lowSpin_unitary ..
  · rfl

/-! ### Fractionality -/

def baseSet : Set Quad := {X | X.2 ∈ big}
def zone : Set Quad := {X | X ∈ baseSet ∧ z X ≠ 0}

theorem open_base : IsOpen baseSet := isOpen_big.preimage continuous_snd

section
variable {s : Set Quad} {f g : Quad → CM 2}

private theorem frac_det (hf : Fractional s f) : Fractional s (fun X ↦ (f X).det) := by
  have h := Fractional.matrix.mp hf
  simp_rw [det_fin_two]
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

private theorem frac_inv (hf : Fractional s f) (hn : ∀ X ∈ s, (f X).det ≠ 0) :
    Fractional s (fun X ↦ (f X)⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two]
  apply ((frac_det hf).cinv hn).smul
  have h := Fractional.matrix.mp hf
  refine Fractional.matrix.mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  · exact h 0 0

private theorem frac_mul (hf : Fractional s f) (hg : Fractional s g) :
    Fractional s (fun X ↦ f X * g X) :=
  Fractional.matrix.mpr fun i j ↦ Fractional.sum Finset.univ fun k ↦
    (Fractional.matrix.mp hf i k).mul (Fractional.matrix.mp hg k j)
end

theorem frac_via : Fractional baseSet via :=
  frac_mul (frac_inv (.of_smooth (lin_asPairMat.comp Lin.snd).contDiff) fun _ h ↦ h)
    (.of_smooth (lin_asPairMat.comp Lin.fst).contDiff)

theorem frac_z : Fractional baseSet z :=
  let h := Fractional.matrix.mp frac_via
  ((Fractional.const _).mul (h _ _).normSq).mul (h _ _).normSq

theorem open_zone : IsOpen zone :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦
    let hn := open_base.mem_nhds h.1
    inter_mem hn ((frac_z.contDiffAt hn).continuousAt.eventually_ne h.2)

theorem zone_good (h : Good X) : X ∈ zone := ⟨h.det_snd, (z_pos h).ne'⟩

theorem frac_divz (c : ℂ) : Fractional zone (fun X ↦ c / z X) :=
  (.cdiv (.const _) (frac_z.ofReal.mono fun _ h ↦ h.1)
    fun _ h ↦ Complex.ofReal_ne_zero.mpr h.2)

theorem frac_pot (s) : Fractional zone (pot s) :=
  (frac_divz _).sub (.const _)

theorem frac_w (s) : Fractional zone (w s) := by
  refine (frac_divz _).mul (Fractional.mono (s := baseSet) ?_ fun _ h ↦ h.1)
  have h := Fractional.matrix.mp frac_via
  unfold weight
  split
  · by_cases hs : sector s.2 = true <;> simp [hs]
    · exact ((h _ _).mul (h _ _).conj).pow _
    · unfold lowSpin
      split
      · split
        · exact (frac_det frac_via).pow _
        · exact (frac_det frac_via).conj.pow _
      · exact .const _
  · exact .const _

/-! ## Axis distribution -/

section

abbrev δ := deltaD (F := ℂ) fault (0,1) 0

def sample (s : Branch) (φ : Quad → ℂ) : Quad → ℂ :=
  w s * (Gate.lap φ + pot s * φ)

def axis (s : Branch) (φ : Quad → ℂ) : ℂ := δ (sample s φ)

def pref : ℂ := -1 / (16 * (content : ℂ))

variable {φ : Quad → ℂ} {U : Set Quad} {f g : PairFn}

theorem test_step (t : Test U φ) (r) : Test U (Gate.step r φ) :=
  t.vf fun _ _ ↦ (Gate.lin_swing r).contDiff.contDiffAt

theorem test_lap (t : Test U φ) : Test U (Gate.lap φ) :=
  ((test_step (test_step t _) _).add (test_step (test_step t _) _)).smul _

theorem test_flips (t : Test good φ) (s) : Test good (φ ∘ quadFlips s) :=
  (t.pre (ortho_quadFlips s).equiv).mono fun X h ↦ by
    have k : Good (quadFlips s X) := h
    change Good X
    simpa only [quadFlips_quadFlips] using k.mirror s

theorem smooth_w (s) (h : Good X) : ContDiffAt ℝ ∞ (w s) X :=
  ((frac_w s).contDiffAt (open_zone.mem_nhds (zone_good h))).of_le le_top

theorem smooth_pot (s) (h : Good X) : ContDiffAt ℝ ∞ (pot s) X :=
  ((frac_pot s).contDiffAt (open_zone.mem_nhds (zone_good h))).of_le le_top

theorem test_sample (t : Test good φ) (s) : Test good (sample s φ) :=
  ((test_lap t).add (t.mul_left (fun _ ↦ smooth_pot _))).mul_left fun _ ↦ smooth_w _

theorem readout_eventually [SchAPI] (t : Test good φ) (s : Branch)
    (hf : Rapid f) (e : φ = tile f g ∘ quadFlips s) :
    ∀ᶠ n in atTop, ∀ x D,
      Gate.readout s g D (Gate.pass (cap n) x (spike s.1 f)) =
        (-1 / 4) * sample s φ (Gate.visit x D) := by
  obtain ⟨b,hb,hl⟩ := t.compact.exists_forall_le'
    (fun _ h ↦ (frac_z.contDiffAt
      (open_base.mem_nhds (zone_good (t.sub h)).1)).continuousAt.continuousWithinAt)
    (fun _ h ↦ z_pos (t.sub h))
  filter_upwards [cap_eventually hb] with n hn x D
  rw [Gate.pass_readout _ _ _ _ hf t.smooth e]
  simp only [sample, Pi.add_apply, Pi.mul_apply]
  by_cases hv : Gate.visit x D ∈ tsupport φ
  · have h := t.sub hv
    have hz : (z (Gate.visit x D) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (z_pos h).ne'
    rw [w, weight_visit _ _ _ h, pot, ← z_visit _ _ h, hn _ (hl _ hv)]
    push_cast
    field_simp
    ring
  · rw [t.on_tsupport.out hv, (test_lap t.on_tsupport).out hv]
    ring

variable [SchAPI]

theorem content_ne : (content : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr content_pos.ne'

theorem pref_ne : pref ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) content_ne)

variable [DistAPI]

theorem bill_eventually (t : Test good (tile f g)) (hf : Rapid f) (s) :
    ∀ᶠ n in atTop, (4:ℝ)⁻¹ • Gate.bill (cap n) f g s =
      pref * axis s (tile f g ∘ quadFlips s) := by
  filter_upwards [readout_eventually (test_flips t s) s hf rfl] with n hn
  simp_rw [Gate.bill, Gate.ip_readout, hn, integral_const_mul]
  rw [axis, δ, disintegrate (test_sample (test_flips t s) s), pref, Complex.real_smul]
  push_cast
  rw [← mul_assoc _ (content : ℂ), ← div_div, div_mul_cancel₀ _ content_ne]
  ring

theorem axis_formula (t : Test good (tile f g)) (hf : Rapid f) (hg : Rapid g) :
    form mainOp f g - form coneOp f g =
      pref * ∑ s, axis s (tile f g ∘ quadFlips s) := by
  have h : Separated f g := fun C D hc hd ↦
    small_ne (X := (C,D)) (by
      by_contra hn
      exact mul_ne_zero hc ((map_ne_zero (starRingEnd ℂ)).mpr hd) (t.out hn))
  refine tendsto_nhds_unique (axis_limit hf hg h) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_all.mpr (bill_eventually t hf)] with n hn
  simp only [Finset.smul_sum, hn, Finset.mul_sum]

end

/-! ## Parity -/

def back := quadFlips ((true,true),(true,true))

theorem ortho_back : Ortho back := ortho_quadFlips _

@[simp] theorem back_back (Y) : back (back Y) = Y := by simp [back]

theorem back_good (h : Good X) : Good (back X) := h.mirror _

theorem back_flips (s Y) : back (quadFlips s Y) = quadFlips (branchCompl s) Y := by
  simp [back, quadFlips, flips, ← mirror_xor, branchCompl, signsCompl]

theorem back_mat (C) :
    asPairMat (flips (true,true) C) = (asPairMat C).map conj := by
  ext i j
  fin_cases j <;> simp [asPairMat, flips, mirror_true, asSpin_flip]

theorem via_back (Y) : via (back Y) = (via Y).map conj := by
  simp only [via, back, quadFlips, back_mat]
  have h (A : CM 2) : (A⁻¹).map conj = (A.map conj)⁻¹ := by
    change A⁻¹ᴴᵀ = Aᴴᵀ⁻¹
    rw [conjTranspose_nonsing_inv, transpose_nonsing_inv]
  rw [Matrix.map_mul, h]

theorem sector_compl (s) : sector (signsCompl s) = sector s := by
  rcases s with ⟨_|_,_|_⟩ <;> rfl

theorem pole_compl (s) : pole (signsCompl s) = (pole s).rev := by
  rcases s with ⟨_|_,_⟩ <;> rfl

theorem highSpin_compl (U : CM 2) (i j : Fin 2) :
    highSpin (U.map conj) i.rev j.rev = highSpin U i j := by
  simp [highSpin, mul_comm]

theorem lowSpin_compl (U : CM 2) (i j : Fin 2) :
    lowSpin (U.map conj) i.rev j.rev = lowSpin U i j := by
  have h : (U.map conj).det = conj U.det := ((starRingEnd ℂ).map_det U).symm
  fin_cases i <;> fin_cases j <;> simp [lowSpin, h]

theorem weight_compl (U : CM 2) (s) : weight (U.map conj) (branchCompl s) = weight U s := by
  simp only [weight, branchCompl, sector_compl, pole_compl]
  split
  · split
    · exact highSpin_compl ..
    · exact lowSpin_compl ..
  · rfl

theorem z_back (Y) : z (back Y) = z Y := by simp [z, via_back]

theorem w_back (s Y) : w (branchCompl s) (back Y) = w s Y := by
  rw [w, z_back, via_back, weight_compl, w]

theorem pot_back (s Y) : pot (branchCompl s) (back Y) = pot s Y := by
  simp only [pot, z_back, Gate.spinOffset, branchCompl, sector_compl]

/-! ## Input phase character -/

def tone (s : Signs) (u : ℝ × ℝ) : ℝ :=
  Plane.negate s.1 u.1 + Plane.negate s.2 u.2

theorem tone_smul (s t u) : tone s ((t:ℝ) • u) = t * tone s u := by
  rcases s with ⟨_|_,_|_⟩ <;> simp [tone, mul_add]

theorem highSpin_tor (U u i j) :
    highSpin (U * torM u) i j = cis (if j = 0 then u.1 - u.2 else u.2 - u.1) ^ 4 *
      highSpin U i j := by
  fin_cases j <;> simp [highSpin, torM, conj_cis, sub_eq_add_neg, cis_add] <;> ring

theorem lowSpin_tor (U u i j) :
    lowSpin (U * torM u) i j = cis (if j = 0 then u.1 + u.2 else -(u.1 + u.2)) ^ 4 *
      lowSpin U i j := by
  simp only [lowSpin, det_mul, det_torM]
  split
  · split
    · ring
    · rw [map_mul, conj_cis]
      ring
  · rw [mul_zero]

theorem weight_tor (U u s) : weight (U * torM u) s =
    cis (tone s.1 u) ^ 4 * weight U s := by
  simp only [weight]
  split
  · rename_i h
    rw [h]
    generalize s.1 = r
    rcases r with ⟨_|_,_|_⟩ <;>
      simp [sector, tone, highSpin_tor, lowSpin_tor, pole, sub_eq_add_neg, add_comm]
  · rw [mul_zero]

theorem w_turn (u s Y) : w s (Lor.tor (u,0) Y) =
    cis (tone s.1 u) ^ 4 * w s Y := by
  have e : via (Lor.tor (u,0) Y) = via Y * torM u := by
    simp [Lor.tor, via_phases]
  have a : z (Lor.tor (u,0) Y) = z Y := by
    simp [z, e, torM, Complex.normSq_eq_norm_sq]
  rw [w, w, e, a, weight_tor]
  ring

/-! ## Second-color vector fields

`J c` for unit complex `c` is a doubled arc normalization of
the angular generator orthogonal to the stabilizer circle.
-/

def bend (c : ℂ) (a : V 4) : V 4 :=
  cact (c • 1) (mirror true a)

def J (c : ℂ) (Y : Quad) : Quad :=
  ((bend c Y.1.2, -bend c Y.1.1), 0)

abbrev J1 := J 1
abbrev J2 := J Complex.I

def br (Y : Quad) : ℂ := bracket Y.1.1 Y.1.2

def b1 (Y : Quad) : ℝ := -2 * (br Y).im
def b2 (Y : Quad) : ℝ :=  2 * (br Y).re

def dep (Y : Quad) : ℝ := depth Y.1

theorem asSpin_bend (c a) :
    asSpin (bend c a) = c • star (asSpin a) := by
  rw [bend, cact_scalar, mirror_true, asSpin_flip]

theorem bil_bend : Bil bend :=
  bil_cact.pre ⟨fun _ _ ↦ add_smul .., fun _ _ ↦ smul_assoc ..⟩ (lin_mirror true)

private theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Lin.negAx
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : Lin f) : Lin (fun x ↦ -f x) :=
  Lin.of_linear (-h.linear)

theorem lin_J (c) : Lin (J c) :=
  (((bil_bend.right c).comp (Lin.snd.comp Lin.fst)).prod
    (((bil_bend.right c).comp (Lin.fst.comp Lin.fst)).negAx)).prod
    ⟨fun _ _ ↦ (add_zero _).symm, fun _ _ ↦ (smul_zero _).symm⟩

theorem bil_J : Bil J :=
  ⟨fun Y ↦ ((bil_bend.left Y.1.2).prod (bil_bend.left Y.1.1).negAx).prod
    ⟨fun _ _ ↦ (add_zero _).symm, fun _ _ ↦ (smul_zero _).symm⟩, lin_J⟩

theorem tr_J (c) : (lin_J c).tr = 0 := by
  let flip (Y : Quad) : Quad := ((Y.1.1, -Y.1.2), Y.2)
  have h : Lin flip := ((Lin.fst.prod Lin.snd.negAx).comp Lin.fst).prod Lin.snd
  apply Lin.tr_anti _ h (fun Y ↦ by simp [flip])
  intro Y
  simp [flip, J, (bil_bend.right c).map_neg]

theorem qua_br : Qua br :=
  (bil_bracket.pre (Lin.fst.comp Lin.fst) (Lin.snd.comp Lin.fst)).diag

theorem bracket_bend (a c) :
    bracket a (bend c a) = c * (-2 * Complex.I * rad a) := by
  rw [bracket, asSpin_bend, ← wedge_asSpin_star]
  simp [wedge]
  ring

theorem d_br (c Y) :
    fderiv ℝ br Y (J c Y) = 2 * Complex.I * c * dep Y := by
  rw [qua_br.d]
  simp only [br, J, dep, Prod.fst_add, Prod.snd_add, bil_bracket.add_left,
    bil_bracket.add_right]
  rw [(bil_bracket.right _).map_neg, bracket_comm (bend c Y.1.2) Y.1.2,
    bracket_bend, bracket_bend, depth, Complex.ofReal_add]
  ring

private theorem proj1 : Lin (fun c : ℂ ↦ -2 * c.im) := by
  constructor <;> intros <;> simp <;> ring

private theorem proj2 : Lin (fun c : ℂ ↦ 2 * c.re) := by
  constructor <;> intros <;> simp <;> ring

theorem qua_b1 : Qua b1 := qua_br.post proj1

theorem qua_b2 : Qua b2 := qua_br.post proj2

theorem d_b1 (c Y) : fderiv ℝ b1 Y (J c Y) = -4 * dep Y * c.re := by
  rw [← qua_br.through proj1 b1 (fun _ ↦ rfl), d_br]
  simp
  ring

theorem d_b2 (c Y) : fderiv ℝ b2 Y (J c Y) = -4 * dep Y * c.im := by
  rw [← qua_br.through proj2 b2 (fun _ ↦ rfl), d_br]
  simp
  ring

theorem d_rad_star (a b) : fderiv ℝ rad a b = (wedge (star (asSpin a)) (asSpin b)).im := by
  rw [d_rad]
  simp [wedge, asSpin, reCol, imCol]
  ring

theorem d_rad_bend (a b c) :
    fderiv ℝ rad a (bend c b) = (c * conj (bracket a b)).im := by
  rw [d_rad_star, asSpin_bend, bracket]
  congr 1
  simp [wedge]
  ring

theorem d_radial_J (c Y) :
    fderiv ℝ radial Y (J c Y) = c.re * b1 Y + c.im * b2 Y := by
  simp only [d_radial, J, map_zero, sub_zero, d_depth, map_neg, d_rad_bend]
  rw [bracket_comm Y.1.2]
  simp [b1, b2, br]
  ring

theorem swing_eq (r Y) :
    Gate.swing r Y = J (-conj ((1/2) * cis r)) Y := by
  rw [Gate.swing, field, rotRaw, tip, qmat_quat, J]
  refine Prod.ext (pr_ext ?_ ?_) rfl
  · simp [flips, mix_fst, mirror_true, asSpin_flip, asSpin_bend]
  · simp [flips, mirror_true, asSpin_flip, mix_snd, lin_asSpin.map_neg,
      asSpin_bend, star_smul, map_ofNat]

theorem J1_swing (Y) : J1 Y = (-2:ℝ) • Gate.swing 0 Y := by
  rw [swing_eq, ← bil_J.smul_left]
  norm_num [Complex.real_smul, J1, map_ofNat]

theorem J2_swing (Y) : J2 Y = (2:ℝ) • Gate.swing (π/2) Y := by
  rw [swing_eq, ← bil_J.smul_left]
  norm_num [Complex.real_smul, J2, map_ofNat, ← mul_assoc]

theorem d_balance_swing (r Y) : fderiv ℝ balance Y (Gate.swing r Y) = 0 := by
  have e : balance ∘ Gate.orbit r Y = fun _ ↦ balance Y :=
    funext fun t ↦ by simp [balance, Gate.orbit, total_rot]
  have h := ((qua_balance.differentiable _).hasFDerivAt.comp_hasDerivAt 0
    (Gate.deriv_orbit_zero r Y))
  rw [Gate.orbit_zero, e] at h
  exact h.unique (hasDerivAt_const ..)

theorem d_fault_J1 (Y) :
    fderiv ℝ fault Y (J1 Y) = (0,b1 Y) := by
  rw [d_fault, d_radial_J, J1_swing, map_smul, d_balance_swing]
  simp

theorem d_fault_J2 (Y) :
    fderiv ℝ fault Y (J2 Y) = (0,b2 Y) := by
  rw [d_fault, d_radial_J, J2_swing, map_smul, d_balance_swing]
  simp

/-! ### Field notation -/

section

abbrev VF := Quad → Quad

variable {V W : VF}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Quad → E}

def vf (V : VF) (f : Quad → E) (Y : Quad) : E :=
  fderiv ℝ f Y (V Y)

theorem vf_add (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) :
    vf V (fun Y ↦ f Y + g Y) X = vf V f X + vf V g X := by
  rw [vf, fderiv_fun_add hf hg]; rfl

theorem vf_neg : vf V (fun Y ↦ -f Y) X = -vf V f X := by
  rw [vf, fderiv_fun_neg]; rfl

theorem vf_smul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E] {r : Quad → R}
    (hr : DifferentiableAt ℝ r X) (hf : DifferentiableAt ℝ f X) :
    vf V (fun Y ↦ r Y • f Y) X = r X • vf V f X + vf V r X • f X := by
  rw [vf, fderiv_fun_smul hr hf]
  rfl

theorem vf_mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {a b : Quad → R}
    (ha : DifferentiableAt ℝ a X) (hb : DifferentiableAt ℝ b X) :
    vf V (fun Y ↦ a Y * b Y) X = a X * vf V b X + vf V a X * b X :=
  vf_smul ha hb

theorem vf_congr (e : f =ᶠ[𝓝 X] g) : vf V f X = vf V g X := by rw [vf, e.fderiv_eq]; rfl

theorem vf_const_smul (hf : DifferentiableAt ℝ f X) (r : ℝ) :
    vf V (fun Y ↦ r • f Y) X = r • vf V f X := by
  rw [vf_smul (differentiableAt_const _) hf]
  simp [vf]

theorem vf_smooth (hV : ContDiffAt ℝ ∞ V X) (hf : ContDiffAt ℝ ∞ f X) :
    ContDiffAt ℝ ∞ (vf V f) X :=
  (hf.fderiv_right (by simp)).clm_apply hV

theorem vf_frac {U} (hU : IsOpen U) (hV : Fractional U V) (hf : Fractional U f) :
    Fractional U (vf V f) :=
  (hf.fderiv hU).clm_apply hV

end

theorem div_add (hV : DifferentiableAt ℝ V X) (hW : DifferentiableAt ℝ W X) :
    divD (fun Y ↦ V Y + W Y) X = divD V X + divD W X := by
  rw [divD, fderiv_fun_add hV hW, divD, divD, ← map_add]
  rfl

theorem div_smul {a : Quad → ℝ} (ha : DifferentiableAt ℝ a X)
    (hV : DifferentiableAt ℝ V X) :
    divD (fun Y ↦ a Y • V Y) X = a X * divD V X + vf V a X := by
  rw [divD, fderiv_fun_smul ha hV, divD,
    show vf V a X = (fderiv ℝ a X).toLinearMap (V X) from rfl,
    ← LinearMap.trace_smulRight (fderiv ℝ a X).toLinearMap (V X),
    ← smul_eq_mul, ← map_smul, ← map_add]
  rfl

/-! ## Normal/tangent fields -/

def Q (Y : Quad) : ℝ := b1 Y * b1 Y + b2 Y * b2 Y

def P : VF := fun Y ↦ b1 Y • J1 Y + b2 Y • J2 Y
def Z : VF := fun Y ↦ (-b2 Y) • J1 Y + b1 Y • J2 Y

/-- Normal field normalized by `fault`: projects onto last unit vector. -/
def N : VF := fun Y ↦ (Q Y)⁻¹ • P Y

variable {n : ℕ∞ω}

theorem smooth_Q : ContDiff ℝ n Q :=
  (qua_b1.contDiff.mul qua_b1.contDiff).add (qua_b2.contDiff.mul qua_b2.contDiff)

theorem smooth_P : ContDiff ℝ n P :=
  (qua_b1.contDiff.smul (lin_J _).contDiff).add (qua_b2.contDiff.smul (lin_J _).contDiff)

theorem smooth_Z : ContDiff ℝ n Z :=
  (qua_b2.contDiff.neg.smul (lin_J _).contDiff).add (qua_b1.contDiff.smul (lin_J _).contDiff)

theorem Q_val (Y) : Q Y = 4 * Complex.normSq (br Y) := by
  rw [Q, b1, b2, Complex.normSq_apply]
  ring

theorem Q_ne (h : Good X) : Q X ≠ 0 := by
  rw [Q_val, br, ← det_asPairMat]
  exact mul_ne_zero (by norm_num) (Complex.normSq_pos.mpr h.det_fst).ne'

theorem smooth_N (h : Q X ≠ 0) : ContDiffAt ℝ n N X :=
  (smooth_Q.contDiffAt.inv h).smul smooth_P.contDiffAt

theorem frac_N {U} (h : ∀ Y ∈ U, Q Y ≠ 0) : Fractional U N :=
  ((Fractional.of_smooth smooth_Q).inv h).smul (.of_smooth smooth_P)

theorem div_J (c Y) : divD (J c) Y = 0 :=
  ((lin_J c).divD Y).trans (tr_J c)

private theorem ds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Quad → ℝ} {f : Quad → E} (ha : DifferentiableAt ℝ a X)
    (hf : DifferentiableAt ℝ f X) :
    DifferentiableAt ℝ (fun Y ↦ a Y • f Y) X :=
  ha.smul hf

private theorem db (Y) : DifferentiableAt ℝ (fun X ↦ -b2 X) Y :=
  (qua_b2.differentiable Y).neg

theorem div_P (Y) : divD P Y = -8 * dep Y := by
  have h1 := qua_b1.differentiable Y
  have h2 := qua_b2.differentiable Y
  have j c := (lin_J c).differentiable Y
  unfold P J1 J2
  rw [div_add (ds h1 (j _)) (ds h2 (j _)),
    div_smul h1 (j _), div_smul h2 (j _), div_J, div_J]
  simp [vf, d_b1, d_b2]
  ring

theorem div_Z (Y) : divD Z Y = 0 := by
  have h1 := db Y
  have h2 := qua_b1.differentiable Y
  have j c := (lin_J c).differentiable Y
  unfold Z J1 J2
  rw [div_add (ds h1 (j _)) (ds h2 (j _)),
    div_smul h1 (j _), div_smul h2 (j _), div_J, div_J, vf_neg]
  simp [vf, d_b1, d_b2]

theorem vf_Z_fault (Y) : vf Z fault Y = 0 := by
  rw [vf, Z, map_add, map_smul, map_smul, d_fault_J1, d_fault_J2]
  apply Prod.ext
  · simp
  · simp [mul_comm]

theorem vf_N_fault (h : Q X ≠ 0) : vf N fault X = (0,1) := by
  rw [vf, N, map_smul, P, map_add, map_smul, map_smul, d_fault_J1, d_fault_J2]
  apply Prod.ext
  · simp
  · simp
    exact inv_mul_cancel₀ h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vf_P (f : Quad → E) :
    vf P f = fun Y ↦ b1 Y • vf J1 f Y + b2 Y • vf J2 f Y := by
  funext Y; simp [vf, P]

theorem vf_Z (f : Quad → E) :
    vf Z f = fun Y ↦ (-b2 Y) • vf J1 f Y + b1 Y • vf J2 f Y := by
  funext Y; simp [vf, Z]

theorem P_eq (h : Q X ≠ 0) : P X = Q X • N X := by rw [N, smul_inv_smul₀ h]

theorem P_near (h : Q X ≠ 0) : P =ᶠ[𝓝 X] fun Y ↦ Q Y • N Y :=
  ((smooth_Q (n := 1)).continuous.continuousAt.eventually_ne h).mono fun _ ↦ P_eq

theorem P_b1 (Y) : vf P b1 Y = -4 * dep Y * b1 Y := by
  rw [vf_P]
  simp [vf, J1, J2, d_b1]
  ring

theorem P_b2 (Y) : vf P b2 Y = -4 * dep Y * b2 Y := by
  rw [vf_P]
  simp [vf, J1, J2, d_b2]
  ring

theorem Z_b1 (Y) : vf Z b1 Y = 4 * dep Y * b2 Y := by
  rw [vf_Z]
  simp [vf, J1, J2, d_b1]
  ring

theorem Z_b2 (Y) : vf Z b2 Y = -4 * dep Y * b1 Y := by
  rw [vf_Z]
  simp [vf, J1, J2, d_b2]
  ring

theorem P_Q (Y) : vf P Q Y = -8 * dep Y * Q Y := by
  have h1 := qua_b1.differentiable Y
  have h2 := qua_b2.differentiable Y
  unfold Q
  rw [vf_add, vf_mul h1 h1, vf_mul h2 h2, P_b1, P_b2]
  · ring
  · exact h1.mul h1
  · exact h2.mul h2

theorem N_Q (h : Q X ≠ 0) : vf N Q X = -8 * dep X := by
  apply mul_left_cancel₀ h
  rw [mul_comm _ (-8 * _), ← P_Q, vf, vf, P_eq h, map_smul]
  rfl

theorem div_N (h : Q X ≠ 0) : divD N X = 0 := by
  have e : divD P X = divD (fun Y ↦ Q Y • N Y) X := by
    rw [divD, divD, (P_near h).fderiv_eq]
  have hQ := (smooth_Q.differentiable one_ne_zero X)
  have hN := (smooth_N h).differentiableAt one_ne_zero
  rw [div_P, div_smul hQ hN, N_Q h, eq_comm, add_eq_right] at e
  exact (mul_eq_zero.mp e).resolve_left h

/-! ### Sum of squares -/

variable {φ : Quad → ℂ}

theorem swing_sq (h : ContDiff ℝ ∞ φ) {r c : ℝ}
    (e : ∀ Y, V Y = c • Gate.swing r Y) (Y) :
    vf V (vf V φ) Y = c^2 • Gate.step r (Gate.step r φ) Y := by
  have k (f : Quad → ℂ) : vf V f = fun X ↦ c • Gate.step r f X := by
    funext X; rw [vf, e, map_smul]; rfl
  rw [k φ, vf_const_smul ((Gate.smooth_step h r).differentiable (by simp) Y),
    k, smul_smul, sq]

theorem lap_eq (h : ContDiff ℝ ∞ φ) (Y) :
    Gate.lap φ Y = vf J1 (vf J1 φ) Y + vf J2 (vf J2 φ) Y := by
  rw [swing_sq h J1_swing, swing_sq h J2_swing]
  simp only [Gate.lap, Pi.smul_apply, Pi.add_apply, smul_add]
  norm_num

theorem lap_pyth (h : ContDiff ℝ ∞ φ) (Y) :
    vf P (vf P φ) Y + vf Z (vf Z φ) Y = Q Y • Gate.lap φ Y := by
  have k (c) : DifferentiableAt ℝ (vf (J c) φ) Y :=
    (vf_smooth (lin_J c).contDiff.contDiffAt h.contDiffAt).differentiableAt (by simp)
  have h1 := qua_b1.differentiable Y
  have h2 := qua_b2.differentiable Y
  rw [lap_eq h, vf_P φ, vf_Z φ, vf_add (ds h1 (k _)) (ds h2 (k _)),
    vf_add (ds (db _) (k _)) (ds h1 (k _)), vf_smul h1 (k _),
    vf_smul h2 (k _), vf_smul (db _) (k _), vf_smul h1 (k _), vf_neg,
    P_b1, P_b2, Z_b2, Z_b1]
  simp only [vf_P, vf_Z, Q, Complex.real_smul]
  push_cast
  ring

theorem vf_P_N (h : Q X ≠ 0) (f : Quad → E) :
    vf P f X = Q X • vf N f X := by rw [vf, P_eq h, map_smul]; rfl

theorem lap_split (h : ContDiff ℝ ∞ φ) (hx : Q X ≠ 0) :
    Gate.lap φ X = Q X • vf N (vf N φ) X + (-8 * dep X) • vf N φ X +
      (Q X)⁻¹ • vf Z (vf Z φ) X := by
  have e : vf P φ =ᶠ[𝓝 X] fun Y ↦ Q Y • vf N φ Y :=
    ((smooth_Q (n := 1)).continuous.continuousAt.eventually_ne hx).mono fun _ hy ↦ vf_P_N hy _
  have k := (vf_smooth (smooth_N hx) h.contDiffAt).differentiableAt (by simp)
  apply smul_right_injective ℂ hx
  dsimp only
  rw [← lap_pyth h X, vf_P_N hx, vf_congr e,
    vf_smul (smooth_Q.differentiable one_ne_zero X) k, N_Q hx,
    smul_add (Q X) _ ((Q X)⁻¹ • _), smul_inv_smul₀ hx]

end

variable {φ : Quad → ℂ}

/-! ## Parity of distributions -/

theorem sub_fault : Submerses good fault :=
  ⟨isOpen_good, qua_fault.contDiff.contDiffOn, fun _ ↦ surj_fault⟩

theorem test_back (t : Test good φ) : Test good (φ ∘ back) :=
  test_flips t _

abbrev δn := deltaD (F := ℂ) fault (0,1)

private def reflMom (x : V 3 × ℝ) := (x.1, -x.2)

private theorem ortho_reflMom : Ortho reflMom :=
  Ortho.id.prod ⟨Lin.id.negAx, fun a b ↦ by simp [pairing_real]⟩

private theorem wave_back (φ : Quad → ℂ) (x) :
    waveD fault (φ ∘ back) (reflMom x) = waveD fault φ x := by
  unfold waveD
  rw [← ortho_back.integral]
  have e Y : pairing (fault (back Y)) (reflMom x) = pairing (fault Y) x := by
    simp [fault, back, reflMom, pairing_prod, pairing_real]
    simp [radial, depth, quadFlips, flips]
    ring
  simp only [e, Function.comp_apply, back_back]

theorem δn_back [DistAPI] (t : Test good φ) (j) :
    δn j (φ ∘ back) = (-1 : ℂ)^j • δn j φ := by
  apply smul_right_injective ℂ
    (show (2*π)^Module.finrank ℝ (V 3 × ℝ) ≠ 0 by positivity)
  dsimp only
  rw [smul_comm _ ((-1 : ℂ)^j), ← sub_fault.moment_delta t,
    ← sub_fault.moment_delta (test_back t), ← ortho_reflMom.integral, ← integral_smul]
  simp_rw [wave_back]
  congr 1
  funext x
  simp [reflMom, pairing_prod, pairing_real]
  rw [← neg_one_mul (Complex.I * _), mul_pow, mul_assoc]

theorem J_back (c Y) : back (J c Y) = J (conj c) (back Y) := by
  rw [back, quadFlips, J, J]
  apply Prod.ext
  · apply pr_ext <;>
      simp [quadFlips, flips, mirror_true, asSpin_flip,
        asSpin_bend, star_smul, lin_asSpin.map_neg]
  · simp [flips, (lin_mirror true).map_zero]

theorem vf_back (h : ContDiff ℝ ∞ φ) (c) :
    vf (J c) (φ ∘ back) = vf (J (conj c)) φ ∘ back := by
  funext Y
  rw [vf, fderiv_comp _ (h.differentiable (by simp) _)
    (ortho_back.toLin.differentiable _), ContinuousLinearMap.comp_apply,
    ortho_back.toLin.d, J_back]
  rfl

theorem vf_J_neg (c) :
    vf (J (-c)) φ = fun X ↦ -vf (J c) φ X := by
  funext Y; rw [vf, (bil_J.left Y).map_neg, map_neg]; rfl

theorem smooth_vfJ (h : ContDiff ℝ ∞ φ) (c) : ContDiff ℝ ∞ (vf (J c) φ) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ vf_smooth (lin_J _).contDiff.contDiffAt h.contDiffAt

theorem lap_back (h : ContDiff ℝ ∞ φ) (Y) :
    Gate.lap (φ ∘ back) Y = Gate.lap φ (back Y) := by
  rw [lap_eq (h.comp ortho_back.toLin.contDiff), lap_eq h]
  unfold J1 J2
  rw [vf_back h, vf_back (smooth_vfJ h _), vf_back h, vf_back (smooth_vfJ h _)]
  simp only [Function.comp_apply, map_one, Complex.conj_I, vf_J_neg, vf_neg, neg_neg]

theorem sample_back (h : ContDiff ℝ ∞ φ) (s) :
    sample (branchCompl s) (φ ∘ back) = sample s φ ∘ back := by
  funext Y
  rw [← back_back Y]
  simp only [sample, Function.comp_apply, Pi.mul_apply, Pi.add_apply, lap_back h, w_back, pot_back]
  simp

theorem axis_back [DistAPI] (t : Test good φ) (s) :
    axis (branchCompl s) (φ ∘ back) = axis s φ := by
  rw [axis, sample_back t.smooth, axis]
  simpa only [pow_zero, one_smul] using δn_back (test_sample t s) 0

end Axis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
