module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast.Hartley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast.Sharp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Taking Fourier transforms in the transverse variables

Transform a profile in scaled coordinates, still working with
compactly supported profiles after the transform, by inserting a
cutoff. The decay easily makes any such cutoff error negligible.

* `raw`: before cutting. We allow an extra sign (or general
  nonzero real factor in the phase) for convenience.
* `strike`: our actual transform.
* `Sharp.strike`: preserves the bounds.
* `twice`: involutive on these profiles modulo negligible errors.

We use the real Hartley transform.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Toll.Tactic FilterAll RealArith
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open Filter Topology

open MeasureTheory Hartley
open scoped RealInnerProductSpace Real

/-! ## Coordinates -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pair : Plane ≃L[ℝ] V 2 := EuclideanSpace.equiv _ _

def normal : V 4 →L[ℝ] Plane := pair.symm.toContinuousLinearMap.comp transverseL

def insert : Plane →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun y := tx 0 (tx 0 (pair y))
    map_add' := by intros; simp only [map_add, ← tx_add, add_zero]
    map_smul' := by intros; simp only [map_smul, RingHom.id_apply, ← tx_smul, mul_zero] }

def center : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := middleRay
    map_add' := by intros; simp only [middleRay, Pi.add_apply, ← tx_add, add_zero]
    map_smul' := by intros; simp only [middleRay, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← tx_smul, smul_zero] }

def page (z : V 4) (y : Plane) := center z + insert y

lemma page_eq (z : V 4) (y : Plane) :
    page z y = tx (z 0) (tx (z 1) (pair y)) := by
  change tx _ (tx _ 0) + tx 0 (tx 0 _) = _
  rw [← tx_add, ← tx_add, add_zero, add_zero, zero_add]

lemma page_y (z : V 4) (y : Plane) : transverse (page z y) = pair y := by
  rw [page_eq, transverse, sp_tx, sp_tx]

lemma page_zero (z : V 4) (y : Plane) : page z y 0 = z 0 := by rw [page_eq, tx_zero]
lemma page_one (z : V 4) (y : Plane) : page z y 1 = z 1 := by rw [page_eq]; rfl
lemma center_page (z : V 4) (y : Plane) : center (page z y) = center z := by
  change middleRay _ = middleRay _
  rw [middleRay, page_zero, page_one]; rfl

lemma page_page (z : V 4) (y : Plane) : page (page z y) = page z := by
  funext v; rw [page, center_page]; rfl

lemma normal_page (z : V 4) (y : Plane) : normal (page z y) = y := by
  change pair.symm (transverse (page z y)) = _
  rw [page_y, pair.symm_apply_apply]

lemma page_normal (z : V 4) : page z (normal z) = z := by
  rw [page_eq]
  change tx (z 0) (tx ((sp z) 0) (pair (pair.symm (sp (sp z))))) = _
  rw [pair.apply_symm_apply, tx_sp, tx_sp]

lemma side_or_low (i : Fin 4) : i < 2 ∨ ∃ j, i = sideIx j := by
  fin_cases i
  · left; decide
  · left; decide
  · right; exact ⟨0, rfl⟩
  · right; exact ⟨1, rfl⟩

def axis (i : Side) : Plane := pair.symm (Pi.single i 1)

lemma dot_axis (y : Plane) (i : Side) : ⟪y, axis i⟫ = pair y i := by
  change ⟪y, EuclideanSpace.single i 1⟫ = y i
  simp [EuclideanSpace.inner_single_right]

def unit (i : Fin 4) : V 4 := Pi.single i 1

lemma normal_low {i : Fin 4} (h : i < 2) : normal (unit i) = 0 := by
  change pair.symm (sp (sp (Pi.single i 1))) = _
  rcases (show i = 0 ∨ i = (0 : Fin 3).succ by change i = 0 ∨ i = 1; omega) with rfl | rfl
  · rw [sp_single_zero, sp_zero, map_zero]
  · rw [sp_single_succ, sp_single_zero, map_zero]

lemma normal_side (i : Side) : normal (unit (sideIx i)) = axis i := by
  change pair.symm (sp (sp (Pi.single i.succ.succ 1))) = _
  rw [sp_single_succ, sp_single_succ]; rfl

lemma center_plain {z : V 4} (hz : normal z = 0) : center z = z := by
  have := page_normal z
  rwa [hz, page, map_zero, add_zero] at this

lemma center_side (i : Side) : center (unit (sideIx i)) = 0 := by
  change middleRay (unit (sideIx i)) = 0
  rw [middleRay, unit, Pi.single_eq_of_ne (by fin_cases i <;> decide),
    Pi.single_eq_of_ne (by fin_cases i <;> decide), tx_zero_zero, tx_zero_zero]

lemma insert_axis (i : Side) : insert (axis i) = unit (sideIx i) := by
  have := page_normal (unit (sideIx i))
  rwa [normal_side, page, center_side, zero_add] at this

lemma page_cd : ContDiff ℝ ∞ (Function.uncurry page) :=
  (center.contDiff.comp contDiff_fst).add (insert.contDiff.comp contDiff_snd)

/-! ## Transform formulas -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def raw (a : ℝ) (f : Fld E) (z : V 4) : E :=
  H (f ∘ page z) (a • normal z)

def strike [Setup] [UIdx] (f : Fld E) (z : V 4) : E :=
  veil z • raw 1 f z

lemma raw_page (z : V 4) (f : Fld E) :
    raw 1 f ∘ page z = H (f ∘ page z) := by
  funext y
  rw [Function.comp_apply, raw, page_page, normal_page, one_smul]

variable [Setup]

section
open SmoothBranching.Extensions

variable [UIdx]

def square : Set Plane := {y | ‖pair y‖ ≤ radius}

lemma square_compact : IsCompact square := by
  have e : square = pair ⁻¹' Metric.closedBall 0 radius := by
    ext; simp [square]
  rw [e]
  exact pair.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall ..)

variable {f g : Fld E}

lemma Boxed.page_cd (hf : Boxed f) (z : V 4) : ContDiff ℝ ∞ (f ∘ page z) :=
  hf.cd.comp (contDiff_const.add insert.contDiff)

lemma Boxed.page_zero (hf : Boxed f) (z : V 4) {y : Plane} (hy : y ∉ square) :
    f (page z y) = 0 :=
  hf.off (by rw [WithinBox, page_y]; exact hy)

lemma Boxed.page_int (hf : Boxed f) (z : V 4) : Integrable (f ∘ page z) :=
  (hf.page_cd z).continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact square_compact
      (fun _ h => by_contra fun hy => h (hf.page_zero z hy)))

def leaf (a : ℝ) (f : Fld E) (z : V 4) (y : Plane) : E :=
  K y (a • normal z) • f (page z y)

lemma raw_formula (a : ℝ) (hf : Boxed f) (z : V 4) :
    raw a f z = ∫ y in square, leaf a f z y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [leaf, hf.page_zero z hy, smul_zero])]
  simp only [raw, H, K_swap (a • normal z), leaf, Function.comp_apply]

omit [Setup] [UIdx] in
lemma leaf_weight_cd (a : ℝ) :
    ContDiff ℝ ∞ (fun p : V 4 × Plane => K p.2 (a • normal p.1)) :=
  Hartley.cd.comp (contDiff_const.mul
    (((innerSL ℝ (E := Plane)).contDiff.comp contDiff_snd).clm_apply
      ((a • normal).contDiff.comp contDiff_fst)))

lemma leaf_cd (a : ℝ) (hf : Boxed f) :
    ContDiff ℝ ∞ (Function.uncurry (leaf a f)) :=
  (leaf_weight_cd a).smul (hf.cd.comp page_cd)

lemma raw_cd (a : ℝ) (hf : Boxed f) : ContDiff ℝ ∞ (raw a f) := by
  rw [funext (raw_formula a hf)]
  exact contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact square_compact
    (fun _ _ => (leaf_cd a hf).contDiffAt) (by simp)

lemma leaf_pd (hf : Boxed f) (a : ℝ) (i : Fin 4) (z : V 4) (y : Plane) :
    pd i (fun x => leaf a f x y) z =
      (2*π * ⟪y, a • normal (unit i)⟫ * K (-y) (a • normal z)) • f (page z y)
      + K y (a • normal z) • fderiv ℝ f (page z y) (center (unit i)) := by
  let P := fun x => page x y
  let N := a • normal
  have hp : DifferentiableAt ℝ P z :=
    center.differentiableAt.add_const _
  have hk := (K_cd y).differentiable (by simp) (N z)
  have hf' := hf.cd.differentiable (by simp) (P z)
  have e : pd i P z = center (unit i) :=
    (pd_add_const (f := center) _).trans (pd_clm _)
  change pd i ((K y ∘ N) • (f ∘ P)) z = _
  rw [pd_smul (hk.comp _ N.differentiableAt) (hf'.comp _ hp),
    pd_comp hk N.differentiableAt, pd_comp hf' hp, K_deriv, e, pd_clm]
  rfl

lemma raw_pd_if (hf : Boxed f) (hg : Boxed g) (i : Fin 4) (a c : ℝ)
    (e : ∀ z y, pd i (fun x => leaf a f x y) z = leaf c g z y) :
    pd i (raw a f) = raw c g := by
  funext z
  rw [funext (raw_formula a hf), pd_setIntegral_compact square_compact
    (fun _ _ => ((leaf_cd a hf).of_le (by simp)).contDiffAt), raw_formula c hg]
  simp only [e]

lemma pd_low (hf : Boxed f) {i : Fin 4} (hi : i < 2) (a : ℝ) :
    pd i (raw a f) = raw a (pd i f) := by
  refine raw_pd_if hf (hf.pd _) _ _ _ fun z y => ?_
  rw [leaf_pd hf, center_plain (normal_low hi), normal_low hi, smul_zero, inner_zero_right,
    mul_zero, zero_mul, zero_smul, zero_add]
  rfl

def freq (a : ℝ) (i : Side) (z : V 4) := 2*π * (a * transverse z i)

omit [Setup] [UIdx] in
lemma freq_cd (a : ℝ) (i : Side) : ContDiff ℝ ∞ (freq a i) :=
  contDiff_const.mul (contDiff_const.mul ((ContinuousLinearMap.proj (sideIx i) : V 4 →L[ℝ] ℝ).contDiff))

lemma Boxed.smul {h : Fld ℝ} (hh : ContDiff ℝ ∞ h) (hf : Boxed f) :
    Boxed (fun z => h z • f z) :=
  Boxed.bi (ContinuousLinearMap.lsmul ℝ ℝ) hh hf

lemma pd_raw (hf : Boxed f) (i : Side) (a : ℝ) :
    pd (sideIx i) (raw a f) = raw (-a) (fun z => freq a i z • f z) := by
  refine raw_pd_if hf (hf.smul (freq_cd ..)) _ _ _ fun z y => ?_
  rw [leaf_pd hf, normal_side, center_side, map_zero, smul_zero, add_zero, leaf, neg_smul,
    K_neg, freq, page_y, real_inner_smul_right, dot_axis, mul_comm _ (K _ _), mul_smul]

lemma raw_pd (hf : Boxed f) (i : Side) (a : ℝ) (z : V 4) :
    raw a (pd (sideIx i) f) z = (-freq a i z) • raw (-a) f z := by
  have eq : (pd (sideIx i) f) ∘ page z =
      fun y => fderiv ℝ (f ∘ page z) y (axis i) := by
    funext y
    have : HasFDerivAt (page z) insert y := insert.hasFDerivAt.const_add _
    rw [((hf.cd.differentiable (by simp) (page z y)).hasFDerivAt.comp _ this).fderiv,
      ContinuousLinearMap.comp_apply, insert_axis]
    rfl
  rw [raw, eq, diff ((hf.page_cd z).differentiable (by simp)) _ _ (hf.page_int _) (by
    rw [← eq]; exact (hf.pd _).page_int _), real_inner_smul_left, dot_axis, raw,
    neg_smul a]
  rfl

lemma Boxed.strike (hf : Boxed f) : Boxed (strike f) :=
  ⟨veil_box.cd.smul (raw_cd 1 hf), fun h => by rw [Fast.strike, veil_box.off h, zero_smul]⟩

lemma strike_add (hf : Boxed f) (hg : Boxed g) :
    strike (f+g) = strike f + strike g := by
  funext z
  rw [Pi.add_apply, strike, strike, strike, ← smul_add, raw, raw, raw, ← Hartley.add
    (hf.page_int z) (hg.page_int z)]; rfl

lemma strike_sub (hf : Boxed f) (hg : Boxed g) :
    strike (f-g) = strike f - strike g := by
  funext z
  rw [Pi.sub_apply, strike, strike, strike, ← smul_sub, raw, raw, raw, ← Hartley.sub
    (hf.page_int z) (hg.page_int z)]; rfl

/-- Commutation including a center-dependent linear map. -/
lemma strike_map_at [CompleteSpace E] [CompleteSpace F] (hf : Boxed f)
    {u : Fld F} (L : E →L[ℝ] F) (z : V 4)
    (e : u ∘ page z = L ∘ f ∘ page z) :
    strike u z = L (strike f z) := by
  rw [strike, strike, map_smul, raw, raw, e, Hartley.map (hf.page_int z)]

lemma strike_map [CompleteSpace E] [CompleteSpace F] (hf : Boxed f)
    (L : E →L[ℝ] F) : strike (L ∘ f) = L ∘ strike f :=
  funext fun z => strike_map_at hf L z rfl

lemma strike_zero_at {z : V 4} (hf : ∀ y, f (page z y) = 0) :
    strike f z = 0 := by
  simp only [strike, raw, H, Function.comp_apply, hf, smul_zero, integral_zero]

lemma strike_per (hf : RayPer f) : RayPer (strike f) := by
  intro z k
  have en : normal (deck k) = 0 := by
    change pair.symm (transverse (deck k)) = _
    rw [transverse_deck, map_zero]
  have eq : f ∘ page (z + deck k) = f ∘ page z := by
    funext y
    simp only [Function.comp_apply, page, map_add, center_plain en]
    rw [add_right_comm, hf]
  rw [strike, strike, raw, raw, eq, map_add, en, add_zero, veil, transverse_add,
    transverse_deck, add_zero, veil]

lemma strike_pd₂ (hf : Boxed f) (i j : Side) (z : V 4) :
    strike (pd (sideIx i) (pd (sideIx j) f)) z =
      (-(freq 1 i z * freq 1 j z)) • strike f z := by
  rw [strike, strike, raw_pd (hf.pd ..), raw_pd hf, neg_neg,
    show freq (-1) j z = -freq 1 j z by simp [freq],
    neg_neg, smul_comm (-(freq _ _ _ * _)) (veil z), ← mul_smul (-freq _ _ _), neg_mul]

lemma strike_time (hf : Boxed f) : strike (pd 0 f) = pd 0 (strike f) := by
  funext z
  have hv : pd 0 veil z = 0 := by
    let D := w • transverseL
    have h : D (unit 0) = 0 := by
      change w • sp (sp (Pi.single 0 1)) = 0
      rw [sp_single_zero, sp_zero, smul_zero]
    change pd 0 (rim (r/6) (r/3) ∘ D) z = _
    rw [pd_comp (rim_cd.differentiable (by simp) _) D.differentiableAt, pd_clm]
    rw [show D (Pi.single 0 1) = 0 from h, map_zero]
  change strike (pd 0 f) z = pd 0 (veil • raw 1 f) z
  rw [pd_smul (veil_box.cd.differentiable (by simp) z)
    ((raw_cd 1 hf).differentiable (by simp) z), hv, zero_smul, zero_add,
    pd_low hf (by decide), strike]

private lemma on_square {g : Par → Fld E} (a : Par → V 4 × Plane → E)
    (h : ∀ p, ContDiff ℝ ∞ (g p))
    (e : ∀ p z, g p z = ∫ y in square, a p (z,y))
    (ha : ∀ p z, TendsCAt ∞ (𝓝 p) a (a p) z) : Cts g := by
  intro p z
  refine ⟨(h p).contDiffAt, fun hk _ =>
    .of_forall fun x => (h x.1).contDiffAt.of_le hk, fun k hk => ?_⟩
  have eq : g = fun p z => ∫ y in square, a p (z,y) := by funext; apply e
  rw [eq]
  refine (TendsJet.setIntegral square_compact tendsto_snd ?_).iter k le_rfl
  intro y _
  exact (((ha p (z,y)).of_le hk).reindex (tendsto_fst.comp tendsto_fst)).tendsJet
    ((tendsto_snd.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds))

lemma strike_cts {h : Par → Fld E} (hb : ∀ p, Boxed (h p)) (hc : Cts h) :
    Cts (fun p => strike (h p)) := by
  intro p z
  refine veil_box.cd.contDiffAt.tendsCAt.smul (show TendsCAt ∞ _ (fun p => raw 1 (h p)) _ _ from ?_)
  exact on_square (fun p => Function.uncurry (leaf 1 (h p)))
    (fun p => raw_cd _ (hb p)) (fun p => raw_formula 1 (hb p))
    (fun p _ => (leaf_weight_cd 1).contDiffAt.tendsCAt.smul
      (page_cd.contDiffAt.tendsCAt.andThen (hc p _))) p z

end

/-! ## Bounds -/

def weight (y : Plane) : ℝ := (1 + ‖y‖)^3

omit [Setup] in
lemma wt_pos (y : Plane) : 0 < weight y := by unfold weight; positivity

omit [Setup] in
lemma wt_int : Integrable (fun y => (weight y)⁻¹) := by
  have e (y) : (weight y)⁻¹ = (1 + ‖y‖) ^ (-(3:ℝ)) := by
    rw [Real.rpow_neg (by positivity)]
    norm_num [weight]
  simp only [e]
  exact integrable_one_add_norm (by norm_num [Plane])

variable {v : ℝ}

private lemma wt_dominate {h : Hy (Plane → E)}
    (hh : ∀ y : Hy Plane, Size v (weight y • h y)) :
    ∃ C : Hy ℝ, Size v C ∧ Ev (∀ y, ‖h y‖ ≤ C * (weight y)⁻¹) := by
  obtain ⟨M,hM,hp,hb⟩ := loss.uniform (fun _ => True)
    (fun y => ‖weight y • h y‖) (fun _ => w^v) (fun y _ => hh y)
  refine ⟨M*w^v, loss.of_at hM ?_, ?_⟩
  · filter_upwards [hp] with i hp
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_abs, le_refl]
  · filter_upwards [hb] with i h
    intro y
    rw [← div_eq_mul_inv, le_div_iff₀' (wt_pos _)]
    have := h y trivial
    rwa [abs_norm, norm_smul, Real.norm_of_nonneg (wt_pos y).le, abs_of_pos (wppos _)] at this

private lemma wt_bound {h : Hy (Plane → E)}
    (hh : ∀ y : Hy Plane, Size v (weight y • h y)) :
    Size v (∫ y, h y) := by
  obtain ⟨C,hC,hb⟩ := wt_dominate hh
  have hC' := hC.product (Size.const (∫ y, (weight y)⁻¹))
  rw [add_zero] at hC'
  refine Size.smaller hC' ?_
  exact .of_le (.of_forall (norm_nonneg _)) (filter_all _ => by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (wt_int.const_mul _) (.of_forall ¡hb))

private lemma wt_integrable {h : Hy (Plane → E)}
    (hc : Ev (Continuous h)) (hh : ∀ y : Hy Plane, Size v (weight y • h y)) :
    Ev (Integrable h) := by
  obtain ⟨_,_,hb⟩ := wt_dominate hh
  exact filter_all _ =>
    (wt_int.const_mul _).mono' (¡hc).aestronglyMeasurable (.of_forall ¡hb)

lemma wt_size {y : Hy Plane} (hy : Size v y) (hv : v ≤ 0) : Size (v*3) (weight y) := by
  simp only [weight, pow_succ, pow_zero, one_mul]
  toll [hy.norm, Size.const (1:ℝ), hv]

variable [FiniteDimensional ℝ E] {f : HF E} {z : Hy (V 4)}

lemma wt_raw {a : Hy ℝ}
    (h : ∀ y : Hy Plane, Size v (weight y • f (page z y))) : Size v (raw a f z) := by
  refine wt_bound fun y => ?_
  simp only [Function.comp_apply]
  rw [show (fun [UIdx] => weight y • K (a • normal z) y • f (page z y)) = _
    from funext (fun _ => smul_comm (weight y) (K (a • normal z) y) (f (page z y)))]
  have hk : Size 0 (K (a • normal z) y) :=
    (Size.const (2:ℝ)).smaller (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (K_bound ..)))
  toll [hk, h y]

lemma slab_page (hz : Ev (z ∈ slab)) (y : Hy Plane) :
    Ev (page z y ∈ slab) :=
  filter_all _ => by
    change (page z y) 0 ∈ Set.Icc firstTime topTime
    rw [page_zero]
    exact ¡hz

lemma size_normal {v : ℝ} (hv : Size v (transverse z)) : Size v (normal z) :=
  hv.lin pair.symm.toContinuousLinearMap

lemma Sharp.raw_better (hf : Sharp v f) {a : Hy ℝ} {d : ℝ} (hz : Ev (z ∈ slab))
    (h : ∀ y : Hy Plane, Size d (f (page z y))) : Size d (raw a f z) := by
  refine wt_raw fun y => ?_
  suffices Size d (weight (normal (page z y)) • f (page z y)) by
    simpa only [normal_page] using this
  have hp := slab_page hz y
  by_cases hn : NearAxis (page z y)
  · toll [wt_size (size_normal hn) le_rfl, h y]
  by_cases hw : Ev (WithinBox (page z y))
  · have hb : OnBox (page z y) := hp.and hw
    toll [wt_size (size_normal hb.y) (by norm_num),
      show Ghost Size (f (page z y)) from hf.tiny hp hn]
  · exact Size.zero.congr (filter_all _ => by
      rw [(¡hf.box).off ¡(ev_not.mpr hw), smul_zero])

lemma Sharp.raw_val (hf : Sharp v f) (a : Hy ℝ) (hz : Ev (z ∈ slab)) :
    Size v (raw a f z) :=
  hf.raw_better hz fun _ => hf.val (slab_page hz _)

lemma Sharp.strike_better (hf : Sharp v f) {d : ℝ} (hz : Ev (z ∈ slab))
    (h : ∀ y : Hy Plane, Size d (f (page z y))) : Size d (strike f z) := by
  unfold strike
  toll [value_veil hz, hf.raw_better (a := 1) hz h]

omit [FiniteDimensional ℝ E] in
private lemma absorb {c : ℝ} {x : Hy E}
    (hx : Size c x) (hy : ∀ i, Size c (transverse z i • x)) :
    Size c ((1 + ‖normal z‖) • x) := by
  have h : Size c (‖x‖ • transverse z) := by
    refine Size.pi fun i => ?_
    simpa only [Size, Pi.smul_apply, norm_smul, norm_norm, mul_comm] using hy i
  have b : Size c (‖normal z‖ • x) := by
    simpa only [map_smul, Size, norm_smul, norm_norm, mul_comm] using!
      h.lin pair.symm.toContinuousLinearMap
  simpa only [add_smul, one_smul] using hx.add b

lemma Sharp.moment (hf : Sharp v f) (hz : Ev (z ∈ slab)) {a : ℝ} (ha : a ≠ 0)
    (n : ℕ) : Size v ((1 + ‖normal z‖)^n • raw a f z) := by
  induction n generalizing f a with
  | zero => simpa only [pow_zero, one_smul] using hf.raw_val a hz
  | succ n ih =>
    simp only [pow_succ', mul_smul]
    refine absorb (ih hf ha) fun i => ?_
    have hp : Sharp v (SmoothBranching.pd (sideIx i) f) := by
      simpa only [pay_side, sub_zero] using hf.pd (sideIx i)
    have h : Size v ((2*π*a)⁻¹ •
        ((1 + ‖normal z‖)^n • raw (-a) (SmoothBranching.pd (sideIx i) f) z)) := by
      toll [ih hp (neg_ne_zero.mpr ha)]
    apply h.congr
    filter_upwards [hf.box] with k hb
    rw [raw_pd hb, neg_neg, freq, neg_mul, mul_neg, neg_neg, ← mul_assoc]
    rw [smul_comm _ (2 * π * a * _), mul_smul (2 * π * a),
      inv_smul_smul₀ (mul_ne_zero (by positivity) ha)]

private lemma shorter (hn : ¬ NearAxis z) :
    Gain Size 0 (1 + ‖normal z‖)⁻¹ := by
  have hn' : ¬Size 0 (normal z) := fun h => hn (h.lin pair.toContinuousLinearMap)
  simp only [size_iff_test, not_forall] at hn'
  obtain ⟨d, hd, h⟩ := hn'
  refine ⟨-d, neg_pos.mpr hd, Size.of_le ?_⟩
  filter_upwards [ev_not.mpr h] with i h
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg wpos.le]
  exact inv_anti₀ (wppos _) ((lt_of_not_ge h).le.trans (le_add_of_nonneg_left zero_le_one))

lemma Sharp.off (hf : Sharp v f) (hz : Ev (z ∈ slab)) (hn : ¬NearAxis z)
    {a : ℝ} (ha : a ≠ 0) (n : ℕ) : Tiny ((1 + ‖normal z‖)^n • raw a f z) := by
  obtain ⟨d, hd, h⟩ := shorter hn
  intro c
  obtain ⟨m, hm⟩ := Archimedean.arch (c-v) hd
  rw [nsmul_eq_mul] at hm
  suffices Size c (((1 + ‖normal z‖)⁻¹)^m •
      ((1 + ‖normal z‖)^(m+n) • raw a f z)) by
    apply this.congr
    exact .of_forall (by intro; rw [inv_pow, pow_add, mul_smul, inv_smul_smul₀ (by positivity)])
  have hp (k : ℕ) : Size (k*d) (((1 + ‖normal z‖)⁻¹)^k) := by
    induction k with
    | zero => simpa using Size.const (1 : ℝ)
    | succ k ih => simpa [pow_succ, add_mul] using ih.product h
  toll [hp m, hf.moment hz ha (m+n), hm]

lemma coat_freq (a : ℝ) (i : Side) : Coat 0 (freq a i) := by
  unfold freq
  toll [coat_y]

lemma Sharp.raw_bud (hf : Sharp v f) {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    Bud n v (raw a f) := by
  induction n generalizing a v f with
  | zero =>
    refine ⟨filter_all _ => raw_cd a ¡hf.box, fun z hz => ?_⟩
    exact ⟨hf.raw_val a (ev_and.mp hz).1, fun hn => by
      simpa only [pow_zero, one_smul] using hf.off (ev_and.mp hz).1 hn ha 0⟩
  | succ n ih =>
    refine ⟨ih hf ha, fun i => ?_⟩
    rcases side_or_low i with hi | ⟨j, rfl⟩
    · exact (ih (hf.pd i) ha).congr (filter_all _ => (pd_low ¡hf.box hi a).symm)
    · rw [pay_side, sub_zero]
      have h : Sharp v (fun z => freq a j z • f z) := by toll [coat_freq a j, hf]
      exact (ih h (neg_ne_zero.mpr ha)).congr (filter_all _ => (pd_raw ¡hf.box _ a).symm)

lemma Sharp.strike (hf : Sharp v f) : Sharp v (strike f) := by
  exact sharp_of (filter_all _ => (¡hf.box).strike) fun n =>
    (Bud.bi (ContinuousLinearMap.lsmul ℝ ℝ) coat_veil
      (hf.raw_bud one_ne_zero n)).mono (by rarith)

/-! ## Inverting -/

lemma raw_int (hf : Sharp v f) (hz : Ev (z ∈ slab)) :
    Ev (Integrable (raw 1 f ∘ page z)) := by
  refine wt_integrable (v := v) (filter_all _ =>
    (raw_cd 1 ¡hf.box).continuous.comp
      (continuous_const.add insert.continuous)) fun y => ?_
  simpa only [normal_page] using! hf.moment (slab_page hz y) one_ne_zero 3

lemma raw_twice (hf : Sharp v f) (hz : Ev (z ∈ slab)) :
    Ev (raw 1 (raw 1 f) z = f z) := by
  filter_upwards [raw_int hf hz, hf.box] with i hi hb
  rw [raw_page] at hi
  rw [raw, raw_page, one_smul, inversion (hb.page_int _) hi
    (hb.page_cd _).continuous.continuousAt, Function.comp_apply, page_normal]

lemma raw_diff (hf : Sharp v f) (hz : Ev (z ∈ slab)) :
    Tiny (raw 1 (strike f - raw 1 f) z) := by
  intro c
  refine wt_raw fun y => ?_
  have hy := slab_page hz y
  by_cases hn : NearAxis (page z y)
  · exact Size.zero.congr (filter_all _ => by
      rw [Pi.sub_apply, strike, ¡hn.one, one_smul, sub_self, smul_zero])
  simp only [Pi.sub_apply, strike, smul_sub]
  have ht : Size c (weight y • raw 1 f (page z y)) := by
    simpa only [normal_page] using! hf.off hy hn one_ne_zero 3 c
  refine (Size.sub ?_ ht)
  have h : Size c (veil (page z y) • weight y • raw 1 f (page z y)) := by
    toll [value_veil hy, ht]
  exact h.congr (.of_forall (smul_comm ..))

lemma twice [Ready] (hf : Sharp v f) :
    Ghost Sharp (strike (strike f) - f) := by
  intro c
  have h : Sharp v (strike (strike f) - f) := by toll [hf.strike.strike, hf]
  refine h.promote fun z hz => ?_
  by_cases hn : NearAxis z
  · apply (raw_diff hf hz c).congr
    filter_upwards [raw_twice hf hz, raw_int hf hz, hf.strike.box, hn.one] with i he hi hb h1
    rw [Pi.sub_apply, strike, h1, one_smul, ← he]
    exact Hartley.sub (hb.page_int z) hi _
  · exact h.tiny hz hn c

lemma reflects [Ready] (hf : Sharp v f) (h : Ghost Sharp (strike f)) :
    Ghost Sharp f := by
  intro c
  have : Sharp c (strike (strike f) - (strike (strike f) - f)) := by
    toll [(h c).strike, twice hf]
  simpa only [sub_sub_cancel] using this

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast
