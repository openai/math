module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Profiles
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Frame
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import OAI.Analysis.VectorCalculus.Identities
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
import Mathlib.MeasureTheory.Function.Jacobian


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer

open _root_.MeasureTheory Set Filter
open scoped Topology FastVector

/-- Determinant of undoing the longitude, expressed using the state. -/
def invJ (a : ℝ) (u : GS) : ℝ :=
  (1 + a * GS.j u 2)⁻¹

/-- `a` is `(R^.05)⁻¹`. -/
def toObs (a : ℝ) (u : GS) : Obs :=
  (-GS.s u, (-invJ a u) • GS.j u, GS.w u)

/-- Restrict to a vertical period interval. -/
def fund (S : Set R3) (p : ℝ) : Set R3 := S ∩ {x | x 2 ∈ Set.Ico 0 p}

/-- A bundle of consequences of change of variables. -/
structure Chg (D C : Set R3) (Ψ : R3 → R3) (J : R3 → ℝ) : Prop where
  md : MeasurableSet D
  mc : MeasurableSet C
  mapsTo : Set.MapsTo Ψ D C
  integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : R3 → E) :
    ∫ y in C, h y = ∫ x in D, |J x| • h (Ψ x)
  integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : R3 → E} :
    IntegrableOn h C volume → IntegrableOn (fun x => |J x| • h (Ψ x)) D volume

/-- Vertical-line invariant cylinder inside a chart. -/
structure Vertical (c : Chart) (S : Set R3) : Prop where
  sub : S ⊆ c.dom
  shift : ∀ x ∈ S, ∀ a : ℝ, x + a • ez ∈ S
  meas : MeasurableSet S

/-- Conclusions valid on a cylinder inside a graph (without a parameter
derivative here). -/
structure Readout (fr : Frame) (t : ℝ) (S : Set R3)
    (m ω : R3 → R3) (θ : R3 → ℝ) (g : R3 → GS) : Prop where
  observe_eq : ∀ x ∈ S,
    observe (fr.R t) (fr.F t) ω θ x = toObs (fr.c t)⁻¹ (g x)
  chg : Chg (fund S fr.per) (fr.F t '' S)
    (fun x => fr.F t (fr.flat t x (g x))) (fun x => invJ (fr.c t)⁻¹ (g x))
  impulse : ∀ x ∈ S, m (fr.F t (fr.flat t x (g x))) =
    (fr.R t ^ 2)⁻¹ • transp (fr.L t (fr.flat t x (g x))).inverse (GS.m (g x))

/-! ## Longitude differential

In particular `Frame.fderiv_shiftVert`, used also in pulling back the PDE.
-/

section

variable {F : R3 → R3} {δ θ : R3 → ℝ} {x : R3}

lemma shift_hasFDeriv (hθ : DifferentiableAt ℝ θ x) :
    HasFDerivAt (fun x => x + θ x • ez)
      (1 + (fderiv ℝ θ x).smulRight ez) x :=
  (hasFDerivAt_id x).add (hθ.hasFDerivAt.smul_const ez)

lemma shift_det (hθ : DifferentiableAt ℝ θ x) :
    (fderiv ℝ (fun x => x + θ x • ez) x).det = 1 + partialDeriv 2 θ x := by
  rw [(shift_hasFDeriv hθ).fderiv, det_eq, Matrix.det_fin_three]
  simp [mentry, partialDeriv]

lemma fderiv_shiftDot (hδ : DifferentiableAt ℝ δ (F x)) (hF : DifferentiableAt ℝ F x)
    (k c : ℝ) (j : R3)
    (hj : j = (c / k) • transp ((fderiv ℝ F x).comp (vertScale k)) (grad δ (F x)))
    (h : R3) :
    dot j h = c / k * fderiv ℝ (δ ∘ F) x (vertScale k h) := by
  rw [hj, dot_smul_left, dot_transp, dot_grad_real, fderiv_comp x hδ hF]
  rfl

/-- The differential of adding the longitude displacement, on
depth-scaled axes, is the rank-one update encoded by the `j` entry. -/
lemma Frame.fderiv_shiftVert (fr : Frame) {t : ℝ}
    (hf : fr.fast = false) (hr : 0 < fr.R t)
    (hd : DifferentiableAt ℝ δ (fr.F t x)) (hF : DifferentiableAt ℝ (fr.F t) x)
    (u : GS) (hu : GS.j u = (fr.c t / fr.k t) • transp (fr.col t x) (grad δ (fr.F t x)))
    (h : R3) :
    fderiv ℝ (fun x => x + δ (fr.F t x) • ez) x (vertScale (fr.k t) h) =
      vertScale (fr.k t) (fr.J t u h) := by
  have hc : 0 < fr.c t := by simp only [Frame.c, hf, Bool.false_eq_true, ↓reduceIte]; positivity
  have hk : 0 < fr.k t := by simp only [Frame.k, hf, Bool.false_eq_true, ↓reduceIte]; positivity
  change fderiv ℝ (fun x => x + (δ ∘ fr.F t) x • ez) x _ = _
  rw [(shift_hasFDeriv (hd.comp x hF)).fderiv]
  simp only [Frame.J, hf, Bool.false_eq_true, ↓reduceIte, add_apply,
    one_apply_eq_self, ContinuousLinearMap.smulRight_apply,
    smul_apply, outer_apply, map_add, map_smul, vertScale_ez]
  rw [fderiv_shiftDot hd hF (fr.k t) (fr.c t) _ hu, smul_smul, smul_smul]
  congr 2
  field_simp

/-- Differentiate the inverse longitude at `x`; `u` is often of the
form `δ ∘ F`. This also yields the determinant identity below. -/
lemma shift_inverse_diff {u : R3 → ℝ}
    (hθ : DifferentiableAt ℝ θ x)
    (hu : DifferentiableAt ℝ u (x + θ x • ez))
    (hi : ∀ᶠ x in 𝓝 x, θ x + u (x + θ x • ez) = 0)
    (v : R3) :
    (1 + partialDeriv 2 u (x + θ x • ez)) * fderiv ℝ θ x v =
      - fderiv ℝ u (x + θ x • ez) v := by
  have he : (fun x => θ x + u (x + θ x • ez)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := hi
  have hd := hθ.hasFDerivAt.add (hu.hasFDerivAt.comp x (shift_hasFDeriv hθ))
  have hz := hd.unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq he)
  have hzv := DFunLike.congr_fun hz v
  simp only [add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul, zero_apply] at hzv
  change (1 + fderiv ℝ u _ ez) * _ = _
  linear_combination hzv

private lemma dot_grad_scaled (f : R3 → ℝ) (x h : R3) {k : ℝ} (hk : k ≠ 0) :
    dot (put (k⁻¹ • hor (grad f x)) (partialDeriv 2 f x)) h =
      k⁻¹ * fderiv ℝ f x (vertScale k h) := by
  rw [← dot_grad_real]
  let v := grad f x
  change dot (put (k⁻¹ • hor v) (v 2)) h = k⁻¹ * dot v (vertScale k h)
  rw [vertScale_apply, ← put_hor h, ← put_hor v, dot_put, dot_put]
  simp only [put_hor, dot_smul_left]
  field_simp

/-- Read off both the determinant and the weighted gradient of the graph. -/
lemma shift_readout (hθ : DifferentiableAt ℝ θ x)
    {y : R3} (hy : y = x + θ x • ez)
    (hd : DifferentiableAt ℝ δ (F y)) (hF : DifferentiableAt ℝ F y)
    (hi : ∀ᶠ x in 𝓝 x, θ x + δ (F (x + θ x • ez)) = 0)
    {k c : ℝ} (hk : k ≠ 0) (hc : c ≠ 0)
    (j : R3) (hj : j = (c / k) • transp ((fderiv ℝ F y).comp (vertScale k)) (grad δ (F y))) :
    1 + partialDeriv 2 θ x = (1 + c⁻¹ * j 2)⁻¹ ∧
      c • put (k⁻¹ • hor (grad θ x)) (partialDeriv 2 θ x) = (-(1 + c⁻¹ * j 2)⁻¹) • j := by
  have hinv (v : R3) :
      (1 + partialDeriv 2 (δ ∘ F) y) * fderiv ℝ θ x v = - fderiv ℝ (δ ∘ F) y v := by
    subst y
    exact shift_inverse_diff hθ (hd.comp _ hF) hi v
  have hz : c⁻¹ * j 2 = partialDeriv 2 (δ ∘ F) y := by
    rw [← dot_unitVec_right j 2, fderiv_shiftDot hd hF k c j hj]
    change c⁻¹ * (_ * fderiv ℝ _ _ (vertScale k ez)) = fderiv ℝ _ _ ez
    rw [vertScale_ez, map_smul, smul_eq_mul]
    field_simp
  rw [hz]
  let a := 1 + partialDeriv 2 (δ ∘ F) y
  have ha : a * (1 + partialDeriv 2 θ x) = 1 := by
    have : a * partialDeriv 2 θ x = - partialDeriv 2 (δ ∘ F) y := hinv ez
    rw [mul_add, mul_one, this]
    exact add_neg_cancel_right _ _
  have ha' : a ≠ 0 := left_ne_zero_of_mul (ha.symm ▸ one_ne_zero)
  constructor
  · exact eq_inv_of_mul_eq_one_right ha
  · change _ = (-a⁻¹) • j
    ext i
    rw [← dot_unitVec_right _ i, ← dot_unitVec_right ((-a⁻¹) • j) i, dot_smul_left,
      dot_grad_scaled _ _ _ hk, dot_smul_left, fderiv_shiftDot hd hF k c j hj]
    apply mul_left_cancel₀ ha'
    rw [mul_left_comm a, mul_left_comm a, hinv, ← mul_assoc a, mul_neg a, mul_inv_cancel₀ ha']
    ring

end

/-! ## Change of variables and readout

A vertical period interval works in *either* the flat labels or
the graph labels; in each case it parametrizes the same physical
region without duplication (`bij_graph`).
-/

open VortexLayer.Frame

section

private lemma mFund {S : Set R3} {p : ℝ} (hS : MeasurableSet S) :
    MeasurableSet (fund S p) :=
  hS.inter (measurableSet_Ico.preimage (EuclideanSpace.proj 2).continuous.measurable)

private lemma unique_rep {p : ℝ} (hp : 0 < p) (z : ℝ) :
    ∃! k : ℤ, z + (k : ℝ) * p ∈ Ico 0 p := by
  simpa only [zero_add, zsmul_eq_mul] using existsUnique_add_zsmul_mem_Ico hp z 0

variable {c : Chart} {I : Set ℝ} {t : ℝ} {S : Set R3} {δ θ : R3 → ℝ}

private lemma bij_graph
    (hc : IsChart c I) (ht : t ∈ I) (hv : Vertical c S)
    (hg : Graphing (c.F t) S δ θ) :
    BijOn (onGraph (c.F t) θ) (fund S c.per) (c.F t '' S) := by
  refine ⟨fun x hx => ⟨_, hv.shift x hx.1 _, rfl⟩, ?_, ?_⟩
  · intro x hx y hy he
    change c.F t (x + θ x • ez) = c.F t (y + θ y • ez) at he
    have e : θ x = θ y := by
      apply add_right_cancel (b := δ (c.F t (x + θ x • ez)))
      rw [hg.inverse_delta x hx.1, he, hg.inverse_delta y hy.1]
    obtain ⟨k, hk⟩ := (hc.eqv t ht _ (hv.sub (hv.shift x hx.1 _)) _
      (hv.sub (hv.shift y hy.1 _))).mp he
    rw [e, add_right_comm x _ ((k * c.per) • ez)] at hk
    have hey := add_right_cancel hk
    have hy' : x 2 + k * c.per ∈ Ico 0 c.per := by
      simpa [hey] using hy.2
    have h0 : k = 0 := (unique_rep hc.per_pos (x 2)).unique hy' (by simpa using hx.2)
    simpa [h0] using hey.symm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := (unique_rep hc.per_pos (x 2 + δ (c.F t x))).exists
    let y := x + (k * c.per) • ez
    have hy : y ∈ S := hv.shift x hx _
    have e : c.F t y = c.F t x :=
      ((hc.eqv t ht x (hv.sub hx) y (hv.sub hy)).mpr ⟨k, rfl⟩).symm
    let z := y + δ (c.F t y) • ez
    refine ⟨z, ⟨hv.shift y hy _, ?_⟩, ?_⟩
    · change z 2 ∈ Ico 0 c.per
      rw [add_right_comm] at hk
      unfold z
      rw [e]
      simpa [y] using hk
    · change c.F t (y + _ + _) = _
      rw [add_assoc, ← add_smul, hg.inverse_theta y hy, zero_smul, add_zero, e]

private lemma mkChg {D C : Set R3} {f Ψ : R3 → R3} {J : R3 → ℝ}
    (hD : MeasurableSet D) (hb : BijOn f D C)
    (hf : ∀ x ∈ D, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ D, (fderiv ℝ f x).det = J x) (he : ∀ x ∈ D, f x = Ψ x) :
    Chg D C Ψ J := by
  have hwd := fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [← hb.image_eq]
  refine ⟨hD, measurable_image_of_fderivWithin hD hwd hb.injOn,
    fun x hx => ⟨x, hx, he x hx⟩, ?_, ?_⟩
  · intro E _ _ g
    refine (integral_image_eq_integral_abs_det_fderiv_smul
      _ hD hwd hb.injOn g).trans (setIntegral_congr_fun hD ?_)
    intro x hx
    simp only [hd x hx, he x hx]
  · intro E _ _ g hg
    refine ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      _ hD hwd hb.injOn g).mp hg).congr_fun ?_ hD
    intro x hx
    simp only [hd x hx, he x hx]

private lemma chg_graph
    (hc : IsChart c I) (ht : t ∈ I) (hv : Vertical c S)
    (hg : Graphing (c.F t) S δ θ) {Ψ : R3 → R3} {J : R3 → ℝ}
    (hΨ : ∀ x ∈ S, onGraph (c.F t) θ x = Ψ x)
    (hJ : ∀ x ∈ S, 1 + partialDeriv 2 θ x = J x) :
    Chg (fund S c.per) (c.F t '' S) Ψ J := by
  have hf (x) (hx : x ∈ S) :=
    hc.diff ht (hv.sub (hv.shift x hx (θ x)))
  have hs (x) (hx : x ∈ S) :=
    (shift_hasFDeriv (hg.diff_theta x hx)).differentiableAt
  refine mkChg (mFund hv.meas) (bij_graph hc ht hv hg) ?_ ?_ (fun x hx => hΨ x hx.1)
  · exact fun x hx => (hf x hx.1).comp x (hs x hx.1)
  · intro x hx
    change (fderiv ℝ (c.F t ∘ fun x => x + θ x • ez) x).det = _
    rw [fderiv_comp x (hf x hx.1) (hs x hx.1)]
    rw [det_comp_clm]
    rw [shift_det (hg.diff_theta x hx.1), hJ x hx.1,
      hc.vol t ht _ (hv.sub (hv.shift x hx.1 _)), one_mul]

private lemma undoM (fr : Frame) (hf : fr.fast = false) {t : ℝ} (hr : 0 < fr.R t) (x m : R3)
    (hl : (fr.L t x).det ≠ 0) :
    m = (fr.R t ^ 2)⁻¹ • transp (fr.L t x).inverse (fr.pullM t x m) := by
  have hk : fr.k t = (fr.R t ^ 3)⁻¹ := by simp [k, hf]
  have hm : (fr.m t)⁻¹ = fr.R t ^ 3 := by simp [Frame.m, hf]
  have e : fr.L t x = fr.R t • fr.col t x := by
    rw [Chart.L, Chart.ax, col, hk, ContinuousLinearMap.comp_smul]
  have hp : fr.pullM t x m = fr.R t ^ 2 • transp (fr.L t x) m := by
    rw [pullM, hm, e]
    change _ = _ • transpCLM ℝ (_ • _) m
    rw [map_smul, smul_apply, smul_smul, transpCLM_apply, ← pow_succ]
  rw [hp, map_smul, inv_smul_smul₀ (pow_pos hr 2).ne']
  change m = (transp (fr.L t x).inverse * transp (fr.L t x)) m
  rw [← transp_mul, mat_mul_inverse hl, transp_one]
  rfl

private lemma pullW_eq (fr : Frame) (hf : fr.fast = false) {t : ℝ} (hr : 0 < fr.R t) (x w : R3) :
    fr.pullW t x w = vertScale (fr.R t ^ 3) ((fderiv ℝ (fr.F t) x).inverse w) := by
  have hk : fr.k t = (fr.R t ^ 3)⁻¹ := by simp [k, hf]
  have hm : fr.m t = fr.k t := by simp [k, Frame.m, hf]
  have hk0 : fr.k t ≠ 0 := by rw [hk]; positivity
  rw [pullW, hm, div_self hk0, one_smul]
  change ((fderiv ℝ _ _) * vertScale _).inverse _ = _
  rw [mat_inverse_mul_rev, inverse_vertScale hk0, hk, inv_inv]
  rfl

end

lemma Vertical.chg_flat {c : Chart} {I : Set ℝ} {t : ℝ} {S : Set R3}
    (hc : IsChart c I) (ht : t ∈ I) (hv : Vertical c S) :
    Chg (fund S c.per) (c.F t '' S) (c.F t) (fun _ => 1) := by
  apply chg_graph (δ := fun _ => 0) (θ := fun _ => 0) hc ht hv
  · constructor <;> simp
  · simp [onGraph]
  · simp [partialDeriv]

/-- Readout from the state in graph coordinates.
`hsub` ensures the longitude inversion holds in a neighborhood,
so we can differentiate it. -/
lemma Vertical.readout {fr : Frame} {I : Set ℝ} {t : ℝ} {S S' : Set R3}
    {δ θ : R3 → ℝ} (m ω : R3 → R3) (g : R3 → GS)
    (hc : IsChart fr.toChart I) (ht : t ∈ I) (hv : Vertical fr.toChart S)
    (hsub : S ⊆ interior S') (hg : Graphing (fr.F t) S' δ θ)
    (hf : fr.fast = false)
    (hstate : ∀ x ∈ S, g x = fr.readState t m ω δ (x + θ x • ez)) :
    Readout fr t S m ω θ g := by
  have hr := hc.R_pos ht
  have hk : fr.k t = (fr.R t ^ 3)⁻¹ := by simp [k, hf]
  have hw : fr.c t = fr.R t ^ (0.05 : ℝ) := by simp [Frame.c, hf]
  have hk0 : fr.k t ≠ 0 := by rw [hk]; positivity
  have hw0 : fr.c t ≠ 0 := by rw [hw]; positivity
  have hSS' : S ⊆ S' := hsub.trans interior_subset
  have hgS : Graphing (fr.F t) S δ θ := {
    diff_delta := fun x hx => hg.diff_delta x (hSS' hx)
    diff_theta := fun x hx => hg.diff_theta x (hSS' hx)
    inverse_delta := fun x hx => hg.inverse_delta x (hSS' hx)
    inverse_theta := fun x hx => hg.inverse_theta x (hSS' hx)
  }
  let y := fun x => x + θ x • ez
  have hy (x) (hx : x ∈ S) : y x ∈ S := hv.shift x hx _
  have hs (x) (hx : x ∈ S) :
      GS.s (g x) = fr.c t / fr.k t * -θ x := by
    rw [hstate x hx]
    simp only [readState, state, GS.s_pack]
    rw [← neg_eq_of_add_eq_zero_right (hgS.inverse_delta x hx)]
  have he (x) (hx : x ∈ S) :
      fr.flat t x (g x) = y x := by
    simp only [flat, hf, Bool.false_eq_true, ↓reduceIte, hs x hx]
    rw [← mul_assoc, div_mul_div_cancel₀ hw0, div_self hk0, one_mul, neg_smul, sub_neg_eq_add]
  -- Determinant and weighted gradient for the inverse longitude shift:
  have deriv (x) (hx : x ∈ S) := shift_readout (hgS.diff_theta x hx)
    (y := y x) rfl (hgS.diff_delta _ (hy x hx)) (hc.diff ht (hv.sub (hy x hx)))
    (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp (hsub hx)) hg.inverse_delta)
    hk0 hw0 (GS.j (g x)) (by rw [hstate x hx]; simp only [readState, state, GS.j_pack]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [observe, toObs, ← hw]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [hs x hx, hk, div_inv_eq_mul, mul_neg, neg_neg, mul_assoc]
    · have hd := (deriv x hx).2
      rw [hk, inv_inv] at hd
      exact hd
    · rw [hstate x hx]
      simp only [readState, state, GS.w_pack, pullW_eq fr hf hr]
  · apply chg_graph hc ht hv hgS
    · intro x hx
      rw [he x hx]
      rfl
    · exact fun x hx => (deriv x hx).1
  · intro x hx
    rw [he x hx, hstate x hx]
    simp only [readState, state, GS.m_pack]
    exact undoM fr hf hr _ _ ((hc.det_L ht (hv.sub (hy x hx))).trans_ne one_ne_zero)

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
