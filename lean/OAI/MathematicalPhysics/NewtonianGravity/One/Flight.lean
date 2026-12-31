module

public import OAI.MathematicalPhysics.NewtonianGravity.One.FlightSpec
import OAI.MathematicalPhysics.NewtonianGravity.One.K.Step
import OAI.MathematicalPhysics.NewtonianGravity.One.Many
import OAI.MathematicalPhysics.NewtonianGravity.One.K.Setup.Cruise
import OAI.MathematicalPhysics.NewtonianGravity.GeographicPrimitive
import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBody
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Symp Geographic MeasureTheory
open scoped RealInnerProductSpace Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastVolume

variable {ι κ X : Type} {d : ℕ}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {x : X}
variable (hd : d = 2 ∨ d = 3)

/-! ### Angular ray coordinates -/

namespace Bin

lemma dx_ray {b : X → Bin d} (hx : (b x).1 ≠ 0)
    {u dq dp} (h : Dx x u b (dq, dp)) :
    let q := (b x).1; let p := (b x).2
    let r := ‖q‖; let dr := ⟪q, dq⟫ / r
    Dx x u (ray ∘ b)
      ((-dr / r ^ 2) • q + r⁻¹ • dq,
        dr • p + r • dp) :=
  let hr := h.fst.norm hx
  ((hr.inv (norm_ne_zero_iff.mpr hx)).smul h.fst).prodMk (hr.smul h.snd)

lemma tangent {b : X → Bin d}
    (hr : ∀ᶠ y in 𝓝 x, ⟪(b y).1, (b y).2⟫ = 0)
    {u dq dp} (h : Dx x u b (dq, dp)) :
    ⟪dq, (b x).2⟫ + ⟪(b x).1, dp⟫ = 0 :=
  (h.fst.inner h.snd).eq.symm.trans
    ((Dx.const x u 0).congr_of_eventuallyEq hr).eq

lemma form_alg {q p q' p' q'' p'' : V d} {r r' r'' : ℝ}
    (hr : r ≠ 0) (h' : ⟪q', p⟫ + ⟪q, p'⟫ = 0)
    (h'' : ⟪q'', p⟫ + ⟪q, p''⟫ = 0) :
    canon (V d)
      ((-r' / r ^ 2) • q + r⁻¹ • q', r' • p + r • p')
      ((-r'' / r ^ 2) • q + r⁻¹ • q'', r'' • p + r • p'') =
    canon (V d) (q', p') (q'', p'') := by
  rw [canon_apply, canon_apply]
  dsimp only
  vector [hr, h', h'']

lemma ray_diff {b : X → Bin d} (hb : DifferentiableAt ℝ b x) (hne : (b x).1 ≠ 0) :
    DifferentiableAt ℝ (ray ∘ b) x :=
  (dx_ray hne (Dx.fderiv hb 0)).diff

lemma ray_form {b : X → Bin d} (hb : DifferentiableAt ℝ b x)
    (hne : (b x).1 ≠ 0) (hr : ∀ᶠ y in 𝓝 x, ⟪(b y).1, (b y).2⟫ = 0)
    (u v : X) :
    canon (V d) (fderiv ℝ (ray ∘ b) x u) (fderiv ℝ (ray ∘ b) x v) =
      canon (V d) (fderiv ℝ b x u) (fderiv ℝ b x v) := by
  have hu := Dx.fderiv hb u
  have hv := Dx.fderiv hb v
  rw [(dx_ray hne hu).eq, (dx_ray hne hv).eq]
  exact form_alg (norm_ne_zero_iff.mpr hne) (tangent hr hu) (tangent hr hv)

end Bin

namespace Middle

include hd

lemma ok {y : Ray d} (hy : IsRay y) (hx : y.1 ≠ -axis d 0) :
    1 + ⟪axis d 0, y.1⟫ ≠ 0 :=
  ((one_add_inner_pos_iff (norm_axis (by omega)) hy.1).mpr hx).ne'

lemma inj {y z : Ray d} (hy : IsRay y) (hz : IsRay z)
    (hy' : y.1 ≠ -axis d 0) (hz' : z.1 ≠ -axis d 0)
    (h : coords y = coords z) : y = z := by
  have he := (Center.toQP d).injective h
  exact (stereo_stereoInv hd hy (ok hd hy hy')).symm.trans <|
    (congrArg stereo he).trans <| stereo_stereoInv hd hz (ok hd hz hz')

lemma coords_form {r : X → Ray d} (hr : DifferentiableAt ℝ r x)
    (hs : ∀ᶠ y in 𝓝 x, IsRay (r y)) (hne : (r x).1 ≠ -axis d 0) :
    DifferentiableAt ℝ (coords ∘ r) x ∧
    ∀ u v : X,
      canon (V (d-1)) (fderiv ℝ (coords ∘ r) x u) (fderiv ℝ (coords ∘ r) x v) =
        canon (V d) (fderiv ℝ r x u) (fderiv ℝ r x v) := by
  let c := stereoInv ∘ r
  have hc : DifferentiableAt ℝ c x :=
    (AnalyticAt.ngStereoInv analyticAt_id (ok hd hs.self_of_nhds hne)).differentiableAt.comp x hr
  let dc := fderiv ℝ c x
  have dq (u : X) : Dx x u (coords ∘ r)
      ((Center.toQP d).toContinuousLinearMap (dc u)) :=
    (Dx.fderiv hc u).clm_comp (Center.toQP d).toContinuousLinearMap
  have dr (u : X) : Dx x u r (fderiv ℝ stereo (c x) (dc u)) := by
    refine ((Dx.fderiv (analyticAt_stereo (c x)).differentiableAt (dc u)).comp
      (Dx.fderiv hc u)).congr_of_eventuallyEq ?_
    filter_upwards [hs, hr.continuousAt.fst.eventually_ne hne] with y hy hy'
    exact (stereo_stereoInv hd hy (ok hd hy hy')).symm
  refine ⟨(dq 0).diff, fun u v => ?_⟩
  rw [(dq u).eq, (dq v).eq, (dr u).eq, (dr v).eq,
    Center.preserves_toQP, preserves_stereo hd]

lemma angular_form {b : X → Bin d} (hb : DifferentiableAt ℝ b x)
    (hne : (b x).1 ≠ 0) (hr : ∀ᶠ y in 𝓝 x, ⟪(b y).1, (b y).2⟫ = 0)
    (ha : (b x).n ≠ -axis d 0) :
    let g := coords ∘ Bin.ray ∘ b
    DifferentiableAt ℝ g x ∧
    ∀ u v : X, canon (V (d-1)) (fderiv ℝ g x u) (fderiv ℝ g x v) =
      canon (V d) (fderiv ℝ b x u) (fderiv ℝ b x v) := by
  have hs := (hb.continuousAt.fst.eventually_ne hne).mp <|
    hr.mono fun y hy hy' => Bin.ray_isRay _ hy' hy
  have h := coords_form hd (Bin.ray_diff hb hne) hs ha
  exact ⟨h.1, fun u v => (h.2 u v).trans (Bin.ray_form hb hne hr u v)⟩

omit hd
/-! ### Density of the middle form -/

open Module

variable (κ) [Fintype κ] (d)

def form (L v : ℝ) : Bil (Middle κ d) :=
  prodForm ((L / v) • Y.omega (Option κ) d) (v⁻¹ • canon (V (d-1)))

lemma density_omega : Symp.density (Y.omega κ d) = 1 := by
  rw [Y.omega, density_piForm]
  exact Finset.prod_eq_one fun i _ => density_canon _

lemma finrank_y : finrank ℝ (Y κ d) = d * Fintype.card κ * 2 := by
  simp [Y, SiteRow, finrank_pi_fintype, mul_add, mul_two]

lemma density_form {L v : ℝ} (hL : 0 < L) (hv : 0 < v) :
    Symp.density (form κ d L v) = density κ d L v := by
  have ha : finrank ℝ (Bin (d-1)) = (d-1) * 2 := by
    simp only [Bin, finrank_prod, V, finrank_euclideanSpace, Fintype.card_fin, mul_two]
  rw [form, density_prodForm, density_smul _ (finrank_y ..), density_smul _ ha,
    abs_of_pos (div_pos hL hv), abs_of_pos (inv_pos.mpr hv), density_omega,
    density_canon, Fintype.card_option, mul_one, mul_one]
  rfl

/-! ### Pullback along families of report data -/

include hd
variable {κ d}

lemma form_coords {L v : ℝ} (hv : 0 < v)
    {g : X → Bin d × Y (Option κ) d} (hg : DifferentiableAt ℝ g x)
    (hne : (g x).1.1 ≠ 0) (hr : ∀ᶠ y in 𝓝 x, ⟪(g y).1.1, (g y).1.2⟫ = 0)
    (ha : (g x).1.n ≠ -axis d 0) (u w : X) :
    let A := fderiv ℝ (fun y => ((g y).2, coords (g y).1.ray)) x
    let dg := fderiv ℝ g x
    v * form κ d L v (A u) (A w) =
      canon (V d) (dg u).1 (dg w).1 + L * Y.omega _ _ (dg u).2 (dg w).2 := by
  intro A dg
  let b := Prod.fst ∘ g
  let r := coords ∘ Bin.ray ∘ b
  have h := angular_form hd (b := b) hg.fst hne hr ha
  have he (u : X) : A u = ((dg u).2, fderiv ℝ r x u) :=
    ((Dx.fderiv hg u).snd.prodMk (Dx.fderiv h.1 u)).eq
  have hb (u : X) : fderiv ℝ b x u = (dg u).1 :=
    (Dx.fderiv hg u).fst.eq
  simp only [form, he, prodForm_apply, smul_apply, smul_eq_mul, r, h.2, hb]
  rw [mul_add, mul_inv_cancel_left₀ hv.ne', ← mul_assoc,
    mul_div_cancel₀ _ hv.ne', add_comm]

end Middle

namespace Train

lemma axis_sim (T : Train ι κ) (m : Mass ι)
    {v : ℝ} (hv : 0 < v) (x : Phase ι d) :
    (T.binary m (similarity v x)).n = (T.binary m x).n := by
  rw [binary_similarity, Bin.sim, Bin.n_scale (pow_pos hv 2)]

variable [Fintype ι] [Fintype κ] (T : Train ι κ)
    {m : Mass ι} (hm : m.Pos) {L v : ℝ} (hL : 0 < L) (hv : 0 < v)

include hd hm hL hv

lemma preserves_report
    {f : X → Phase ι d} (hf : DifferentiableAt ℝ f x)
    (hx : T.Good m (f x)) (hx' : (T.binary m (f x)).n ≠ -axis d 0)
    (hs : ∀ᶠ y in 𝓝 x, m.com (f y) = 0 ∧ T.rad (f y) = 0) :
    Preserves (pull (m.symp d) (fderiv ℝ f x)) (Middle.form κ d L v)
      (fderiv ℝ (T.report m L v ∘ f) x) := by
  let z := similarity v ∘ f
  let g := T.read m L⁻¹ ∘ z
  have dz (u : X) : Dx x u z (similarity v (fderiv ℝ f x u)) :=
    (Dx.fderiv hf u).clm_comp _
  have hg : DifferentiableAt ℝ g x :=
    (T.read m L⁻¹).differentiableAt.comp x (dz 0).diff
  have hw : z =ᶠ[𝓝 x] T.write m L⁻¹ ∘ g := by
    filter_upwards [hs] with y hy
    exact (T.write_read hm (inv_ne_zero hL.ne') (by simp [z, m.com_similarity, hy.1])).symm
  have he (u : X) : similarity v (fderiv ℝ f x u) =
      T.write m L⁻¹ (fderiv ℝ g x u) :=
    (dz u).eq.symm.trans
      (((Dx.fderiv hg u).clm_comp (T.write m L⁻¹)).congr_of_eventuallyEq hw).eq
  have hr : ∀ᶠ y in 𝓝 x, ⟪(g y).1.1, (g y).1.2⟫ = 0 := by
    filter_upwards [hs] with y hy
    simp only [g, z, Function.comp_apply, read_apply, binary_similarity, Bin.inner_sim]
    rw [(T.rad_zero_iff hm _).mp hy.2, mul_zero]
  have ha : (g x).1.n ≠ -axis d 0 := (T.axis_sim m hv _).trans_ne hx'
  intro u w
  apply mul_left_cancel₀ hv.ne'
  refine (Middle.form_coords hd hv hg (hx.similarity hm hv).ne hr ha u w).trans ?_
  refine Eq.trans ?_ (m.preserves_similarity d v (fderiv ℝ f x u) (fderiv ℝ f x w))
  rw [he, he, Mass.symp, T.symp_write hm, inv_inv]

lemma unique_report {x y : Phase ι d} (hx : T.Good m x) (hy : T.Good m y)
    (hx' : (T.binary m x).n ≠ -axis d 0)
    (hy' : (T.binary m y).n ≠ -axis d 0)
    (he : m.H x = m.H y)
    (h : T.report m L v x = T.report m L v y) : x = y := by
  have gx := hx.similarity hm hv
  have gy := hy.similarity hm hv
  have hr := Middle.inj hd (gx.isRay hm) (gy.isRay hm)
    ((T.axis_sim m hv _).trans_ne hx') ((T.axis_sim m hv _).trans_ne hy')
    (congrArg Prod.snd h)
  have hs := gx.unique hm gy (by rw [m.H_similarity, m.H_similarity, he])
    hr (inv_ne_zero hL.ne') (congrArg Prod.fst h)
  simpa only [similarity_similarity, inv_mul_cancel₀ hv.ne', similarity_one]
    using congrArg (similarity v⁻¹) hs

end Train

theorem K.reports [Fintype ι] [Fintype κ] (T : Train ι κ)
    {m : Mass ι} (hm : m.Pos) {L v : ℝ} (hL : 0 < L) (hv : 0 < v) (hd : d = 2 ∨ d = 3) :
    K.Reports T m L v d where
  convert := T.report_convert hm hv
  unique := T.unique_report hd hm hL hv
  density_eq h_dim _ _ hf hx hx' hs := by
    rw [← Middle.density_form _ _ hL hv]
    exact (T.preserves_report hd hm hL hv hf hx hx' hs).density_eq h_dim
  scale hx := hx.similarity hm hv

end OAI.MathematicalPhysics.NewtonianGravity.One

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K

/-! ## Conclusion of the flight estimates -/

/-- Flight package. -/
public theorem spec : Spec where
  reports T _ hm _ _ hL hv _ hd := reports T hm hL hv hd
  flights T _ hd := Setup.Engine.flights Step.spec Many.estimates Many.algorithm T hd

end OAI.MathematicalPhysics.NewtonianGravity.One.K
