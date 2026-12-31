module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.MovingDomain.KernelSeparationPaths
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Spatial collars, persistence and sectors

These estimates transfer spatial bounds within physical margins
and price pairs along Fare arcs with near-linear relative Jacobian.
See `CollarTheory`, `SectorTheory`.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Geo

open Analysis.AsymptoticField MovingDomain Set Filter Function
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

attribute [local trop_rule] norm_mulVec_le

open Metric

/-- To let a radius `s` in cutoff bounds approach `r` from below. -/
lemma limit {L D P r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ s in 𝓝[<] r, L ≤ P * r / s * D) :
    L ≤ P * D := by
  have t : Tendsto (fun s => P * r / s * D) (𝓝[<] r) (𝓝 (P * r / r * D)) :=
    ((tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) hr.ne').mul tendsto_const_nhds)
  rw [mul_div_cancel_right₀ _ hr.ne'] at t
  exact ge_of_tendsto t h

variable [Scale]

section Collars

variable {Ω : Set AsymptoticVector3}
  {Y f : AsymptoticVector3 → AsymptoticVector3} {P r : ℝ} {A : AsymptoticMatrix3}

/-- Differentiating in physical coordinates. -/
lemma dirDerivWithin_phys {g : AsymptoticVector3 → AsymptoticVector3}
    {x : AsymptoticVector3} (v : AsymptoticVector3)
    (m : IsChange Ω Y) (hx : x ∈ Ω)
    (hg : DifferentiableAt 𝓡 g (Y x)) (he : EqOn f (g ∘ Y) Ω) :
    dirDerivWithin univ v g (Y x) = dirDerivWithin univ ((jacobianWithin univ Y x)⁻¹ *ᵥ v) f x := by
  have nh := m.op.isOpen.mem_nhds hx
  rw [← jacobianWithin_mulVec, ← jacobianWithin_mulVec,
    jacobianWithin_congr (eventually_of_mem nh he),
    jacobianWithin_comp hg (m.reg.diff.differentiableAt nh), Matrix.mulVec_mulVec,
    mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (m.det _ hx)), mul_one]

/-! ## Cutoff
To convert a local derivative estimate to a global Lipschitz
bound, crop near any point using a (label) cutoff. The cutoff
costs little; now we can zero-extend the physical field
and get a Lipschitz estimate (`zoom`). If two labels
are close, we choose one crop containing both;
if far, a crop around each excluding the other.
With a constant label field, zoom gives the physical margin.
-/

lemma pushLip {K} (hP : 0 ≤ P) (m : IsChange Ω Y)
    (hk : KSet K) (hsub : K ⊆ Ω)
    (reg : RegularOn f Ω) (supp : Ω ∩ support f ⊆ K)
    (der : ∀ x ∈ Ω, ∀ v, ‖dirDerivWithin univ
      ((jacobianWithin univ Y x)⁻¹ *ᵥ v) f x‖ ≤ P * ‖v‖) (a b) :
    ‖chartPush Ω Y f a - chartPush Ω Y f b‖ ≤ P * ‖a - b‖ := by
  have rg := m.regular_chartPush hk hsub reg supp
  apply rg.step_to_univ
  intro t _
  generalize b + t • (a - b) = z
  by_cases hz : z ∈ Y '' K
  · obtain ⟨x, hx, rfl⟩ := hz
    rw [dirDerivWithin_phys _ m (hsub hx) (rg.diff.differentiableAt univ_mem)
      (fun _ hu => (m.chartPush_apply hu).symm)]
    exact der _ (hsub hx) _
  · have ez : z ∉ tsupport (chartPush Ω Y f) :=
      fun h => hz (closure_minimal (m.support_chartPush supp)
        (hk.image (m.reg.ni.mono hsub)).isClosed h)
    rw [dirDerivWithin_of_notMem_tsupport ez, norm_zero]
    exact mul_nonneg hP (norm_nonneg _)

lemma crop (hA : IsUnit A.det) (margin : AMargin Ω r A)
    {s} (hs : 0 < s) (hsr : s < r) {a} (ha : a ∈ Ω) :
    ∃ K, KSet K ∧ K ⊆ Ω ∧ ∃ g : AsymptoticVector3 → 𝓡,
    Regular g ∧ support g ⊆ K ∧
    (∀ b, dist (A *ᵥ b) (A *ᵥ a) < s → g b = 1) ∧
    (∀ b, r ≤ dist (A *ᵥ b) (A *ᵥ a) → g b = 0) ∧
    ∀ x, ‖g x‖ ≤ 1 ∧ ∀ v, ‖dirDerivWithin univ v g x‖ ≤ ‖A *ᵥ v‖ / s := by
  obtain ⟨χ, hr, hj, hsp, h1⟩ := exists_ballCut (A *ᵥ a) hs
  obtain ⟨K, hk, hsub, h⟩ := exists_kSet_between_balls (A *ᵥ a) hsr
  let L := (Matrix.toLin' A).toContinuousLinearMap
  refine ⟨(fun x => A⁻¹ *ᵥ x) '' K, hk.image (by fun_prop), ?_, χ ∘ L, hr.after (by fun_prop), ?_,
    fun _ hx => h1 _ hx, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    apply margin _ ha
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec,
      ← dist_eq_norm]
    exact h hx
  · intro x hx
    refine ⟨A *ᵥ x, hsub (hsp hx), ?_⟩
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  · intro b hb
    by_contra hn
    exact hb.not_gt ((mem_closedBall.mp (hsp hn)).trans_lt hsr)
  · intro x
    refine ⟨(hj _).norm, fun v => ?_⟩
    rw [dirDerivWithin_univ, fderiv_comp x (hr.diff.differentiableAt univ_mem) L.differentiableAt,
      L.fderiv, ContinuousLinearMap.comp_apply, ← dirDerivWithin_univ, div_eq_mul_one_div]
    exact ((hj _).map.dirDerivWithin_ball hs _).norm

section
variable (hr : 0 < r) (hP : 0 ≤ P) (hA : A.det ≠ 0)
    (m : IsChange Ω Y) (margin : AMargin Ω r A) (reg : RegularOn f Ω)
    (der : ∀ x ∈ Ω, ‖jacobianWithin univ f x * (jacobianWithin univ Y x)⁻¹‖ ≤ P)
    (size : ∀ x ∈ Ω, ‖f x‖ * ‖A * (jacobianWithin univ Y x)⁻¹‖ ≤ P * r)

include hr hP hA m margin reg der size

lemma zoom {a} (ha : a ∈ Ω) (s : ℝ) (hs : 0 < s) (hsr : s < r) (y) :
    ∃ g : AsymptoticVector3 → 𝓡,
      (∀ b, dist (A *ᵥ b) (A *ᵥ a) < s → g b = 1) ∧
      (∀ b, r ≤ dist (A *ᵥ b) (A *ᵥ a) → g b = 0) ∧
      ‖f a - chartPush Ω Y (fun x => g x • f x) y‖ ≤ P * r / s * ‖Y a - y‖ := by
  obtain ⟨K, hk, hsub, g, hg, hsp, h1, h0, hj⟩ := crop (isUnit_iff_ne_zero.mpr hA) margin hs hsr ha
  refine ⟨g, h1, h0, ?_⟩
  -- Truncate f with this crop; now apply the supported case.
  have rr := (hg.mono (subset_univ _)).smul reg
  have e : chartPush Ω Y (fun x => g x • f x) (Y a) = f a := by
    rw [m.chartPush_apply ha, h1 a (by simpa), one_smul]
  rw [← e]
  refine pushLip (by positivity) m hk hsub rr ?_ ?_ _ _
  · exact fun _ hx => hsp (support_smul_subset_left g f hx.2)
  intro x hx v
  rw [(hg.regAt univ_mem).cdr.dirDerivWithin_smul (reg.regAt (m.op.isOpen.mem_nhds hx)).cdr]
  have v₁ := (hj x).2 ((jacobianWithin univ Y x)⁻¹ *ᵥ v)
  rw [Matrix.mulVec_mulVec] at v₁
  rw [← jacobianWithin_mulVec, Matrix.mulVec_mulVec]
  trop [v₁, (hj x).1, der x hx, size x hx, hs, hsr]

lemma cutoff : PairBound Ω Y f P := by
  have far {a b} (ha : a ∈ Ω) (hb : b ∈ Ω) (h : r ≤ dist (A *ᵥ b) (A *ᵥ a)) :
      ‖f a‖ ≤ P * ‖Y a - Y b‖ := by
    apply limit hr
    filter_upwards [Ioo_mem_nhdsLT hr] with s hs
    obtain ⟨g, -, hg, h'⟩ := zoom hr hP hA m margin reg der size ha s hs.1 hs.2 (Y b)
    rwa [m.chartPush_apply hb, hg b h, zero_smul, sub_zero] at h'
  intro a ha b hb
  rcases le_or_gt r (dist (A *ᵥ b) (A *ᵥ a)) with h | h
  · have h' := far hb ha (by rwa [dist_comm])
    rw [norm_sub_rev] at h'
    exact um_sub (far ha hb h) h'
  apply limit hr
  filter_upwards [Ioo_mem_nhdsLT h, Ioo_mem_nhdsLT hr] with s hd hs
  obtain ⟨g, hg, -, h'⟩ := zoom hr hP hA m margin reg der size ha s hs.1 hs.2 (Y b)
  rwa [m.chartPush_apply hb, hg b hd.1, one_smul] at h'

end

lemma physical (hr : 0 < r) (hP : 0 < P) (hA : A.det ≠ 0)
    (m : IsChange Ω Y) (margin : AMargin Ω r A)
    (h : ∀ x ∈ Ω, ‖A * (jacobianWithin univ Y x)⁻¹‖ ≤ P) :
    Margin (Y '' Ω) (r / P) := by
  rintro _ ⟨a, ha, rfl⟩ y hy
  by_contra hn
  have hz : 1 ≤ P / r * ‖Y a - y‖ := by
    apply limit hr
    filter_upwards [Ioo_mem_nhdsLT hr] with s hs
    obtain ⟨g, -, -, hg⟩ := zoom hr (show 0 ≤ P / r by positivity) hA m margin
      (RegularOn.const (asymptoticUnitVec 0)) (by
        intro x _
        rw [jacobianWithin_const_univ, zero_mul, norm_zero]
        positivity)
      (fun x hx => by rw [norm_asymptoticUnitVec, one_mul, div_mul_cancel₀ _ hr.ne']; exact h _ hx)
      ha s hs.1 hs.2 y
    rwa [chartPush, indicator_of_notMem hn, sub_zero, norm_asymptoticUnitVec] at hg
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, one_mul, mul_comm] at hz
  exact hz.not_gt ((lt_div_iff₀ hP).mp (by rwa [← dist_eq_norm, dist_comm]))

/-! ## Persistence
Covering the same image when changing to a nearby regular plot:
to cover a point y in the old image, minimize magnitude distance
over a K-set of labels (`KSet.surj_near`). Our K-set:
the labels mapping (under old placement) into a neighborhood of y.
-/

lemma keep {h} (hh : h < r) (m : IsChange Ω Y) (margin : Margin (Y '' Ω) r)
    (reg : RegularOn f Ω) (det : ∀ x ∈ Ω, (jacobianWithin univ f x).det ≠ 0)
    (near : ∀ x ∈ Ω, ‖f x - Y x‖ ≤ h) :
    f '' Ω = Y '' Ω := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply margin _ (mem_image_of_mem _ hx)
    rw [mem_ball, dist_eq_norm]
    exact (near _ hx).trans_lt hh
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hsr⟩ := exists_between hh
  obtain ⟨K, hk, hb, hsub⟩ := exists_kSet_between_balls (Y x) hsr
  have hK := hsub.trans (margin _ (mem_image_of_mem _ hx))
  have hk' := hk.image (m.regularOn_invFunOn.ni.mono hK)
  have hsub' : invFunOn Y Ω '' K ⊆ Ω := by
    rintro _ ⟨a, ha, rfl⟩
    exact (surjOn_image Y Ω).mapsTo_invFunOn (hK ha)
  have pick {z} (hz : z ∈ Ω) (b : Y z ∈ ball (Y x) s) :
      z ∈ invFunOn Y Ω '' K :=
    ⟨Y z, hb (ball_subset_closedBall b), m.inj.leftInvOn_invFunOn hz⟩
  have pos := ((norm_nonneg _).trans (near x hx)).trans_lt hs
  refine image_mono hsub' (hk'.surj_near (reg.ni.mono hsub') (pick hx (mem_ball_self pos)) ?_)
  -- Label with small residual: check nondegeneracy and interior.
  intro z hz he
  replace hz := hsub' hz
  have nh := m.op.isOpen.mem_nhds hz
  refine ⟨?_, reg.diff.differentiableAt nh, bijective_fderiv_of_det (det z hz)⟩
  have b : Y z ∈ ball (Y x) s := by
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel (Y z) (f z) (Y x)]
    have gz := near z hz
    rw [norm_sub_rev] at gz
    trop [he, near x hx, gz, hs]
  filter_upwards [nh, m.reg.continuousOn.continuousAt nh (isOpen_ball.mem_nhds b)] using @pick

end Collars

local notation "I" => uIcc (0 : 𝓡) 1

/-! ## Pair representation through a physical margin -/

/-- Represent the pair difference on an arc by integrating the
relative spatial derivative along a physical segment; same
label path at every arc parameter. -/
lemma pair_rep {Ω Y} {v : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {r a b}
    (m : IsChange Ω Y) (rg : RegularOn v (slit ×ˢ Ω))
    (ha : a ∈ Ω) (hb : b ∈ Ω)
    (ball : Metric.ball (Y a) r ⊆ Y '' Ω) (hs : ‖Y a - Y b‖ < r) :
    ∃ F : 𝓡 → 𝓡 → AsymptoticVector3, NearlyInternalOn (uncurry F) (slit ×ˢ I) ∧
      EqOn (fun z => v (z, a) - v (z, b)) (fun z => intervalIntegral 0 1 (F z)) slit ∧
      ∀ t ∈ I, ∃ x ∈ Ω, ∀ z ∈ slit,
        F z t = (frame v (z, x) * (jacobianWithin univ Y x)⁻¹) *ᵥ (Y a - Y b) := by
  let g := fun p : 𝓡 × AsymptoticVector3 => v (p.1, invFunOn Y Ω p.2)
  have reg : RegularOn g (slit ×ˢ (Y '' Ω)) :=
    rg.comp (RegularOn.id.fst.prod m.regularOn_invFunOn.liftRight)
      fun _ hp => ⟨hp.1, (surjOn_image Y Ω).mapsTo_invFunOn hp.2⟩
  have op := isOpen_slit.prod m.opImage.isOpen
  have e (z) : EqOn (freeze v z) (freeze g z ∘ Y) Ω :=
    fun _ hx => (congrArg (freeze v z) (m.inj.leftInvOn_invFunOn hx)).symm
  let d := Y a - Y b
  let y := fun t : 𝓡 => Y b + t • d
  have hm t (ht : t ∈ I) : y t ∈ Y '' Ω := by
    rw [uIcc_of_le zero_le_one] at ht
    have hb' : Y b ∈ Metric.ball (Y a) r := by rwa [mem_ball, dist_comm, dist_eq_norm]
    exact ball (seg_ball' hb' (mem_ball_self ((norm_nonneg _).trans_lt hs)) ht)
  let F := fun z t => dirDerivWithin (slit ×ˢ (Y '' Ω)) (0, d) g (z, y t)
  refine ⟨F, (reg.cds op.uniqueDiffOn [(0, d)]).ni.comp
    (f := fun p : 𝓡 × 𝓡 => (p.1, y p.2)) (by unfold y; fun_prop)
    (fun _ (hp : _ ∈ slit ×ˢ I) => ⟨hp.1, hm _ hp.2⟩), ?_, ?_⟩
  · intro z hz
    change freeze v z a - freeze v z b = intervalIntegral 0 1 (F z)
    rw [e z ha, e z hb]
    have seg : MapsTo (fun t => (z, Y b) + t • (0, d)) I (slit ×ˢ (Y '' Ω)) :=
      fun t ht => ⟨by simpa, hm _ ht⟩
    simpa [freeze, F, y, d] using (intervalIntegral_dirDerivWithin_segment reg.ni reg.diff seg).symm
  · intro t ht
    obtain ⟨x, hx, he⟩ := hm t ht
    refine ⟨x, hx, fun z hz => ?_⟩
    have nb := op.mem_nhds (x := (z, Y x)) ⟨hz, mem_image_of_mem _ hx⟩
    have pt := reg.regAt nb
    unfold F
    rw [← he, dirDerivWithin_of_mem_nhds nb,
      ← dirDerivWithin_freeze pt, dirDerivWithin_phys d m hx pt.freeze.diff
        (e z), ← jacobianWithin_mulVec, Matrix.mulVec_mulVec]
    rfl

omit [Scale] in
public theorem collar_theory : CollarTheory where
  physical := physical
  keep _ := keep
  cutoff := cutoff
  near {s} {Ω Y f} {r P a b} _ m reg der ha hb ball h := by
    obtain ⟨F, hn, he, g⟩ := pair_rep m reg.liftRight ha hb ball h
    rw [show f a - f b = intervalIntegral 0 1 (F 0) from he zero_mem_slit]
    refine norm_intervalIntegral_le_unit (hn.holdLeft zero_mem_slit) ?_
    intro t ht
    obtain ⟨x, hx, e⟩ := g t ht
    rw [e 0 zero_mem_slit]
    exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_right (der _ hx) (norm_nonneg _))

/-! ## Sector criterion at short distances

Integrate the Jacobian along a physical segment. In integrating a
first-order expansion we do not want to choose the linear coefficient
noncanonically. Instead, use an equivalent choice read off
at any fixed parameter (in the slit, norm one). This preserves
mildness (a Euclidean condition) because the ambiguity is
small in sharp norm compared with the pair separation.
-/

lemma clen_avg_le {d} {f : 𝓡 → AsymptoticVector d} {B : 𝓡}
    (hf : NearlyInternalOn f I) (h : ∀ t ∈ I, clen (f t) ≤ B) :
    clen (intervalIntegral 0 1 f) ≤ B := by
  let x := intervalIntegral 0 1 f
  rcases (clen_nonneg x).eq_or_lt with e | hx
  · exact e.ge.trans ((clen_nonneg _).trans (h _ left_mem_uIcc))
  apply le_of_mul_le_mul_left _ hx
  rw [← sq, sq_clen]
  have he : intervalIntegral 0 1 (fun t => x ⬝ᵥ f t) = x ⬝ᵥ x :=
    intervalIntegral_clm hf (dotBiLinear x)
  rw [← he]
  simpa using intervalIntegral_mono zero_le_one
    ((NearlyInternalOn.const x).dot (hf.mono Icc_subset_uIcc)) (.const (clen x * B))
    (fun _ ht => ((le_abs_self _).trans (abs_dot_le_clen ..)).trans
      (mul_le_mul_of_nonneg_left (h _ (Icc_subset_uIcc ht)) hx.le))

def Soft (p v : AsymptoticVector3) : Prop :=
  ∀ c : ℝ, 1 < c → clen v ≤ fixed c * clen p

lemma Soft.perturb {p v w : AsymptoticVector3} {h : ℝ}
    (hv : Soft p v) (e : ‖w - v‖ ≤ h * ‖p‖) (hh : h < 1) :
    Soft p w := by
  rcases (norm_nonneg p).eq_or_lt with hp | hp
  · have g : w = v := sub_eq_zero.mp (norm_le_zero_iff.mp (by rwa [← hp, mul_zero] at e))
    exact g.symm ▸ hv
  intro c hc
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  have d : clen (w - v) ≤ fixed (c - b) * clen p := by
    have pos := sub_pos.mpr hbc
    refine (col_lt (mul_nonneg (fixed_nonneg_iff.mpr pos.le) (clen_nonneg _)) ?_).le
    rw [norm_mul, norm_fixed pos.ne', one_mul, norm_clen, norm_clen]
    exact e.trans_lt (mul_lt_of_lt_one_left hp hh)
  simpa [fixed_sub, sub_mul] using (clen_add_le (w - v) v).trans (add_le_add d (hv b hb))

def Leaning (p : AsymptoticVector3) (h : ℝ) (f : 𝓡 → AsymptoticVector3) : Prop :=
  ∃ v, Soft p v ∧ Fare (fun z => f z - p - z • v) (h * ‖p‖)

section
variable {p : AsymptoticVector3} {h : ℝ} {f : 𝓡 → AsymptoticVector3}

lemma Leaning.sample (hf : Leaning p h f) (hh : h < 1)
    {τ : 𝓡} (hm : τ ∈ slit) (hn : ‖τ‖ = 1) :
    let w := τ⁻¹ • (f τ - p)
    Soft p w ∧ Fare (fun z => f z - p - z • w) (h * ‖p‖) := by
  intro w
  obtain ⟨v, hv, g⟩ := hf
  have e : ‖w - v‖ ≤ h * ‖p‖ := by
    have ne : τ ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact zero_lt_one)
    rw [← one_mul ‖w - v‖, ← hn, ← norm_smul, smul_sub, smul_inv_smul₀ ne]
    exact g.bound hm
  refine ⟨hv.perturb e hh, (g.sub_same
    ((LineExtensionBound.fare_id.smul (.const _ (w - v))).mono (by rwa [one_mul]))).congr ?_⟩
  intro z _
  beta_reduce
  rw [smul_sub]
  abel

lemma Leaning.keel (hf : Leaning p h f) (hh : h < 1) :
    Keel f := by
  obtain ⟨v, hv, g⟩ := hf
  refine (Keel.affine hv).perturb_rel ?_ hh
  simpa [sub_add_eq_sub_sub]

lemma leaning_avg {F : 𝓡 → 𝓡 → AsymptoticVector3}
    (hn : NearlyInternalOn (uncurry F) (slit ×ˢ I)) (hh : h < 1)
    (hf : ∀ t ∈ I, Leaning p h (fun z => F z t)) :
    Leaning p h (fun z => intervalIntegral 0 1 (F z)) := by
  obtain ⟨τ, tm, tn⟩ : ∃ τ ∈ slit, ‖τ‖ = 1 := by
    refine ⟨fixed (1 / 2 : ℝ), ⟨1 / 2, by norm_num, ?_⟩, norm_fixed (by norm_num)⟩
    rw [abs_of_nonneg (fixed_nonneg_iff.mpr (by norm_num))]
  have one (z) (hz : z ∈ slit) : NearlyInternalOn (F z) I := hn.holdLeft hz
  let w t := τ⁻¹ • (F τ t - p)
  have nw : NearlyInternalOn w I := .smul (.const _) ((one _ tm).sub (.const _))
  refine ⟨intervalIntegral 0 1 w, fun c hc => clen_avg_le nw
    (fun t ht => ((hf t ht).sample hh tm tn).1 c hc), ?_⟩
  have jw : NearlyInternalOn (fun p => w p.2) (slit ×ˢ I) := nw.liftRight
  refine (LineExtensionBound.avg (f := fun z t => F z t - p - z • w t)
    ((hn.sub (.const _)).sub (NearlyInternalOn.id.fst.smul jw))
    (fun t ht => ((hf t ht).sample hh tm tn).2)).congr fun z hz => ?_
  beta_reduce
  rw [intervalIntegral_sub ((one _ hz).sub (.const _)) (.smul (.const _) nw),
    intervalIntegral_sub (one _ hz) (.const _), intervalIntegral_const,
      intervalIntegral_smul nw, sub_zero, one_smul]

end

omit [Scale]
public theorem sector_theory : SectorTheory where
  near {s} {Ω} {Y} {h r a b} rg m hh sector ha hb ball hs := by
    obtain ⟨F, hn, he, g⟩ := pair_rep m rg ha hb ball hs
    let p := Y (0, a) - Y (0, b)
    refine ((leaning_avg (p := p) hn hh ?_).keel hh).congr he
    intro t ht
    obtain ⟨x, hx, hx'⟩ := g t ht
    obtain ⟨M, hm, hf⟩ := sector x hx
    refine ⟨_, fun c hc => hm c hc p, (hf.mulVec (.const _ p)).congr ?_⟩
    intro z hz
    beta_reduce
    rw [hx' z hz, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec]
    rfl
  pair m rg _ hf ha hb ball hs := by
    obtain ⟨F, hn, he, g⟩ := pair_rep m rg ha hb ball hs
    refine (LineExtensionBound.avg hn ?_).congr he
    intro t ht
    obtain ⟨x, hx, hx'⟩ := g t ht
    exact ((hf x hx).mulVec (.const _ _)).congr (fun z => hx' z)
  ray hm hh he := by
    have k := Leaning.keel ⟨_, fun c hc => hm c hc _, he⟩ hh
    exact ⟨k, by rw [inv_pow]; exact k.dot_inv⟩

end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
