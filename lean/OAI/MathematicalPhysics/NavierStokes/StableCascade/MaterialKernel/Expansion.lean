module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.KernelCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.AngularAndRadialCalculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Geometry
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Radial coefficients and the opposite scalar pair (IV, CO.d3, CO.e)

Rescale readings into the radial blowup on rays `(x, r, X)`.
Take derivatives by varying `X`: for derivatives at the source
`x - rX` we vary just `X`; for derivatives at the receiver `x`
include a corresponding translation of `x`.

* For probing we only need the source response. Its normalization
  `imprint` at `r=0` gives one-sided actions on the principal symbol;
  this approximation is sharp (`stable_imprint`).
* For conormal descent (after smoothing), instead of computing many
  singular orders of the full reading at once, we'll compute at each step
  just the order we need, discarding contributions already estimated.
  Here we get the radial expansions: a leading term for each group
  of contributions; and, crucially, the **second** term for a pair
  of opposite scalar operators (`scalar_pulse`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set
open Real (exp)
open Filter
open scoped FastNormed Fast FastCol Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

attribute [local irreducible] K₀ dK₀ Motion.K Motion.dK Motion.B Motion.dB

variable {A : Aperture} {m : Motion} {w : Window A}

variable {x y X : AsymptoticVector3} {r : 𝓡}
variable {j : ℕ}

/-! ## Rescaling derivatives -/

private lemma rescale {f g : AsymptoticVector3 → AsymptoticMatrix3}
    (s : Multi j) {a : AsymptoticVector3} {c k : 𝓡}
    (hf : RegularAt f y) (hy : a + c • X = y)
    (he : ∀ᶠ u in 𝓝 X, g u = k • f (a + c • u)) :
    k • c ^ j • md s f y = md s g X := by
  subst y
  have hd : RegularAt (fun u => f (a + c • u)) X :=
    hf.comp (f := fun u => a + c • u) ((RegularAt.const a).add ((RegularAt.const c).smul .id))
  rw [md_congr he, md_smul hd, md_affine a c hf]

namespace Motion
variable (m : Motion)

/-- Desingularized kernel (time-integrated), allowing
translation of the receiver. We use `c=0` for source-side
derivatives and `c=1` for receiver-side derivatives. -/
private def shift (W : 𝓡 → AsymptoticMatrix3) (x X : AsymptoticVector3)
    (c r : 𝓡) (u : AsymptoticVector3) : AsymptoticMatrix3 :=
  m.spread W (x + r • c • (u - X)) r u

private lemma shift_fixed (W x X r) :
    m.shift W x X 0 r = m.spread W x r := by funext; simp [shift]

private lemma shift_zero_radius (W x X c) :
    m.shift W x X c 0 = m.spread W x 0 := by funext; simp [shift]

/-- Normalized source response, acting from the back. -/
private def imprint (x : AsymptoticVector3) (r : 𝓡)
    (X : AsymptoticVector3) (b : COp j) : AsymptoticMatrix3 :=
  ∑ s, md s (m.spread 1 x r) X * (b s)ᵀ

end Motion

namespace Controls
variable (H : Controls A m)
include H

private lemma source_rescale (hr : 0 < r) (h : (x, r, X) ∈ A.rays) (s : Multi j) :
    r ^ 3 • (-r) ^ j • md s (m.merge 1 x) (x - r • X) =
      md s (m.spread 1 x r) X := by
  have hp := Aperture.ray_pairs h hr.ne'
  refine rescale s ((H.merged.right x).atPoint hp)
    (a := x) (by rw [neg_smul, sub_eq_add_neg]) ?_
  filter_upwards [A.isOpen_angles.mem_nhds h.2.2] with u hu
  rw [H.spread_pos (x := x) (X := u) Timed.one.reg hr ⟨h.1, h.2.1, hu⟩, neg_smul, sub_eq_add_neg]

private lemma receiver_rescale (hr : 0 < r) (h : (x, r, X) ∈ A.rays) (s : Multi j)
    {W} (hw : RegularOn W m.I) :
    r ^ (3 + j) • md s (fun z => m.merge W z (x - r • X)) x =
      md s (m.shift W x X 1 r) X := by
  have hp := Aperture.ray_pairs h hr.ne'
  rw [pow_add, mul_smul]
  refine rescale s (((H.merge hw).left _).atPoint hp) (sub_add_cancel ..) ?_
  have hc : Tendsto (fun u => x - r • X + r • u) (𝓝 X) (𝓝 x) := by
    have ht : Continuous (fun u => x - r • X + r • u) :=
      continuous_const.add (continuous_id.const_smul r)
    simpa only [sub_add_cancel] using ht.tendsto X
  have hx : ∀ᶠ u in 𝓝 X, x - r • X + r • u ∈ A.domain :=
    hc.eventually (A.isOpen_domain.eventually_mem h.1)
  filter_upwards [hx, A.isOpen_angles.eventually_mem h.2.2] with u hu hu'
  have h' : (x - r • X + r • u, r, u) ∈ A.rays :=
    mk_mem_prod hu (mk_mem_prod h.2.1 hu')
  rw [Motion.shift, one_smul, smul_sub, ← add_sub_assoc, ← sub_add_eq_add_sub,
    H.spread_pos hw hr h', add_sub_cancel_right]

private lemma back_rescale (hr : 0 < r) (h : (x, r, X) ∈ A.rays) (b : COp j) :
    r ^ 3 • (-r) ^ j • m.back x (x - r • X) b = m.imprint x r X b := by
  simp only [Motion.imprint, ← H.source_rescale hr h, Motion.back_apply, Finset.smul_sum,
    smul_mul_assoc]

private lemma imprint_zero (hx : x ∈ A.domain) (hX : X ∈ A.angles) (b : COp j) :
    m.imprint x 0 X b = (b.actMat (m.principal x) X)ᵀ := by
  rw [Motion.imprint, funext (H.spread_principal hx)]
  simp only [Op.actMat, Matrix.transpose_sum, Matrix.transpose_mul, H.principal_trans_md hx hX]

end Controls

/-! ## Sharp imprint bounds

Uniform discs in small directions; in particular these give
a stability bound for the probe argument.
-/

namespace Aperture

/-- Allowable directions varying a ray triple. -/
private def slides (A : Aperture) : Set (AsymptoticVector3 × 𝓡 × AsymptoticVector3) :=
  {v | ‖v.1‖ ≤ exp (-A.q - A.β) ∧ ‖v.2.1‖ ≤ exp (-A.q - A.β) ∧ ‖v.2.2‖ ≤ exp (-A.β)}

private lemma slides_subset (A : Aperture) : A.slides ⊆ A.spreadDirs :=
  fun v hv =>
    ⟨⟨hv.1.trans (by trop [A.budget]), (norm_le_pi_norm _ _).trans (by trop [hv.1, A.budget])⟩,
      hv.2.1.trans (by trop [A.budget]), hv.2.2.trans (by trop [A.budget]),
      (norm_le_pi_norm _ _).trans (by trop [hv.2.2, A.budget])⟩

private lemma slide {p v} (hp : p ∈ A.rays) (hv : v ∈ A.slides) (t : 𝓡) (ht : ‖t‖ < 1) :
    p + t • v ∈ A.rays := by
  refine ⟨add_mem_box hp.1 (smul_mem_box
    ⟨hv.1.trans (by trop [A.budget]), (norm_le_pi_norm _ _).trans hv.1⟩ ht.le), ?_, ?_, ?_⟩
  · have h : ‖p.2.1‖ ≤ _ := hp.2.1
    change ‖p.2.1 + t • v.2.1‖ ≤ _
    trop [h, ht, hv.2.1]
  · change ‖p.2.2 + t • v.2.2‖ ≤ _
    trop [hp.2.2.1, ht, hv.2.2, A.budget]
  · change ‖p.2.2 1 + t • v.2.2 1‖ = _
    trop [hp.2.2.2, ht, (norm_le_pi_norm _ 1).trans hv.2.2, A.budget]

end Aperture

namespace Controls
variable (H : Controls A m)
include H

private lemma disc_imprint (hj : j ≤ 3) {p v} (hp : p ∈ A.rays) (hv : v ∈ A.slides)
    {b : 𝓡 → COp j} {L} (hb : BDisc b L) :
    BDisc (fun t : 𝓡 => let z := p + t • v; m.imprint z.1 z.2.1 z.2.2 (b t)) (exp (400 * A.α) * L) :=
  .sum (mul_nonneg (Real.exp_nonneg _) hb.nonneg) fun s _ =>
    disc_mm ((Drift.line p v).disc A.isOpen_rays (H.reg_md_spread s) (Aperture.slide hp hv)
      (fun t ht => H.jet_md_spread hj (Aperture.slide hp hv t ht) s)
      (A.slides_subset hv)) (disc_trans (hb.apply s))

/-- The normalized source response approximates a principal response,
allowing even small shifts in base point and angle. -/
lemma stable_imprint (hj : j ≤ 3) {z U : AsymptoticVector3}
    (hz : z ∈ A.domain) (hX : X ∈ A.angles)
    (hr : 0 < r)
    (hx : ‖x - z‖ ≤ exp (-A.q - 3 * A.β))
    (hb : ‖r‖ ≤ exp (-A.q - 3 * A.β))
    (hu : ‖U - X‖ ≤ exp (-3 * A.β))
    (b : COp j) :
    ‖r ^ 3 • (-r) ^ j • m.back x (x - r • U) b - (b.actMat (m.principal z) X)ᵀ‖ ≤
      exp (-A.β) * ‖b‖ := by
  have hp : (z, (0 : 𝓡), X) ∈ A.rays := ⟨hz, zero_mem_disk, hX⟩
  have hv : cpowN (2 * A.β) • ((x, r, U) - (z, 0, X)) ∈ A.slides :=
    ⟨show ‖cpowN _ • (x - z)‖ ≤ _ by trop [hx],
      show ‖cpowN _ • (r - 0)‖ ≤ _ by trop [hb],
      show ‖cpowN _ • (U - X)‖ ≤ _ by trop [hu]⟩
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  have ht : ‖(cpowN (2 * A.β))⁻¹‖ < 1 := by trop [A.budget]
  have h := (H.disc_imprint hj hp hv (.const b)).norm_sub_le ht (by simp : ‖(0 : 𝓡)‖ < 1)
  have hg := Aperture.slide hp hv _ ht
  rw [inv_smul_smul₀ (cpowN_pos _).ne', add_sub_cancel] at hg h
  rw [zero_smul, add_zero, sub_zero] at h
  rw [H.back_rescale hr hg, ← H.imprint_zero hz hX]
  trop [h, A.budget]

end Controls

/-! ## Expansions at testing rays -/

variable {u : AsymptoticVector3} {c : 𝓡} {L : ℝ}

/-- Source sign for order `j`. -/
def sign (j : ℕ) : 𝓡 := (-1) ^ j

lemma norm_sign (j : ℕ) : ‖sign j‖ = 1 := by rw [sign, norm_pow, norm_neg, norm_one, one_pow]

lemma sign_sq (j : ℕ) : sign j * sign j = 1 := by
  rw [sign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

private lemma src_scale (j : ℕ) (r : 𝓡) (z : AsymptoticMatrix3) :
    r ^ (3 + j) • sign j • z = r ^ 3 • (-r) ^ j • z := by
  rw [sign, pow_add, neg_pow' r, mul_smul, mul_smul]

/-- Back action with the source sign. -/
def Motion.rear (m : Motion) (x y : AsymptoticVector3) : COp j →ₗ[𝓡] AsymptoticMatrix3 :=
  sign j • m.back x y

lemma Motion.rear_apply (y) (b : COp j) :
    m.rear x y b = sign j • m.back x y b := rfl

/-- Testing point in the window and admissible angular direction,
for radial expansions along `x - rX`. -/
structure Beam (w : Window A) (x X : AsymptoticVector3) : Prop where
  origin : x ∈ w.test
  angle : X ∈ A.cone

namespace Beam

variable (h : Beam w x X)
include h

lemma here : x ∈ A.domain := w.near_domain (w.test_near h.origin)
private lemma angle' : X ∈ A.angles := A.cone_angles h.angle

private lemma ray (hr : w.Sample x r) : (x, r, X) ∈ A.rays :=
  ⟨h.here, hr.depth.trans_le (by trop [w.scale, A.budget]), h.angle'⟩

private lemma pairs (hr : w.Sample x r) : (x, x - r • X) ∈ A.pairs :=
  Aperture.ray_pairs (h.ray hr) hr.pos.ne'

/-! ## Radial regularity

For the translated kernel we need analyticity in radius after
taking angular derivatives. This follows from radial analyticity
at every fixed angle and regularity, via closure under pointwise limits.
-/

omit h
private def R (w : Window A) := cpowN (w.s + A.ω)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

private lemma to_radial [IsUltrametricDist E] {f : 𝓡 → E} (hf : Disc (fun t => f (t * R w))) :
    w.Radial f := by
  have hr : ‖cpowN w.s / R w‖ < 1 := by unfold R; trop [A.budget]
  refine (hf _ hr).congr fun t _ => ?_
  dsimp only [R]
  rw [mul_right_comm, div_mul_cancel₀ _ (cpowN_pos _).ne']

include h

private lemma start (hu : u ∈ A.angles) :
    (x, (0 : 𝓡), u) ∈ A.rays :=
  ⟨h.here, zero_mem_disk, hu⟩

private lemma step (hu : u ∈ A.angles) (hc : ‖c‖ ≤ 1) :
    (R w • c • (u - X), R w, (0 : AsymptoticVector3)) ∈ A.slides :=
  ⟨show ‖R w • c • (u - X)‖ ≤ _ by unfold R; trop [hc, hu.1, h.angle.1, w.scale, A.budget],
    show ‖R w‖ ≤ _ by unfold R; trop [w.scale, A.budget],
    show ‖(0 : AsymptoticVector3)‖ ≤ _ by trop⟩

private lemma straight :
    ((0 : AsymptoticVector3), R w, (0 : AsymptoticVector3)) ∈ A.slides := by
  simpa using h.step h.angle' (c := 1) (by simp)

private lemma along {b : AsymptoticVector3 → E} [IsUltrametricDist E] (hb : w.Local b L) :
    BDisc (fun t => b (x - (t * R w) • X)) L := by
  have hs : ‖-(R w • X)‖ ≤ exp (w.s + A.β) := by
    unfold R
    trop [h.angle.1, A.budget]
  simpa only [mul_smul, sub_eq_add_neg, smul_neg] using hb (w.test_patch h.origin) hs

variable (H : Controls A m) {W : 𝓡 → AsymptoticMatrix3}
include H

private lemma radial_shift (hw : Timed m W L) (hc : ‖c‖ ≤ 1) (s : Multi j) :
    w.Radial (fun r => md s (m.shift W x X c r) X) := by
  have path (u : AsymptoticVector3) :
      Drift (fun t => (x + (t * R w) • c • (u - X), t * R w, u)) (R w • c • (u - X), R w, 0) :=
    ⟨(x, 0, u), funext (fun t => by simp [mul_smul])⟩
  have geom {u} (hu : u ∈ A.angles) (t : 𝓡) (ht : ‖t‖ < 1) :
      (x + (t * R w) • c • (u - X), t * R w, u) ∈ A.rays := by
    simpa [mul_smul] using Aperture.slide (h.start hu) (h.step hu hc) t ht
  have hd (u) (hu : u ∈ A.angles) : Disc (fun t => m.shift W x X c (t * R w) u) :=
    ((path u).disc A.isOpen_rays (H.spread hw.reg).reg (geom hu)
      (fun t ht => H.jet_spread hw (geom hu t ht)) (A.slides_subset (h.step hu hc))).disc
  have hg t (ht : ‖t‖ < 1) : RegularOn (m.shift W x X c (t * R w)) A.angles :=
    (H.spread hw.reg).reg.comp
      (f := fun u => (x + (t * R w) • c • (u - X), t * R w, u))
      (.prod (.add (.const _) (.smul (.const _) (.smul (.const _) (.sub .id (.const X)))))
        (.prod (.const _) .id)) (fun _ hu => geom hu t ht)
  exact to_radial (Disc.cds_univ A.isOpen_angles hg hd (s.val.toList.map asymptoticUnitVec) h.angle')

/-! ## Leading terms -/

lemma lead_front {q : 𝓡 → COp j} (hq : Timed m q L) :
    w.Leading x j (fun r => m.front x (x - r • X) q) (m.glyph x X q) := by
  refine ⟨fun r => ∑ s : Multi j, md s (m.shift (fun t => q t s) x X 1 r) X, ?_, ?_, ?_⟩
  · exact IsTate.sum (fun s _ => h.radial_shift H (hq.entryOp s) (by simp) s)
  · simp only [Motion.shift_zero_radius, Motion.glyph]
  · intro r hr
    dsimp only
    rw [Motion.front, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ =>
      H.receiver_rescale hr.pos (h.ray hr) s (hq.entryOp s).reg

lemma lead_rear {b : AsymptoticVector3 → COp j} (hj : j ≤ 3) (hb : w.Local b L) :
    w.Leading x j (fun r => m.rear x (x - r • X) (b (x - r • X)))
      ((b x).actMat (m.principal x) X)ᵀ := by
  refine ⟨fun r => m.imprint x r X (b (x - r • X)), ?_, ?_, ?_⟩
  · exact to_radial (by
      simpa using (H.disc_imprint hj (h.start h.angle') h.straight (h.along hb)).disc)
  · simp only [zero_smul, sub_zero, H.imprint_zero h.here h.angle']
  · intro r hr
    dsimp only
    rw [Motion.rear_apply, src_scale, H.back_rescale hr.pos (h.ray hr)]

lemma lead_change : w.Leading x 0 (fun r => m.changeK x (x - r • X)) (m.echo x X) := by
  refine ⟨fun r => m.changeB x r X, ?_, rfl,
    fun _ hr => (H.changeB_pos hr.pos (h.ray hr)).symm⟩
  have hp := h.start h.angle'
  have hg := Aperture.slide hp h.straight
  exact to_radial (by
    simpa using ((Drift.line _ _).disc A.isOpen_rays H.changeB.reg hg
      (fun t ht => H.jet_changeB (hg t ht)) (A.slides_subset h.straight)).disc)

end Beam

/-! ## The scalar pair's subleading coefficient

With an opposite pair of scalar operators, projections can be
removed thanks to solenoidality. Take one scalar symbol entry
(order `j`, multiindex `s`). The rescaled difference is

* scalar entry at `x` times angular derivative of `shift` (`c=1`),
* minus scalar entry at `x-rX` times angular derivative of `shift` (`c=0`).

To first order in `r`, the two kernels (before angular differentiation in `u`)
differ just by a base derivative of the principal kernel (see `slip`).
We can commute the angular derivatives with taking that radial derivative.
Together with the derivative of the source scalar, this gives our
correction term.

For extrapolation by `Pulse`, we needn't reason asymptotically: the
rescaled difference has an analytic extension through radius zero.
-/

namespace Motion
variable (m : Motion)

def slip (x X u : AsymptoticVector3) : AsymptoticMatrix3 :=
  dirDerivWithin univ (u - X) (m.principal · u) x

/-- Subleading conormal contribution of an opposite scalar pair. -/
def correction (x : AsymptoticVector3) (p : AsymptoticVector3 → CScalar j)
    (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  Scalar.act (dirDerivWithin univ X p x) (m.principal x) X +
    (p x).act (m.slip x X) X

end Motion

namespace Beam
variable (h : Beam w x X) (H : Controls A m)
include h H

/-- Radial derivative of shifted minus fixed-base kernel. -/
private lemma slip (hu : u ∈ A.angles) :
    dirDerivWithin univ 1 (fun r => m.shift 1 x X 1 r u) 0 -
    dirDerivWithin univ 1 (fun r => m.shift 1 x X 0 r u) 0 =
      m.slip x X u := by
  let f := fun z : AsymptoticVector3 × 𝓡 × AsymptoticVector3 => m.spread 1 z.1 z.2.1 z.2.2
  have hf : RegularAt f (x, 0, u) := (H.spread Timed.one.reg).atPoint (h.start hu)
  have hd (c : 𝓡) :
      dirDerivWithin univ 1 (fun r => m.shift 1 x X c r u) 0 =
        dirDerivWithin univ (c • (u - X), 1, 0) f (x, 0, u) :=
    dirDerivWithin_of_hasDerivAt
      (by simpa using! hasDerivAt_dirDerivWithin_line hf.diff (c • (u - X), 1, 0))
  have he : dirDerivWithin univ (u - X) (fun z => f (z, 0, u)) x = m.slip x X u :=
    dirDerivWithin_congr_near ((eventually_mem_set.mpr (A.isOpen_domain.mem_nhds h.here)).mono
      fun z hz => H.spread_principal hz u) _
  rw [hd, hd, ← he, hf.dirDerivWithin_left, sub_eq_iff_eq_add, ← dirDerivWithin_add_dir]
  simp

/-- The same relation for angular derivatives. -/
private lemma slip_md (s : Multi j) :
    dirDerivWithin univ 1 (fun r => md s (m.shift 1 x X 1 r) X) 0 -
    dirDerivWithin univ 1 (fun r => md s (m.shift 1 x X 0 r) X) 0 =
      md s (m.slip x X) X := by
  have hs (c : 𝓡) :
      RegularAt (fun p => m.shift 1 x X c p.1 p.2) (0, X) := by
    let g := fun p : 𝓡 × AsymptoticVector3 => (x + p.1 • c • (p.2 - X), p.1, p.2)
    have hg : RegularAt g (0, X) :=
      .prod ((RegularAt.const _).add (.smul RegularAt.id.fst (.smul (.const c)
        (.sub RegularAt.id.snd (.const X))))) .id
    refine ((H.spread Timed.one.reg).atPoint (x := g (0, X)) ?_).comp hg
    simpa [g] using h.start h.angle'
  have hd (c : 𝓡) :
      RegularAt (fun u => dirDerivWithin univ 1 (fun r => m.shift 1 x X c r u) 0) X :=
    ((hs c).reg_cds_left [1]).comp (f := fun u => (0, u)) (.prod (.const _) .id)
  refine (congrArg₂ (· - ·) (dirDerivWithin_slice_md (hs 1) 1 s)
    (dirDerivWithin_slice_md (hs 0) 1 s)).trans ?_
  refine ((md_sub (hd 1) (hd 0) s).symm.trans ?_)
  exact md_congr ((eventually_mem_set.mpr (A.isOpen_angles.mem_nhds h.angle')).mono
    fun _ hu => h.slip H hu) s

variable {p : AsymptoticVector3 → CScalar j}

/-- Subleading term before summing over the scalar symbol. -/
private lemma correction_term (hp : w.Local p L) (s : Multi j) :
    HasDerivAt
      (fun r =>
        p x s • md s (m.shift 1 x X 1 r) X -
        p (x - r • X) s • md s (m.shift 1 x X 0 r) X)
      (dirDerivWithin univ X p x s • md s (m.principal x) X + p x s • md s (m.slip x X) X)
      0 := by
  have dh : HasDerivAt (fun r : 𝓡 => p (x - r • X)) (-(dirDerivWithin univ X p x)) 0 := by
    simpa only [smul_neg, ← sub_eq_add_neg, dirDerivWithin_neg_dir] using
      hasDerivAt_dirDerivWithin_line (hp.differentiableAt w.region (w.test_patch h.origin)) (-X)
  have dhs : HasDerivAt (fun r : 𝓡 => p (x - r • X) s) (-(dirDerivWithin univ X p x s)) 0 :=
    hasDerivAt_pi.mp dh s
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  have ds {c} (hc : ‖c‖ ≤ 1) := hasDerivAt_dirDerivWithin (h.radial_shift H .one hc s).diff
  refine (((ds (c := 1) (by simp)).const_smul (p x s)).sub
    (dhs.smul (ds (c := 0) (by simp)))).congr_deriv ?_
  simp only [zero_smul, sub_zero, Motion.shift_zero_radius, neg_smul]
  rw [← h.slip_md H, smul_sub]
  rw [funext (H.spread_principal h.here)]
  rw [← sub_sub, sub_neg_eq_add]
  exact add_comm ..

/-- Contribution of opposite scalar operators of order `j`,
at conormal order `j-1`. -/
lemma scalar_pulse (hp : w.Local p L) {δ : ℝ} (hd : 0 ≤ δ) :
    w.Pulse x j δ (fun r =>
      m.front x (x - r • X) (fun _ => (p x).proj) -
      m.rear x (x - r • X) (p (x - r • X)).proj)
      (m.correction x p X) := by
  refine ⟨fun r => ∑ s : Multi j,
    (p x s • md s (m.shift 1 x X 1 r) X -
      p (x - r • X) s • md s (m.shift 1 x X 0 r) X), ?_, ?_, ?_⟩
  · refine IsTate.sum (fun s _ => ?_)
    have hy : w.Radial (fun r => p (x - r • X) s) := to_radial ((h.along hp).apply s).disc
    exact (IsTate.smul (.const (p x s)) (h.radial_shift H .one (c := 1) (by simp) s)).sub
      (IsTate.smul hy (h.radial_shift H .one (c := 0) (by simp) s))
  · rw [Motion.correction, Scalar.act, Scalar.act, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (fun s _ => h.correction_term H hp s)
  intro r hr
  dsimp only
  refine le_trans (norm_le_zero_iff.mpr (sub_eq_zero.mpr ?_)) hd
  rw [H.front_scalar (h.pairs hr), Motion.rear_apply, H.back_scalar (h.pairs hr),
    Scalar.act, Scalar.act, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Motion.shift_fixed, smul_sub, src_scale,
    smul_comm _ (p x s), H.receiver_rescale hr.pos (h.ray hr) s Timed.one.reg,
    smul_comm ((-r) ^ j), smul_comm (r ^ 3), H.source_rescale hr.pos (h.ray hr)]

end Beam

/-! ## Writing the correction in symbol form -/

private lemma scalar_fd (p : AsymptoticVector3 → CScalar j) :
    Scalar.act (dirDerivWithin univ X p x) (m.principal x) X =
      ∑ i, X i • Scalar.act (fderiv 𝓡 p x (asymptoticUnitVec i)) (m.principal x) X := by
  have h : dirDerivWithin univ X p x = ∑ i, X i • fderiv 𝓡 p x (asymptoticUnitVec i) := by
    simpa only [dirDerivWithin_univ] using dirDerivWithin_eq_sum_asymptoticUnitVec univ X p x
  simp only [h, Scalar.act, Finset.sum_apply, Finset.sum_smul, Pi.smul_apply, smul_eq_mul,
    mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Only scalar derivative at order −1. -/
lemma Motion.correction_zero (p : AsymptoticVector3 → CScalar 0) :
    m.correction x p X =
      (X ⬝ᵥ (fun i => fderiv 𝓡 p x (asymptoticUnitVec i) Sym.nil)) • m.principal x X := by
  have he (b : CScalar 0) (g : AsymptoticVector3 → AsymptoticMatrix3) :
    b.act g X = b Sym.nil • g X := by
    rw [Scalar.act, Fintype.sum_subsingleton _ Sym.nil, md_nil]
  rw [correction, scalar_fd]
  simp only [he, dotProduct, Finset.sum_smul, mul_smul,
    slip, sub_self, dirDerivWithin_zero_dir, smul_zero, add_zero]

/-- Coordinate-commutation in the scalar operator produces a derivative of symbol. -/
lemma Controls.correction_succ (H : Controls A m)
    (hx : x ∈ A.domain) (hX : X ∈ A.angles) (p : AsymptoticVector3 → CScalar (j + 1)) :
    m.correction x p X =
      (∑ i, X i • Scalar.act (fderiv 𝓡 p x (asymptoticUnitVec i)) (m.principal x) X) +
      ∑ i, Scalar.act (pdiff i (p x))
        (fun u => dirDerivWithin univ (asymptoticUnitVec i) (m.principal · u) x) X := by
  let g i (u : AsymptoticVector3) := dirDerivWithin univ (asymptoticUnitVec i) (m.principal · u) x
  let f i (u : AsymptoticVector3) := u i • g i u - X i • g i u
  have hg i : RegularAt (g i) X :=
    ((H.reg_base i).regAt ((A.isOpen_domain.prod A.isOpen_angles).mem_nhds
      (x := (x, X)) ⟨hx, hX⟩)).comp (f := fun u => (x, u)) (.prod (.const _) .id)
  have ha i := (RegularAt.id.apply i).smul (hg i)
  have hb i := (RegularAt.const (X i)).smul (hg i)
  have hf i : RegularAt (f i) X := (ha i).sub (hb i)
  have he : m.slip x X = fun u => ∑ i, f i u := by
    funext u
    rw [Motion.slip, dirDerivWithin_eq_sum_asymptoticUnitVec]
    simp only [f, g, Pi.sub_apply, sub_smul]
  rw [Motion.correction, scalar_fd, he, add_right_inj]
  calc
    _ = ∑ i, (p x).act (f i) X := by
      simp only [Scalar.act, md_sum (fun i _ => hf i), Finset.smul_sum]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun i _ => by
      calc
        _ = (p x).act (fun u => u i • g i u) X - X i • (p x).act (g i) X := by
          simp only [f, Scalar.act, md_sub (ha i) (hb i), md_smul (hg i),
            Finset.smul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ => by rw [smul_sub, smul_comm _ (X i)]
        _ = _ := by rw [Scalar.act_coord _ (hg i), add_sub_cancel_left]

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
