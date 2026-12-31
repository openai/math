module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Basics
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcVariation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Haul
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Relative movement through position or time

* Relative cost of comparing frames — also varying one frame analytically
  on the small slit for motion fares. Using the **same** estimate to
  compare both frame columns and dual columns. Shapes also close.
* Along time arcs: stroke impulses give this control slot by slot.
* On the short path: applying pairwise comparisons to the eligibility
  test for the brush.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set Matrix GramTriple Loom MovingDomain
open Real (exp)
open scoped FastCol Matrix.Norms.Elementwise Estimates Rules

set_option autoImplicit false
variable [Scale]

/-!
## Relative costs

* Firm: a pair of frames differing relatively by at most δ.
* Wander: allow the perturbed frame to vary, controlling this
  relative change in the stronger sense of motion fare.

Both with δ ≤ 1. Can promote the former to a constant arc
and use the same price results. We allow nonconstant arcs only
for δ strictly below one, ensuring good complex denominators.
-/

section Relative

variable {F G H : AsymptoticMatrix3} {δ : ℝ}

/-- Relative error ≤ δ ≤ 1. Even at δ = 1 the change preserves norm, for the
frame applied to any vector or for the inverse transpose (`column`, `co`). -/
structure Firm (F G : AsymptoticMatrix3) (δ : ℝ) : Prop where
  f : F.det = 1
  g : G.det = 1
  small : δ ≤ 1
  fee : ‖G * F⁻¹ - 1‖ ≤ δ

lemma rel_mul (hf : F.det = 1) : G * F⁻¹ * F = G :=
  nonsing_inv_mul_cancel_right _ _ (du hf)

lemma co_rel (hf : F.det = 1) (k) :
    G⁻¹ᵀ *ᵥ k = (G * F⁻¹)⁻¹ᵀ *ᵥ (F⁻¹ᵀ *ᵥ k) := by
  rw [mulVec_mulVec, ← transpose_mul, ← Matrix.mul_inv_rev, rel_mul hf]

namespace Firm

lemma of_near (hf : F.det = 1) (hg : G.det = 1) (h : ‖G * F⁻¹‖ ≤ 1) : Firm F G 1 :=
  ⟨hf, hg, le_rfl, by trop [h]⟩

lemma refl (hf : F.det = 1) (hδ : δ ∈ Icc 0 1) : Firm F F δ :=
  ⟨hf, hf, hδ.2, by rw [mi hf, sub_self, norm_zero]; exact hδ.1⟩

variable (h : Firm F G δ)
include h

lemma near : ‖G * F⁻¹‖ ≤ 1 := by trop [h.small, h.fee]

lemma det : (G * F⁻¹).det = 1 := by rw [det_mul, h.g, idet h.f, mul_one]

lemma inv : ‖(G * F⁻¹)⁻¹‖ ≤ 1 := by trop [unimod h.det, h.near]

lemma mono {δ'} (le : δ ≤ δ') (le' : δ' ≤ 1) : Firm F G δ' :=
  ⟨h.f, h.g, le', h.fee.trans le⟩

lemma trans (h' : Firm G H δ) : Firm F H δ := by
  refine ⟨h.f, h'.g, h.small, ?_⟩
  rw [← sub_add_sub_cancel _ (G * F⁻¹), ← rel_mul (G := H) h.g, Matrix.mul_assoc,
    ← sub_one_mul]
  trop [h.fee, h'.fee, h.small]

lemma symm : Firm G F δ := by
  refine ⟨h.g, h.f, h.small, ?_⟩
  have e : F * G⁻¹ = (G * F⁻¹)⁻¹ := by
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (du h.f)]
  rw [e, norm_sub_rev, ← im h.det, ← mul_sub_one]
  trop [h.inv, h.fee]

private lemma column_le (x) : ‖G *ᵥ x‖ ≤ ‖F *ᵥ x‖ := by
  rw [← rel_mul (G := G) h.f, ← mulVec_mulVec]
  trop [h.fee, h.small]

private lemma co_le (k) : ‖G⁻¹ᵀ *ᵥ k‖ ≤ ‖F⁻¹ᵀ *ᵥ k‖ := by
  rw [co_rel h.f]; trop [h.inv]

lemma column (x) : ‖G *ᵥ x‖ = ‖F *ᵥ x‖ :=
  (h.column_le x).antisymm (h.symm.column_le x)

lemma co (k) : ‖G⁻¹ᵀ *ᵥ k‖ = ‖F⁻¹ᵀ *ᵥ k‖ :=
  (h.co_le k).antisymm (h.symm.co_le k)

lemma D (R : GramTriple) : ‖(figure R G).D‖ = ‖(figure R F).D‖ := by
  rw [figure, figure, Rules.normD, Rules.normD, push_d, push_d, h.column]

end Firm

/-- Arc version of `Firm`, pricing also motion by a fare; only
constant arcs at δ = 1. -/
structure Wander (F : AsymptoticMatrix3) (G : Path) (δ : ℝ) : Prop where
  f : F.det = 1
  g : ∀ z ∈ slit, (G z).det = 1
  small : δ ≤ 1
  fare : Fare (fun z => G z * F⁻¹ - 1) δ
  constant : δ = 1 → ∀ z ∈ slit, G z = G 0

lemma Firm.wander (h : Firm F G δ) : Wander F (fun _ => G) δ :=
  ⟨h.f, fun _ _ => h.g, h.small, (LineExtensionBound.const _ _).mono h.fee, fun _ _ _ => rfl⟩

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Norm preserved; relative error costs at most δ (by fare).
At δ = 1 only constant arcs; thus for a vector the arc has a `Keel`.
Unlike `AsymptoticField.MovingDomain.TwinExact`, can price against a reference other than `f 0`. -/
structure Steady (δ : ℝ) (x : Y) (f : 𝓡 → Y) : Prop where
  nonneg : 0 ≤ δ
  small : δ ≤ 1
  norm : ∀ z ∈ slit, ‖f z‖ = ‖x‖
  fare : Fare (fun z => f z - x) (δ * ‖x‖)
  constant : δ = 1 → ∀ z ∈ slit, f z = f 0

namespace Steady

lemma bound [ModelVectorSpace Y Y₀] {x : Y} {f} (h : Steady δ x f) : Fare f ‖x‖ :=
  (h.fare.carry (LineExtensionBound.const _ x)).mono (by trop [h.small])

lemma congr {x : Y} {f g} (h : Steady δ x f) (e : EqOn g f slit) : Steady δ x g :=
  ⟨h.nonneg, h.small, fun _ hz => e hz ▸ h.norm _ hz,
    h.fare.congr fun _ hz => congrArg (· - x) (e hz),
    fun l _ hz => (e hz).trans ((h.constant l _ hz).trans (e zero_mem_slit).symm)⟩

lemma mul {x y : 𝓡} {f g} (h : Steady δ x f) (i : Steady δ y g) :
    Steady δ (x * y) (fun z => f z * g z) where
  nonneg := h.nonneg
  small := h.small
  norm _ hz := by rw [norm_mul, h.norm _ hz, i.norm _ hz, norm_mul]
  constant l _ hz := by rw [h.constant l _ hz, i.constant l _ hz]
  fare := (((h.bound.mul i.fare).add (h.fare.mul (LineExtensionBound.const _ y))).congr
    (fun _ _ => by rw [mul_sub, sub_mul, sub_add_sub_cancel])).mono (by trop [h.nonneg])

variable {x y : AsymptoticVector3} {f g : 𝓡 → AsymptoticVector3}

lemma dot (h : Steady δ x f) (i : Steady δ y g) :
    Fare (fun z => f z ⬝ᵥ g z - x ⬝ᵥ y) (δ * ‖x‖ * ‖y‖) := by
  refine (((h.bound.dot i.fare).add (h.fare.dot (LineExtensionBound.const _ y))).mono
    (by trop [h.nonneg])).congr fun z _ => ?_
  dsimp only
  rw [dotProduct_sub, sub_dotProduct, sub_add_sub_cancel]

lemma nz (h : Steady δ x f) (hx : x ≠ 0) (z) (hz : z ∈ slit) : f z ≠ 0 :=
  norm_pos_iff.mp ((h.norm _ hz).symm ▸ norm_pos_iff.mpr hx)

lemma keel (h : Steady δ x f) : Keel f := by
  rcases h.small.eq_or_lt with eq | lt
  · exact (Keel.const (f 0)).congr fun _ => h.constant eq _
  exact (Keel.const x).perturb_rel h.fare lt

lemma inv_dot (h : Steady δ x f) (hx : x ≠ 0) :
    Steady δ (x ⬝ᵥ x)⁻¹ (fun z => (f z ⬝ᵥ f z)⁻¹) where
  nonneg := h.nonneg
  small := h.small
  norm _ hz := by
    rw [norm_inv, norm_inv, norm_dotProduct_self, norm_dotProduct_self, h.norm _ hz]
  constant l _ hz := by rw [h.constant l _ hz]
  fare := by
    have q := h.keel.dot_inv
    rw [h.norm _ zero_mem_slit] at q
    exact (q.fare_inv_sub (fun z hz => (asymptoticVector_dot_self_pos (h.nz hx z hz)).ne')
      (asymptoticVector_dot_self_pos hx).ne' (h.dot h)).mono (by trop [h.nonneg])

lemma length (h : Steady δ x f) (hx : x ≠ 0) :
    Steady δ (clen x) (fun z => clen (f z)) where
  nonneg := h.nonneg
  small := h.small
  norm _ hz := by rw [norm_clen, norm_clen, h.norm _ hz]
  constant l _ hz := by rw [h.constant l _ hz]
  fare := by
    rw [norm_clen]
    exact h.keel.clen_sub (h.nz hx 0 zero_mem_slit) h.fare

end Steady

namespace Wander
variable {G : Path} (h : Wander F G δ)
include h

-- From fare to each individual comparison on the slit.
lemma firm (z) (hz : z ∈ slit) : Firm F (G z) δ :=
  ⟨h.f, h.g z hz, h.small, h.fare.bound hz⟩

-- Relative matrix and its inverse both under control in the same fare.
lemma bound : Fare (fun z => G z * F⁻¹) 1 :=
  (h.fare.carry (LineExtensionBound.const _ 1)).mono (by trop [h.small])

lemma inverse : Fare (fun z => (G z * F⁻¹)⁻¹) 1 :=
  (h.bound.inv_unit_det (fun z hz => (h.firm z hz).det)).mono (by simp)

lemma inverse_fare : Fare (fun z => (G z * F⁻¹)⁻¹ - 1) δ := by
  refine ((h.inverse.matMul h.fare).neg.mono (one_mul _).le).congr fun z hz => ?_
  simp [Matrix.mul_sub, im (h.firm z hz).det]

lemma column (x) : Steady δ (F *ᵥ x) (fun z => G z *ᵥ x) where
  nonneg := h.fare.nonneg
  small := h.small
  norm z hz := (h.firm z hz).column x
  fare := (h.fare.mulVec (LineExtensionBound.const _ _)).congr fun z _ => by
    dsimp only
    rw [sub_mulVec, mulVec_mulVec, rel_mul h.f, one_mulVec]
  constant l z hz := by rw [h.constant l z hz]

lemma co (k) : Steady δ (F⁻¹ᵀ *ᵥ k) (fun z => (G z)⁻¹ᵀ *ᵥ k) where
  nonneg := h.fare.nonneg
  small := h.small
  norm z hz := (h.firm z hz).co k
  fare := (h.inverse_fare.transpose.mulVec (LineExtensionBound.const _ _)).congr fun z _ => by
    dsimp only
    rw [transpose_sub, transpose_one, sub_mulVec, one_mulVec, ← co_rel h.f]
  constant l z hz := by rw [h.constant l z hz]

-- Thus D (via a column), Q and r (via D and a dual column)
-- share the relative bound; for η charge r in place of itself.
variable {R : GramTriple} (hr : R.Valid)
include hr

lemma ky : Steady δ (R.push F).ky (fun z => (R.push (G z)).ky) := by
  rw [hr.push_ky h.f]
  exact (h.co R.ky).congr fun z hz => hr.push_ky (h.g z hz)

lemma gram : Steady δ (gramY (R.push F))⁻¹ (fun z => (gramY (R.push (G z)))⁻¹) :=
  (h.ky hr).inv_dot (hr.push h.f).ky_ne

lemma D : Steady δ (figure R F).D (fun z => (figure R (G z)).D) :=
  (h.column R.d).length (hr.push h.f).d_ne

lemma r : Steady δ (figure R F).r (fun z => (figure R (G z)).r) := by
  rw [Ellipse.r (hr.push h.f)]
  exact ((h.D hr).mul (h.gram hr)).congr fun z hz => Ellipse.r (hr.push (h.g z hz))

lemma Q : Steady δ (figure R F).Q (fun z => (figure R (G z)).Q) := by
  rw [Ellipse.Q (hr.push h.f), sq]
  exact (((h.D hr).mul (h.D hr)).mul (h.gram hr)).congr fun z hz => by
    dsimp only
    rw [Ellipse.Q (hr.push (h.g z hz)), sq]

lemma eta : Fare (fun z => (figure R (G z)).η - (figure R F).η) (δ * ‖(figure R F).r‖) := by
  -- Freeze at the unperturbed center, so the changing dot product is based at zero.
  let b := (figure R F).η
  have ss : Steady δ (side (R.push F) b) (fun z => side (R.push (G z)) b) := by
    rw [Ellipse.push_side hr h.f]
    exact (h.co _).congr fun z hz => Ellipse.push_side hr (h.g z hz) b
  refine ((((h.ky hr).dot ss).neg.mul (h.gram hr).bound).mono ?_).congr ?_
  · rw [Ellipse.norm_center (hr.push h.f)]
    trop [h.fare.nonneg]
  · intro z hz; dsimp only
    rw [Ellipse.eta (hr.push (h.g z hz)), Ellipse.perp (hr.push h.f), sub_zero]

end Wander

lemma Firm.Q {R : GramTriple} (h : Firm F G δ) (hr : R.Valid) :
    ‖(figure R G).Q‖ = ‖(figure R F).Q‖ :=
  (h.wander.Q hr).norm 0 zero_mem_slit

lemma Firm.r {R : GramTriple} (h : Firm F G δ) (hr : R.Valid) :
    ‖(figure R G).r‖ = ‖(figure R F).r‖ :=
  (h.wander.r hr).norm 0 zero_mem_slit

lemma Firm.likes {R : GramTriple} (h : Firm F G δ) (hr : R.Valid) (u v : 𝓡) :
    Likes (figure R F, u) (figure R G, v) δ :=
  ⟨(h.wander.D hr).fare.bound zero_mem_slit,
    (h.wander.Q hr).fare.bound zero_mem_slit,
    (h.wander.r hr).fare.bound zero_mem_slit,
    (h.wander.eta hr).bound zero_mem_slit⟩

lemma Firm.likes_state [p : Params] {e : AsymptoticVector2} {a t : 𝓡} {f g : Path}
    (h : Firm (f t) (g t) δ) (he : e ⬝ᵥ e = 1) :
    Likes (state e a f t) (state e a g t) δ :=
  h.likes (flag_valid he) ..

lemma Likes.mono {u v : ShearAmplifier.State} (h : Likes u v δ) {δ'} (le : δ ≤ δ') : Likes u v δ' :=
  ⟨h.D.trans (by gcongr), h.Q.trans (by gcongr),
    h.r.trans (by gcongr), h.eta.trans (by gcongr)⟩

end Relative

/-!
## Movements along the small time arcs

The update of relative matrices uses only the **difference** of slips
(`child_relative`); pull the physical increment back before integrating.
Its cost has the reciprocal normal length; this cancels the normal cost
in updating the arc.
-/

section Turns

variable {U : Set 𝓡} {a t h : 𝓡}

namespace Wander

variable {s : Stroke} (g : s.Good U) {δ c : ℝ}
variable (p : Wander (s.F t) (fun z => s.F (t + z * h)) δ)
include p

/-- Physical increment fare for an instantaneous stroke. -/
lemma impulse {v : AsymptoticVector3} (hk : s.k ≠ 0)
    (flash : ∀ t, s.n t = s.L t *ᵥ v) :
    Fare (fun z => s.N (t + z * h)) (‖s.F t *ᵥ (s.k ⨯₃ v)‖ / ‖s.K t‖) := by
  have k : Steady δ (s.K t) (fun z => s.K (t + z * h)) := p.co _
  have w := p.column (s.k ⨯₃ v)
  refine ((((k.inv_dot (co_nonzero p.f hk)).bound).smul (w.bound.cross k.bound)).mono
    (by trop [])).congr fun z hz => ?_
  exact Sharp.impulse (p.g z hz) hk (flash _)

variable (ha : a ∈ U) (ht : t ∈ U) (stays : ∀ z ∈ slit, t + z * h ∈ U)
include g ha ht stays

/-- Update if a short arc-length times the cost of
the rank-one kick (physical increment times normal) fits. -/
lemma update (f : Fare (fun z => s.N (t + z * h)) c)
    (fee : ‖h‖ * c * ‖s.K t‖ ≤ δ) :
    Fare (fun z => s.child a (t + z * h) * (s.child a t)⁻¹ - 1) δ := by
  -- Pull back the physical increment to the single epoch t before integrating.
  let w x := s.F t *ᵥ s.n x
  have w_pay : Fare (fun z => w (t + z * h)) c := by
    refine ((p.inverse.mulVec f).mono (one_mul _).le).congr fun z hz => ?_
    dsimp only [Stroke.N]
    rw [mulVec_mulVec, Matrix.mul_inv_rev, Matrix.mul_assoc,
      im (p.g z hz), mul_one, nonsing_inv_nonsing_inv _ (du p.f)]
  have cw := turn_intervalIntegral
    ((NearlyInternalOn.const _).mulVec g.nreg.ni) g.ord ha ht stays w_pay
  have pay := ((p.bound.mulVec cw).vecMulVec (LineExtensionBound.const _ (s.K t))).mono
    (show _ ≤ δ by rwa [one_mul])
  refine (p.fare.add_same pay).congr fun z hz => ?_
  dsimp only
  rw [FinalInsertion.Haul.child_relative g ha ht,
    intervalIntegral_const_mulVec (g.nreg.ni.mono (g.ord.uIcc_subset ha (stays z hz))),
    intervalIntegral_const_mulVec (g.nreg.ni.mono (g.ord.uIcc_subset ha ht)),
    ← mulVec_sub, mulVec_mulVec, rel_mul p.f, add_sub_right_comm]
  rfl

end Wander

variable [p : Params] [Separated p]

namespace Arena.Ready
variable {w : Arena} (r : w.Ready)
include r

lemma wander {F : Path} (f : PathOK F w.c.a w.c.U) (small : w.SmallArc F)
    (ht : t ∈ w.c.U) (hh : h ∈ w.width t) :
    Wander (F t) (fun z => F (t + z * h)) (spn (-0.02)) :=
  have l : spn (-0.02) < 1 := by tfast
  ⟨f.det t ht, fun z hz => f.det _ ((r.ray t ht h hh).2 z hz),
    l.le, small t ht h hh, fun e => (l.ne e).elim⟩

lemma arc {x : AsymptoticVector3} (hx : x ∈ w.patch) {q : Address} (hq : q.Ordinary) (n) :
    w.SmallArc (q.film w.e w.c.a (w.V x) n) := by
  induction n using Fin.induction with
  | zero => rw [Address.film_zero]; exact r.smallArc x hx
  | succ i ih =>
    intro t ht h hh
    rw [q.film_succ]
    let s := q.stroke w.e w.c.a (w.V x) i
    have a : Wander (s.F t) (fun z => s.F (t + z * h)) (spn (-0.02)) :=
      r.wander ((r.long_ok hx).film _ q i.castSucc) ih ht hh
    have n := a.impulse (s := s) (v := q.g i) (q.k_ne r.unit i) (fun _ => rfl)
    have g := (r.long_ok hx).stroke w.e q i
    have ray := r.ray t ht h hh
    apply a.update g r.ok.mem ht ray.2 n
    rw [q.pushed_cross]
    trop [r.span x hx t ht, r.rV t ht, hq.dose i, ray.1]

end Arena.Ready

end Turns

/-!
## The early-time ellipse test for the brush

Through a low-rate pair the clock advances so little, relative to
the offset of this brush, that the turned normal keeps its length.
This is the step using eligibility of the scheduled strength.
-/

section Open

open PlaneKinematics

variable {e : AsymptoticVector2}

-- The brush normal is a multiple of the side dual vector in
-- the tilted flag. Its physical norm (see `Ellipse.norm_side`) is
-- controlled by the max of the shape-height and offset norms.
private lemma tangent_norm {a b : 𝓡} (he : e ⬝ᵥ e = 1) (hb : 1 - a * b ≠ 0)
    {F : AsymptoticMatrix3} (d : F.det = 1) :
    let s := figure (mount e a) F
    ‖F⁻¹ᵀ *ᵥ mk3 e (tangentSlope a b)‖ =
      ‖s.D‖ / √‖s.Q‖ * max ‖s.r‖ ‖s.η - b‖ / ‖1 - a * b‖ := by
  intro s
  let R := mount e a
  have r : R.Valid := mount_valid he _
  have scale : mk3 e (tangentSlope a b) = (1 - a * b)⁻¹ • side R b := by
    rw [add_height, tangentSlope, side, mount_kx he, mount_ky he,
      smul_sub, smul_smul, ← add_sub_assoc, add_sub_right_comm, show EW e - (b * a) • EW e =
        (1 - b * a) • EW e by rw [sub_smul, one_smul],
      smul_add, mul_comm b a, inv_smul_smul₀ hb, smul_smul, ← div_eq_inv_mul]
  have ratio : ‖(R.push F).ky‖ = ‖(R.push F).shape.D‖ / √‖(R.push F).shape.Q‖ := by
    trop [Ellipse.norm_Q (r.push d), norm_pos_iff.mpr (r.push d).d_ne]
  rw [scale, mulVec_smul, ← Ellipse.push_side r d, norm_smul, norm_inv,
    Ellipse.norm_side (r.push d), ratio, ← div_eq_inv_mul]

private lemma after_strong (he : e ⬝ᵥ e = 1) {a b L t start : 𝓡} (ha : a ≠ 0)
    (hb : 1 - a * b ≠ 0) {F : Path} {U} (hf : PathOK F start U) (ht : t ∈ U) :
    let G := (strong a L).move e start F
    let s := fun t => figure (mount e a) (F t)
    ‖(G t)⁻¹ᵀ *ᵥ mk3 e (tangentSlope a b)‖ =
      ‖(s t).D‖ / √‖(s t).Q‖ *
      max ‖(s t).r‖ ‖(s t).η + L * Shape.clock s start t - b‖ / ‖1 - a * b‖ := by
  intro G s
  have state : figure (mount e a) (G t) = Shape.hor L start s t := by
    have q := Stroke.Axis.child_shape (lens_axis he ha L)
      (hf.flash (mk3 e (-a⁻¹)) (-L • asymptoticUnitVec 2))
      (fun _ _ => rfl) hf.mem ht
    change figure _ _ = Shape.hor (Stroke.amp (mount e a) (mk3 e (-a⁻¹)) _) _ _ _ at q
    rwa [lens_amp _ ha] at q
  rw [tangent_norm he hb ((hf.move e (strong a L)).det t ht), state]
  rfl

variable [p : Params] [Separated p]

-- Across the time pair, height covers the motion of η (before
-- applying the strong pulse). Change of clock-offset L·T is
-- small relative to the max of height and current offset:
-- compare S 205 and S 206 in `paid`, `len`.
private lemma offset {η η' L T T' b Q : 𝓡} {r : ℝ}
    (paid : ‖L * Q‖ ≤ exp (p.S 206) * max r ‖η + L * T - b‖)
    (len : ‖T' - T‖ ≤ exp (-p.S 205) * ‖Q‖) (diff : ‖η' - η‖ ≤ r) :
    max r ‖η' + L * T' - b‖ = max r ‖η + L * T - b‖ := by
  have e : ‖(η' + L * T' - b) - (η + L * T - b)‖ ≤ max r (‖L‖ * ‖T' - T‖) := by
    rw [sub_sub_sub_cancel_right, add_sub_add_comm, ← mul_sub]
    trop [diff]
  trop [paid, len, diff, e]

namespace Arena.Ready
variable {w : Arena} {x : AsymptoticVector3} (r : w.Ready) (hx : x ∈ w.patch)
variable {t u : 𝓡} (ht : t ∈ w.c.S) (hu : u ∈ w.c.S) (h : w.moon t u)
include r hx ht hu h

omit [Separated p] in
lemma moon_firm : Firm (w.N x t) (w.N x u) 1 :=
  have n := (r.short_ok hx).det
  .of_near (n _ (r.ok.sub' ht)) (n _ (r.ok.sub' hu)) (by
    rw [← (r.sync x hx).eq ht, ← (r.sync x hx).eq hu]
    exact r.low x hx t u h)

omit [Separated p] in
private lemma moon_clock {R} (hr : R.Valid) :
    let f t := figure R (w.N x t)
    ‖Shape.clock f w.c.a' u - Shape.clock f w.c.a' t‖ ≤ exp (-p.S 205) * ‖(f t).Q‖ := by
  intro f
  obtain ⟨len, ray⟩ := r.through t u h
  have span := r.suffix.uIcc_subset ht hu
  have s := r.short_ok hx
  have ni : NearlyInternalOn (fun t => (f t).Q) w.c.U' := s.niQ hr
  have n := ni.mono (span.trans r.ok.sub')
  rw [Shape.clock, Shape.clock, ni.intervalIntegral_sub_intervalIntegral s.ord s.mem
    (r.ok.sub' ht) (r.ok.sub' hu)]
  exact (norm_intervalIntegral_le n
    (fun z hz => ((r.moon_firm hx ht (span hz) (ray z hz)).Q hr).le)).trans
    (mul_le_mul_of_nonneg_right len (norm_nonneg _))

omit ht hu h in
/-- Admissibility of the offset ensures the norm of the turned
normal is stable throughout these pairs. -/
lemma open_stamp {s : Stamp} (hs : s.Good w) {j}
    (ok : s.Admits w j x) : s.Open w j x := by
  obtain ⟨b, ink, hb, paid⟩ := ok
  intro t ht u hu h
  have rel := r.moon_firm hx ht hu h
  have v := mount_valid r.unit (s.tilt j)
  have ne := (hs.tilt j).ne_zero
  rw [ink, one, after_strong r.unit ne hb (r.short_ok hx) (r.ok.sub' hu),
    after_strong r.unit ne hb (r.short_ok hx) (r.ok.sub' ht),
    rel.D, rel.Q v, rel.r v]
  have close := (rel.likes v 0 0).eta
  rw [one_mul] at close
  congr 2
  exact offset (paid t ht ((r.through t u h).2 t left_mem_uIcc))
    (r.moon_clock hx ht hu h v) close

end Arena.Ready

end Open

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
