module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Projectively parameterized null rays

Shared by the ideal ingress and the perturbed AP collar.
In an unphysical metric g, move along null geodesics and keep
track of a conformal multiplier L. Choose the pregeodesic and
multiplier equations so that L Ω is affine; then for variations
through null solutions, L² g pairs velocity and variation constantly.
Just choose initial data to suit the gauge and depth coordinate.

* `G`: phase vector field of the ODE.
* `Jet`: verification hypotheses for a regular solution.
* `Segment.null`, `.affine`, `.cross`: propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Cartan SmoothBranching.Coord

section
variable {z : V 4}

lemma tan_bil {v a b : V 4} {X Y : V 4 → V 4} {g : V 4 → Mat 4 4} {m : Mat 4 4}
    (hg : HasTan z v g m) (hx : HasTan z v X a) (hy : HasTan z v Y b) :
    HasTan z v (fun q => bil (g q) (X q) (Y q))
      (bil m (X z) (Y z) + bil (g z) a (Y z) + bil (g z) (X z) b) :=
  ⟨hg.diff.bil hx.diff hy.diff, by rw [fderiv_bil hg.diff hx.diff hy.diff, hg.eq, hx.eq, hy.eq]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set (V 4)} {v : V 4} {f g : V 4 → E} {a b : E}

lemma tan_adjust (hf : HasTan z v f a) (e : a = b) : HasTan z v f b := e ▸ hf

lemma fderiv_within (hu : UniqueDiffWithinAt ℝ S z) (hz : z ∈ S)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (e : f =ᶠ[𝓝[S] z] g) :
    fderiv ℝ f z = fderiv ℝ g z := by
  rw [← fderivWithin_eq_fderiv hu hf, ← fderivWithin_eq_fderiv hu hg]
  exact e.fderivWithin_eq (e.self_of_nhdsWithin hz)

lemma tan_within (hu : UniqueDiffWithinAt ℝ S z) (hz : z ∈ S)
    (hf : HasTan z v f a) (hg : HasTan z v g b) (e : f =ᶠ[𝓝[S] z] g) : a = b := by
  rw [← hf.eq, ← hg.eq, fderiv_within hu hz hf.diff hg.diff e]

end

namespace Projective
open scoped SmoothBranching.SmoothAt

/-- Pregeodesic acceleration. -/
def accel (c : Cap) (y k : V 4) (l r : ℝ) : V 4 :=
  -christApply c.g y k k - (2 * r / l) • k

def bend (c : Cap) (y k : V 4) (l : ℝ) : ℝ :=
  l * bil (schouten c.g y) k k

/-- State (Y, K, L, r). -/
abbrev Phase := V 4 × V 4 × ℝ × ℝ

def G (c : Cap) (p : Phase) : Phase :=
  (p.2.1, accel c p.1 p.2.1 p.2.2.1 p.2.2.2, p.2.2.2, bend c p.1 p.2.1 p.2.2.1)

-- Formulas also useful for controlling perturbations.

def accelOp (p : Phase × T3 4) : V 4 :=
  -(fun i => ∑ j, ∑ k, p.2 i j k * p.1.2.1 j * p.1.2.1 k) -
    (2 * p.1.2.2.2 / p.1.2.2.1) • p.1.2.1

def Gop (p : Phase × T3 4 × Mat 4 4) : Phase :=
  (p.1.2.1, accelOp (p.1, p.2.1), p.1.2.2.2, p.1.2.2.1 * bil p.2.2 p.1.2.1 p.1.2.1)

variable {c : Cap} {z : V 4} {j k : ℕ∞ω}

lemma cd_accelOp {q : Phase × T3 4} (h : q.1.2.2.1 ≠ 0) :
    ContDiffAt ℝ j accelOp q := by
  unfold accelOp
  smooth_at
  exact h

lemma cd_Gop {p : Phase × T3 4 × Mat 4 4} (h : p.1.2.2.1 ≠ 0) :
    ContDiffAt ℝ j Gop p := by
  have a := contDiffAt_fst (𝕜 := ℝ) (n := j) (p := p)
  have b := contDiffAt_snd (𝕜 := ℝ) (n := j) (p := p)
  have c := (cd_accelOp (q := (p.1, p.2.1)) h).comp p (a.prodMk b.fst)
  exact without_expected_type a.snd.fst.prodMk (c.prodMk (a.snd.snd.snd.prodMk
    (a.snd.snd.fst.mul (b.snd.bil a.snd.fst a.snd.fst))))

lemma cd_G {p : Phase} (h : IsMetricAt k c.g p.1) (hl : 0 < p.2.2.1) (hj : j + 2 ≤ k) :
    ContDiffAt ℝ j (G c) p := by
  have hj₁ := (add_le_add_right (by decide : (1 : ℕ∞ω) ≤ 2) j).trans hj
  exact ContDiffAt.comp p (cd_Gop hl.ne') (contDiffAt_id.prodMk
    (((h.christ_contDiffAt hj₁).prodMk (h.schouten_contDiffAt hj)).comp p contDiffAt_fst))

/-- The system with RHS `G`: along D, Y follows a pregeodesic
with covariant acceleration −(2L'/L)Y', and L'' = L P(Y',Y'). -/
structure Law (c : Cap) (D Y K : V 4 → V 4) (L r : V 4 → ℝ) (z : V 4) : Prop where
  dy : HasTan z (D z) Y (K z)
  dk : HasTan z (D z) K (accel c (Y z) (K z) (L z) (r z))
  dl : HasTan z (D z) L (r z)
  dr : HasTan z (D z) r (bend c (Y z) (K z) (L z))

/-- Solution in a vector field direction D. -/
structure Jet (c : Cap) (D Y K : V 4 → V 4) (L r : V 4 → ℝ) (z : V 4) : Prop
    extends Law c D Y K L r z where
  metric : IsMetricAt 1 c.g (Y z)
  omega : ContDiffAt ℝ 2 c.Ω (Y z)
  position : ContDiffAt ℝ 2 Y z
  diff : DifferentiableAt ℝ D z
  pos : 0 < L z

variable {D Y K : V 4 → V 4} {L r : V 4 → ℝ}

/-- The hypotheses for differentiating dY = K and nullity in
variation directions (allows one-sided neighborhoods). -/
def Thick (c : Cap) (D Y K : V 4 → V 4) (z : V 4) : Prop :=
  ∃ S, z ∈ S ∧ UniqueDiffWithinAt ℝ S z ∧ ∀ᶠ q in 𝓝[S] z,
    fderiv ℝ Y q (D q) = K q ∧ bil (c.g (Y q)) (K q) (K q) = 0

namespace Jet
open scoped SmoothBranching.KArith

variable (g : Jet c D Y K L r z)
include g

private lemma second :
    HasTan z (D z) (fun q => r q * c.Ω (Y q) + L q * fderiv ℝ c.Ω (Y q) (K q))
      (L z * bil (hessian c.g c.Ω (Y z) + c.Ω (Y z) • schouten c.g (Y z)) (K z) (K z)) := by
  have dd := (g.omega.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine tan_adjust ((g.dr.mul (g.dy.comp (.of_diff
    (g.omega.differentiableAt (by decide))))).add
      (g.dl.mul ((g.dy.comp (.of_diff dd)).clm_apply g.dk))) ?_
  rw [accel, bend, map_sub, map_neg, map_smul, smul_eq_mul, add_bil, smul_bil,
    bil_hessian g.omega]
  karith [mul_inv_cancel₀ g.pos.ne' * (r z * fderiv ℝ c.Ω (Y z) (K z))]

lemma variation (h : Thick c D Y K z) {X : V 4 → V 4}
    (hx : HasTan z (D z) X (fderiv ℝ D z (X z))) :
    HasTan z (D z) (fun q => fderiv ℝ Y q (X q)) (fderiv ℝ K z (X z)) := by
  have f := g.position
  have d := (f.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine tan_adjust ((HasTan.of_diff d).clm_apply hx) ?_
  rw [f.isSymmSndFDerivAt (by simp) _ _]
  obtain ⟨_, hs, hu, e⟩ := h
  exact tan_within hu hs ((HasTan.of_diff d).clm_apply (.of_diff g.diff))
    (.of_diff g.dk.diff) (e.mono fun _ => And.left)

variable [CurvatureAPI]

private lemma null_d :
    HasTan z (D z) (fun q => L q ^ 4 * bil (c.g (Y q)) (K q) (K q)) 0 := by
  have m := g.metric
  refine tan_adjust ((g.dl.pow 4).mul (tan_bil (g.dy.comp
    (.of_diff (m.contDiffAt.differentiableAt one_ne_zero))) g.dk g.dk)) ?_
  rw [m.bil_fderiv, accel, bil_sub_left, bil_neg_left, bil_smul_left,
    bil_sub_right, bil_neg_right, bil_smul_right, Nat.cast_ofNat]
  change 4 * L z ^ 3 * _ * _ + _ = 0
  karith [mul_inv_cancel₀ g.pos.ne' * (L z ^ 3 * r z * bil (c.g (Y z)) (K z) (K z))]

-- Linearized null identity.

private lemma lin_null (h : Thick c D Y K z) (v : V 4) :
    bil (c.g (Y z)) (K z) (fderiv ℝ K z v) +
      bil (c.g (Y z)) (K z) (christApply c.g (Y z) (K z) (fderiv ℝ Y z v)) = 0 := by
  obtain ⟨_, hs, hu, e⟩ := h
  have m := g.metric
  have d := HasTan.of_diff (v := v) g.dk.diff
  have e := tan_within hu hs
    (tan_bil ((HasTan.of_diff g.dy.diff).comp
      (.of_diff (m.contDiffAt.differentiableAt one_ne_zero))) d d) (.const _ _ 0)
    (e.mono fun _ => And.right)
  rw [m.bil_fderiv] at e
  rw [m.isSymm.bil_comm _ (K z), m.isSymm.bil_comm _ (K z),
    m.christApply_symm _ (K z)] at e
  karith [e]

private lemma cross_d (h : Thick c D Y K z) {X : V 4 → V 4}
    (hx : HasTan z (D z) X (fderiv ℝ D z (X z))) :
    HasTan z (D z) (fun q => L q ^ 2 * bil (c.g (Y q)) (K q) (fderiv ℝ Y q (X q))) 0 := by
  have m := g.metric
  refine tan_adjust ((g.dl.pow 2).mul (tan_bil
    (g.dy.comp (.of_diff (m.contDiffAt.differentiableAt one_ne_zero)))
    g.dk (g.variation h hx))) ?_
  rw [m.bil_fderiv, accel, bil_sub_left, bil_neg_left, bil_smul_left, Nat.cast_ofNat]
  change 2 * L z ^ 1 * _ * _ + _ = 0
  karith [g.lin_null h (X z) * (L z ^ 2), mul_inv_cancel₀ g.pos.ne' *
    (L z * r z * bil (c.g (Y z)) (K z) (fderiv ℝ Y z (X z)))]

end Jet

/-- Regular solution along a segment, null at launch. -/
structure Segment (c : Cap) (D Y K : V 4 → V 4) (L r : V 4 → ℝ)
    (p : ℝ → V 4) (d : ℝ) : Prop where
  line : ∀ t ∈ uIcc 0 d, HasDerivAt p (D (p t)) t
  jet : ∀ t ∈ uIcc 0 d, Jet c D Y K L r (p t)
  init : bil (c.g (Y (p 0))) (K (p 0)) (K (p 0)) = 0

namespace Segment

variable {p : ℝ → V 4} {d t : ℝ}

private lemma constant (f : ℝ → ℝ)
    (h : ∀ t ∈ uIcc 0 d, ContinuousAt f t ∧ (t ≠ 0 → HasDerivAt f 0 t)) :
    f d = f 0 := by
  suffices ∀ a b, a < b → Icc a b = uIcc 0 d → (a = 0 ∨ b = 0) → f b = f a by
    rcases lt_trichotomy 0 d with l | rfl | l
    · exact this _ _ l (uIcc_of_le l.le).symm (.inl rfl)
    · rfl
    · exact (this _ _ l (uIcc_of_ge l.le).symm (.inr rfl)).symm
  intro a b l e z
  rw [← e] at h
  obtain ⟨_, _, E⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) l
    (fun t ht => (h t ht).1.continuousWithinAt)
    (fun t ht => (h t (Ioo_subset_Icc_self ht)).2 (z.elim
      (fun g => (g ▸ ht.1.ne')) (fun g => (g ▸ ht.2.ne))))
  rw [eq_div_iff (sub_ne_zero.mpr l.ne'), zero_mul] at E
  exact sub_eq_zero.mp E.symm

variable (s : Segment c D Y K L r p d)
include s

private lemma path (ht : t ∈ uIcc 0 d) {f : V 4 → ℝ} {a : ℝ} (h : HasTan (p t) (D (p t)) f a) :
    HasDerivAt (fun t => f (p t)) a t :=
  (h.diff.hasFDerivAt.comp_hasDerivAt t (s.line t ht)).congr_deriv h.eq

private lemma freeze (f : V 4 → ℝ) (h : ∀ t ∈ uIcc 0 d, HasTan (p t) (D (p t)) f 0)
    (ht : t ∈ uIcc 0 d) : f (p t) = f (p 0) :=
  constant (fun t => f (p t)) fun u hu =>
    have m := uIcc_subset_uIcc_left ht hu
    have g := s.path m (h u m)
    ⟨g.continuousAt, fun _ => g⟩

variable [CurvatureAPI]

lemma null (ht : t ∈ uIcc 0 d) : bil (c.g (Y (p t))) (K (p t)) (K (p t)) = 0 := by
  have e := s.freeze _ (fun t ht => (s.jet t ht).null_d) ht
  rw [s.init, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (s.jet t ht).pos.ne')

/-- If X commutes with the ray direction D, and differentiation in X is
allowed, its pairing with D in L² Y* g is constant. -/
lemma cross (thick : ∀ t ∈ uIcc 0 d, Thick c D Y K (p t)) (X : V 4 → V 4)
    (comm : ∀ t ∈ uIcc 0 d, HasTan (p t) (D (p t)) X (fderiv ℝ D (p t) (X (p t)))) :
    L (p d) ^ 2 * bil (c.g (Y (p d))) (K (p d)) (fderiv ℝ Y (p d) (X (p d))) =
      L (p 0) ^ 2 * bil (c.g (Y (p 0))) (K (p 0)) (fderiv ℝ Y (p 0) (X (p 0))) :=
  s.freeze _ (fun t ht => (s.jet t ht).cross_d (thick t ht) (comm t ht)) right_mem_uIcc

/-- For conformal vacuum the rescaled Ω is affine along null segments. -/
lemma affine (pure : ∀ t ∈ uIcc 0 d, t ≠ 0 → ∃ a : ℝ,
    hessian c.g c.Ω (Y (p t)) = a • c.g (Y (p t)) -
      c.Ω (Y (p t)) • schouten c.g (Y (p t))) :
    L (p d) * c.Ω (Y (p d)) =
      L (p 0) * c.Ω (Y (p 0)) +
        d * (r (p 0) * c.Ω (Y (p 0)) + L (p 0) * fderiv ℝ c.Ω (Y (p 0)) (K (p 0))) := by
  -- Extrapolate to d by first-order Taylor at t.
  have e := constant (d := d) (fun t => L (p t) * c.Ω (Y (p t)) +
    (d - t) * (r (p t) * c.Ω (Y (p t)) + L (p t) * fderiv ℝ c.Ω (Y (p t)) (K (p t))))
  rw [sub_self, zero_mul, add_zero, sub_zero] at e
  apply e
  intro t ht
  have j := s.jet t ht
  have dl := s.path ht (j.dl.mul (j.dy.comp (.of_diff (j.omega.differentiableAt (by decide)))))
  have h := dl.add (((hasDerivAt_id' t).const_sub d).mul (s.path ht j.second))
  refine ⟨h.continuousAt, fun hn => h.congr_deriv ?_⟩
  obtain ⟨a, he⟩ := pure t ht hn
  rw [he, sub_add_cancel, smul_bil, s.null ht, mul_zero, mul_zero, mul_zero,
    add_zero, neg_one_mul, add_neg_cancel]

end Segment

end Projective

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
