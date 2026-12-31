module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Profile residuals and ray kinematics

This file works on the angular profile of a chart (V.F1).
Consider the sheet x=(P(θ), y(θ)) in Eulerian space;
our normal has slope q; h is the Hamiltonian there at momentum
(1, q); G the angular velocity. At a slot velocity u define
two auxiliary functions (also used for variations):

* The scalar defect `err`, h minus the sheet velocity paired
  with (1, q).
* Label `drift` along θ, to match G.

The aligning field makes the scalar defect vanish through order a
and the drift agree with diagonal rates through order 1.
The key derivative identity `grad_err` expresses slope motion on
the sheet. From this we get the ray and the angular Jacobi columns,
in instantaneous kinematic form.

Roadmap:
* `SheetLaw` packages residual-jet and longitudinal scale conditions.
  The field satisfies it; it determines the spatial slot velocity.
* `Slot.grad_err`: differentiating the residual, with the symmetric
  Hessian of the longitudinal polynomial.
* `Slot.OK.material_orbit`: phase motion of the sheet agrees with
  ray velocity up to a radial term and terms controlled by err.
  For `material_lift`, on the bundle of directions, there's no radial term.
* At the base point even the explicit error terms vanish; moreover by
  two orders of alignment the first jet vanishes too. This gives
  column motion (`AlignedProfile.pCol_deriv`).
* Finally obtain all the statements in `Kinematic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

namespace Slot

variable {a : ℕ} (s u : Slot a) (g : Met) (t : ℝ)

def err (θ : V 2) : ℝ :=
  s.h g t θ - s.q θ ⬝ᵥ u.y θ - u.P θ

def drift (θ : V 2) : V 2 :=
  s.A⁻¹ *ᵥ (s.G g t θ - u.y θ)

/-- Change of slope at fixed label. -/
def dq (θ : V 2) : V 2 :=
  -(s.A⁻¹ᵀ *ᵥ (grad u.P θ + u.Aᵀ *ᵥ s.q θ))

/-- Momentum with longitudinal component 1. -/
def conormal (θ : V 2) : V 3 := tx 1 (s.q θ)

def site (θ : V 2) : V 4 := tx t (s.profile θ)

def momRHS (θ : V 2) := force g (s.site t θ) (s.conormal θ)

lemma conormal_ne (θ : V 2) : s.conormal θ ≠ 0 :=
  fun e => one_ne_zero (congrFun e 0 : (1 : ℝ) = 0)

@[simp]
lemma site_zero : s.site t 0 = s.pt t := by simp [site, pt]

end Slot
open Slot
variable {a : ℕ} {k : ℕ∞ω}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity tests on a sampled sheet; no derivatives of the
metric needed outside the sample. -/
structure OnSheet (k : ℕ∞ω) (s : E → Slot a) (g : E → Met) (t : E → ℝ)
    (θ : E → V 2) (z : E) : Prop where
  slot : ContDiffAt ℝ k s z
  ang : ContDiffAt ℝ k θ z
  ok : (s z).OK
  sampled : ContDiffAt ℝ k (fun x => g x ((s x).site (t x) (θ x))) z
  sliced : Sliced (g z ((s z).site (t z) (θ z)))

namespace OnSheet

variable {s : E → Slot a} {g : E → Met} {t : E → ℝ}
  {θ : E → V 2} {z : E} (h : OnSheet k s g t θ z)
  {u : E → Slot a}

include h

lemma q : ContDiffAt ℝ k (fun x => (s x).q (θ x)) z :=
  cd_q h.slot h.ang h.ok

lemma conormal : ContDiffAt ℝ k (fun x => (s x).conormal (θ x)) z :=
  contDiffAt_const.tx h.q

lemma ham : ContDiffAt ℝ k (fun x => (s x).h (g x) (t x) (θ x)) z := by
  have hh := cd_ham h.sliced (conormal_ne (s z) (θ z)) (n := k)
  exact hh.comp z (h.sampled.prodMk h.conormal)

lemma G : ContDiffAt ℝ k (fun x => (s x).G (g x) (t x) (θ x)) z := by
  have hh := cd_vel h.sliced (conormal_ne (s z) (θ z)) (n := k)
  exact (hh.comp z (h.sampled.prodMk h.conormal)).sp

lemma err (hu : ContDiffAt ℝ k u z) :
    ContDiffAt ℝ k (fun x => (s x).err (u x) (g x) (t x) (θ x)) z :=
  (h.ham.sub (h.q.dotProduct (cd_y hu h.ang))).sub (cd_P hu h.ang)

lemma drift (hu : ContDiffAt ℝ k u z) :
    ContDiffAt ℝ k (fun x => (s x).drift (u x) (g x) (t x) (θ x)) z :=
  ((contDiff_A.contDiffAt.comp z h.slot).matrix_inv h.ok.det_ne).matrix_mulVec
    (h.G.sub (cd_y hu h.ang))

lemma mono {m : ℕ∞ω} (hm : m ≤ k) : OnSheet m s g t θ z :=
  ⟨h.slot.of_le hm, h.ang.of_le hm, h.ok, h.sampled.of_le hm, h.sliced⟩

end OnSheet
end

variable {s : Slot a} {g : Met} {t : ℝ} {r : Rates}

abbrev SliceTest (k : ℕ∞ω) (s : Slot a) (g : Met) (t : ℝ) : Prop :=
  OnSheet k (fun _ => s) (fun _ => g) (fun _ => t) (fun θ => θ) 0

lemma sliceTest (ho : s.OK) (hc : ContDiffAt ℝ k g (s.pt t)) (hg : Sliced (g (s.pt t))) :
    SliceTest k s g t := by
  rw [← s.site_zero] at hc hg
  exact ⟨contDiffAt_const, contDiffAt_id, ho,
    hc.comp 0 (contDiffAt_const.tx (cd_profile contDiffAt_const contDiffAt_id)), hg⟩

lemma Good.sliceTest (hs : Good g t s) : SliceTest (a + 2 : ℕ) s g t :=
  Frame.sliceTest hs.ok hs.cd hs.reg.sliced

lemma Good.sheet_a (hs : Good g t s) : SliceTest a s g t :=
  hs.sliceTest.mono (Nat.cast_le.mpr (Nat.le_add_right ..))

/-! ## The two jet cancellations -/

structure AlignedProfile (s u : Slot a) (g : Met) (r : Rates) (t : ℝ) : Prop where
  scalar : EqJet a (s.err u g t) (fun _ => 0) 0
  motion : EqJet 1 (s.drift u g t) (fun θ => r.b * θ) 0

section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : E → F} {x : E}

lemma eqJet_one
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (he : f x = g x) (hd : ∀ v, fderiv ℝ f x v = fderiv ℝ g x v) :
    EqJet 1 f g x := by
  rw [← Nat.cast_one] at hf hg
  exact EqJet.of_succ (n := 0) hf hg he (EqJet.of_zero (hf.fderiv_right (by simp))
    (hg.fderiv_right (by simp)) (ContinuousLinearMap.ext hd))

/-- Directional derivative along any test curve. -/
lemma along (hf : DifferentiableAt ℝ f x) {c : ℝ → E} {v : E} {z : ℝ}
    (hc : HasDerivAt c v z) (he : c z = x) :
    HasDerivAt (fun t => f (c t)) (fderiv ℝ f x v) z := by
  subst x; exact hf.hasFDerivAt.comp_hasDerivAt z hc

lemma cdDiff (hf : ContDiffAt ℝ 1 f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt one_ne_zero

lemma hd_mat {m n : ℕ} (A : Mat m n) {θ : ℝ → V n} {v : V n} {z : ℝ}
    (h : HasDerivAt θ v z) :
    HasDerivAt (fun y => A *ᵥ θ y) (A *ᵥ v) z := by
  simpa only [Matrix.zero_mulVec, zero_add] using (hasDerivAt_const z A).matrix_mulVec h

end Calculus

-- Explicit slots of the aligning field.

section
variable (g r t s)

lemma field_B : (field g r t s).B = s.G g t 0 := rfl

lemma field_A : (field g r t s).A = jacmat (s.G g t) 0 - s.A * Matrix.diagonal r.b := rfl

lemma field_ang (m : Taylor.through (Fin 2) a) :
    field g r t s (.ang m) =
      Taylor.coeff (fun θ => s.h g t θ - s.q θ ⬝ᵥ (field g r t s).y θ) m := rfl

lemma field_c : (field g r t s).c = s.c * (s.hv g t 0 - r.κ) := rfl

lemma field_spin : (field g r t s).spin = turnVel g (s.pt t) s.slope - r.ω := rfl

end

lemma SliceTest.alignedProfile (hs : SliceTest a s g t) (ha : 1 ≤ a) (r : Rates) :
    AlignedProfile s (field g r t s) g r t := by
  let u := field g r t s
  constructor
  · apply EqJet.of_coeff_eq (hs.err contDiffAt_const) contDiffAt_const
    intro m hm
    have hle : (m.card : ℕ∞ω) ≤ a := Nat.cast_le.mpr hm
    let i : Taylor.through (Fin 2) a := ⟨m, Taylor.mem_through.mpr hm⟩
    change Taylor.coeff (fun θ => (s.h g t θ - s.q θ ⬝ᵥ u.y θ) - u.P θ) i.val = _
    rw [Taylor.coeff_zero, Taylor.coeff_sub, u.coeff_P i, sub_eq_zero]
    · exact (field_ang (g := g) (t := t) (r := r) (s := s) i).symm
    · exact (hs.ham.of_le hle).sub ((hs.q.of_le hle).dotProduct
        (cd_y contDiffAt_const contDiffAt_id))
    · exact cd_P contDiffAt_const contDiffAt_id
  · have h1 : SliceTest 1 s g t := hs.mono (by exact_mod_cast ha)
    have hf : ContDiffAt ℝ 1 (s.drift u g t) 0 := h1.drift contDiffAt_const
    have hg : ContDiffAt ℝ 1 (fun θ => r.b * θ) 0 := contDiffAt_const.mul contDiffAt_id
    apply eqJet_one hf hg
    · simp [drift, u, field_B]
    · intro v
      obtain ⟨c, e, hc⟩ := exists_curve (0 : V 2) v
      have hdG : DifferentiableAt ℝ (s.G g t) 0 := cdDiff h1.G
      have hdf := hd_mat s.A⁻¹ ((along hdG hc e.symm).sub (u.y_deriv hc))
      rw [(along (cdDiff hf) hc e.symm).unique hdf,
        (along (cdDiff hg) hc e.symm).unique (hc.const_mul _)]
      dsimp only [u]
      rw [field_A, Matrix.sub_mulVec, jacmat_mulVec, sub_sub_cancel,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hs.ok.unit_det,
        Matrix.one_mulVec]
      funext i
      exact Matrix.mulVec_diagonal ..

structure SheetLaw (s u : Slot a) (g : Met) (r : Rates) (t : ℝ) : Prop
    extends AlignedProfile s u g r t where
  scale : u.c = s.c * (s.hv g t 0 - r.κ)

lemma SliceTest.sheetLaw (hs : SliceTest a s g t) (ha : 1 ≤ a) (r : Rates) :
    SheetLaw s (field g r t s) g r t :=
  ⟨hs.alignedProfile ha r, rfl⟩

variable {u : Slot a}

lemma Good.law (hs : Good g t s) (ha : 1 ≤ a)
    (hu : u.X = (field g r t s).X) : SheetLaw s u g r t := by
  have h := hs.sheet_a.sheetLaw ha r
  rw [eq_addSpin hu]
  refine ⟨⟨h.scalar.congr_left (.of_forall fun θ => ?_),
    h.motion.congr_left (.of_forall fun θ => ?_)⟩, by rw [addSpin_c, h.scale]⟩
  · rw [err, err, addSpin_P, addSpin_y]
  · rw [drift, drift, addSpin_y]

lemma Slot.OK.mul_drift (hs : s.OK) (u : Slot a) (g : Met) (t : ℝ) (θ : V 2) :
    s.A *ᵥ s.drift u g t θ = s.G g t θ - u.y θ := by
  rw [drift, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hs.unit_det, Matrix.one_mulVec]

section Jets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n m b : ℕ} {x : E}

lemma jet_mat (A : Mat b m) {f g : E → V m} (h : EqJet n f g x) :
    EqJet n (fun y => A *ᵥ f y) (fun y => A *ᵥ g y) x :=
  h.post (g := fun v => A *ᵥ v) (contDiffAt_const.matrix_mulVec contDiffAt_id)

lemma poly_eq {f g : V m → F} (hf : Taylor.IsPoly n f) (hg : Taylor.IsPoly n g)
    (h : EqJet n f g 0) : f = g :=
  hf.cut_eq.symm.trans (h.cut_eq.trans hg.cut_eq)

lemma jet_move {f g f' g' : E → F}
    (h : EqJet n f g x) (hc : ContDiffAt ℝ n f' x)
    (he : ∀ y, f y - g y = f' y - g' y) :
    EqJet n f' g' x := by
  refine ((EqJet.refl (hc.sub h.left)).add h).congr ?_ ?_
  · exact .of_forall fun y => (sub_add_cancel ..).symm
  · exact .of_forall fun y => by
      dsimp only
      rw [sub_add, he, sub_sub_cancel]

end Jets

lemma SheetLaw.unique (hs : s.OK) (hu : SheetLaw s u g r t)
    {v : Slot a} (hv : SheetLaw s v g r t) : u.X = v.X := by
  have hy : u.y = v.y := by
    apply poly_eq u.poly_y v.poly_y
    refine jet_move (jet_mat s.A (hv.motion.trans hu.motion.symm))
      (cd_y contDiffAt_const contDiffAt_id) ?_
    intro θ
    rw [hs.mul_drift, hs.mul_drift]
    abel
  have hp : u.P = v.P := by
    apply poly_eq u.poly_P v.poly_P
    refine jet_move (hv.scalar.trans hu.scalar.symm)
      (cd_P contDiffAt_const contDiffAt_id) ?_
    intro θ
    rw [err, err, hy]
    abel
  funext x
  rw [X, X, hy, hp, hu.scale, hv.scale]

lemma AlignedProfile.err_zero (h : AlignedProfile s u g r t) :
    s.err u g t 0 = 0 := h.scalar.value

lemma AlignedProfile.drift_zero (h : AlignedProfile s u g r t) :
    s.drift u g t 0 = 0 := h.motion.value.trans (mul_zero _)

/-! ## Differential identities -/

lemma dot_move {m n : ℕ} (A : Mat m n) (v : V m) (w : V n) :
    (Aᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

namespace Slot

variable (s : Slot a) (θ : V 2)

lemma cds_P : ContDiffAt ℝ k s.P θ := cd_P contDiffAt_const contDiffAt_id

lemma diff_P : DifferentiableAt ℝ s.P θ := cdDiff (s.cds_P θ)

namespace OK

variable {s} (hs : s.OK)
include hs

lemma cds_q : ContDiffAt ℝ k s.q θ := cd_q contDiffAt_const contDiffAt_id hs

lemma diff_q : DifferentiableAt ℝ s.q θ := cdDiff (hs.cds_q θ)

lemma fderiv_P (v : V 2) :
    fderiv ℝ s.P θ v = -(s.q θ ⬝ᵥ (s.A *ᵥ v)) := by
  rw [hs.q_dot, grad_dot, neg_neg]

lemma A_dq (u : Slot a) :
    s.Aᵀ *ᵥ s.dq u θ = -(grad u.P θ + u.Aᵀ *ᵥ s.q θ) := by
  rw [dq, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hs.unit_det, Matrix.transpose_one,
    Matrix.one_mulVec]

lemma dq_dot (u : Slot a) (v : V 2) :
    s.dq u θ ⬝ᵥ (s.A *ᵥ v) = -(fderiv ℝ u.P θ v + s.q θ ⬝ᵥ (u.A *ᵥ v)) := by
  rw [← dot_move, hs.A_dq, neg_dotProduct, add_dotProduct, grad_dot, dot_move]

lemma fderiv_q_symm (v w : V 2) :
    fderiv ℝ s.q θ v ⬝ᵥ (s.A *ᵥ w) = fderiv ℝ s.q θ w ⬝ᵥ (s.A *ᵥ v) := by
  have hc : ContDiffAt ℝ 2 s.P θ := s.cds_P θ
  have hd := cdDiff (hc.fderiv_right (by exact le_rfl))
  have pair (v w : V 2) :
      fderiv ℝ (fderiv ℝ s.P) θ v w = -(fderiv ℝ s.q θ v ⬝ᵥ (s.A *ᵥ w)) := by
    obtain ⟨p, e, hp⟩ := exists_curve θ v
    have hh := (along hd hp e.symm).clm_apply (hasDerivAt_const 0 w)
    have hh' := (along (hs.diff_q θ) hp e.symm).dotProduct (hasDerivAt_const 0 (s.A *ᵥ w))
    simp only [Matrix.mulVec_zero, neg_zero, dotProduct_zero, add_zero, hs.fderiv_P] at hh hh'
    exact hh.unique hh'.neg
  apply neg_injective
  rw [← pair, ← pair]
  exact hc.isSymmSndFDerivAt (by simp) v w

end OK
end Slot

lemma Slot.lin_grad_P (θ : V 2) :
    IsLinearMap ℝ (fun s : Slot a => grad s.P θ) where
  map_add s u := by
    have e : (s + u).P = fun θ => s.P θ + u.P θ :=
      funext fun θ => (lin_P θ).map_add ..
    rw [e, grad_add (s.diff_P _) (u.diff_P _)]
  map_smul c s := by
    have e : (c • s).P = fun θ => c • s.P θ :=
      funext fun θ => (lin_P θ).map_smul ..
    rw [e, grad_const_smul]

lemma Slot.OK.unitAt (hs : s.OK) : IsUnit s.Aᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]; exact hs.unit_det

lemma deriv_q {p : ℝ → Slot a} {z : ℝ} (ho : (p z).OK) (hp : HasDerivAt p u z) (θ : V 2) :
    HasDerivAt (fun x => (p x).q θ) ((p z).dq u θ) z := by
  let Q (s : Slot a) := s.q θ
  let v := fderiv ℝ Q (p z) u
  have hd : DifferentiableAt ℝ Q (p z) := cdDiff (cd_q contDiffAt_id contDiffAt_const ho)
  have h : HasDerivAt (fun x => (p x).q θ) v z := along hd hp rfl
  suffices (p z).dq u θ = v from this.symm ▸ h
  have h₁ := (lin_hasDerivAt lin_A hp).matrix_transpose.matrix_mulVec h
  have h₂ := (lin_hasDerivAt (lin_grad_P θ) hp).neg
  have e := h₁.unique (h₂.congr_of_eventuallyEq
    ((hp.continuousAt.eventually ho.eventually).mono fun x hx => hx.mulVec_q θ))
  apply Matrix.mulVec_injective_of_isUnit ho.unitAt
  rw [ho.A_dq, neg_add, ← e]
  abel

lemma ham_along {p : ℝ → V 3} {z : ℝ → V 4} {x : ℝ} {w v : V 3}
    (hg : Regular g (z x)) (hz : HasDerivAt z (tx 0 w) x)
    (hp : HasDerivAt p v x) (hn : p x ≠ 0) :
    HasDerivAt (fun y => ham (g (z y)) (p y))
      (-(force g (z x) (p x) ⬝ᵥ w) + v ⬝ᵥ Bichar.vel (g (z x)) (p x)) x := by
  rw [hg.force hn, neg_neg]
  exact deriv_ham (along (hg.cd.differentiableAt (by decide)) hz rfl) hp
    (hz.continuousAt.eventually hg.sliced_near) hn

lemma vec_eq {n : ℕ} {x y : V n} (h : ∀ v, x ⬝ᵥ v = y ⬝ᵥ v) : x = y := by
  funext i
  simpa only [dotProduct_single, mul_one] using h (Pi.single i 1)

lemma Slot.grad_err (hs : s.OK) (θ : V 2) (hg : Regular g (s.site t θ)) (u : Slot a) :
    grad (s.err u g t) θ =
      s.Aᵀ *ᵥ ((s.momRHS g t θ 0 • s.q θ - sp (s.momRHS g t θ)) +
        s.dq u θ + fderiv ℝ s.q θ (s.drift u g t θ)) := by
  apply vec_eq
  intro v
  rw [dot_move, grad_dot, add_dotProduct, add_dotProduct, sub_dotProduct,
    smul_dotProduct, hs.dq_dot, hs.fderiv_q_symm θ _ v, hs.mul_drift, dotProduct_sub]
  obtain ⟨p, rfl, hp⟩ := exists_curve θ v
  have h : OnSheet 2 (fun _ => s) (fun _ => g) (fun _ => t) (fun y => y) (p 0) :=
    ⟨contDiffAt_const, contDiffAt_id, hs,
      hg.cd.comp _ (contDiffAt_const.tx (cd_profile contDiffAt_const contDiffAt_id)),
      hg.sliced⟩
  have hd : DifferentiableAt ℝ (s.err u g t) (p 0) :=
    (h.err contDiffAt_const).differentiableAt (by decide)
  have hq := along (hs.diff_q _) hp rfl
  have hz := (hasDerivAt_const 0 t).tx ((along (s.diff_P _) hp rfl).tx (s.y_deriv hp))
  have hh := ham_along (z := fun x => s.site t (p x)) hg hz
    ((hasDerivAt_const 0 1).tx hq) (s.conormal_ne _)
  rw [(along hd hp rfl).unique
    ((hh.sub (hq.dotProduct (u.y_deriv hp))).sub (along (u.diff_P _) hp rfl))]
  rw [dot_tx, dotProduct_comm (tx 0 _), dot_tx_zero, hs.fderiv_P]
  rw [dotProduct_comm _ (s.G _ _ _), smul_eq_mul]
  unfold momRHS G conormal site
  rarith

/-! ## Material motion on the sheet -/

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {φ : E × F → G} {y : E} {z : F}

lemma partial_left (h : DifferentiableAt ℝ φ (y, z)) (v : E) :
    fderiv ℝ (fun x => φ (x, z)) y v = fderiv ℝ φ (y, z) (v, 0) := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const z y)
  have he := (h.hasFDerivAt.comp y hi).fderiv
  exact DFunLike.congr_fun he v

lemma partial_right (h : DifferentiableAt ℝ φ (y, z)) (w : F) :
    fderiv ℝ (fun x => φ (y, x)) z w = fderiv ℝ φ (y, z) (0, w) := by
  have hi := (hasFDerivAt_const y z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have he := (h.hasFDerivAt.comp z hi).fderiv
  exact DFunLike.congr_fun he w

lemma partials (h : DifferentiableAt ℝ φ (y, z)) (v : E) (w : F) :
    fderiv ℝ φ (y, z) (v, w) =
      fderiv ℝ (fun x => φ (x, z)) y v + fderiv ℝ (fun x => φ (y, x)) z w := by
  rw [partial_left h, partial_right h, ← map_add]
  rw [Prod.mk_add_mk, add_zero, zero_add]

end

namespace Slot

variable (s u : Slot a)

/-- Sheet phase. -/
def orbit (z : Slot a × V 2) : Phase := (z.1.profile z.2, z.1.normal z.2)

/-- Corresponding unit-momentum phase. -/
def lift (z : Slot a × V 2) := normed (orbit z)

def pos (z : Slot a × V 2) := z.1.profile z.2

lemma fderiv_profile (θ v : V 2) :
    fderiv ℝ s.profile θ v = tx (fderiv ℝ s.P θ v) (s.A *ᵥ v) := by
  have hd : DifferentiableAt ℝ s.profile θ :=
    cdDiff (cd_profile contDiffAt_const contDiffAt_id)
  obtain ⟨p, rfl, hp⟩ := exists_curve θ v
  exact (along hd hp rfl).unique ((along (s.diff_P _) hp rfl).tx (s.y_deriv hp))

lemma cd_pos (θ : V 2) : ContDiffAt ℝ k pos (s, θ) :=
  cd_profile contDiffAt_fst contDiffAt_snd

lemma fderiv_pos (θ v : V 2) :
    fderiv ℝ pos (s, θ) (u, v) = u.profile θ + fderiv ℝ s.profile θ v := by
  rw [partials (cdDiff (s.cd_pos θ))]
  apply congrArg (· + fderiv ℝ s.profile θ v)
  let L := linCL (lin_profile (a := a) θ)
  exact DFunLike.congr_fun (L.hasFDerivAt (x := s)).fderiv u

@[simp] lemma orbit_zero : orbit (s, 0) = s.ray := by simp [orbit, ray]

namespace OK
variable {s} (hs : s.OK)
include hs

lemma orbit_ne (θ : V 2) : (orbit (s, θ)).2 ≠ 0 := hs.normal_ne θ

lemma cd_orbit (θ : V 2) : ContDiffAt ℝ k orbit (s, θ) :=
  (s.cd_pos θ).prodMk (cd_normal contDiffAt_fst contDiffAt_snd hs)

lemma cd_lift (θ : V 2) : ContDiffAt ℝ k lift (s, θ) :=
  (cd_normed (hs.orbit_ne θ)).comp _ (hs.cd_orbit θ)

lemma material_pos (θ : V 2) (hg : Sliced (g (s.site t θ))) :
    fderiv ℝ pos (s, θ) (u, s.drift u g t θ) =
      Bichar.vel (g (s.site t θ)) (s.normal θ) - tx (s.err u g t θ) 0 := by
  let v := Bichar.vel (g (s.site t θ)) (s.conormal θ)
  have h : v 0 + s.q θ ⬝ᵥ s.G g t θ = s.h g t θ := by
    have hh : v ⬝ᵥ tx 1 (s.q θ) = s.h g t θ := by
      rw [dotProduct_comm]; exact dot_vel hg (s.conormal_ne θ)
    rw [dot_tx, mul_one, dotProduct_comm] at hh
    exact hh
  have e : tx (v 0) (s.G g t θ) = Bichar.vel (g (s.site t θ)) (s.conormal θ) := tx_sp v
  rw [normal, vel_smul _ _ (inv_pos.mpr hs.c_pos)]
  change _ = v - _
  rw [fderiv_pos, fderiv_profile, hs.fderiv_P, hs.mul_drift, profile, ← tx_add]
  change _ = Bichar.vel (g (s.site t θ)) (s.conormal θ) - _
  rw [← e, ← tx_sub, sub_zero, add_sub_cancel, err, ← h, dotProduct_sub]
  congr 1
  rarith

lemma material_q (θ : V 2) (hg : Regular g (s.site t θ)) :
    s.dq u θ + fderiv ℝ s.q θ (s.drift u g t θ) =
      sp (s.momRHS g t θ) - s.momRHS g t θ 0 • s.q θ +
        s.A⁻¹ᵀ *ᵥ grad (s.err u g t) θ := by
  rw [grad_err hs θ hg, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hs.unit_det,
    Matrix.transpose_one, Matrix.one_mulVec]
  abel

lemma fderiv_orbit (θ v : V 2) :
    fderiv ℝ orbit (s, θ) (u, v) =
      (fderiv ℝ pos (s, θ) (u, v), s.c⁻¹ • tx 0 (s.dq u θ + fderiv ℝ s.q θ v) -
        (u.c / s.c) • s.normal θ) := by
  let Q (z : Slot a × V 2) := z.1.q z.2
  have hd : DifferentiableAt ℝ Q (s, θ) :=
    cdDiff (cd_q contDiffAt_fst contDiffAt_snd hs)
  obtain ⟨p, e, hp⟩ := exists_curve s u
  have hQ : fderiv ℝ Q (s, θ) (u, v) = s.dq u θ + fderiv ℝ s.q θ v := by
    rw [partials hd]
    have h : DifferentiableAt ℝ (fun x => Q (x, θ)) s :=
      cdDiff (cd_q contDiffAt_id contDiffAt_const hs)
    subst s
    rw [(along h hp rfl).unique (deriv_q hs hp θ)]
  subst s
  obtain ⟨ℓ, rfl, hℓ⟩ := exists_curve θ v
  have h := hp.prodMk hℓ
  have ho := along (cdDiff (hs.cd_orbit _)) h rfl
  have hx := along (cdDiff (cd_pos _ _)) h rfl
  have hq := (hasDerivAt_const 0 1).tx (along hd h rfl)
  have hc := (lin_hasDerivAt lin_c hp).inv hs.c_pos.ne'
  rw [ho.unique (hx.prodMk (hc.smul hq)), hQ]
  congr 1
  dsimp [Q]
  rw [normal, smul_smul]
  rw [sq, neg_div, neg_smul]
  simp only [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, sub_eq_add_neg]

end OK

/-- Error from the scalar defect. -/
def forceErr (g : Met) (t : ℝ) (θ : V 2) : Phase :=
  (-tx (s.err u g t θ) 0,
    s.c⁻¹ • tx 0 (s.A⁻¹ᵀ *ᵥ grad (s.err u g t) θ))

private lemma slit (f : V 3) (q d : V 2) :
    tx 0 (sp f - f 0 • q + d) =
      f - f 0 • tx 1 q + tx 0 d := by
  conv_rhs => lhs; lhs; rw [← tx_sp f]
  rw [← tx_smul, mul_one, ← tx_sub, ← tx_add, sub_self, add_zero]

namespace OK
variable {s} (hs : s.OK)
include hs

lemma material_orbit (θ : V 2) (hg : Regular g (s.site t θ)) :
    fderiv ℝ orbit (s, θ) (u, s.drift u g t θ) =
      Bichar.field g (t, orbit (s, θ))
        - (s.momRHS g t θ 0 + u.c / s.c) • radial (orbit (s, θ)) + s.forceErr u g t θ := by
  rw [hs.fderiv_orbit, hs.material_pos u θ hg.sliced, hs.material_q u θ hg,
    slit, smul_add, smul_sub, smul_comm s.c⁻¹ (s.momRHS g t θ 0)]
  have hf : s.c⁻¹ • s.momRHS g t θ = force g (s.site t θ) (s.normal θ) :=
    (force_smul g _ _ (inv_pos.mpr hs.c_pos).le).symm
  rw [hf]
  apply Prod.ext
  · rw [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, radial, smul_zero, sub_zero]
    exact sub_eq_add_neg ..
  · rw [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, add_smul]
    exact (add_sub_right_comm ..).trans (congrArg (· + _) (sub_sub ..))

lemma material_lift (θ : V 2) (hg : Regular g (s.site t θ)) :
    fderiv ℝ lift (s, θ) (u, s.drift u g t θ) =
      pField g (t, lift (s, θ)) +
        fderiv ℝ normed (orbit (s, θ)) (s.forceErr u g t θ) := by
  have hn := hs.orbit_ne θ
  unfold lift
  rw [fderiv_fun_comp _ (cdDiff (cd_normed hn)) (cdDiff (hs.cd_orbit θ)),
    ContinuousLinearMap.comp_apply, hs.material_orbit u θ hg, map_add, map_sub, map_smul,
    fderiv_normed_radial hn, smul_zero, sub_zero, pField_normed hn]
  rfl

end OK
end Slot

lemma jet_grad {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ} {f g : V m → F} {x : V m} (h : EqJet (n + 1) f g x) :
    EqJet n (grad f) (grad g) x :=
  EqJet.pi h.pd

lemma jet_grad_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ} {f : V m → F} {x : V m} (h : EqJet (n + 1) f (fun _ => 0) x) :
    EqJet n (grad f) (fun _ => 0) x :=
  (jet_grad h).congr_right (.of_forall fun _ => (grad_const ..).symm)

lemma AlignedProfile.forceErr (ha : 2 ≤ a) (h : AlignedProfile s u g r t) :
    EqJet 1 (s.forceErr u g t) (fun _ => 0) 0 := by
  have he := h.scalar.of_le ha
  let F (v : ℝ × V 2) : Phase := (-tx v.1 0, s.c⁻¹ • tx 0 (s.A⁻¹ᵀ *ᵥ v.2))
  have hc (v : ℝ × V 2) : ContDiffAt ℝ (↑(1 : ℕ)) F v :=
    (contDiffAt_fst.tx contDiffAt_const).neg.prodMk
      (contDiffAt_const.fun_smul (contDiffAt_const.tx
        (contDiffAt_const.matrix_mulVec contDiffAt_snd)))
  refine (((he.of_le (by decide)).prodMk (jet_grad_zero he)).post (hc _)).congr_right ?_
  exact .of_forall fun _ => by simp [F, Prod.mk_zero_zero]

lemma normed_domain {e : Phase} (he : (t, e) ∈ domain g) :
    (t, normed e) ∈ domain g :=
  ⟨he.1, (rad_pos_iff.mp ((rad_dir he.2).symm ▸ zero_lt_one) : dir e.2 ≠ 0)⟩

lemma Good.orbit (hg : Good g t s) : (t, Slot.orbit (s, 0)) ∈ domain g := by
  refine ⟨?_, hg.ok.orbit_ne 0⟩
  rw [orbit_zero]; exact hg.reg

lemma Good.diff_pField (hg : Good g t s) :
    DifferentiableAt ℝ (fun e => pField g (t, e)) (lift (s, 0)) :=
  cdDiff ((cd1_pField (normed_domain hg.orbit)).comp _ (contDiffAt_const.prodMk contDiffAt_id))

lemma AlignedProfile.lift_jet (h : AlignedProfile s u g r t) (ha : 2 ≤ a)
    (hg : Good g t s) :
    EqJet 1 (fun θ => fderiv ℝ lift (s, θ) (u, s.drift u g t θ))
      (fun θ => pField g (t, lift (s, θ))) 0 := by
  let n : ℕ∞ω := ↑(1 : ℕ)
  have hn : n = 1 := Nat.cast_one
  have hp : ContDiffAt ℝ n (fun θ => pField g (t, lift (s, θ))) 0 := by
    rw [hn]
    exact (cd1_pField (normed_domain hg.orbit)).comp (f := fun θ => (t, lift (s, θ))) 0
      (contDiffAt_const.prodMk ((hg.ok.cd_lift _).comp _ (contDiffAt_const.prodMk contDiffAt_id)))
  have ho : ContDiffAt ℝ n (fun θ => orbit (s, θ)) 0 :=
    (hg.ok.cd_orbit _).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hd : ContDiffAt ℝ n (fun θ => fderiv ℝ normed (orbit (s, θ))) 0 :=
    ((cd_normed hg.orbit.2).fderiv_right le_rfl).comp (f := fun θ => orbit (s, θ)) 0 ho
  refine ((EqJet.refl hp).add ((EqJet.refl hd).clm_apply (h.forceErr ha))).congr ?_ ?_
  · have hc : ContinuousAt (fun θ => tx t (orbit (s, θ)).1) 0 :=
      (contDiffAt_const.tx ho.fst).continuousAt
    exact (hc.eventually hg.orbit.1.eventually).mono fun θ hθ =>
      hg.ok.material_lift u θ hθ
  · exact .of_forall fun _ => by simp

/-! ## Kinematic statements -/

variable {p : ℝ → Slot a}

lemma SheetLaw.ray_deriv (h : SheetLaw (p t) u g r t) (ha : 2 ≤ a) (hg : Good g t (p t))
    (hp : HasDerivAt p u t) :
    HasDerivAt (fun z => (p z).ray)
      (Bichar.field g (t, (p t).ray) + (0, r.κ • (p t).ray.2)) t := by
  have hv : (p t).momRHS g t 0 0 + u.c / (p t).c = -r.κ := by
    rw [h.scale, mul_div_cancel_left₀ _ hg.ok.c_pos.ne']
    change _ + ( -((p t).momRHS g t 0 0) - _) = _
    rarith
  have hm := hg.ok.material_orbit u 0 hg.orbit.1
  rw [h.toAlignedProfile.drift_zero, hv, (h.toAlignedProfile.forceErr ha).value, add_zero,
    orbit_zero, neg_smul, sub_neg_eq_add, radial, Prod.smul_mk, smul_zero] at hm
  have hd := along (cdDiff (hg.ok.cd_orbit _)) (hp.prodMk (hasDerivAt_const t 0)) rfl
  rw [hm] at hd
  simpa only [orbit_zero] using hd

namespace Slot.OK

variable (hs : s.OK)
include hs

lemma col_deriv (i : Fin 2) :
    s.col i = fderiv ℝ orbit (s, 0) (0, Pi.single i 1) :=
  partial_right (cdDiff (hs.cd_orbit 0)) (Pi.single i 1)

lemma col_formula (i : Fin 2) :
    s.col i = (fderiv ℝ s.profile 0 (Pi.single i 1),
      s.c⁻¹ • tx 0 (fderiv ℝ s.q 0 (Pi.single i 1))) := by
  have hz : s.dq 0 0 = 0 := by
    have hd := deriv_q hs (hasDerivAt_const (0 : ℝ) s) 0
    exact hd.unique (hasDerivAt_const ..)
  rw [hs.col_deriv, hs.fderiv_orbit, hz, zero_add, show (0 : Slot a).c = 0 from rfl, zero_div,
    zero_smul, sub_zero, ← partial_right (cdDiff (s.cd_pos _))]
  rfl

lemma col_fst (i : Fin 2) :
    (s.col i).1 = (s.DX 0).col i.succ := by
  rw [hs.col_formula, fderiv_profile, Matrix.mulVec_single_one]
  funext j
  rw [Matrix.col_apply, DX_is, sp_zero]
  rfl

lemma taut_col (i : Fin 2) : taut s.ray (s.col i) = 0 := by
  rw [taut, hs.col_fst, ← Matrix.mulVec_single_one]
  simpa [ray] using hs.normal_dot 0 (Pi.single i.succ 1)

lemma dtaut_col (i j : Fin 2) : dtaut (s.col i) (s.col j) = 0 := by
  rw [dtaut, hs.col_formula, hs.col_formula, sub_eq_zero]
  dsimp only [taut]
  simp only [fderiv_profile, smul_dotProduct, dot_tx, sp_tx]
  rw [hs.fderiv_q_symm]
  simp

lemma pCol_deriv (i : Fin 2) :
    s.pCol i = fderiv ℝ lift (s, 0) (0, Pi.single i 1) := by
  unfold lift pCol
  rw [fderiv_fun_comp _ (cdDiff (cd_normed (hs.orbit_ne _))) (cdDiff (hs.cd_orbit _)),
    ContinuousLinearMap.comp_apply, orbit_zero, hs.col_deriv]

end Slot.OK

/-- Differentiating a material-motion identity gives column evolution. -/
private lemma column_motion
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : ℝ → E} {u : E} (hp : HasDerivAt p u t)
    {L : E × F → G} (hc : ContDiffAt ℝ 2 L (p t, 0))
    {d : F → F} (hd : DifferentiableAt ℝ d 0) (hd0 : d 0 = 0)
    {R : G → G} (hr : DifferentiableAt ℝ R (L (p t, 0)))
    (hj : EqJet 1 (fun θ => fderiv ℝ L (p t, θ) (u, d θ)) (fun θ => R (L (p t, θ))) 0)
    (v : F) {b : ℝ} (he : fderiv ℝ d 0 v = b • v) :
    HasDerivAt (fun y => fderiv ℝ L (p y, 0) (0, v))
      (fderiv ℝ R (L (p t, 0)) (fderiv ℝ L (p t, 0) (0, v)) -
        b • fderiv ℝ L (p t, 0) (0, v)) t := by
  have hh := cdDiff (hc.fderiv_right le_rfl)
  obtain ⟨q, hz, hq⟩ := exists_curve 0 v
  have hq' := (hasDerivAt_const 0 (p t)).prodMk hq
  have hqz : (p t, q 0) = (p t, 0) := by rw [← hz]
  have h₁ := (along hh hq' hqz).clm_apply ((hasDerivAt_const 0 u).prodMk (along hd hq hz.symm))
  have hl := along (hc.differentiableAt (by decide)) hq' hqz
  have h₂ := along hr hl (congrArg L hqz)
  have ej₁ := (along (hj.left.differentiableAt (by simp)) hq hz.symm).unique h₁
  have ej₂ := (along (hj.right.differentiableAt (by simp)) hq hz.symm).unique h₂
  have he' : ((0 : E), fderiv ℝ d 0 v) = b • ((0 : E), v) := by rw [he, Prod.smul_mk, smul_zero]
  rw [← ej₂, ← hj.fderiv_eq le_rfl, ej₁]
  rw [← hz, hd0, he', map_smul, add_sub_cancel_right]
  have hh' := (along hh (hp.prodMk (hasDerivAt_const t 0)) rfl).clm_apply
    (hasDerivAt_const t (0, v))
  rw [map_zero, add_zero] at hh'
  rw [hc.isSymmSndFDerivAt (by simp) _ _]
  exact hh'

lemma AlignedProfile.pCol_deriv (h : AlignedProfile (p t) u g r t)
    (ha : 2 ≤ a) (hg : Good g t (p t)) (hp : HasDerivAt p u t) (i : Fin 2) :
    HasDerivAt (fun z => (p z).pCol i)
      (fderiv ℝ (fun e => pField g (t, e)) (normed (p t).ray) ((p t).pCol i) -
        r.b i • (p t).pCol i) t := by
  have hd := h.motion.left.differentiableAt (by simp)
  have he : fderiv ℝ ((p t).drift u g t) 0 (Pi.single i 1) =
      r.b i • Pi.single i 1 := by
    obtain ⟨q, hz, hq⟩ := exists_curve (0 : V 2) (Pi.single i 1)
    rw [h.motion.fderiv_eq le_rfl,
      (along (h.motion.right.differentiableAt (by simp)) hq hz.symm).unique (hq.const_mul r.b)]
    funext j
    by_cases hji : j = i <;> simp [hji]
  rw [hg.ok.pCol_deriv, ← orbit_zero]
  exact (column_motion hp (hg.ok.cd_lift 0) hd h.drift_zero hg.diff_pField
    (h.lift_jet ha hg) _ he).congr_of_eventuallyEq
    ((hp.continuousAt.eventually hg.ok.eventually).mono fun _ ho => ho.pCol_deriv i)

lemma cd_slopeOf {p : V 3} (hp : p 0 ≠ 0) : ContDiffAt ℝ k slopeOf p := by
  let L : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact (L.contDiff.contDiffAt.inv hp).fun_smul contDiffAt_id.sp

lemma fderiv_slopeOf {p : V 3} (hp : p 0 ≠ 0) (v : V 3) :
    fderiv ℝ slopeOf p v = (p 0)⁻¹ • (sp v - v 0 • slopeOf p) := by
  obtain ⟨q, rfl, h⟩ := exists_curve p v
  have h₁ := along (cdDiff (cd_slopeOf hp)) h rfl
  have h₂ : HasDerivAt (fun z => q z 0) (v 0) 0 :=
    (ContinuousLinearMap.proj 0 : V 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h
  rw [h₁.unique ((h₂.inv hp).smul h.sp), slopeOf, smul_sub, neg_div,
    neg_smul, sub_eq_add_neg, smul_smul (v 0), smul_smul]
  have h3 : v 0 / (q 0 0)^2 = (q 0 0)⁻¹ * (v 0 * (q 0 0)⁻¹) := by
    simp only [sq, div_eq_mul_inv, mul_inv_rev]
    rw [mul_left_comm]
  rw [h3]
  rfl

lemma AlignedProfile.dq_zero (h : AlignedProfile s u g r t)
    (ha : 2 ≤ a) (hg : Good g t s) :
    s.dq u 0 = fderiv ℝ slopeOf (s.conormal 0) (s.momRHS g t 0) := by
  have hq := hg.ok.material_q u 0 hg.orbit.1
  rw [h.drift_zero, map_zero, add_zero, (jet_grad_zero (h.scalar.of_le ha)).value,
    Matrix.mulVec_zero, add_zero] at hq
  rw [hq, fderiv_slopeOf (by exact one_ne_zero), slopeOf]
  simp [conormal]

lemma Slot.OK.pCol_fst (hs : s.OK) (i : Fin 2) : (s.pCol i).1 = (s.col i).1 := by
  rw [pCol, fderiv_normed (e := s.ray) (hs.normal_ne 0)]

lemma vel_variation {e : Phase} (he : (t, e) ∈ domain g) (v : Phase) :
    (fderiv ℝ (fun j => pField g (t, j)) (normed e) (fderiv ℝ normed e v)).1 =
      fderiv ℝ (fun j : Phase => Bichar.vel (g (tx t j.1)) j.2) e v := by
  obtain ⟨q, rfl, h⟩ := exists_curve e v
  have hp := cdDiff ((cd1_pField (normed_domain he)).comp _ (contDiffAt_const.prodMk contDiffAt_id))
  have hn := along (cdDiff (cd_normed he.2)) h rfl
  have hv : DifferentiableAt ℝ (fun j : Phase => Bichar.vel (g (tx t j.1)) j.2) (q 0) :=
    cdDiff (((cd1_field he).comp _ (contDiffAt_const.prodMk contDiffAt_id)).fst)
  apply HasDerivAt.unique _ (along hv h rfl)
  refine (deriv_fst (along hp hn rfl)).congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.snd.eventually_ne he.2] with z hz
  dsimp only [Function.comp_def, id_eq]
  rw [pField_normed hz, pField_fst hz]

lemma SheetLaw.kinematic (h : SheetLaw (p t) u g r t)
    (ha : 2 ≤ a) (hg : Good g t (p t)) (hp : HasDerivAt p u t) :
    Kinematic g r p t := by
  have hor : (t, (p t).ray) ∈ domain g := by rw [← orbit_zero]; exact hg.orbit
  have hr := h.ray_deriv ha hg hp
  refine ⟨?_, hr, ?_, ?_⟩
  · have hf := deriv_fst hr
    rw [Prod.fst_add, add_zero] at hf
    exact (hasDerivAt_id' t).tx hf
  · have hd := deriv_q hg.ok hp 0
    rw [h.toAlignedProfile.dq_zero ha hg, momRHS, site_zero] at hd
    exact hd
  · intro i
    have hc := deriv_fst (h.toAlignedProfile.pCol_deriv ha hg hp i)
    rw [Prod.fst_sub, Prod.smul_fst, hg.ok.pCol_fst, pCol, vel_variation hor] at hc
    exact hc.congr_of_eventuallyEq
      ((hp.continuousAt.eventually hg.ok.eventually).mono fun _ ho => (ho.pCol_fst i).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
