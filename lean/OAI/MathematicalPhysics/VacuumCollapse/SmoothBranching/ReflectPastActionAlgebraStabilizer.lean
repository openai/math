module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Slot algebra and generating-family tensors for the action

Foundational slot identities for the regular action in ADS (`xlocal` §§1–2).
All are finite-dimensional, independent of the operator theory.

Includes polarization, symmetry and current identities for the
regular action, and the expansion at the pump.

Besides the stabilizer, pairing and error contracts, this includes the key
transversality calculation for the generating family (Lemma
`Internal.transverse_onto`) and the consequence `Internal.canonical_iff`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.Action
open scoped Extensions.Matrix PolyFamily RealArith VRing
open CEFE Matrix
open scoped ContDiff
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

-- A few grading lemmas to speed up regularity and linearity proofs
-- here and later.

poly_compile [
  skewTractor, AtI.projectAlg, AtI.project, legPart,
  pair22, bCouple, Generator.pCoord, Generator.bCoord,
  Generator.timeFlip, Generator.cartan, Generator.transverse,
  Generator.entry, Generator.dentry, Generator.form,
  AtI.quadratic, AtI.current, AtI.contact, pairBracket, AtI.triple, AtI.quart,
  AtI.defectB, AtI.defect, algWeight, AtI.pushA, pushB, AtI.pushError
]

/-! ## Stabilizer -/

theorem skewTractor_act (J K I : Tcr) :
    (skewTractor J K).act I = K.dot I • J - J.dot I • K := by
  vring

theorem unit_tractor (p : ESU) : (ESU.I₀ p).dot (ESU.I₀ p) = 1 := by
  calc
    _ = p.2.1 ⬝ᵥ p.2.1 := by
      rw [dotProduct, Fin.sum_univ_four]
      vring
    _ = 1 := p.2.2

namespace Internal

lemma skewTractor_pair (J K : Tcr) (a : TAlg) :
    algPair (skewTractor J K) a = J.dot (a.act K) := by
  vring

lemma skew_zero (I : Tcr) : skewTractor 0 I = 0 :=
  (plin% (fun J => skewTractor J I)).map_zero

lemma dot_act (a : TAlg) (I : Tcr) : (a.act I).dot I = 0 := by
  vring

lemma algPair_comm (a b : TAlg) : algPair a b = algPair b a := by
  vring

lemma projectAlg_act (p : ESU) (a : TAlg) : (projectAlg p a).act (ESU.I₀ p) = 0 := by
  rw [projectAlg, AtI.projectAlg, (plin% (fun x : TAlg => x.act (ESU.I₀ p))).map_sub,
    skewTractor_act, dot_act, unit_tractor, one_smul, zero_smul, sub_zero, sub_self]

lemma projectAlg_eq {p : ESU} {a : TAlg} (h : a.act (ESU.I₀ p) = 0) :
    projectAlg p a = a := by
  rw [projectAlg, AtI.projectAlg, h, skew_zero, sub_zero]

lemma algPair_lin (b : TAlg) : IsLinearMap ℝ (fun a => algPair a b) := by poly_fam

lemma tcr_dot_comm (I J : Tcr) : I.dot J = J.dot I := by vring

lemma projectAlg_pair (p : ESU) (a b : TAlg) :
    algPair (projectAlg p a) b = algPair a (projectAlg p b) := by
  rw [algPair_comm a]
  unfold projectAlg AtI.projectAlg
  rw [(algPair_lin b).map_sub, (algPair_lin a).map_sub, skewTractor_pair, skewTractor_pair,
    algPair_comm, tcr_dot_comm]

lemma projectAlg_lin (p : ESU) : IsLinearMap ℝ (projectAlg p) := by poly_fam

lemma project_lin (p : ESU) : IsLinearMap ℝ (project p) := by poly_fam

lemma couple_act (I : Tcr) (m : CEFE.Slot) :
    (couple I m).act I = 0 := by
  vring

lemma bCouple_lin (I : Tcr) : IsLinearMap ℝ (bCouple I) := by poly_fam

lemma bCouple_act (I : Tcr) (m : CEFE.Slot) :
    (bCouple I m).act I = 0 := couple_act I _

lemma get_map₂ {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    {f : E → F} (hf : IsLinearMap ℝ f) (x : Two E) (i j : Fin 4) :
    (map₂ f x).get i j = f (x.get i j) := by
  have h : map₂ f x = two (fun i j => f (x.get i j)) := by
    exact Prod.ext (ext3 rfl rfl rfl) (ext3 rfl rfl rfl)
  rw [h]
  exact get_two (fun i j => by rw [x.get_flip, hf.map_neg]) i j

/-- Fixed-slot conditions on a single row. -/
def FixOne (p : ESU) (x : Frm TAlg) : Prop :=
  ∀ i, (x i).act (ESU.I₀ p) = 0

def FixTwo (p : ESU) (x : Two TAlg) : Prop :=
  ∀ i j, (x.get i j).act (ESU.I₀ p) = 0

def projectOne (p : ESU) (x : Frm TAlg) := projectAlg p ∘ x
def projectTwo (p : ESU) := map₂ (projectAlg p)

lemma projectOne_lin (p : ESU) : IsLinearMap ℝ (projectOne p) := by poly_fam
lemma projectTwo_lin (p : ESU) : IsLinearMap ℝ (projectTwo p) := by poly_fam

lemma projectOne_fix (p : ESU) (x) : FixOne p (projectOne p x) :=
  fun _ => projectAlg_act p _

lemma projectTwo_fix (p : ESU) (x) : FixTwo p (projectTwo p x) := by
  intro i j
  rw [projectTwo, get_map₂ (projectAlg_lin p)]
  apply projectAlg_act

lemma FixOne.eq {p x} (h : FixOne p x) : projectOne p x = x :=
  funext fun i => projectAlg_eq (h i)

lemma FixTwo.eq {p x} (h : FixTwo p x) : projectTwo p x = x :=
  Two.ext fun i j =>
    (get_map₂ (projectAlg_lin p) _ _ _).trans (projectAlg_eq (h i j))

lemma fixOne_iff {p x} : FixOne p x ↔ projectOne p x = x :=
  ⟨FixOne.eq, fun h => h ▸ projectOne_fix p x⟩

lemma FixOne.zero (p) : FixOne p 0 := fixOne_iff.mpr (projectOne_lin p).map_zero

lemma FixOne.add {p x y} (hx : FixOne p x) (hy : FixOne p y) : FixOne p (x + y) := by
  rw [fixOne_iff, (projectOne_lin p).map_add, hx.eq, hy.eq]

lemma FixOne.sub {p x y} (hx : FixOne p x) (hy : FixOne p y) : FixOne p (x - y) := by
  rw [fixOne_iff, (projectOne_lin p).map_sub, hx.eq, hy.eq]

lemma FixOne.neg {p x} (hx : FixOne p x) : FixOne p (-x) := by
  rw [fixOne_iff, (projectOne_lin p).map_neg, hx.eq]

lemma FixOne.smul {p x} (hx : FixOne p x) (t : ℝ) : FixOne p (t • x) := by
  rw [fixOne_iff, (projectOne_lin p).map_smul, hx.eq]

lemma fixOne {p : ESU} {x} (h : Admissible p x) : FixOne p x.a := h.a

lemma fixTwo_iff {p x} : FixTwo p x ↔ projectTwo p x = x :=
  ⟨FixTwo.eq, fun h => h ▸ projectTwo_fix p x⟩

lemma FixTwo.zero (p) : FixTwo p 0 := fixTwo_iff.mpr (projectTwo_lin p).map_zero

lemma FixTwo.add {p x y} (hx : FixTwo p x) (hy : FixTwo p y) : FixTwo p (x + y) := by
  rw [fixTwo_iff, (projectTwo_lin p).map_add, hx.eq, hy.eq]

lemma FixTwo.sub {p x y} (hx : FixTwo p x) (hy : FixTwo p y) : FixTwo p (x - y) := by
  rw [fixTwo_iff, (projectTwo_lin p).map_sub, hx.eq, hy.eq]

lemma FixTwo.neg {p x} (hx : FixTwo p x) : FixTwo p (-x) := by
  rw [fixTwo_iff, (projectTwo_lin p).map_neg, hx.eq]

lemma FixTwo.smul {p x} (hx : FixTwo p x) (t : ℝ) : FixTwo p (t • x) := by
  rw [fixTwo_iff, (projectTwo_lin p).map_smul, hx.eq]

lemma fixTwo {p : ESU} {x} (h : Admissible p x) : FixTwo p x.b := h.b

lemma project_admissible (p : ESU) (u : Phase) : Admissible p (project p u) :=
  ⟨projectOne_fix p u.a, projectTwo_fix p u.b⟩

lemma project_eq {p : ESU} {u : Phase} (h : Admissible p u) : project p u = u :=
  Prod.ext (fixOne h).eq (Prod.ext (fixTwo h).eq rfl)

/-- Admissibility is the linear constraint of being projected. -/
lemma admissible_iff (p : ESU) (u : Phase) :
    Admissible p u ↔ project p u = u :=
  ⟨project_eq, fun h => h ▸ project_admissible p u⟩

lemma bCoord_act (I : Tcr) (x : Two CEFE.Slot) (i j) :
    ((Generator.bCoord I x).get i j).act I = 0 := by
  rw [Generator.bCoord, get_map₂ (bCouple_lin I)]
  apply bCouple_act

lemma good_admissible {p : ESU} {u : Phase} (h : u.Good p) : Admissible p u := by
  refine ⟨h.fixes, fun i j => ?_⟩
  rw [h.dual]
  exact bCoord_act (ESU.I₀ p) (u.split p).m i j

end Internal
open Internal

theorem makeStabilizerAPI : StabilizerAPI where
  good_admissible := good_admissible
  zero p := (admissible_iff ..).mpr (project_lin p).map_zero
  add {p} _ _ hu hv := by
    rw [admissible_iff, (project_lin p).map_add, project_eq hu, project_eq hv]
  sub {p} _ _ hu hv := by
    rw [admissible_iff, (project_lin p).map_sub, project_eq hu, project_eq hv]
  smul {p} _ _ hu := by
    rw [admissible_iff, (project_lin p).map_smul, project_eq hu]
  project_lin := project_lin
  project_admissible := project_admissible
  project_eq := project_eq
  projectAlg_lin := projectAlg_lin
  projectAlg_act := projectAlg_act
  projectAlg_eq := projectAlg_eq
  projectAlg_pair := projectAlg_pair
  project_smooth := by poly_fam
  projectAlg_smooth := by poly_fam

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makeStabilizerAPI

/-! ## Pairings -/

namespace Internal

lemma background_leg : legPart ESU.A₀ = 1 := by
  funext i j
  rw [Matrix.one_apply]
  change ESU.leg j i = _
  rw [ESU.leg, Pi.single_apply]

lemma solder_eq (u : Phase) : u.solder = 1 + legPart u.a :=
  congrArg (· + legPart u.a) background_leg

lemma pair22_comm (x y : Two TAlg) : pair22 x y = pair22 y x := by
  unfold pair22 w22
  refine congrArg sum3 (funext fun i => ?_)
  rw [add_comm, algPair_comm (x.2 i), algPair_comm (x.1 i)]

lemma br_skew (a b : TAlg) : a.br b = -b.br a := by vring

lemma w11_br_comm (A B : Frm TAlg) : w11 TAlg.br A B = w11 TAlg.br B A := by
  refine congrArg two (funext fun i => funext fun j => ?_)
  rw [br_skew (A i), br_skew (A j), neg_sub_neg]

/-- The square as the polarized bracket with factor 1/2. -/
lemma tSquare_eq (A : Frm TAlg) : tSquare A = (2 : ℝ)⁻¹ • w11 TAlg.br A A := by
  rw [w11, ← (plin% (@two TAlg)).map_smul]
  refine congrArg two (funext fun i => funext fun j => ?_)
  rw [Pi.smul_apply, Pi.smul_apply, br_skew (A j), sub_neg_eq_add,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

end Internal

theorem makePairingAPI : PairingAPI where
  legPart_lin := by poly_fam
  solder_eq := solder_eq
  solder_smooth := by poly_fam
  algPair_bil := by poly_fam
  algPair_comm := algPair_comm
  pair22_bil := by poly_fam
  pair22_comm := pair22_comm
  pair13_bil := by poly_fam
  pairBracket_bil _ := by poly_fam
  pairBracket_lin _ _ := by poly_fam
  pairBracket_comm b _ _ := congrArg (pair22 b) (w11_br_comm ..)
  pairBracket_smooth := by poly_fam
  moment_bil := by poly_fam
  defectB_bil := by poly_fam
  defectB_congr p _ _ hG hH := by
    unfold defectB AtI.defectB
    rw [hG, hH]
  defect_bil _ := by poly_fam
  defect_smooth := by poly_fam

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makePairingAPI

/-! ## Slot Euclidean pairings -/

namespace Pack

theorem dot_scalar (x y) : scalar x ⬝ᵥ scalar y = x * y := by
  rw [dotProduct, Fintype.sum_unique]
  rfl

variable {E F I J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype I] [Fintype J]
  (e : E ≃ₗ[ℝ] (I → ℝ)) (f : F ≃ₗ[ℝ] (J → ℝ))

theorem dot_prod (x y) :
    prod e f x ⬝ᵥ prod e f y =
      e x.1 ⬝ᵥ e y.1 + f x.2 ⬝ᵥ f y.2 := by
  rw [dotProduct, Fintype.sum_sum_type]
  rfl

theorem dot_pi (K : Type) [Fintype K] (x y) :
    pi K e x ⬝ᵥ pi K e y =
      ∑ i, e (x i) ⬝ᵥ e (y i) := by
  rw [dotProduct, Fintype.sum_prod_type]
  rfl

theorem dot_one (x y) :
    one e x ⬝ᵥ one e y =
      ∑ i, e (x i) ⬝ᵥ e (y i) := dot_pi ..

theorem dot_two (x y) :
    two e x ⬝ᵥ two e y =
      (∑ i, e (x.1 i) ⬝ᵥ e (y.1 i)) + ∑ i, e (x.2 i) ⬝ᵥ e (y.2 i) := by
  rw [two, dot_prod, dot_pi, dot_pi]

theorem dot_lor (x y) :
    lor x ⬝ᵥ lor y =
      x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2 := dot_prod (flat 3) (flat 3) x y

set_option backward.isDefEq.respectTransparency.types false in
theorem dot_alg (x y) :
    alg x ⬝ᵥ alg y =
      x.lam * y.lam +
      (x.e ⬝ᵥ y.e + (x.p ⬝ᵥ y.p + lor x.γ ⬝ᵥ lor y.γ)) := by
  change prod scalar (prod (flat 4) (prod (flat 4) lor)) x ⬝ᵥ
    prod scalar (prod (flat 4) (prod (flat 4) lor)) y = _
  rw [dot_prod, dot_prod, dot_prod, dot_scalar]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem dot_phase (x y) :
    phase x ⬝ᵥ phase y =
      one alg x.a ⬝ᵥ one alg y.a +
      (two alg x.b ⬝ᵥ two alg y.b +
      (one lor x.c ⬝ᵥ one lor y.c +
      two lor x.F ⬝ᵥ two lor y.F)) := by
  let e := prod (one alg) (prod (two alg) (prod (one lor) (two lor)))
  change e x ⬝ᵥ e y = _
  unfold e
  rw [dot_prod, dot_prod, dot_prod]
  rfl

theorem dot_state (x y) :
    state x ⬝ᵥ state y =
      phase x.vals ⬝ᵥ phase y.vals +
      one (one alg) x.grad ⬝ᵥ one (one alg) y.grad :=
  dot_prod phase (one (one alg)) x y

end Pack

theorem dot_algWeight (a b) :
    Pack.alg a ⬝ᵥ Pack.alg (algWeight b) = algPair a b := by
  rw [Pack.dot_alg, Pack.dot_lor]
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]
  vring

/-- The weighted push of the curvature defect. -/
theorem dot_pushB (b F) :
    Pack.two Pack.alg b ⬝ᵥ Pack.two Pack.alg (pushB F) = bias * pair22 b F := by
  rw [pushB, map_smul, dotProduct_smul, smul_eq_mul]
  apply congrArg (bias * ·)
  rw [Pack.dot_two, pair22, w22, sum3_eq, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => dot_algWeight ..)
    (Finset.sum_congr rfl fun i _ => dot_algWeight ..)

theorem dot_pushA (A p G H) :
    Pack.one Pack.alg A ⬝ᵥ Pack.one Pack.alg (pushA p G H) =
      bias * w13 algPair A (fun i => bCouple (ESU.I₀ p) (G i, H i)) := by
  rw [Pack.dot_one, w13, sum4_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pushA, AtI.pushA, map_smul, dotProduct_smul, dot_algWeight, smul_eq_mul]

theorem dot_pushError (p r v) :
    Pack.phase v ⬝ᵥ Pack.phase (pushError p r) = bias * defect p r v := by
  have zero {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
      (e : E ≃ₗ[ℝ] (I → ℝ)) (x : E) : e x ⬝ᵥ e 0 = 0 := by rw [map_zero, dotProduct_zero]
  calc
    _ = bias * w13 algPair v.a (defectB p r) + (bias * pair22 v.b r.F + (0 + 0)) :=
      (Pack.dot_phase v (pushError p r)).trans <|
        congrArg₂ (· + ·) (dot_pushA v.a p r.G r.H) <|
          congrArg₂ (· + ·) (dot_pushB v.b r.F) (congrArg₂ (· + ·) (zero ..) (zero ..))
    _ = _ := by
      rw [add_zero, add_zero, add_comm, ← mul_add]
      rfl

theorem makeErrorAPI : ErrorAPI where
  pushA_bil := by poly_fam
  pushB_lin := by poly_fam
  pushError_lin _ := by poly_fam
  pushError_smooth := by poly_fam
  pushError_pair := dot_pushError

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makeErrorAPI

namespace Internal

/-! ## Nondegeneracy

The pairings detect even the stabilizer by stabilized tests, because
projection onto it is orthogonal. No positivity property is needed here.
-/

lemma projectOne_pair (p x y) :
    w13 algPair (projectOne p x) y = w13 algPair x (projectOne p y) :=
  congrArg sum4 (funext fun _ => projectAlg_pair ..)

lemma projectTwo_pair (p x y) :
    pair22 (projectTwo p x) y = pair22 x (projectTwo p y) :=
  congrArg sum3 (funext fun _ => congrArg₂ (· + ·) (projectAlg_pair ..) (projectAlg_pair ..))

lemma algPair_zero_left (y) : algPair 0 y = 0 := (algPair_lin y).map_zero

lemma algWeight_involutive (x) : algWeight (algWeight x) = x := by vring

lemma algPair_detect {y} (h : ∀ x, algPair x y = 0) : y = 0 := by
  have g : algPair y (algWeight y) = 0 := (algPair_comm ..).trans (h _)
  rw [← dot_algWeight, algWeight_involutive] at g
  exact Pack.alg.injective ((dotProduct_self_eq_zero.mp g).trans (map_zero Pack.alg).symm)

lemma algPair_sum_detect {n} {y : Fin n → TAlg}
    (h : ∀ x : Fin n → TAlg, ∑ i, algPair (x i) (y i) = 0) : y = 0 := by
  funext i
  refine algPair_detect (fun a => ?_)
  specialize h (Pi.single i a)
  rw [Finset.sum_eq_single i, Pi.single_eq_same] at h
  · exact h
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, algPair_zero_left]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

lemma pair13_detect {y} (h : ∀ x, w13 algPair x y = 0) : y = 0 :=
  algPair_sum_detect fun x => (sum4_eq _).symm.trans (h x)

lemma pair22_detect {y} (h : ∀ x, pair22 x y = 0) : y = 0 := by
  refine Prod.ext (algPair_sum_detect ?_) (algPair_sum_detect ?_) <;> intro x
  · specialize h (0, x)
    simpa only [pair22, w22, sum3_eq, Pi.zero_apply, algPair_zero_left, zero_add] using h
  · specialize h (x, 0)
    simpa only [pair22, w22, sum3_eq, Pi.zero_apply, algPair_zero_left, add_zero] using h

lemma FixOne.detect {p y} (hy : FixOne p y)
    (h : ∀ x, FixOne p x → w13 algPair x y = 0) : y = 0 := by
  refine pair13_detect fun x => ?_
  rw [← hy.eq, ← projectOne_pair]
  exact h _ (projectOne_fix _ _)

lemma FixTwo.detect {p y} (hy : FixTwo p y)
    (h : ∀ x, FixTwo p x → pair22 x y = 0) : y = 0 := by
  refine pair22_detect fun x => ?_
  rw [← hy.eq, ← projectTwo_pair]
  exact h _ (projectTwo_fix _ _)

end Internal

/-! ## The two slot coordinates

The high and middle fields jointly have two stabilizer-valued coordinates:
the curvature coordinate `couple` and the conjugate coordinate `bCouple`.
The former occurs in the coupling to the Cartan curvature in the equations
of motion; the latter gives the value of the independent variable `b` on
shell.

We will need their joint injectivity, their ambient symplectic pairing, and a
transverse combination of their two-form versions that gives independent
coordinates.
-/

namespace Internal
open Generator

variable (p : ESU)

/-- Adjoint of `couple (ESU.I₀ p)`, using on TAlg the inner product from the
Cartan involution; on slots use Euclidean coordinates weighting the
`LorAlg` part by 2. -/
def dec (a : TAlg) : CEFE.Slot :=
  let I := ESU.I₀ p
  let r := space I.n
  let g : LorAlg := (a.p 0 • r, cross r (space a.p))
  (g - I.s • a.γ, a.lam • I.n + I.s • a.e - I.Ω • a.p,
   join (dot a.γ.2 r) (cross r a.γ.1))

lemma decoder (m : CEFE.Slot) :
    dec p (couple (ESU.I₀ p) m) - starSlot (dec p (bCouple (ESU.I₀ p) m)) = m := by
  vring_mod [m, unit_tractor p]

lemma joint {m n : CEFE.Slot}
    (h : couple (ESU.I₀ p) m = couple (ESU.I₀ p) n)
    (h' : bCouple (ESU.I₀ p) m = bCouple (ESU.I₀ p) n) : m = n := by
  rw [← decoder p m, ← decoder p n, h, h']

lemma couple_feed (I : Tcr) (v : V 4) : couple I (feed I v) = 0 := by
  vring

lemma bCouple_feed (v : V 4) :
    bCouple (ESU.I₀ p) (feed (ESU.I₀ p) v) = projectAlg p (0, 0, v, 0) := by
  vring_mod [unit_tractor p]

set_option backward.isDefEq.respectTransparency.types false in
/-- The current couples with the solder of the connection variation. -/
lemma pair_feed {a : TAlg} (ha : a.act (ESU.I₀ p) = 0) (v) :
    algPair a (bCouple (ESU.I₀ p) (feed (ESU.I₀ p) v)) = mdot a.e v := by
  rw [bCouple_feed, ← projectAlg_pair, projectAlg_eq ha]
  vring

lemma algPair_br (a b c : TAlg) :
    algPair (a.br b) c = algPair a (b.br c) := by vring

/-- The canonical skew pairing of the two middle slots. -/
def skewHP (x y : HP) := mdot x.1 y.2 - mdot x.2 y.1

lemma pair_skew (I : Tcr) (m n : CEFE.Slot) :
    algPair (bCouple I m) (couple I n) -
      algPair (bCouple I n) (couple I m) =
      I.dot I * skewHP m.2 n.2 := by
  vring

lemma cartan_pair (a b) : algPair a (cartan b) = algPair b (cartan a) := by
  vring

lemma transverse_pair (a b) :
    pair22 a (transverse b) = pair22 b (transverse a) := by
  have aux (x y : TAlg) : algPair x (-cartan y) = algPair y (-cartan x) := by
    have l (x) : IsLinearMap ℝ (algPair x) := by poly_fam
    rw [(l x).map_neg, (l y).map_neg, cartan_pair]
  exact congrArg sum3 (funext fun i => congrArg₂ (· + ·) (aux ..) (cartan_pair ..))

/-! ### Transversality

Write `P` for couple, `B` for bCouple, `θ` for cartan. The two-form combination
is `P - transverse ∘ B`, i.e., on electric/magnetic pairs,
```
(m,n) ↦ (P m - θ (B n), P n + θ (B m)).
```
We will need to prescribe this combination arbitrarily in the
stabilizer-valued two-forms, with slots constrained to the kinetic plane.

First work one pair at a time. The combination sees both Lorentz ("high")
slots but only a certain mixture of the HP ("middle") slots:
```
mix = m.hp + twist n.hp
```
These data give an isometry to a pair of stabilizers in the positive metrics
(Lorentz slot weight 2 as in `dec`); in particular we can prescribe those
data by applying the adjoint to our desired output. We verify the needed
direction directly by polynomial identities.
-/

def twist (x : HP) : HP := (timeFlip x.2, -timeFlip x.1)

def mixed (u v : TAlg) : CEFE.Slot :=
  dec p u - starSlot (dec p (cartan v))

lemma mixed_decode (u v : TAlg) {x y : HP}
    (h : x + twist y = (mixed p u v).2) :
    let m : CEFE.Slot := ((mixed p u v).1, x)
    let n : CEFE.Slot := ((mixed p v (-u)).1, y)
    (couple (ESU.I₀ p) m - cartan (bCouple (ESU.I₀ p) n),
     couple (ESU.I₀ p) n + cartan (bCouple (ESU.I₀ p) m)) =
      (projectAlg p u, projectAlg p v) := by
  rw [eq_sub_of_add_eq h]
  dsimp only
  vring_mod [u, v, y, unit_tractor p]

/-- On the kinetic plane this is the part controlling transversality. -/
def kinMix (e : Mat 4 4) (c : Frm LorAlg) : Fin 3 → HP :=
  let k := kinetic e.col c
  fun i => k.1 i + twist (k.2 i)

lemma kinMix_bil : IsBilinearMap ℝ kinMix := by poly_fam

lemma kinMix_one {c} (h : kinMix 1 c = 0) : c = 0 := by
  vring_mod [h]

open Module Filter
open scoped Topology

private lemma eventually_surjective
    {U V W : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {b : U → V → W} (hb : IsBilinearMap ℝ b)
    (hd : finrank ℝ V = finrank ℝ W)
    {u : U} (hu : ∀ v, b u v = 0 → v = 0) :
    ∀ᶠ x in 𝓝 u, Function.Surjective (b x) := by
  let B : U →L[ℝ] V →L[ℝ] W :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp hb.toLinearMap).toContinuousLinearMap
  have i : Function.Injective ⇑(B u).toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hu)
  have h : ∀ᶠ x in 𝓝 u, Function.Injective (B x) :=
    (ContinuousLinearMap.isOpen_injective.preimage B.continuous).mem_nhds i
  exact h.mono fun x hx =>
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (B x).toLinearMap)).mp hx

theorem kinMix_onto : ∀ᶠ e in 𝓝 1, Function.Surjective (kinMix e) := by
  apply eventually_surjective kinMix_bil _ (fun _ => kinMix_one)
  apply LinearEquiv.finrank_eq
  exact {
    toFun := fun x i => (fun j => (x j).1 i, fun j => (x j).2 i)
    invFun := fun y j => (fun i => (y i).1 j, fun i => (y i).2 j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

private lemma transverse_ext (s : Two CEFE.Slot) (z : Two TAlg) (I : Tcr)
    (h : ∀ i,
      (couple I (s.1 i) - cartan (bCouple I (s.2 i)),
       couple I (s.2 i) + cartan (bCouple I (s.1 i))) = (z.1 i, z.2 i)) :
    pCoord I s - transverse (bCoord I s) = z := by
  refine Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => ?_)
  exact (sub_neg_eq_add _ _).trans (congrArg Prod.snd (h i))

/-- Uniform transversality. The neighborhood is independent of the
base point because `kinMix` is. -/
lemma transverse_onto {e} (hs : Function.Surjective (kinMix e)) (z : Two TAlg) :
    ∃ v : Phase, v.a = 0 ∧ v.b = 0 ∧
      pCoord (ESU.I₀ p) (v.plane e) - transverse (bCoord (ESU.I₀ p) (v.plane e)) =
        map₂ (projectAlg p) z := by
  let m i := mixed p (z.1 i) (z.2 i)
  let n i := mixed p (z.2 i) (-z.1 i)
  obtain ⟨c, hc⟩ := hs fun i => (m i).2
  refine ⟨(0, 0, c, fun i => (m i).1, fun i => (n i).1), rfl, rfl, ?_⟩
  let k := kinetic e.col c
  apply transverse_ext
  intro i
  exact mixed_decode p (z.1 i) (z.2 i)
    (x := k.1 i) (y := k.2 i) (congrFun hc i)

/-- Canonical 2-form at the given solder. -/
def canonical (e : Mat 4 4) (u : Phase) :=
  bCoord (ESU.I₀ p) (u.plane e)

def coupling (e : Mat 4 4) (u : Phase) :=
  pCoord (ESU.I₀ p) (u.plane e)

lemma canonical_fix (e u) : FixTwo p (canonical p e u) :=
  bCoord_act (ESU.I₀ p) _

lemma couple_lin (I : Tcr) : IsLinearMap ℝ (couple I) := by poly_fam

lemma coupling_fix (e u) : FixTwo p (coupling p e u) := by
  intro i j
  rw [coupling, pCoord, get_map₂ (couple_lin ..)]
  apply couple_act

lemma canonical_split (u : Phase) :
    canonical p u.solder u = conjugateB (u.split p) :=
  rfl

lemma quadratic_eq (e u v) :
    quadratic p e u v =
      pair22 (u.b - canonical p e u)
        (coupling p e v + transverse (v.b - canonical p e v)) +
      pair22 v.b (coupling p e u) := by
  unfold quadratic AtI.quadratic form canonical coupling
  rfl

lemma pair22_zero_left (x) : pair22 0 x = 0 :=
  (plin% (fun b => pair22 b x)).map_zero

lemma quadratic_of_canonical {e} {u : Phase} (hu : u.b = canonical p e u) (v) :
    quadratic p e u v = pair22 v.b (coupling p e u) := by
  rw [quadratic_eq, hu, sub_self, pair22_zero_left, zero_add]

lemma transverse_lin : IsLinearMap ℝ transverse := by poly_fam

/-- Stationarity in `c,F` imposes the canonical relation on `b`.
No condition on `u.a`. -/
lemma canonical_iff {e} (hs : Function.Surjective (kinMix e))
    {u : Phase} (hu : FixTwo p u.b) :
    u.b = canonical p e u ↔
      ∀ v : Phase, v.a = 0 → v.b = 0 → quadratic p e u v = 0 := by
  constructor
  · intro hb v _ hv
    rw [quadratic_of_canonical p hb, hv, pair22_zero_left]
  · intro h
    apply sub_eq_zero.mp
    refine (hu.sub (canonical_fix p e u)).detect fun z hz => ?_
    obtain ⟨v, ha, hb, hv⟩ := transverse_onto p hs z
    change coupling p e v - transverse (canonical p e v) = projectTwo p z at hv
    rw [pair22_comm, ← hz.eq, ← hv]
    specialize h v ha hb
    rwa [quadratic_eq, hb, pair22_zero_left, add_zero, zero_sub, transverse_lin.map_neg,
      ← sub_eq_add_neg] at h

end Internal

namespace Internal
open Generator CEFE.FormCalc
attribute [local instance] makePairingAPI

/-! ## Skew pairing on the kinetic plane -/

lemma lowBit_comm (x y) (c) :
    lowBit x (packAct c y) = lowBit y (packAct c x) := by
  vring

lemma lowBit_bil : IsBilinearMap ℝ lowBit := by poly_fam
lemma packAct_bil : IsBilinearMap ℝ packAct := by poly_fam
lemma lowBit_right (e) : IsLinearMap ℝ (w12 lowBit e) := by poly_fam

/-- Flip the factors defining the kinetic two-form. -/
def actRight (x : V 4) (c : LorAlg) := packAct c x

lemma kinetic_flip (e c) : w11 actRight e c = -kinetic e c := by
  rw [kinetic, w11, w11, ← (plin% (@two HP)).map_neg]
  exact congrArg two (funext fun _ => funext fun _ => (neg_sub ..).symm)

/-- Vanishing of the would-be low-slot correction. -/
lemma lowBit_kinetic (e c) : w12 lowBit e (kinetic e c) = 0 := by
  have h := w12_rotate (g := packAct) (k := actRight) lowBit_bil lowBit_bil
    (fun _ _ _ => lowBit_comm ..) e c e
  rw [kinetic_flip, (lowBit_right e).map_neg] at h
  change w12 lowBit e (kinetic e c) = _ at h
  rw [← add_eq_zero_iff_eq_neg, ← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

def dualPair (a b : LorAlg) := dot a.1 b.2 + dot a.2 b.1

lemma skewHP_pack (c x y) :
    skewHP (packAct c x) y = dualPair c (lowBit x y) := by
  vring

lemma skewHP_bil : IsBilinearMap ℝ skewHP := by poly_fam
lemma dualPair_bil : IsBilinearMap ℝ dualPair := by poly_fam

lemma skewHP_kinetic (e c d) :
    w22 skewHP (kinetic e c) (kinetic e d) = 0 := by
  rw [kinetic, w22_assoc (g := packAct) skewHP_bil dualPair_bil lowBit_bil skewHP_pack,
    lowBit_kinetic]
  exact (plin% (w13 dualPair c)).map_zero

lemma Coord_skew (I : Tcr) (m n : Two CEFE.Slot) :
    pair22 (bCoord I m) (pCoord I n) -
      pair22 (bCoord I n) (pCoord I m) =
        I.dot I * w22 skewHP (map₂ Prod.snd m) (map₂ Prod.snd n) := by
  rw [pair22_comm (bCoord _ n)]
  unfold pair22 w22
  rw [sum3_eq, sum3_eq, sum3_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_sub_add_comm,
    algPair_comm _ ((bCoord _ n).1 i), algPair_comm _ ((bCoord _ n).2 i), mul_add]
  exact congrArg₂ (· + ·) (pair_skew I (m.1 i) (n.2 i)) (pair_skew I (m.2 i) (n.1 i))

lemma plane_pair (I : Tcr) {e} {m n : Two CEFE.Slot} (c d)
    (hm : map₂ Prod.snd m = kinetic e c)
    (hn : map₂ Prod.snd n = kinetic e d) :
    pair22 (bCoord I m) (pCoord I n) =
      pair22 (bCoord I n) (pCoord I m) := by
  rw [← sub_eq_zero, Coord_skew, hm, hn, skewHP_kinetic, mul_zero]

lemma pair22_l (y) : IsLinearMap ℝ (fun x => pair22 x y) :=
  lft PairingAPI.pair22_bil y

/-- The generator form before entry is not symmetric.
Its asymmetry records exactly the skew pairing. -/
lemma form_swap (p : ESU) (x y : Entry) :
    form (ESU.I₀ p) y x - form (ESU.I₀ p) x y =
      w22 skewHP (map₂ Prod.snd x.2) (map₂ Prod.snd y.2) := by
  conv => rhs; rw [← one_mul (w22 ..), ← unit_tractor p, ← Coord_skew]
  unfold form
  rw [PairingAPI.pair22_bil.add_right, PairingAPI.pair22_bil.add_right,
    transverse_pair, (pair22_l (pCoord _ x.2)).map_sub, (pair22_l (pCoord _ y.2)).map_sub]
  rarith

lemma quadratic_comm (p e u v) : quadratic p e u v = quadratic p e v u := by
  unfold quadratic AtI.quadratic
  rw [← sub_eq_zero, form_swap]
  exact skewHP_kinetic e.col v.c u.c

lemma form_bil (I) : IsBilinearMap ℝ (form I) := by poly_fam

lemma kinetic_l (c) : IsLinearMap ℝ (fun e => kinetic e c) := by poly_fam

lemma entry_shift (e d u) :
    entry (e + d) u = entry e u + dentry d u := by
  have q : u.plane (e + d) = u.plane e + pair₂ 0 (kinetic d.col u.c) := by
    rw [Phase.plane, Phase.plane, show (e + d).col = e.col + d.col from rfl, (kinetic_l u.c).map_add]
    have h := (plin% (fun x : Two LorAlg × Two HP => pair₂ x.1 x.2)).map_add
      (u.F, kinetic e.col u.c) (0, kinetic d.col u.c)
    simpa only [Prod.fst_add, Prod.snd_add, add_zero] using h
  exact Prod.ext (add_zero _).symm q

/-! ## Polarization and differentiation -/

lemma quadratic_shift (p e d u v) :
    quadratic p (e + d) u v =
      quadratic p e u v + current p e d u v + contact p d d u v / 2 := by
  unfold quadratic current contact AtI.quadratic AtI.current AtI.contact
  rw [entry_shift, entry_shift, (form_bil _).add_left,
    (form_bil _).add_right, (form_bil _).add_right]
  rarith

lemma current_shift (p e d d' u v) :
    current p (e + d) d' u v = current p e d' u v + contact p d d' u v := by
  unfold current contact AtI.current AtI.contact
  rw [entry_shift, entry_shift, (form_bil _).add_left, (form_bil _).add_right]
  rarith

/- Rewrite the zero Lor slot literally so `poly_fam` sees linearity. -/

private lemma dentry_eq (d u) :
    dentry d u =
    (0, (fun i => (0, (kinetic d.col u.c).1 i)), (fun i => (0, (kinetic d.col u.c).2 i))) := rfl

lemma dentry_bil : IsBilinearMap ℝ dentry := by
  rw [show dentry = _ from funext fun d => funext fun u => dentry_eq d u]
  poly_fam

lemma current_lin (p e u v) : IsLinearMap ℝ (fun d => current p e d u v) := by
  simp only [current, AtI.current, dentry_eq]
  poly_fam

lemma contact_lin (p u v) : IsBilinearMap ℝ (fun d d' => contact p d d' u v) := by
  simp only [contact, AtI.contact, dentry_eq]
  poly_fam

lemma quadratic_line (p e d u v) (t : ℝ) :
    quadratic p (e + t • d) u v =
      quadratic p e u v + t * (current p e d u v + t * (contact p d d u v / 2)) := by
  rw [quadratic_shift, (current_lin ..).map_smul, (contact_lin p u v).smul_left,
    (contact_lin p u v).smul_right, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rarith

lemma deriv_poly1 (a b : ℝ) {r : ℝ → ℝ} (hr : DifferentiableAt ℝ r 0) :
    HasDerivAt (fun t : ℝ => a + t * (b + t * r t)) b 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  simpa only [Pi.mul_apply, zero_mul, add_zero, one_mul] using
    (h.mul ((h.mul hr.hasDerivAt).const_add b)).const_add a

lemma quadratic_deriv (p e u v) :
    DifferentiableAt ℝ (fun g => quadratic p g u v) e ∧
      ∀ d, fderiv ℝ (fun g => quadratic p g u v) e d = current p e d u v := by
  have h : DifferentiableAt ℝ (fun g => quadratic p g u v) e := by poly_fam
  refine ⟨h, fun d => ?_⟩
  have hl := h.hasFDerivAt.hasLineDerivAt d
  unfold HasLineDerivAt at hl
  rw [funext (quadratic_line p e d u v)] at hl
  exact hl.unique (deriv_poly1 _ _ (differentiableAt_const _))

lemma current_comm (p e d u v) : current p e d u v = current p e d v u := by
  rw [← (quadratic_deriv ..).2, ← (quadratic_deriv ..).2,
    funext (fun g => quadratic_comm p g u v)]

lemma contact_comm (p d d' u v) :
    contact p d d' u v = contact p d d' v u := by
  rw [← add_right_inj (current p 0 d' u v), ← current_shift,
    current_comm, current_shift, current_comm]

lemma triple_def (p e A u v) :
    triple p e A u v = current p e (legPart A) u v +
      (pairBracket u.b A v.a + pairBracket v.b A u.a) / 2 := rfl

lemma quart_def (p A B u v) :
    quart p A B u v = contact p (legPart A) (legPart B) u v := rfl

lemma contact_symm (p d d' u v) : contact p d d' u v = contact p d' d u v := by
  unfold contact AtI.contact
  exact add_comm ..

lemma quadratic_withoutA (p e) (u v : Phase) :
    quadratic p e u.withoutA v.withoutA = quadratic p e u v := by
  unfold quadratic AtI.quadratic
  rfl

lemma current_withoutA (p e d) (u v : Phase) :
    current p e d u.withoutA v.withoutA = current p e d u v := by
  unfold current AtI.current
  rfl

lemma contact_withoutA (p d d') (u v : Phase) :
    contact p d d' u.withoutA v.withoutA = contact p d d' u v := by
  unfold contact AtI.contact
  rfl

lemma triple_withoutA (p e A) (u v : Phase) :
    triple p e A u.withoutA v.withoutA = current p e (legPart A) u v := by
  rw [triple_def, current_withoutA]
  have h (b) (x : Phase) : pairBracket b A x.withoutA.a = 0 :=
    (rgt (PairingAPI.pairBracket_bil b) A).map_zero
  rw [h, h, add_zero, zero_div, add_zero]

end Internal
open Internal

theorem makeTensorAPI : TensorAPI where
  quadratic_comm := quadratic_comm
  quadratic_bil _ _ := by poly_fam
  quadratic_smooth := by poly_fam
  current_comm := current_comm
  current_bil _ _ _ := by
    unfold current AtI.current
    simp only [dentry_eq]
    poly_fam
  current_lin := current_lin
  current_smooth := by poly_fam
  contact_comm := contact_comm
  contact_bil _ _ _ := by
    unfold contact AtI.contact
    simp only [dentry_eq]
    poly_fam
  contact_lin := contact_lin
  contact_symm := contact_symm
  contact_smooth := by poly_fam
  triple_comm _ _ _ _ _ := by
    rw [triple_def, triple_def, current_comm, add_comm (pairBracket ..)]
  triple_bil _ _ _ := by
    unfold triple AtI.triple AtI.current
    simp only [dentry_eq]
    poly_fam
  triple_lin _ _ _ _ := by
    unfold triple AtI.triple AtI.current
    simp only [dentry_eq]
    poly_fam
  triple_smooth := by poly_fam
  quart_comm p _ _ _ _ := by rw [quart_def, quart_def, contact_comm]
  quart_bil _ _ _ := by
    unfold quart AtI.quart AtI.contact
    simp only [dentry_eq]
    poly_fam
  quart_lin _ _ _ := by
    unfold quart AtI.quart AtI.contact
    simp only [dentry_eq]
    poly_fam
  quart_symm _ _ _ _ _ := by rw [quart_def, quart_def, contact_symm]
  quart_smooth := by poly_fam
  quadratic_shift := quadratic_shift
  current_shift := current_shift
  triple_shift _ _ _ _ _ _ := by
    rw [triple_def, triple_def, quart_def, current_shift, contact_symm, add_right_comm]
  quadratic_deriv := quadratic_deriv
  triple_withoutA := triple_withoutA

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makeTensorAPI

namespace Internal
open Generator CEFE.FormCalc
attribute [local instance] makePairingAPI makeTensorAPI

/-! ## Current on the kinetic plane -/

lemma pair22_zero_right (x) : pair22 x 0 = 0 := by
  rw [pair22_comm, pair22_zero_left]

/-- If already canonical, no variation from moving only the other slot. -/
lemma form_entry_dentry {p e} {u : Phase} (hu : u.b = canonical p e u) (d v) :
    form (ESU.I₀ p) (entry e u) (dentry d v) = 0 := by
  unfold form
  change pair22 (u.b - canonical p e u) _ + pair22 0 _ = _
  rw [hu, sub_self, pair22_zero_left, pair22_zero_left, add_zero]

lemma skewHP_act (x c y) :
    skewHP (actRight x c) y = mdot x (pairCurrent c y) := by vring

lemma mdot_bil : IsBilinearMap ℝ mdot := by poly_fam
lemma pairCurrent_bil : IsBilinearMap ℝ pairCurrent := by poly_fam

/-- Current identity on the plane. -/
lemma current_eq {p e} {u v : Phase} (hu : u.b = canonical p e u)
    (hv : v.b = canonical p e v) (d) :
    current p e d u v =
      w13 mdot d.col (w12 pairCurrent u.c (kinetic e.col v.c)) := by
  have h := form_swap p (dentry d u) (entry e v)
  rw [form_entry_dentry hv, zero_sub] at h
  change -_ = w22 skewHP (kinetic d.col u.c) (kinetic e.col v.c) at h
  unfold current AtI.current
  rw [form_entry_dentry hu, add_zero, ← neg_neg (form ..), h,
    ← (plin% (fun x => w22 skewHP x (kinetic e.col v.c))).map_neg,
    ← kinetic_flip,
    w22_assoc (g := actRight) skewHP_bil mdot_bil pairCurrent_bil skewHP_act]

lemma current_self {p e} {u : Phase} (hu : u.b = canonical p e u) (d) :
    current p e d u u / 2 =
      w13 mdot d.col (waveCurrent e.col u.c) := by
  rw [current_eq hu hu, waveCurrent, (plin% (w13 mdot d.col)).map_smul,
    smul_eq_mul, inv_mul_eq_div]

lemma good_canonical {p u} (h : Phase.Good u p) :
    u.b = canonical p u.solder u := h.dual

/-! ## Expanding about a pump -/

lemma solder_add (P u : Phase) : (P + u).solder = P.solder + legPart u.a := by
  rw [solder_eq, solder_eq, add_assoc]
  rfl

lemma kinetic_r (e) : IsLinearMap ℝ (kinetic e) := by poly_fam

lemma dentry_zero {P : Phase} (hc : P.c = 0) (d) : dentry d P = 0 := by
  rw [dentry, hc, (kinetic_r d.col).map_zero]
  rfl

lemma current_pump {p P} (h : Phase.Good P p) (hc : P.c = 0) (d v) :
    current p P.solder d P v = 0 := by
  rw [current, AtI.current, dentry_zero hc, form_entry_dentry (good_canonical h),
    (lft (form_bil _) _).map_zero, add_zero]

lemma contact_pump (p) {P : Phase} (hc : P.c = 0) (d d' v) :
    contact p d d' P v = 0 := by
  rw [contact, AtI.contact, dentry_zero hc, dentry_zero hc,
    (lft (form_bil _) _).map_zero, (lft (form_bil _) _).map_zero, add_zero]

lemma density_eq (p u κ) :
    density p u κ =
      pair22 u.b κ + (pairBracket u.b u.a u.a + quadratic p u.solder u u) / 2 := by
  rw [density, PairingAPI.pair22_bil.add_right, tSquare_eq, PairingAPI.pair22_bil.smul_right,
    smul_eq_mul, pairBracket]
  rarith

lemma first_eq (p u κ v η) :
    first p u κ v η =
      pair22 v.b κ + pair22 u.b η + pairBracket v.b u.a u.a / 2 +
        pairBracket u.b u.a v.a +
        quadratic p u.solder u v + current p u.solder (legPart v.a) u u / 2 := by
  rw [first, PairingAPI.pair22_bil.add_right, PairingAPI.pair22_bil.add_right,
    tSquare_eq, PairingAPI.pair22_bil.smul_right, smul_eq_mul, pairBracket, pairBracket]
  rarith

private lemma add_a (u v : Phase) : (u + v).a = u.a + v.a := rfl
private lemma add_b (u v : Phase) : (u + v).b = u.b + v.b := rfl

section
variable {X : Type} [AddCommGroup X] [Module ℝ X]
  {q : X → X → ℝ}
  (hq : IsBilinearMap ℝ q) (hs : ∀ x y, q x y = q y x)
include hq hs

lemma diag_add (x y) :
    q (x + y) (x + y) = q x x + 2 * q x y + q y y := by
  rw [hq.add_left, hq.add_right, hq.add_right, hs y x]
  rarith

lemma diag_shift (x y) (t : ℝ) :
    q (x + t • y) (x + t • y) = q x x + 2 * t * q x y + t ^ 2 * q y y := by
  rw [diag_add hq hs, hq.smul_right, hq.smul_left, hq.smul_right]
  simp only [smul_eq_mul]
  rarith

end

lemma bracket_add (b A B) :
    pairBracket b (A + B) (A + B) =
      pairBracket b A A + 2 * pairBracket b A B + pairBracket b B B :=
  diag_add (PairingAPI.pairBracket_bil b) (PairingAPI.pairBracket_comm b) A B

lemma current_add_pump {p P} (h : Phase.Good P p) (hc : P.c = 0) (u d) :
    current p P.solder d (P + u) (P + u) = current p P.solder d u u := by
  rw [diag_add (TensorAPI.current_bil ..) (current_comm _ _ _),
    current_pump h hc, current_pump h hc, mul_zero, zero_add, zero_add]

lemma contact_add_pump (p) {P : Phase} (hc : P.c = 0) (u d d') :
    contact p d d' (P + u) (P + u) = contact p d d' u u := by
  rw [diag_add (TensorAPI.contact_bil ..) (contact_comm _ _ _),
    contact_pump p hc, contact_pump p hc, mul_zero, zero_add, zero_add]

lemma first_increment {p P} (h : Phase.Good P p) (hc : P.c = 0) (κ u η v γ) :
    first p (P + u) (κ + η) v γ = first p P κ v γ + increment p P u η v γ := by
  rw [first_eq, first_eq, increment, second, triple_def, triple_def, quart_def, quart_def,
    add_b, add_a, solder_add, quadratic_shift, current_shift]
  rw [current_add_pump h hc, contact_add_pump p hc,
    (TensorAPI.quadratic_bil ..).add_left,
    (TensorAPI.current_bil ..).add_left, (TensorAPI.contact_bil ..).add_left,
    current_pump h hc, current_pump h hc, contact_pump p hc]
  rw [PairingAPI.pair22_bil.add_right, PairingAPI.pair22_bil.add_left,
    bracket_add, (PairingAPI.pairBracket_lin _ _).map_add,
    (PairingAPI.pairBracket_bil _).add_left, (PairingAPI.pairBracket_bil _).add_left,
    PairingAPI.pairBracket_comm u.b v.a u.a]
  rarith

lemma density_increment {p P} (h : Phase.Good P p) (hc : P.c = 0) (κ u η) :
    density p (P + u) (κ + η) = density p P κ + first p P κ u η +
      second p P u η u η / 2 +
      triple p P.solder u.a u u / 2 + quart p u.a u.a u u / 4 := by
  rw [density_eq, density_eq, first_eq, second, triple_def, quart_def,
    add_b, add_a, solder_add, quadratic_shift, current_add_pump h hc,
    contact_add_pump p hc, current_pump h hc,
    diag_add (TensorAPI.quadratic_bil ..) (quadratic_comm _ _)]
  rw [PairingAPI.pair22_bil.add_left, PairingAPI.pair22_bil.add_right,
    PairingAPI.pair22_bil.add_right, (PairingAPI.pairBracket_lin _ _).map_add,
    bracket_add, bracket_add]
  rarith

/-! ## Density derivative -/

/-- Differentiating a quadratic expression with varying parameter.
Proved via direct expansion along the line. -/
lemma diag_deriv {X : Type} [AddCommGroup X] [Module ℝ X]
    {q : ℝ → X → X → ℝ} (hq : ∀ t, IsBilinearMap ℝ (q t))
    (hs : ∀ t x y, q t x y = q t y x)
    {d : X → X → ℝ}
    (hd : ∀ x y, HasDerivAt (fun t => q t x y) (d x y) 0)
    (x y : X) :
    HasDerivAt (fun t => q t (x + t • y) (x + t • y))
      (d x x + 2 * q 0 x y) 0 := by
  rw [funext fun t => diag_shift (hq t) (hs t) x y t]
  have h := hasDerivAt_id' (0 : ℝ)
  have g := ((hd x x).add ((h.const_mul 2).mul (hd x y))).add ((h.pow 2).mul (hd y y))
  simp at g
  exact g

lemma line_deriv (a b : ℝ) : HasDerivAt (fun t => a + t * b) b 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a

lemma bracket_deriv (b b' : Two TAlg) (A A') :
    HasDerivAt (fun t : ℝ => pairBracket (b + t • b') (A + t • A') (A + t • A'))
      (pairBracket b' A A + 2 * pairBracket b A A') 0 := by
  let q (t : ℝ) := pairBracket (b + t • b')
  have d (x y) : HasDerivAt (fun t => q t x y) (pairBracket b' x y) 0 := by
    have l := PairingAPI.pairBracket_lin x y
    simp only [q, l.map_add, l.map_smul, smul_eq_mul]
    exact line_deriv _ _
  have h := diag_deriv (q := q) (fun _ => PairingAPI.pairBracket_bil _)
    (fun _ => PairingAPI.pairBracket_comm _) d A A'
  simpa only [q, zero_smul, add_zero] using h

lemma diagonal_deriv (p e d u v) :
    HasDerivAt (fun t : ℝ => quadratic p (e + t • d) (u + t • v) (u + t • v))
      (current p e d u u + 2 * quadratic p e u v) 0 := by
  let q (t : ℝ) := quadratic p (e + t • d)
  have dh (x y) : HasDerivAt (fun t => q t x y) (current p e d x y) 0 := by
    dsimp only [q]
    rw [funext (quadratic_line p e d x y)]
    exact deriv_poly1 _ _ (differentiableAt_const _)
  have h := diag_deriv (q := q) (fun _ => TensorAPI.quadratic_bil ..)
    (fun _ => quadratic_comm _ _) dh u v
  simpa only [q, zero_smul, add_zero] using h

lemma pair22_deriv (a b c d) :
    HasDerivAt (fun t : ℝ => pair22 (a + t • b) (c + t • d))
      (pair22 b c + pair22 a d) 0 := by
  have h (t : ℝ) : pair22 (a + t • b) (c + t • d) =
      pair22 a c + t * (pair22 b c + pair22 a d + t * pair22 b d) := by
    have l := PairingAPI.pair22_bil
    rw [l.add_left, l.smul_left, l.add_right, l.add_right, l.smul_right, l.smul_right]
    simp only [smul_eq_mul]
    rarith
  rw [funext h]
  exact deriv_poly1 _ _ (differentiableAt_const _)

lemma solder_shift (u v : Phase) (t : ℝ) :
    (u + t • v).solder = u.solder + t • legPart v.a := by
  rw [solder_add]
  rfl

lemma density_deriv (p u κ v η) :
    HasDerivAt (fun t : ℝ => density p (u + t • v) (κ + t • η))
      (first p u κ v η) 0 := by
  have h := ((bracket_deriv u.b v.b u.a v.a).add
    (diagonal_deriv p u.solder (legPart v.a) u v)).div_const 2
  simp only [density_eq, solder_shift]
  refine ((pair22_deriv u.b v.b κ η).add h).congr_deriv ?_
  rw [first_eq]
  rarith

end Internal

end ADS.Action

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
