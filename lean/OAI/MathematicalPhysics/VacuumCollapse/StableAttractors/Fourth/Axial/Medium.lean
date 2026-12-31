module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadGal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Linear

/-!
# Transverse implementation of the axial operations

Coefficients on an optical box will be extended to a full spacetime torus.
This file abstracts the data needed for a medium on the torus. It
constructs the corresponding axial operations, using a longitudinal
Galerkin solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false

noncomputable section

open Torus

@[expose] public section

/-- Scalar fields (usually periodic). -/
abbrev Signal := X 4 → ℂ

/-- Extended coefficients for circuit operations; also contains the
Galerkin cutoff parameters. -/
structure Medium where
  gal : Gal
  coef : Coef → X 4 → ℝ
  reg : Fin 4 → Fin 4 → X 4 → ℝ
  beta : Fin 2 → X 4 → ℝ
  l : Fin 4 → X 4 → ℝ
  e : Fin 2 → Fin 2 → X 4 → ℝ
  deriving Inhabited

namespace Medium

variable (M : Medium)

def potential {n : ℕ} (A : DMat n) : Fin n → Fin n → X 4 → ℝ :=
  fun i j => M.coef (A.ent i j)

/-- Axial operations of a medium. -/
def ops : Ops Signal where
  mul z f := cx (M.coef z) * f
  reg i f := ∑ j, cx (M.reg i j) * Dop j f
  der i f := Fin.cases
    (Dop 1 f + ∑ j, cx (M.beta j) * Dop (screen j) f)
    (Fin.cases
      (∑ j, cx (M.l j) * Dop j f)
      (fun a => ∑ j, cx (M.e a j) * Dop (screen j) f)) i
  sol A := M.gal.sol M.beta (M.potential A)

/-- Agreement with an optical box. -/
structure Agrees (B : Box) (U : Set (X 4)) : Prop where
  valid : B.Valid
  isOpen : IsOpen U
  sub : U ⊆ B.dom
  coef (z) : Set.EqOn (M.coef z) (z.val B) U
  reg (i j) : Set.EqOn (M.reg i j) (fun x => (B.J x).inv j i) U
  beta (i) : Set.EqOn (M.beta i) (fun x => B.D x (screen i)) U
  l (i) : Set.EqOn (M.l i) (fun x => B.L x i) U
  e (i j) : Set.EqOn (M.e i j) (fun x => B.E i x (screen j)) U

end Medium

variable (S : Strip) (c : ℝ)

/-- Multiplier with a uniform bound. -/
structure Factor (f : ℋ (X 4 → ℝ)) : Prop where
  mult : S.Mult (cx f)
  sup : S.K.SupT c (cx f)

/-- Basic estimates for a medium. -/
structure Medium.Ok (M : ℋ Medium) : Prop where
  pos : 0 < c
  width : S.w ≤ S.m + c
  coef (z : Coef) : Factor S ((z.cost + 1 : ℝ) * c) (M.coef z)
  small {z} : z.In .d → S.K.SupT 0 (cx (M.coef z))
  tagged {z k} : z.In k → S.K.SupT c (cx (M.coef z))
  reg (i j : Fin 4) : Factor S c (M.reg i j)
  l (i : Fin 4) : Factor S c (M.l i)
  e (i j : Fin 2) : Factor S c (M.e i j)
  gal : ∃ b : ℝ, Gal.Fits S M.gal b ∧ Gal.Drift S b M.beta

/-- Estimates for the (extended) coupling coefficients. -/
def Link {ι : Type} (A : ℋ (Wave.LinearEq ι)) : Prop :=
  ∀ z : Wave.Coeff ι →ₗ[ℝ] ℝ, Factor S c (fun x => z (A x))

/-- Local zone. It is thin in U for glue arguments. -/
def Zone (p x : ℋ (X 4)) : Prop :=
  S.K.Bd (-(S.m - S.d / 2)) (x - p) ∧
  S.K.Bd (-(S.m + 6*c)) (x 0 - p 0)

/-- Local estimate on a signal. -/
def Local (p : ℋ (X 4)) (a : ℝ) (f : ℋ Signal) : Prop :=
  ∀ x : ℋ (X 4), Zone S c p x → S.K.Bd a (f x)

/-- Region of physical accuracy about a point. -/
structure Accurate (M : ℋ Medium) (p : ℋ (X 4)) (b : ℝ) : Prop where
  patch : ∃ B : ℋ Box, ∃ U : ℋ (Set (X 4)), Ev (M.Agrees B U) ∧
    ∀ x : ℋ (X 4), Zone S c p x →
      Ev (x ∈ U) ∧ S.K.Bd c (B.L x 0)⁻¹ ∧ S.K.Bd b (B.error (B.y x))

namespace Medium

variable (M : Medium) (f : Signal)

theorem mul (z) : M.ops.mul z f = cx (M.coef z) * f := rfl

theorem regular (i) :
    M.ops.reg i f = ∑ j, cx (M.reg i j) * Dop j f := rfl

theorem D : M.ops.D f =
    Dop 1 f + ∑ j, cx (M.beta j) * Dop (screen j) f := rfl

theorem L : M.ops.L f =
    ∑ j, cx (M.l j) * Dop j f := rfl

theorem E (i) : M.ops.E i f =
    ∑ j, cx (M.e i j) * Dop (screen j) f := by
  fin_cases i <;> rfl

theorem sol {n : ℕ} (A : DMat n) :
    M.ops.sol A = ⇑(M.gal.sol M.beta (M.potential A)) := rfl

theorem int (hz : M.coef 0 = 0) :
    M.ops.int f = M.gal.inv M.beta f := by
  rw [Ops.int, sol, show M.potential (0 : DMat 1) = 0 from
    funext fun _ => funext fun _ => hz]
  rfl

end Medium

theorem Lin.mul_const_left (c : Signal) : Lin ℂ (fun f => c * f) :=
  fun _ _ _ _ => by simp only [mul_add, mul_smul_comm]

namespace Medium

variable (M : Medium)

theorem linear : M.ops.Linear ℂ where
  mul _ := Lin.mul_const_left _
  reg i := Lin.sum_fn Finset.univ fun j => (Lin.mul_const_left (cx (M.reg i j))).comp (Dop_lin j)
  der i := by
    cases i using frameCases with
    | d =>
      exact (Dop_lin 1).add_fn (.sum_fn _ fun a =>
        (Lin.mul_const_left _).comp (Dop_lin (screen a)))
    | l =>
      exact Lin.sum_fn Finset.univ fun j => (Lin.mul_const_left (cx (M.l j))).comp (Dop_lin j)
    | e a =>
      change Lin ℂ (M.ops.E a)
      rw [funext fun f => M.E f a]
      exact Lin.sum_fn Finset.univ fun j => (Lin.mul_const_left _).comp (Dop_lin (screen j))
  sol A := by rw [M.sol]; intro _ _ _ _; simp

theorem Agrees.on {M : Medium} {B U} (h : M.Agrees B U) : M.ops.On B U where
  valid := h.valid
  isOpen := h.isOpen
  sub := h.sub
  mul c f x hx := by
    simp [Medium.mul, cx, h.coef c hx, Complex.real_smul]
  reg i f x hx hf := by
    simp [regular, cx, h.reg _ _ hx, Dop_eq _ hf, Box.reg, Complex.real_smul]
  der i f x hx hf := by
    cases i using frameCases with
    | d =>
      change M.ops.D f x = _
      rw [D, Box.der, sum_frame]
      simp [cx, h.beta _ hx, Dop_eq _ hf, Complex.real_smul,
        h.valid.D_U x (h.sub hx), h.valid.D_t x (h.sub hx)]
    | l =>
      change M.ops.L f x = _
      rw [L]
      simp [cx, h.l _ hx, Dop_eq _ hf, Complex.real_smul, Box.der]
    | e a =>
      change M.ops.E a f x = _
      rw [E, Box.der, sum_frame, show B.fr (screen a) = B.E a from rfl]
      simp [cx, h.e _ _ hx, Dop_eq _ hf, Complex.real_smul,
        h.valid.E_U a x (h.sub hx), h.valid.E_t a x (h.sub hx)]

end Medium
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
