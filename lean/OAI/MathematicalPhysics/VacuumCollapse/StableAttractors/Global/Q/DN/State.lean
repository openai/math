module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.DeriveFintype

/-!
# Variables of the double-null conformal system

[V, Q2]. We work on the screen frame bundle (more precisely,
its spin cover; unit quaternions for the sphere). Frames are parallel
along `L` in projected connection. Vertically (along `V`) a frame
rotates at unit speed. We take horizontal lifts of `N,e₁,e₂` too;
this determines their vertical components. Thus the derivative vector
fields are
* `L=−∂y`;
* `N=e^(−F)(∂u+b·D)`;
* `eᵢ=Eᵢ·D`, with D the two horizontal reference derivatives plus
  the vertical derivative (see Shell).

This bundles the screen connection coefficients with b and E.
Compared to V our complex Weyl components include constant rescalings,
chosen to give rational equations. See `weyl`.

### Variables at a glance

* `sLL,sL,ss` Schouten components; its N row/column is zero.
* Log lapse `F`, shift `b`, screen-frame coefficients `E` as above.
* Connection entries `Pᵢ = ⟨eᵢ,∇_N L⟩`, `χᵢⱼ = ⟨eⱼ,∇_{eᵢ} L⟩`.
* `dx` and `dz` encode respectively `d₀–d₃` and `d₁–d₄` of
  divided Weyl.

We partition the variables by evolution direction:
`A` (`ix`) N and `B` (`iz`) L. For the full evolution system `Sat`
see Defs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency.types false in
/-- Symmetric pair of screen indices. -/
inductive Pair
  | xx | xy | yy
deriving DecidableEq, Fintype

def pair (i j : Fin 2) : Pair :=
  if i ≠ j then .xy else if i = 0 then .xx else .yy

def Pair.fst : Pair → Fin 2
  | xx => 0
  | xy => 0
  | yy => 1

def Pair.snd : Pair → Fin 2
  | xx => 0
  | xy => 1
  | yy => 1

/-- Components evolved by N. -/
inductive ix
  | sLL
  | sL (i : Fin 2)
  | ss (ij : Pair)
  /-- Real or imaginary part of Weyl component i. -/
  | d (i : Fin 4) (a : Fin 2)
deriving DecidableEq, Fintype

/-- Components evolved by L. -/
inductive iz
  | F
  | b (j : Fin 3)
  | E (i : Fin 2) (j : Fin 3)
  | chi (ij : Pair)
  | P (i : Fin 2)
  /-- Real or imaginary part of Weyl component i+1. -/
  | d (i : Fin 4) (a : Fin 2)
deriving DecidableEq, Fintype

abbrev A := ix → ℝ
abbrev B := iz → ℝ
abbrev State := A × B

/-- Length scaling power. -/
def ix.p : ix → ℤ
  | sLL => 2
  | sL _ => 1
  | ss _ => 0
  | d i _ => 3 - i.val

/-- Length scaling power. -/
def iz.p : iz → ℤ
  | F => 0
  | b _ => -1
  | E .. => 0
  | chi _ => 1
  | P _ => 0
  | d i _ => 2 - i.val

def scale (D : ℝ) (s : State) : State :=
  (fun i => D ^ (-i.p) * s.1 i, fun i => D ^ (-i.p) * s.2 i)

/-! ## Fields -/

def cplx (v : X 2) : ℂ := ⟨v 0, v 1⟩
def part (z : ℂ) (i : Fin 2) : ℝ := if i = 0 then z.re else z.im

def dx (w : A) (i : Fin 4) : ℂ := cplx (fun a => w (.d i a))
def dz (w : B) (i : Fin 4) : ℂ := cplx (fun a => w (.d i a))

/-- Components used in all algebraic terms:

* d₀ = W(L,1,L,m)
* d₁ = W(L,N,L,m)
* d₂ = W(L,N,L,N) + i W(L,N,1,2)
* d₃ = −2 W(L,N,N,m̅)
* d₄ = 4 W(N,1,N,m̅)

where W denotes the conformal Weyl tensor divided by y, 1,2 are
screen legs (Fin 2 index 0,1), and m=e₁+i e₂.
-/
def weyl (s : State) : ℕ → ℂ
  | 0 => dx s.1 0
  | 1 => dx s.1 1
  | 2 => dz s.2 1
  | 3 => dz s.2 2
  | 4 => dz s.2 3
  | _ => 0

def sLL (s : State) := s.1 .sLL
def sL (s : State) (i : Fin 2) := s.1 (.sL i)
def ss (s : State) (i j : Fin 2) := s.1 (.ss (pair i j))
def F (s : State) := s.2 .F
def f (s : State) := Real.exp (F s)
def b (s : State) (j : Fin 3) := s.2 (.b j)
def E (s : State) (i : Fin 2) (j : Fin 3) := s.2 (.E i j)
def chi (s : State) (i j : Fin 2) := s.2 (.chi (pair i j))
def P (s : State) (i : Fin 2) := s.2 (.P i)

def det (s : State) := E s 0 0 * E s 1 1 - E s 0 1 * E s 1 0

def k (y : ℝ) (s : State) := -y * sLL s
def q (y : ℝ) (s : State) (i : Fin 2) := -y * sL s i
def mu (y : ℝ) (s : State) (i j : Fin 2) := -y * ss s i j

/-- Agreement of `d₁,d₂,d₃` across their two copies. -/
def agree (s : State) : Prop :=
  ∀ i : Fin 3, dx s.1 i.succ = dz s.2 i.castSucc

/-- χ component convention for STF tensor. -/
def stf (z : ℂ) : Pair → ℝ
  | .xx => z.re
  | .xy => z.im
  | .yy => -z.re

/-! ## Right hand sides -/

open scoped ComplexConjugate

/-- Connection action on Weyl components for derivative along a
horizontal vector X with ∇_X L = t L + w, ∇_X N = −t N + v.
The action of horizontal lift removes the screen-rotation terms. -/
def conn (s : State) (t : ℝ) (w v : X 2) (i : ℕ) : ℂ :=
  (2 - i) * t * weyl s i
  + (4 - i) / 2 * cplx w * weyl s (i+1)
  + i * conj (cplx v) * weyl s (i-1)

def connL (y : ℝ) (s : State) := conn s (k y s) 0 (q y s)
def connN (s : State) := conn s 0 (P s) 0
def connE (y : ℝ) (s : State) (a : Fin 2) := conn s (q y s a) (chi s a) (mu y s a)

/-- Vertical coefficient in [L,N]. -/
def cLN (y : ℝ) (s : State) : ℝ :=
  y * (weyl s 2).im - (q y s 0 * P s 1 - q y s 1 * P s 0)

/-- Vertical coefficient in [L,eᵢ]. -/
def cLE (y : ℝ) (s : State) (i : Fin 2) : ℝ :=
  (if i = 0 then y * (weyl s 1).im - sL s 1
    else -y * (weyl s 1).re + sL s 0)
  - (q y s 0 * chi s i 1 - q y s 1 * chi s i 0)

/-- Algebraic right side for N equations. -/
def rhsN (y : ℝ) (s : State) : A
  | .sLL =>
    (weyl s 2).re + y * (∑ i, sL s i ^ 2) + 2 * ∑ i, P s i * sL s i
  | .sL i =>
    part (conj (weyl s 3)) i / 2
    + y * (∑ j, sL s j * ss s i j) + ∑ j, P s j * ss s i j
  | .ss ij =>
    stf (conj (weyl s 4)) ij / 4 + y * ∑ a, ss s ij.fst a * ss s ij.snd a
  | .d i a =>
    part (connN s i.val -
      (connE y s 0 (i.val+1) + Complex.I * connE y s 1 (i.val+1)) / 2) a

/-- Algebraic right side for L equations. -/
def rhsL (y : ℝ) (s : State) : B
  | .F => k y s
  | .b j =>
    f s * ((∑ i, (q y s i - P s i) * E s i j) + if j = 2 then cLN y s else 0)
  | .E i j =>
    - (∑ a, chi s i a * E s a j) + if j = 2 then cLE y s i else 0
  | .chi ij =>
    let i := ij.fst
    let j := ij.snd
    k y s * chi s i j - (∑ a, chi s i a * chi s a j)
      - y * stf (weyl s 0) ij - if i = j then sLL s else 0
  | .P i =>
    -y * part (weyl s 1) i - sL s i + ∑ j, chi s i j * (q y s j - P s j)
  | .d i a =>
    part (connL y s (i.val+1) - connE y s 0 i.val + Complex.I * connE y s 1 i.val) a

/-- Angular cross matrix; its transpose implements complex conjugation. -/
def cross (s : State) (j : Fin 3) : ix → iz → ℝ
  | .d i a, .d i' b =>
    if i ≠ i' then 0
    else if a = b then E s 0 j
    else if b = 0 then E s 1 j else -E s 1 j
  | _, _ => 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
