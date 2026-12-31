module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Split polynomial algebra for tube continuation

The split conformal equations, factored into **bilinear** operations. Polarizations;
Ward identities (current identities).

In particular `EngineAPI.energy` is an exact pointwise energy identity used in the
stability proof. Though quadratic in the variation, its right hand side involves the
variations themselves and their **linearized** residuals; there is one explicit
derivative on the background potential. It follows as an efficient package of the
degree-two current identity and a Leibniz step (avoiding further integration by parts).
This corresponds to the paragraph "The current identity at second order" and also the
commuted version. Signs follow our CEFE conventions (`CEFE.DivAPI`).

Toll rules are available here for pointwise operations. In particular:
* `linger` collects the derivative-free terms in the residual. See `low₀` for the exact
  value, `low₁` through `low₄` for polarizations.
* `kinetic`, `Split.ell`, `waveCurrent`, `Split.J` as in CEFE. `ell₁` is the linearization
  of `Split.ell`, etc.
* `linT` is the linearized residual.
* `JC` is the cross current.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.Tube
open scoped Extensions.Matrix PolyFamily
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

/-! ## The residual -/

abbrev Pot := Frm LorAlg

def Fc (U V : Frm TAlg) : Two TAlg :=
  (2 : ℝ)⁻¹ • w11 TAlg.br U V

def Fb (I : Tcr) (z : Two LorAlg) : Two TAlg :=
  -map₂ (insertJ I) z

def Fℓ (I : Tcr) (k : Two HP) : Two TAlg :=
  map₂ (fun h => couple I (0,h)) k

def Gb (U : Frm TAlg) (z : Two LorAlg) : Tri LorAlg :=
  w12 TAlg.op U z

def Gℓ (U : Frm TAlg) (k : Two HP) : Tri LorAlg :=
  w12 (fun t h => skew t.p h.1 - (skew t.p h.2).dual) U k

def GJ (I : Tcr) (j : Current) : Tri LorAlg :=
  fun i => (skew I.n (j i)).dual

def Hb (U : Frm TAlg) (z : Two LorAlg) : Tri HP :=
  hWedge (legs U) z

def Hℓ (U : Frm TAlg) (k : Two HP) : Tri HP :=
  w12 (fun t h => (t.γ.act h.1,t.γ.act h.2)) U k

def HJ (I : Tcr) (j : Current) : Tri HP :=
  fun i => (0, -I.Ω • j i)

/-- Bilinear in the left argument and remaining Triple jointly.
Here the left contributes `(I,U)`, and the right contributes `(I,U,b)`. -/
def linger (u v : Split) (k : Two HP) (j : Current) : Res :=
  (tAct u.U v.I,
   Fc u.U v.U + Fb u.I v.b + Fℓ u.I k,
   Gb u.U v.b + Gℓ u.U k + GJ u.I j,
   Hb u.U v.b + Hℓ u.U k + HJ u.I j)

def pair12 (a : Pot) (k : Two HP) : Current :=
  w12 pairCurrent a k

def JC (e : Frm (V 4)) (a c : Pot) : Current :=
  pair12 a (kinetic e c)

def ell₁ (u v : Split) :=
  kinetic u.e v.a + kinetic v.e u.a

def J₁ (u v : Split) : Current :=
  JC u.e u.a v.a + waveCurrent v.e u.a

def J₂ (u v : Split) : Current :=
  waveCurrent u.e v.a + JC v.e u.a v.a

def low₀ (u : Split) : Res :=
  linger u u u.ell u.J

def low₁ (u v : Split) : Res :=
  linger v u u.ell u.J + linger u v (ell₁ u v) (J₁ u v)

def low₂ (u v : Split) : Res :=
  linger v v (ell₁ u v) (J₁ u v) + linger u 0 v.ell (J₂ u v)

def low₃ (u v : Split) : Res :=
  linger v 0 v.ell (J₂ u v) + linger u 0 0 v.J

def low₄ (v : Split) : Res :=
  linger v 0 0 v.J

/-- Principal exterior derivatives. -/
def dHigh (u : Fld Split) (k : Fld (Two HP)) (x : V 4) : Res :=
  (parts (Split.I ∘ u) x,
   d₁ (parts (Split.U ∘ u) x),
   d₂ (parts (Split.b ∘ u) x),
   d₂ (parts k x))

/-- Linearized residual. -/
def linT (u v : Fld Split) (x : V 4) : Res :=
  dHigh v (fun y => ell₁ (u y) (v y)) x + low₁ (u x) (v x)

/-! ## Current identity terms -/

def pair13 (a : Pot) (h : Tri HP) : V 4 :=
  w13 pairCurrent a h

def pair22 (z : Two LorAlg) (k : Two HP) : V 4 :=
  w22 pairCurrent z k

def pack12 (a : Pot) (k : Two (V 4)) : Tri HP :=
  w12 packAct a k

def leakF (a : Pot) (r : Res) : Tri HP :=
  (2 : ℝ)⁻¹ • pack12 a (de r.F)

def connJ (U : Frm TAlg) (j : Current) : V 4 :=
  w13 (fun t y => t.γ.act y - t.lam • y) U j

/-- RHS for first-current identity. -/
def leak₁ (u v : Split) (r s : Res) : V 4 :=
  -connJ u.U (J₁ u v) - connJ v.U u.J -
  pair22 u.b (ell₁ u v) - pair22 v.b u.ell -
  pair13 u.a (s.H + leakF u.a s + leakF v.a r) -
  pair13 v.a (r.H + leakF u.a r)

/-- RHS for quadratic-energy identity. -/
def leak₂ (u v : Split) (r s : Res) (da : Two LorAlg) : V 4 :=
  -connJ u.U (J₂ u v) - connJ v.U (J₁ u v) -
  pair22 u.b v.ell - pair22 v.b (ell₁ u v) -
  pair13 u.a ((low₂ u v).H + leakF u.a (low₂ u v) + leakF v.a s) -
  pair13 v.a (s.H + leakF u.a s + leakF v.a r) -
  pair22 da v.ell

/-! ## The identities -/

class EngineAPI : Prop where

  form {u : Fld Split} {x : V 4} (hu : DifferentiableAt ℝ u x) :
    T u x = dHigh u (Split.ell ∘ u) x + low₀ (u x)

  ell_poly (u v : Split) (z : ℝ) :
    (u + z • v).ell = u.ell + z • ell₁ u v + z^2 • v.ell

  J_poly (u v : Split) (z : ℝ) :
    (u + z • v).J = u.J + z • J₁ u v + z^2 • J₂ u v + z^3 • v.J

  low_poly (u v : Split) (z : ℝ) :
    low₀ (u + z • v) = low₀ u + z • low₁ u v + z^2 • low₂ u v +
      z^3 • low₃ u v + z^4 • low₄ v

  T_poly {u v : Fld Split} {x : V 4} (hu : DifferentiableAt ℝ u x)
      (hv : DifferentiableAt ℝ v x) (z : ℝ) :
    T (u + z • v) x =
      T u x + z • linT u v x +
      z^2 • (dHigh 0 (Split.ell ∘ v) x + low₂ (u x) (v x)) +
      z^3 • low₃ (u x) (v x) + z^4 • low₄ (v x)

  Fb_de (I : Tcr) (z : Two LorAlg) :
    de (Fb I z) = 0

  Fℓ_de (I : Tcr) (k : Two HP) :
    de (Fℓ I k) = I.Ω • map₂ Prod.fst k

  JC_symm (e : Frm (V 4)) (a c : Pot) :
    JC e a c = JC e c a

  /-- A Jacobi identity; implies in particular a cancellation against
  `z` satisfying the algebraic Weyl condition. -/
  pair22_kinetic (z : Two LorAlg) (e : Frm (V 4)) (a : Pot) :
    pair22 z (kinetic e a) = -pair13 a (hWedge e z)

  pair13_kin (a : Pot) (m : Mat 4 4) (p : V 4) (c : Pot) :
    pair13 a (Wave.kin m p c) = -contract4 p (JC (colegs m) a c)

  /-- Derivative of kinetic form -/
  d_kinetic {e : Fld (Frm (V 4))} {a : Fld Pot} {x : V 4}
      (he : DifferentiableAt ℝ e x) (ha : DifferentiableAt ℝ a x) :
    d₂ (parts (fun y => kinetic (e y) (a y)) x) =
      hWedge (e x) (d₁ (parts a x)) - pack12 (a x) (d₁ (parts e x))

  /-- Derivative of cross current; right hand side has no derivatives of
  the potentials except through kinetic derivatives. -/
  d_JC {e : Fld (Frm (V 4))} {a c : Fld Pot} {x : V 4}
      (he : DifferentiableAt ℝ e x) (ha : DifferentiableAt ℝ a x)
      (hc : DifferentiableAt ℝ c x) :
    d₃ (parts (fun y => JC (e y) (a y) (c y)) x) =
      -pair13 (c x) (d₂ (parts (fun y => kinetic (e y) (a y)) x) +
        pack12 (a x) (d₁ (parts e x))) -
      pair13 (a x) (d₂ (parts (fun y => kinetic (e y) (c y)) x))

  /-- Linearization of current identity -/
  d_J₁ {u v : Fld Split} {x : V 4} (hu : DifferentiableAt ℝ u x)
      (hv : DifferentiableAt ℝ v x) :
    d₃ (parts (fun y => J₁ (u y) (v y)) x) =
      leak₁ (u x) (v x) (T u x) (linT u v x)

  /-- Quadratic energy identity -/
  energy {u v : Fld Split} {x : V 4} (hu : DifferentiableAt ℝ u x)
      (hv : DifferentiableAt ℝ v x) :
    d₃ (parts (fun y => waveCurrent (u y).e (v y).a) x) =
      leak₂ (u x) (v x) (T u x) (linT u v x) (d₁ (parts (Split.a ∘ u) x))

/-! ## Polynomial and toll rules -/

poly_compile [
  Fc, Fb, Fℓ, Gb, Gℓ, GJ, Hb, Hℓ, HJ, linger,
  pair12, JC, ell₁, J₁, J₂,
  low₀, low₁, low₂, low₃, low₄,
  pair13, pair22, pack12, leakF, connJ, leak₁, leak₂
]

namespace Rules
open scoped Toll.Tactic

/- `linear.Foo` and `bi.Foo` below record and register linearity of `Foo`.
Use, e.g., `Rules.bi.kinetic`. -/

local macro "ward_linear " ops:ident,+ : command => do
  let cmds ← ops.getElems.mapM fun op => do
    let name := Lean.mkIdent (`linear ++ op.getId)
    `(@[toll_rule] theorem $name:ident : IsLinearMap ℝ $op:ident := by poly_fam)
  return ⟨Lean.mkNullNode (cmds.map (·.raw))⟩

local macro "ward_bi " ops:ident,+ : command => do
  let cmds ← ops.getElems.mapM fun op => do
    let name := Lean.mkIdent (`bi ++ op.getId)
    `(@[toll_rule] theorem $name:ident : IsBilinearMap ℝ $op:ident := by poly_fam)
  return ⟨Lean.mkNullNode (cmds.map (·.raw))⟩

ward_linear LorAlg.dual, Tcr.Ω, Tcr.n, Tcr.s, TAlg.lam, TAlg.e, TAlg.p, TAlg.γ,
  legs, legsMat, colegs,
  Res.E, Res.F, Res.G, Res.H, Res.W,
  Split.I, Split.U, Split.b, Split.a, Split.e, Split.cof,
  DivRes.dE, DivRes.dF, DivRes.dG, DivRes.dH, divOf, de,
  anti, readH, lowLift,
  Wave.raiseSlot

ward_bi dot, cross, mdot, LorAlg.act, LorAlg.br, skew, Tcr.dot,
  TAlg.act, TAlg.br, insertJ, TAlg.op, opWedge, tAct, hWedge, hTarget,
  packAct, pairCurrent, kinetic,
  couple, slotAct, feed, lowBit, lowSlot, dirac,
  rotA, maxSymb, dot4, dotLor, dotHP, dotA,
  Wave.dotPol, Wave.poleContract,
  Fc, Fb, Fℓ, Gb, Gℓ, GJ, Hb, Hℓ, HJ, pair12, pair13, pair22, pack12, leakF, connJ

variable {E G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]

@[toll_rule] theorem linear.tail : IsLinearMap ℝ (tail (α := E)) := by poly_fam
@[toll_rule] theorem linear.d₁ : IsLinearMap ℝ (d₁ (α := E)) := by poly_fam
@[toll_rule] theorem linear.d₂ : IsLinearMap ℝ (d₂ (α := E)) := by poly_fam
@[toll_rule] theorem linear.d₃ : IsLinearMap ℝ (d₃ (α := E)) := by poly_fam
@[toll_rule] theorem bi.push : IsBilinearMap ℝ (push (E := E)) := by poly_fam
@[toll_rule] theorem bi.pull₁ : IsBilinearMap ℝ (pull₁ (E := E)) := by poly_fam
@[toll_rule] theorem bi.contract3 : IsBilinearMap ℝ (contract3 (E := E)) := by poly_fam
@[toll_rule] theorem bi.contract4 : IsBilinearMap ℝ (contract4 (E := E)) := by poly_fam
@[toll_rule] theorem bi.long3 : IsBilinearMap ℝ (long3 (E := E)) := by poly_fam
@[toll_rule] theorem bi.long4 : IsBilinearMap ℝ (long4 (E := E)) := by poly_fam
@[toll_rule] theorem bi.cross3 : IsBilinearMap ℝ (cross3 (E := E)) := by poly_fam
@[toll_rule] theorem bi.wedgeK : IsBilinearMap ℝ (wedgeK (E := E)) := by poly_fam

@[toll_rule] theorem linear.map₂ {f : E → G} (hf : IsLinearMap ℝ f) :
    IsLinearMap ℝ (map₂ f) := by
  constructor
  · intro x y
    exact Prod.ext (funext fun _ => hf.map_add ..) (funext fun _ => hf.map_add ..)
  · intro z x
    exact Prod.ext (funext fun _ => hf.map_smul ..) (funext fun _ => hf.map_smul ..)

@[toll_rule] theorem bi.ell₁ :
    IsBilinearMap ℝ ell₁ := by poly_fam

@[toll_rule] theorem linear.J₁ (u : Split) :
    IsLinearMap ℝ (J₁ u) := by poly_fam

@[toll_rule] theorem linear.low₁ (u : Split) :
    IsLinearMap ℝ (low₁ u) := by poly_fam

theorem bi.linger :
    IsBilinearMap ℝ (fun u (x : Split × Two HP × Current) => linger u x.1 x.2.1 x.2.2) := by
  poly_fam

@[toll_rule] theorem bi.JC (e : Frm (V 4)) :
    IsBilinearMap ℝ (JC e) := by poly_fam

end Rules

end ADS.Tube

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
