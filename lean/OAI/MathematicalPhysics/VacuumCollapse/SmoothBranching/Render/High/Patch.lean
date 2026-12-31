module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignQuant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Microlocal patch operators

This file specifies the operators of the high-frequency construction.
We work in torus patches in the physical Cartesian coordinates, scaled so
the center annulus (input residual localization) is small. Thus we use
wide patches to allow a fixed principal propagation time; patch width
parameter `w`, i.e. log width, scales linearly in the time. See `Chart`.

Here also is the finite criterion on operator modifications needed
for the statistical application. This allows decay estimates via a
corrected Egorov test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Chart Cyl Micro Matrix Gravity
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC

sb_fix_matrix

structure Config where
  /-- Log width parameter. -/
  w : ℕ
  /-- Unsigned propagation time. -/
  T : ℝ
  /-- Ray splitting threshold, from the damping condition. -/
  c : ℝ
  /-- Elliptic post-correction scale. -/
  μ : ℝ
  /-- A standard paraproduct stencil (choice immaterial). -/
  stencil : Stencil 4

structure Config.Valid (c : Config) : Prop where
  time : 0 < c.T
  threshold : 0 < c.c
  aperture : 0 < c.μ

def Config.time (c : Config) (s : Bool) : ℝ := if s then c.T else -c.T

def Config.para (c : Config) : ParaCfg 4 := ⟨c.stencil, 0, true⟩

namespace Fiber

open EAlg

variable (g : Ten ℝ) (b : Block)

def top (ξ : V 4) : CM :=
  cpx (TT.symbol g ξ (gaugeSymbol b ξ) b.A)

/-- Regular numerator of the inverse principal symbol. -/
def residue (ξ : V 4) : CM :=
  cpx (TT.residue g ξ (gaugeSymbol b ξ) b.A)

def normal (ξ : V 4) : V 4 :=
  (1 / 2 : ℝ) • (EAlg.mat g *ᵥ ξ)

def xtop (ξ : V 4) : CM :=
  fderiv ℝ (top g b) ξ (normal g ξ)

/-- Elliptic correction. At unit ξ:

`1 - top * post = mask • (xtop * residue).`
-/
def post (μ : ℝ) (ξ : V 4) : CM :=
  ellipse μ (quadChar g ξ) (residue g b ξ)
    (fderiv ℝ (residue g b) ξ (normal g ξ))

def forward (c : ℝ) (x ξ : V 4) : ℝ :=
  Real.smoothTransition ((x 0 * ((EAlg.mat g)⁻¹ *ᵥ ξ) 0 / (c * rad x) + 1) / 2)

end Fiber

/-! ## Patch symbols -/

structure Page where
  g : Tensor
  /-- Increment in principal part. -/
  h : Tensor
  b : BlockField
  /-- Optionally replace the first-order coefficient; this allows using
  other frames such as conjugation by a scalar weight. -/
  replaceB : Option (V 4 → Slot → RM)

/-- At patch `j`, use fields in patch units, i.e. scaled by patch `j`. -/
def page (d : Data) (h : Tensor) (j : ℤ) : Page :=
  ⟨scroll j d.1.1, scroll j h, scroll j d.2.2, none⟩

namespace Page

variable (P : Page)

def met : Tensor := P.g + P.h

def coeffA (x : V 4) := linA (P.met x) (P.b x)

def coeffB (x : V 4) : Slot → RM :=
  match P.replaceB with
  | none => linB (rj1 P.g x) (rj1 P.b x)
  | some f => f x

def coeffC (x : V 4) := linC (dir x) (rj2 P.g x) (rj2 P.b x)

variable (c : Config)

def diff : DiffOp where
  a i j y :=
    let x := wrap y
    coat c.w x • P.coeffA x i j
  b j y :=
    let x := wrap y
    (coat c.w x / rad x) • P.coeffB x j +
      ∑ i, pd i (coat c.w) x • P.coeffA x i j

def v : Sym :=
  shell (-1) (ν c.w) fun z =>
    rad z.1 • Fiber.residue (P.met z.1) (P.b z.1) z.2

def p : Phase → ℝ :=
  shell 1 (ν c.w) fun z =>
    rad z.1 * EAlg.quadChar (P.met z.1) z.2

def model : Model := ⟨P.diff c, P.v c, P.p c⟩

def post : Sym :=
  shell (-2) (ν c.w) fun z =>
    Fiber.post (P.met z.1) (P.b z.1) c.μ z.2

def forward : Phase → ℝ :=
  shell 0 (ν c.w) fun z =>
    Fiber.forward (P.met z.1) c.c z.1 z.2

def sign (s : Bool) : Phase → ℝ :=
  if s then P.forward c else 1 - P.forward c

end Page

/-! ## Torus operators -/

abbrev Wave := FSeq 4 Pol
abbrev Endo := FOp 4 Pol Pol

def cutOp (χ : V 4 → ℝ) : Endo :=
  vmulOp (fun y => χ (wrap y) • 1)

irreducible_def DiffOp.op (D : DiffOp) (p : ParaCfg 4) : Endo :=
  (∑ i, ∑ j, p.pmul (fun x => cpx (D.a i j x)) ∘ₗ (-vdiffOp i) ∘ₗ vdiffOp j) +
  ∑ i, p.pmul (fun x => cpx (D.b i x)) ∘ₗ (-vdiffOp i)

/-- Changes in L and in V-core. Ordinary usage (Macro) takes `Δ = 0`. -/
abbrev Change := Endo × Endo

namespace Page

variable (P : Page) (c : Config)

/-- Para operator plus change. -/
def L (Δ : Change) : Endo := (P.diff c).op c.para + Δ.1

def core (Δ : Change) : Endo := requant (P.v c) + Δ.2

def Vop (Δ : Change) : Endo := cutOp (η c.w) ∘ₗ P.core c Δ

/-- Generator on `[0,1]`. -/
def gen (Δ : Change) (s : Bool) : Endo :=
  (-Complex.I * c.time s) • (P.L c Δ ∘ₗ P.Vop c Δ)

def Wcore : Endo := requant (P.post c)

def Wop : Endo := cutOp (η c.w) ∘ₗ P.Wcore c

def signOp (s : Bool) : Endo :=
  let F := requant fun z => P.forward c z • 1
  if s then F else LinearMap.id - F

lemma add_signOp : P.signOp c true + P.signOp c false = LinearMap.id :=
  add_sub_cancel ..

end Page

/-! ## Perturbation checklist

At each residual order `s`, check:
* operator smallness, including on finitely many spare levels;
* crude energy condition (any price);
* corrected energy test on a family of observables.

The upper energy observable at `s+1` is used to handle differences.
We also use energy at one lower level to preserve high-frequency
localization.

Corrections need only be **static**. Thus we can use them for
fixed-energy propagation without any time calculus for the correction.
For transporting observables, take short intervals and interpolate
corrected energy forms.
-/

/-- Changes small through spare levels. -/
structure Small (s τ : ℝ) (Δ : Change) : Prop where
  first (j : ℤ) (hj : |j| ≤ 6) :
    Bd (vsob (s + j + 2)) (vsob (s + j)) Δ.1 τ
  second (j : ℤ) (hj : |j| ≤ 6) :
    Bd (vsob (s + j)) (vsob (s + j + 1)) Δ.2 τ

/-- Crude diagonal condition at energy level `r`. -/
def FinitePrice (r : ℝ) (g : Endo) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ u, FinSupp u →
    (wpair (vsob r) u (g u)).re ≤ C * (wpair (vsob r) u u).re

/-- Real energy bracket. -/
def eb (g A : Endo) (u : Wave) : ℝ :=
  (pair (g u) (A u)).re + (pair u (A (g u))).re

/-- Existence of a small correction recovering nominal energy bracket on `A`. -/
def Corrects (r τ : ℝ) (nominal actual A : Endo) : Prop :=
  ∃ C : Endo, Bd (vsob r) (vsob (-r)) C τ ∧
    ∀ u, Fits (vsob (r + 1)) u → ∀ R, Ball (vsob r) u R →
      |eb actual (A + C) u - eb nominal A u| ≤ τ * R ^ 2

/-- The finite order seminorm we use in specifying test symbols. -/
def UnitBound (k : ℕ) (a : Sym) (C : ℝ) : Prop :=
  ∀ z : Phase, rad z.2 = 1 → ∀ j ≤ k, ‖iteratedFDeriv ℝ j a z‖ ≤ C

/-- The energy tests. -/
structure Tests (k : ℕ) (s τ : ℝ) (nominal actual : Endo) : Prop where
  price (j : ℤ) (hj : |j| ≤ 4) : FinitePrice (s + j) actual
  basic (j : ℤ) (hj : |j| ≤ 1) :
    Corrects (s + j) τ nominal actual (weightOp (vsob (2 * (s + j))))
  transport (a : Sym) (ha : HClass k (2*s) a) (hb : UnitBound k a (τ⁻¹)) :
    Corrects s τ nominal actual (requant a)

/-- Patch criterion for the changes. -/
structure Check (P : Page) (c : Config) (k : ℕ) (s τ : ℝ) (Δ : Change) : Prop where
  small : Small s τ Δ
  real (u : Wave) : vflipConj (Δ.1 u) = Δ.1 (vflipConj u)
  tests (e : Bool) : Tests k s τ (P.gen c 0 e) (P.gen c Δ e)

variable {s τ τ' : ℝ} {k : ℕ} {nominal actual A : Endo} {P : Page} {c : Config} {Δ : Change}

lemma Small.zero (hτ : 0 ≤ τ) : Small s τ 0 :=
  ⟨fun _ _ => Bd.zero.mono hτ, fun _ _ => Bd.zero.mono hτ⟩

lemma Small.mono (h : Small s τ Δ) (hτ : τ ≤ τ') : Small s τ' Δ :=
  ⟨fun j hj => (h.first j hj).mono hτ, fun j hj => (h.second j hj).mono hτ⟩

lemma Corrects.refl (hτ : 0 ≤ τ) : Corrects s τ actual actual A :=
  ⟨0, Bd.zero.mono hτ, fun _ _ _ _ => by rw [add_zero, sub_self, abs_zero]; positivity⟩

lemma Corrects.mono (h : Corrects s τ nominal actual A) (hτ : τ ≤ τ') :
    Corrects s τ' nominal actual A :=
  h.imp fun _ ⟨hb, he⟩ => ⟨hb.mono hτ,
    fun _ hu _ hR => (he _ hu _ hR).trans (mul_le_mul_of_nonneg_right hτ (sq_nonneg _))⟩

lemma Tests.refl (hτ : 0 ≤ τ) (hp : ∀ j : ℤ, |j| ≤ 4 → FinitePrice (s + j) actual) :
    Tests k s τ actual actual :=
  ⟨hp, fun _ _ => .refl hτ, fun _ _ _ => .refl hτ⟩

lemma UnitBound.mono {a : Sym} {C C' : ℝ}
    (h : UnitBound k a C) (hC : C ≤ C') : UnitBound k a C' :=
  fun _ hz _ hj => (h _ hz _ hj).trans hC

lemma Tests.mono (h : Tests k s τ nominal actual) (hτ : 0 < τ) (hτ' : τ ≤ τ') :
    Tests k s τ' nominal actual :=
  ⟨h.price, fun j hj => (h.basic j hj).mono hτ', fun a ha hb =>
    (h.transport a ha (hb.mono (antitoneOn_inv_pos hτ (hτ.trans_le hτ') hτ'))).mono hτ'⟩

lemma Check.mono (h : Check P c k s τ Δ) (hτ : 0 < τ) (hτ' : τ ≤ τ') :
    Check P c k s τ' Δ :=
  ⟨h.small.mono hτ', h.real, fun e => (h.tests e).mono hτ hτ'⟩

lemma Check.zero (hτ : 0 ≤ τ)
    (hp : ∀ e, ∀ j : ℤ, |j| ≤ 4 → FinitePrice (s + j) (P.gen c 0 e)) :
    Check P c k s τ 0 :=
  ⟨.zero hτ, fun _ => map_zero _, fun e => .refl hτ (hp e)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
