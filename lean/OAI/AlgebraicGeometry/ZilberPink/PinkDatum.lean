module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Torus
public import OAI.NumberTheory.Transcendence.Groups.Arith.Defs

/-!
# Mixed Shimura data

The matrix group and Hodge conditions follow Richard Pink, *Arithmetical
compactification of mixed Shimura varieties* (1990), Definition 2.1.
Clause (v) uses the weight filtration in the effective Zilber–Pink manuscript.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix

/-- Linear algebraic group over ℚ.

We use closed matrix groups; `DefinedOver` says Galois invariant, the usual
coordinate criterion for definition over ℚ. -/
structure QGrp where
  n : Type
  [finite : Fintype n]
  [dec : DecidableEq n]
  sub : Subgroup (GL n ℂ)
  closed : ZClosed (sub : Set (GL n ℂ))
  rational : DefinedOver ℚ (sub : Set (GL n ℂ))

attribute [instance] QGrp.finite QGrp.dec

abbrev cc : GalC := Complex.conjAe.toRingEquiv

namespace QGrp

instance : CoeSort QGrp Type := ⟨fun G => G.sub⟩

variable (G : QGrp)

abbrev Mat := Matrix G.n G.n ℂ

def gal (σ : GalC) (g : G) : G :=
  ⟨twist σ g.val, G.rational σ (.rat _) g.property⟩

abbrev pts (R : Type) [CommRing R] [Algebra R ℂ] : Subgroup G := subpoints G.sub R

abbrev Conn : Prop := ZConnected (G.sub : Set (GL G.n ℂ))

abbrev W := unipotentRadical G.sub

@[ext] structure Hom (G H : QGrp) where
  hom : G →* H
  regular : Regular hom
  gal (σ g) : hom (G.gal σ g) = H.gal σ (hom g)

instance {G H : QGrp} : CoeFun (G.Hom H) (fun _ => G → H) := ⟨fun f => f.hom⟩

/-- Projection onto quotient by N. -/
def Hom.QuotientBy {G H : QGrp} (f : G.Hom H) (N : Subgroup (GL G.n ℂ)) : Prop :=
  Function.Surjective f ∧ ∀ g : G, f g = 1 ↔ g.val ∈ N

/-- Projection onto the adjoint quotient. -/
def Hom.Adjoint {G H : QGrp} (f : G.Hom H) : Prop :=
  Function.Surjective f ∧ ∀ g : G, f g = 1 ↔ g ∈ Subgroup.center G.sub

def CompactType : Prop := IsCompact (G.pts ℝ : Set G)

/-- No nontrivial ℚ-direct factor of compact type. -/
def NoCompactFactor : Prop :=
  ∀ (H : QGrp) (q : G.Hom H) (ι : H.Hom G),
    (∀ h, q (ι h) = h) → (∀ h g, q g = 1 → Commute (ι h) g) → H.CompactType → Subsingleton H

/-- Cartan involution given by conjugation by real point t:
is involutive and twisting real structure gives a compact form. -/
def Cartan (t : G) : Prop :=
  t * t ∈ Subgroup.center G.sub ∧ IsCompact {g | t * G.gal cc g * t⁻¹ = g}

/-- ℚ-split torus (all characters are rational). -/
def SplitTorus : Prop :=
  IsTorus G.sub ∧
  ∀ χ : G →* ℂˣ, Regular χ → ∀ σ g, χ (G.gal σ g) = twist σ (χ g)

/-- Torus, almost direct product of split and compact. -/
def MixedTorus : Prop :=
  IsTorus G.sub ∧
  ∃ (S C : QGrp) (a : S.Hom G) (b : C.Hom G),
    S.SplitTorus ∧ IsTorus C.sub ∧ C.CompactType ∧
    Function.Injective a ∧ Function.Injective b ∧
    (∀ g, ∃ s t, a s * b t = g) ∧ (Set.range a ∩ Set.range b).Finite

/-- Action by automorphisms (all over ℚ). -/
structure Acts (T B : QGrp) where
  act : T →* MulAut B
  regular : Regular (Function.uncurry (fun t b => act t b))
  gal (σ t b) : act (T.gal σ t) (B.gal σ b) = B.gal σ (act t b)

/-- Action of the center of the reductive quotient on a given radical grade
factors through a mixed torus (clause viii). Quantified over models of
center and grade: `q` reductive quotient, `j` central inclusion, `ι`
inclusion of N, `p` projection of N onto N/K. -/
def Through (N K : Subgroup (GL G.n ℂ)) : Prop :=
  ∀ (R Z H B : QGrp)
    (q : G.Hom R) (j : Z.Hom R) (ι : H.Hom G) (p : H.Hom B),
    q.QuotientBy G.W →
    Function.Injective j → (∀ r, r ∈ Set.range j ↔ r ∈ Subgroup.center R.sub) →
    Function.Injective ι → (∀ g : G, g ∈ Set.range ι ↔ g.val ∈ N) →
    Function.Surjective p → (∀ h, p h = 1 ↔ (ι h).val ∈ K) →
    ∃ (T : QGrp) (α : Z.Hom T) (a : T.Acts B), T.MixedTorus ∧
      ∀ z g, q g = j z → ∀ h h', g * ι h * g⁻¹ = ι h' →
        a.act (α z) (p h) = p h'

end QGrp

/-- Complex points of Deligne's torus. -/
abbrev SDel := ℂˣ × ℂˣ

def iDel : SDel :=
  let i := Units.mk0 Complex.I Complex.I_ne_zero
  (i, -i)

/-- Pointwise homomorphism. -/
@[ext] structure Hodge (G : QGrp) where
  hom : SDel →* G
  regular : Regular hom

instance {G : QGrp} : CoeFun (Hodge G) (fun _ => SDel → G) := ⟨fun h => h.hom⟩

def char (p q : ℤ) (s : SDel) : ℂ :=
  (s.1 : ℂ) ^ (-p) * (s.2 : ℂ) ^ (-q)

namespace Hodge

variable {G : QGrp} (h : Hodge G)

/-- Hodge filtration on the ambient representation. -/
def F (j : ℤ) : Submodule ℂ (G.n → ℂ) :=
  ⨆ p, ⨆ (_ : j ≤ p), ⨆ q, Submodule.span ℂ
    {v | ∀ s, (h s).val.val *ᵥ v = char p q s • v}

attribute [local instance 100] LieRing.ofAssociativeRing

def adjEig (p q : ℤ) : Submodule ℂ G.Mat :=
  Submodule.span ℂ {A | A ∈ lieOf G.sub ∧ ∀ s,
    (h s).val.val * A * ((h s).val⁻¹).val = char p q s • A}

def adjW (n : ℤ) : Submodule ℂ G.Mat :=
  ⨆ p, ⨆ q, ⨆ (_ : p + q ≤ n), h.adjEig p q

def adjF (j : ℤ) : Submodule ℂ G.Mat :=
  ⨆ p, ⨆ (_ : j ≤ p), ⨆ q, h.adjEig p q

def Types : Prop :=
  ∀ p q, h.adjEig p q ≠ ⊥ → -1 ≤ p ∧ -1 ≤ q ∧ p + q ≤ 0

def Weights (U : Subgroup (GL G.n ℂ)) : Prop :=
  ∀ n, h.adjW n =
    if n < -2 then ⊥
    else if n = -2 then (lieOf U).toSubmodule
    else if n = -1 then (lieOf G.W).toSubmodule
    else (lieOf G.sub).toSubmodule

/-- Rational mixed Hodge condition for adjoint filtrations: weight filtration
rational, and induced Hodge filtration opposed to its conjugate on each
weight grade. -/
def MHS : Prop :=
  (∀ n, DefinedOver ℚ (h.adjW n : Set G.Mat)) ∧
  ∀ n p : ℤ,
    let A := h.adjW (n-1) ⊔ (h.adjW n ⊓ h.adjF p)
    let B := h.adjW (n-1) ⊔ (h.adjW n ⊓
      Submodule.span ℂ (twist cc '' (h.adjF (n+1-p) : Set G.Mat)))
    A ⊔ B = h.adjW n ∧ A ⊓ B = h.adjW (n-1)

structure Good (h : Hodge G) (U : Subgroup (GL G.n ℂ)) : Prop where
  -- (ii)
  real_mod (s : SDel) :
    ((G.gal cc (h s))⁻¹ * h (twist cc s.swap)).val ∈ U
  -- (iii)
  central (g : G) (z : ℂˣ) :
    (h (z,z) * g * (h (z,z))⁻¹ * g⁻¹).val ∈ G.W
  -- (iv)
  mhs : h.MHS
  types : h.Types
  -- (v)
  weights : h.Weights U
  -- (vi) & (vii)
  pure_adj (R A : QGrp) (q : G.Hom R) (a : R.Hom A) :
    q.QuotientBy G.W → a.Adjoint →
      A.Cartan (a (q (h iDel))) ∧ A.NoCompactFactor

end Hodge

/-- `G(ℝ)·U(ℂ)` (for U normal). -/
def QGrp.plus (G : QGrp) (U : Subgroup (GL G.n ℂ)) : Subgroup G :=
  G.pts ℝ ⊔ U.subgroupOf G.sub

/-- Pink mixed Shimura datum. -/
structure Datum where
  P : QGrp
  conn : P.Conn
  U : Subgroup (GL P.n ℂ)
  closedU : ZClosed (U : Set (GL P.n ℂ))
  ratU : DefinedOver ℚ (U : Set (GL P.n ℂ))
  normalU : P.sub ≤ Subgroup.normalizer (U : Set (GL P.n ℂ))
  leU : U ≤ P.W
  X : Type
  [act : MulAction (P.plus U) X]
  transitive (x y : X) : ∃ g : P.plus U, g • x = y
  h : X → Hodge P
  equivariant (g : P.plus U) (x : X) (s : SDel) :
    h (g • x) s = g.val * h x s * g.val⁻¹

  -- (i)
  finite (y) : (h ⁻¹' {y}).Finite
  good : ∃ x, (h x).Good U
  -- (viii)
  throughU : P.Through U ⊥
  throughV : P.Through P.W U
  /-- Homogeneous space topology (quotient topology). -/
  [top : TopologicalSpace X]
  quotient (x : X) : Topology.IsQuotientMap (fun g : P.plus U => g • x)

attribute [instance] Datum.act Datum.top

namespace Datum

abbrev plus (D : Datum) := D.P.plus D.U
abbrev W (D : Datum) := D.P.W

/-- Pink morphism. -/
structure Hom (D E : Datum) where
  φ : D.P.Hom E.P
  plus_mem (g : D.plus) : φ g.val ∈ E.plus
  map : D.X → E.X
  equivariant (g : D.plus) (x : D.X) :
    map (g • x) = (⟨_, plus_mem g⟩ : E.plus) • map x
  compat (x) (s) : E.h (map x) s = φ (D.h x s)

def Hom.Emb {D E : Datum} (f : D.Hom E) : Prop :=
  Function.Injective f.φ ∧ Function.Injective f.map

end Datum
end OAI.AlgebraicGeometry.ZilberPink.Pink
