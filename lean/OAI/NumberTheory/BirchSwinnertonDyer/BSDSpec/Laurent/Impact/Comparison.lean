module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Cochain
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Comparison specification

Here is the conclusion that we'll assert about the Laurent
expansion complexes, based purely on a little geography (the
`Lobby`), the arithmetic complexes and localization there, and
the "wiring" of abelian groups (rectangle labels with coefficients).
In the rest of the specification we'll say what the expansion
complexes are.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Impact

open HomologicalComplex

variable {P : Plaza}

/-- Formal wiring in IP and then in the outside category.
An exact extension of the rectangle wire, by filtered colimits. -/
structure Wire (P : Plaza) where
  F : Ab ⥤ P.IP
  colim : PreservesColimits F
  exact : PreservesFiniteLimits F
  additive : (F ⋙ P.out).Additive
  left : PreservesFiniteLimits (F ⋙ P.out)
  right : PreservesFiniteColimits (F ⋙ P.out)

abbrev Wire.W (B : Wire P) : Ab ⥤ P.PIP := B.F ⋙ P.out

instance (B : Wire P) : B.W.Additive := B.additive
instance (B : Wire P) : PreservesFiniteLimits B.W := B.left
instance (B : Wire P) : PreservesFiniteColimits B.W := B.right

/-- Identification of formal and actual wiring (on finitely generated inputs). -/
structure Warp (B : Wire P) (rect : Ab ⥤ P.Δ) where
  turn : B.F ⟶ rect ⋙ P.inside
  turn_iso (A : Ab) [Module.Finite ℤ A] : IsIso (turn.app A)

/-- Groups and indexing data. -/
structure Lobby where
  S : Finset Nat.Primes
  V : Type
  [finite : Finite V]
  Q : Type
  [qGrp : Group Q]
  [qTop : TopologicalSpace Q]
  H : Type
  [hGrp : Group H]
  [hTop : TopologicalSpace H]
  D : V → Type
  [dGrp : ∀ w, Group (D w)]
  [dTop : ∀ w, TopologicalSpace (D w)]
  q : H →ₜ* Q
  sub : ∀ w, D w →ₜ* H

attribute [instance] Lobby.finite Lobby.qGrp Lobby.qTop Lobby.hGrp Lobby.hTop
  Lobby.dGrp Lobby.dTop

abbrev Lobby.loc (L : Lobby) (w : L.V) := L.q.comp (L.sub w)

def Lobby.Allowed (L : Lobby) (M : Coeff L.Q) : Prop :=
  ∀ p : Nat.Primes, p.val ∣ Nat.card M.B → p ∈ L.S

variable {L : Lobby}

def Encodes {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {i : G →ₜ* H} (A : Cochains i) {M N : Coeff G}
    (U : AddSubgroup ((A.obj M).homology 1)) (a : M.Map N) : Prop :=
  Function.Injective a.f ∧ ∀ x, homologyMap (A.map a) 1 x = 0 ↔ x ∈ U

/-- The Galois complexes, before wiring. -/
structure Source (L : Lobby) where
  G : Cochains (ContinuousMonoidHom.id L.Q)
  D (w : L.V) : Cochains (L.sub w)
  restricts (w) : (D w).Computes
  loc (M : Coeff L.Q) (w : L.V) :
    G.obj M ⟶ (D w).obj (M.res (L.loc w))
  loc_read (M w) (n : ℕ) (c) (x) :
    (D w).read (M.res (L.loc w)) n ((loc M w).f (n : ℤ) c) x =
      G.read M n c (L.q ∘ x)
  fiber (M : Coeff L.Q) : Fiber (loc M)

  /- Finiteness and encodability of local conditions. -/
  globally (M i) : L.Allowed M → Finite ((G.obj M).homology i)
  locally (w M i) : Finite (((D w).obj M).homology i)
  compactly (M i) : L.Allowed M → Finite ((fiber M).obj.homology i)
  encode (w M U) : ∃ N, ∃ a : Coeff.Map M N, Encodes (D w) U a

abbrev Source.Conditions (A : Source L) (M : Coeff L.Q) :=
  (w : L.V) → AddSubgroup (((A.D w).obj (M.res (L.loc w))).homology 1)

structure Sel {A : Source L} {M : Coeff L.Q} (U : A.Conditions M) where
  group : Ab
  incl : group ⟶ (A.G.obj M).homology 1
  mono : Mono incl
  mem (x) : (∃ s, incl s = x) ↔ ∀ w, homologyMap (A.loc M w) 1 x ∈ U w

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {i : G →ₜ* H} {B : Wire P} {A : Source L}

/-- A section complex with evaluation. -/
structure Target (B : Wire P) (C : Cochains i) extends System G P.PIP where
  eval (M : Coeff G) : (complexes B.W).obj (C.obj M) ⟶ obj M
  natural {M N : Coeff G} (a : M.Map N) :
    eval M ≫ map a = (complexes B.W).map (C.map a) ≫ eval N

/-- Diagram of complexes with evaluation, compatible with localization.
The requirements already imply naturality on compact supports:
such a commuting square induces a map of fibers, here denoted
`onFiber`. Thus the compatibility of alpha with local inclusion.
And compatibility with coefficient connecting maps: fiber too is
termwise exact in coefficients, and evaluation between complexes is
natural, so use the cohomology sequence. -/
structure Expansion (B : Wire P) (A : Source L) where
  mer : Target B A.G
  laur (w : L.V) : Target B (A.D w)
  expand (M : Coeff L.Q) (w : L.V) :
    mer.obj M ⟶ (laur w).obj (M.res (L.loc w))
  natural {M N : Coeff L.Q} (a : M.Map N) (w : L.V) :
    mer.map a ≫ expand N w =
      expand M w ≫ (laur w).map (a.res (L.loc w))
  comm (M : Coeff L.Q) (w : L.V) :
    mer.eval M ≫ expand M w =
      (complexes B.W).map (A.loc M w) ≫ (laur w).eval (M.res (L.loc w))
  compact (M : Coeff L.Q) : Fiber (expand M)
  onFiber (M : Coeff L.Q) :
    FiberMap B.W (A.fiber M) (compact M)
      (mer.eval M) (fun w => (laur w).eval (M.res (L.loc w)))

namespace Expansion
variable (X : Expansion B A) (M : Coeff L.Q)

abbrev comparison (i : ℤ) : B.W.obj ((A.fiber M).obj.homology i) ⟶
    (X.compact M).obj.homology i :=
  alpha B.W (X.onFiber M).map i

variable {M}

/-- Evaluation on Selmer into meromorphic cohomology. -/
def selMap {U : A.Conditions M} (s : Sel U) :
    B.W.obj s.group ⟶ (X.mer.obj M).homology 1 :=
  B.W.map s.incl ≫ alpha B.W (X.mer.eval M) 1

/-- Expansion in degree one then change of coefficients. -/
def test {w : L.V} {N : Coeff (L.D w)} (a : (M.res (L.loc w)).Map N) :
    (X.mer.obj M).homology 1 ⟶ ((X.laur w).obj N).homology 1 :=
  homologyMap (X.expand M w) 1 ≫ homologyMap ((X.laur w).map a) 1

/-- The Selmer assertion at U: for **any** encoding,
evaluation identifies wired Selmer with the kernel of the tests. -/
def Selmer (U : A.Conditions M) : Prop :=
  ∃ s : Sel U, Mono (X.selMap s) ∧
    ∀ (N : ∀ w, Coeff (L.D w)) (a : ∀ w, (M.res (L.loc w)).Map (N w)),
      (∀ w, Encodes (A.D w) (U w) (a w)) →
      ∀ (T : P.PIP) (x : T ⟶ (X.mer.obj M).homology 1),
        (∃ y, y ≫ X.selMap s = x) ↔ (∀ w, x ≫ X.test (a w) = 0)

end Expansion

def Target.Low {C : Cochains i} (X : Target B C) (r : ℕ) (M : Coeff G) : Prop :=
  let z : ℤ := min 2 ((r : ℤ)-1)
  (∀ n : ℤ, n < z → IsIso (alpha B.W (X.eval M) n)) ∧
  (∀ n : ℤ, n ≤ z → Mono (alpha B.W (X.eval M) n))

/-- **Comparison claim**, given r active axes. -/
structure Comparison (X : Expansion B A) (r : ℕ) : Prop where
  iso (M i) : L.Allowed M → i < (r : ℤ) → IsIso (X.comparison M i)
  mono (M) : L.Allowed M → Mono (X.comparison M r)
  not_epi (M) : L.Allowed M → Nontrivial M.B → ¬ Epi (X.comparison M r)

  global_low : ∀ M, L.Allowed M → X.mer.Low r M
  local_low : ∀ w N, (X.laur w).Low r N

  selmer : 2 ≤ r → ∀ M, L.Allowed M → ∀ U : A.Conditions M, X.Selmer U

end BSDSpec.Laurent.Impact

end OAI.NumberTheory.BirchSwinnertonDyer
