module
public import OAI.NumberTheory.EllipticRank.SAM.Clock
public import OAI.NumberTheory.RankCircuits.HX.SumHom
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open IPred

/-- Signed phase action. -/
structure Beat (c : Clock G) (X : C.Obj) where
  w : ℤˢ → (X ⟶ₕ X)
  legal_w : Legal w
  zero : w 0 = .id X
  add (a b) : w (a+b) = (w a).comp (w b)
  period (t) : w (c.N * t) = .id X
  half : w ((c.N/2 : ℕˢ) : ℤˢ) = -Hom.id X
  two_ker : (Hom.id X + Hom.id X).ker = ⊥

variable {c : Clock G} {X Z : C.Obj}

def Beat.Locks (u : Beat c X) (v : Beat c Z) (f : X ⟶ₕ Z) : Prop :=
  ∀ a, f.comp (u.w a) = (v.w a).comp f

def Beat.Stable (u : Beat c X) (U : X.Sub) : Prop :=
  ∀ a, (u.w a).image U ≤ U

/-- Lattice realization of internal masks by subobjects.
`I` arbitrary, not assumed testable. -/
structure Screen (I : NSA.Obj.{0}) (X : C.Obj) where
  atSet : IPred I → X.Sub
  legal_atSet : Legal atSet
  full : atSet fullP = ⊤
  empty : atSet emptyP = ⊥
  cap {u v t} : (∀ i, i ∈ t ↔ i ∈ u ∧ i ∈ v) → atSet t = atSet u ⊓ atSet v
  cup {u v t} : (∀ i, i ∈ t ↔ i ∈ u ∨ i ∈ v) → atSet t = atSet u ⊔ atSet v

variable {I D : NSA.Obj.{0}}

/-- Poly-size finite automaton reading coordinates with margins
recognizes the retention mask on a good domain. -/
def Reads {α : NSA.Obj.{0}} (P : ℝˢ)
    (x : α ⟶ᵢ I ⟶ᵢ fixed ℝ) (good θ : IPred α) : Prop :=
  ∃ (A : NSA.Obj.{0}) (_ : HFinite A) (s : fixed ℕ ⟶ᵢ α ⟶ᵢ A) (n : ℕˢ),
    (hcard A : ℝˢ) ≤ P ∧ (n : ℝˢ) ≤ P ∧
    (∀ a, a ∈ good → ∀ b, b ∈ good → s 0 a = s 0 b) ∧
    (∀ (t : ℕˢ), t < n → ∀ h : A, ∃ i : I,
      ∀ a, a ∈ good → ∀ b, b ∈ good → s t a = h → s t b = h →
        |x a i - x b i| ≤ P⁻¹ → s (t+1) a = s (t+1) b) ∧
    (∀ a, a ∈ good → ∀ b, b ∈ good → s n a = s n b →
      (a ∈ θ → b ∈ θ))

/-- Label spaces A,B,C' (input, control, output) have momenta x,y,z
indexed by I. For design in D and integer phase shift depending on control
we get an arrow X ⟶ Z specified even on parts restricted to sets of controls,
respecting conservation of momentum. -/
structure Rig (I D : NSA.Obj.{0}) (c : Clock G) (X Z : C.Obj) where
  A : NSA.Obj.{0}
  B : NSA.Obj.{0}
  C' : NSA.Obj.{0}
  x : A ⟶ᵢ I ⟶ᵢ fixed ℝ
  y : B ⟶ᵢ I ⟶ᵢ fixed ℝ
  z : C' ⟶ᵢ I ⟶ᵢ fixed ℝ
  sx : Screen A X
  sz : Screen C' Z
  u : Beat c X
  v : Beat c Z
  stable_x (p) : u.Stable (sx.atSet p)
  stable_z (p) : v.Stable (sz.atSet p)
  shift : D → (B ⟶ᵢ fixed ℤ) → IPred B → (X ⟶ₕ Z)
  legal_shift : Legal shift
  lock (d s p) : u.Locks v (shift d s p)
  plus (d s) {p q r} :
    (∀ b, b ∈ r ↔ b ∈ p ∨ b ∈ q) → (∀ b, b ∈ p → b ∈ q → False) →
    shift d s r = shift d s p + shift d s q
  phase (d : D) (s t : B ⟶ᵢ fixed ℤ) (p : IPred B) (j : ℤˢ) :
    (∀ b, b ∈ p → t b = s b + j) →
    shift d t p = (v.w j).comp (shift d s p)
  momentum (d s p) (l : IPred A) (r : IPred C') :
    (∀ a, a ∈ l → ∀ b, b ∈ p → ∀ c',
      (∀ i, |x a i - (z c' i + y b i)| ≤ (c.M : ℝˢ)⁻¹) → c' ∈ r) →
    (shift d s p).image (sx.atSet l) ≤ sz.atSet r

namespace Rig
variable (r : Rig I D c X Z)

def bare (d : D) := r.shift d (iconst _ (0 : ℤˢ)) fullP

@[internal]
def freq {A : NSA.Obj.{0}} (θ : D ⟶ᵢ IPred A) (a : A) : ℝˢ :=
  ★((Nat.card {d // θ d a} : ℝ) / Nat.card D)

/-- Coverage by readable retention masks; loss budget h.
Parameter P for polynomial bounds. -/
structure Laser (P p : ℝˢ) (h : G.R) where
  bound_x (a i) : |r.x a i| ≤ P
  bound_y (b i) : |r.y b i| ≤ P
  bound_z (a i) : |r.z a i| ≤ P
  dim_x : X.dim ≤ G.res P
  nonneg : 0 ≤ p
  le_one : p ≤ 1
  θ : D ⟶ᵢ IPred r.A
  good : IPred r.A
  coverage (a) : a ∈ good → p ≤ freq θ a
  reads (d) : Reads P r.x good (θ d)
  loss (d) :
    (X.dim - (r.sx.atSet good).dim) +
      (r.sx.atSet (θ d) ⊓ (r.bare d).ker).dim ≤ h

end Rig

/-- One programmable arrow, as internal parameters. The shift can
depend on control's momentum vector. -/
abbrev Play (I D : NSA.Obj.{0}) := D ×ᵢ ((I ⟶ᵢ fixed ℝ) ⟶ᵢ fixed ℤ)

/-- Multiple rows each with arbitrarily many columns. -/
abbrev Choir (I D : NSA.Obj.{0}) (m : ℕˢ) :=
  HFin m ⟶ᵢ fixed ℕ ⟶ᵢ Play I D

abbrev Stage (X : C.Obj) (k : ℕˢ) [G.Small (HFin k)] :=
  Πₕ _ : HFin k, X

namespace Rig
variable (r : Rig I D c X Z)

attribute [legal] Rig.legal_shift
def eval (a : Play I D) : X ⟶ₕ Z :=
  r.shift (ifst a) (icomp (isnd a) r.y) fullP

@[legal] theorem legal_eval : Legal r.eval := by
  have := r.legal_shift
  unfold eval
  legal

variable {m : ℕˢ} [G.Small (HFin m)] (k : ℕˢ) [G.Small (HFin k)]

def run (M : Choir I D m) : Stage X k ⟶ₕ Stage Z m :=
  Hom.pi fun i => Hom.copi fun j => r.eval (M i (hval j))

@[legal] theorem legal_run : Legal (r.run (m:=m) k) := by
  unfold run; legal

end Rig

/-- Short list of matrix trials, with testable index count. -/
structure Menu (I D : NSA.Obj.{0}) (m : ℕˢ) where
  seeds : NSA.Obj.{0}
  [test : Testable seeds]
  [nonempty : Nonempty seeds]
  trial : seeds ⟶ᵢ Choir I D m

attribute [instance] Menu.test Menu.nonempty

/-- Uniform conclusion: for each rig with these common parameters,
whose k-pack of inputs fits in V by any monomorphism, there is a
successful menu entry. Races are thus over a single testable menu
(critical in the sparse discipline). -/
def Menu.Solves {m : ℕˢ} [G.Small (HFin m)] (M : Menu I D m)
    (V : C.Obj) (c : Clock G) (P : ℝˢ) (ε : G.R) : Prop :=
  ∀ {k : ℕˢ} [G.Small (HFin k)] {X Z : C.Obj}
    (r : Rig I D c X Z) {p : ℝˢ} {h : G.R},
    r.Laser P p h → (k : ℝˢ) ≤ p * m →
    ∀ f : Stage X k ⟶ₕ V, f.ker = ⊥ →
    ∀ b : G.R, 0 ≤ b → G.res m ≤ b^2 →
      ∃ s, (r.run k (M.trial s)).ker.dim ≤ G.res m * h + b * X.dim + ε

end OAI.NumberTheory.EllipticRank.SAM
