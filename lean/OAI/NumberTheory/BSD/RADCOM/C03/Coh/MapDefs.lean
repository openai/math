module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs

/-!
# Bundle maps and forms; morphisms of coherent categories — definitions

Use with the Strict instances. In particular `Rational` uses strict
biproduct preservation. Operations on forms (bundles over the same
generic object) are on objects; `Comm` means commensurable, the usual
hypothesis for `meet`/`join`. Morphisms of coherent categories
here are strict maps of the abelian categories preserving charges and
bundles; "strong maps" will have further requirements.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable (W : Coh)

/-- Generic map with rational graph. -/
structure Rational (A B : W.C.Ob) (g : W.G.Arr) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  on : g :ₒ W.η.ob A ⟶ W.η.ob B
  graph : W.Reg (A ⊞ B) g.graph

/-- Pole degree, on rational maps. -/
def pole (A B : W.C.Ob) (g : W.G.Arr) : ℝ :=
  W.d A - W.deg (A ⊞ B) g.graph

/-- Commensurable forms. -/
structure Comm (A B : W.C.Ob) : Prop
  extends W.Rational A B (W.η.ob A).id

/-- Degree gap in the lattice of commensurable forms. -/
def formGap (A B : W.C.Ob) : ℝ :=
  W.pole A B (W.η.ob A).id

def formDist (A B : W.C.Ob) : ℝ := W.formGap A B + W.formGap B A

/-- Meet in a forms component. -/
def meet (A B : W.C.Ob) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨A⟩
  Classical.epsilon fun C => W.Below C A ∧ W.Below C B ∧
    (∀ D, W.Below D A → W.Below D B → W.Below D C)

/-- Join in a forms component. -/
def join (A B : W.C.Ob) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨A⟩
  Classical.epsilon fun C => W.Below A C ∧ W.Below B C ∧
    (∀ D, W.Below A D → W.Below B D → W.Below C D)

/-- Domain of a rational map: subform on which it's integral. -/
def domain (A B : W.C.Ob) (g : W.G.Arr) : W.C.Ob :=
  A.sub ((A.fst B).map (W.sat (A ⊞ B) g.graph))

/-- Torsion quotient for a forms inclusion. -/
def band (A B : W.C.Ob) : W.C.Ob :=
  B.quot (W.incl A B).im

def bandProj (A B : W.C.Ob) : W.C.Arr := B.proj (W.incl A B).im

/-- Intermediate form as cut in the torsion quotient. -/
def bandCut (A B C : W.C.Ob) : W.C.Cut :=
  (W.bandProj A B).map (W.incl C B).im

/-- Form corresponding to a cut in the torsion quotient. -/
def bandForm (A B : W.C.Ob) (U : W.C.Cut) : W.C.Ob :=
  B.sub ((W.bandProj A B).comap U)

/-- Completeness on monotone chains of forms, even without
predetermined outer bound. -/
class FormComplete : Prop where
  inc (f : ℕ → W.C.Ob) (c : ℝ) :
    (∀ n, W.Below (f n) (f (n+1))) → Tendsto (W.d ∘ f) atTop (𝓝 c) →
    ∃ A, (∀ n, W.Below (f n) A) ∧ W.d A = c
  dec (f : ℕ → W.C.Ob) (c : ℝ) :
    (∀ n, W.Below (f (n+1)) (f n)) → Tendsto (W.d ∘ f) atTop (𝓝 c) →
    ∃ A, (∀ n, W.Below A (f n)) ∧ W.d A = c

variable (V : Coh) [W.Strict] [V.Strict]

/-- Strict charge-preserving morphism. -/
structure Map where
  c : W.C.Map V.C
  g : W.G.Map V.G
  [ct : c.Total]
  [cp : c.PP]
  [cs : c.Sym]
  [cs' : c.Strict]
  [gt : g.Total]
  [gp : g.PP]
  [gs : g.Sym]
  [gs' : g.Strict]
  eta_ob (A) : V.η.ob (c.ob A) = g.ob (W.η.ob A)
  eta_arr (f) : V.η.arr (c.arr f) = g.arr (W.η.arr f)
  rk (X) : (g.ob X).rk = X.rk
  d (A) : V.d (c.ob A) = W.d A
  bundle {A} : W.Bundle A → V.Bundle (c.ob A)
  roof (A) : c.arr (W.roof A) = V.roof (c.ob A)

namespace Map

attribute [instance] ct cp cs cs' gt gp gs gs'

variable {W V}

/-- Lies over a fixed generic functor. -/
structure Over (F : Map W V) (g : W.G.Map V.G) [g.PP] : Prop where
  ob (X) : F.g.ob X = g.ob X
  arr (f) : F.g.arr f = g.arr f
  cut (U) : F.g.cut U = g.cut U

abbrev changeG (F : Map W V) (g : W.G.Map V.G)
    [g.Total] [g.PP] [g.Sym] [g.Strict]
    (h : F.Over g) : Map W V where
  c := F.c
  g := g
  eta_ob A := (F.eta_ob A).trans (h.ob _)
  eta_arr f := (F.eta_arr f).trans (h.arr _)
  rk X := by rw [← h.ob]; exact F.rk X
  d := F.d
  bundle := F.bundle
  roof := F.roof

end Map

end OAI.NumberTheory.BSD.RADCOM.Coh
