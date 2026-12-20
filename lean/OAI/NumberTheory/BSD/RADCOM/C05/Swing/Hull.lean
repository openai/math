module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Path
public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs

/-!
# The lattice for the swing argument

We formulate our constructions relative to a given `Path.Hull`: a rank-complete lattice
receiving the named terms of the path. Later we can plug in the rank completion. In
fact we don't need density: regularity in our final degree will mean admitting a
*limiting degree*, and so regular cuts are limits of names anyway.

Also, `Charge`s on terms and `Prize`s, charges on limiting degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy OAI.NumberTheory.HeckeWeil.AR
universe uI uL

variable {B : Blocks} {v : Dims B}

namespace Path

/-- A complete rank lattice in which the path is represented. -/
structure Hull {O : Orchard.{uI, uL} v} (P : O.Path) where
  L : Type uL
  [rankLat : RankLat L]
  cut : O.Term → L
  bot : cut ⊥ = ⊥
  top : cut ⊤ = ⊤
  inf {U V} : P.Named U → P.Named V → cut (U ⊓ V) = cut U ⊓ cut V
  sup {U V} : P.Named U → P.Named V → cut (U ⊔ V) = cut U ⊔ cut V
  len_cut {U} : P.Named U → len (cut U) = P.r U

attribute [instance] Hull.rankLat

namespace Hull

variable {O : Orchard v} {P : O.Path} (H : P.Hull)

/-- The pairs (cut of named term, degree). -/
def graph : Set (H.L × Form v) :=
  (fun U => (H.cut U, P.d U)) '' {U | P.Named U}

def Limits (x : H.L) (d : Form v) : Prop :=
  (x, d) ∈ closure H.graph

end Hull
end Path

/-- Coefficients for a charge. A (free) multiple of the mass and any finite
nonnegative sum of cut-charges. -/
structure Weights where
  ι : Type
  [finite : Fintype ι]
  c : ι → ℝ
  b : ℝ
  nonneg (i) : 0 ≤ c i

attribute [instance] Weights.finite

def Weights.size (w : Weights) : ℝ := ∑ i, w.c i

/-- A charge on presentations. -/
structure Charge (O : Orchard v) extends Weights where
  cut : ι → O.Term

namespace Charge

variable {O : Orchard v} (Q : Charge O)

def pay (r : O.Term → ℝ) (U : O.Term) : ℝ :=
  (∑ i, Q.c i * r (U ⊓ Q.cut i)) + Q.b * r U

def Fresh (i : O.Stage) : Prop := ∀ j, O.Fresh i (Q.cut j)

def Named (P : O.Path) : Prop := ∀ j, P.Named (Q.cut j)

end Charge

namespace Path.Hull

variable {O : Orchard v} {P : O.Path}

/-- A charge on limiting degrees. -/
structure Prize (H : P.Hull) extends Weights where
  cut : ι → H.L
  award : ι → Form v
  limits (i) : H.Limits (cut i) (award i)

namespace Prize

variable {H : P.Hull} (Q : H.Prize)

def pay (x : H.L) : ℝ :=
  (∑ i, Q.c i * len (x ⊓ Q.cut i)) + Q.b * len x

def degree : Form v :=
  (∑ i, Q.c i • Q.award i) + Q.b • P.d ⊤

def score (D : Form v) (t : ℝ) (x : H.L × Form v) : ℝ :=
  D.dot x.2 + Q.pay x.1 - t * len x.1

end Prize

lemma limits_cut (H : P.Hull) {U} (hU : P.Named U) : H.Limits (H.cut U) (P.d U) :=
  subset_closure (s := H.graph) ⟨U, hU, rfl⟩

def lift (H : P.Hull) (Q : Charge O) (hQ : Q.Named P) : H.Prize where
  toWeights := Q.toWeights
  cut i := H.cut (Q.cut i)
  award i := P.d (Q.cut i)
  limits i := H.limits_cut (hQ i)

end Path.Hull
end OAI.NumberTheory.BSD.RADCOM.Orchard
