module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem.Pact.GoSquare
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.There

/-!
# Tail after a leg
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {W' : Type} {q : Fuel}
variable {H : Gov g W L} {d : District g W I}
    {H' : Gov g W' L} {e : District g W' J}

namespace Tandem

variable {R : (I → g.clock.Color) → (J → g.clock.Color) → Prop}
    {n : ℕ} {x y z : Tandem g U V}
    {i k : H.Pad U} {j l : H'.Pad V} {t : Tempo U} {t' : Tempo V}

variable [Serre.Available.{0}] {D : Depot L} {b : U.Branch V}
    {s : Shift (H.years I) b (H'.years J)} {r : Face → ℝ}

open _root_.CategoryTheory

abbrev tail (x : Tandem g U V) (D : Depot L) (s : Shift (H.years I) b (H'.years J))
    (e : District g W' J) (n : ℕ) (i : H.Pad U) (j : H'.Pad V)
    (v : Palette g.clock V) (l : H'.Pad V) :
    (H.hub D x.src.shape i).C ⟶ (H'.hub D v.shape l).C :=
  x.go D s e i j ≫ H'.through D e n x.tgt v j l

namespace Pact

variable (p : Pact D q d e n R s r) (u : t.roll b ≤ t')
    (a : Leg d e n R t t' x i j) (c : Leg d e n R t t' y k l)

variable [Theme.GrowLaw] {v : Palette g.clock V}
include p a

lemma tail_go : x.tail D s e n i j x.tgt j = x.go D s e i j := by
  rw [tail, p.tgt.through_id a.right.toAt, Category.comp_id]

include c u
variable [CableKit]

lemma retarget {o} (w : H'.Here e n t' v o) :
    H.through D d n x.src y.src i k ≫ y.tail D s e n k l v o =
      x.tail D s e n i j v o := by
  have eq := p.square u a c
  unfold Square at eq
  unfold tail
  rw [← Category.assoc, eq, Category.assoc, p.tgt.journey_comp a.right c.right w]

end Pact
end Tandem
end OAI.NumberTheory.Langlands.ArithmeticShtukas
