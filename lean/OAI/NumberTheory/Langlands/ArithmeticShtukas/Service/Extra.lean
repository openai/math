module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Straight

/-!
Claim on arbitrary angular width extension; straight claim through a further repetition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {P : Nat.Primes} {D : Depot L}

namespace Service

variable (Q : Service g.setup L P)

variable {M : Type} {Y : UFrame M} {y : ℕ → g.setup.QuakeShape}

/-- Wider syntax than gClaim: given explicitly the final branch and width
instead of drawing a width. -/
def gToll (h : Q.GHitch K G s) (a : Q.film.Tariff D) (b : U.Branch V)
    (m : J → s.Packet → TimeGroup K) (z : V.Branch Y) (w : M → ℝ) (A B : Face)
    (T : J → Terrain Q.scope y) (i : G.Pad U) :
    (G.hub D A i).C.Obj → ℂ :=
  a.collect A B (T ∘ z.base) w (Q.gEnd h (b.trans z) (m ∘ z.base) w) i

/-- Straight claim through the draw followed by an extra branch. -/
def extra (d : Donor K) (h : Q.GHitch K G s) (a : Q.film.Tariff D)
    (c : I → Multiplier) (p : Spark g) (i : G.Pad U)
    (b : U.Branch V) (k : J → s.Packet → ℤ) (n : (Draw.frame V).Branch Y) :
    (G.hub D p.face i).C.Obj → ℂ :=
  Q.gToll h a b (fun j => d.frobs (k j)) ((Draw.after V).trans n)
    (Draw.width (c ∘ b.base) ∘ n.base) p.face p.face
    (fun j => g.plainLag Q.scope (k j ∘ s.pack) p.colors) i

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
