module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery

/-!
# Paired crossing agreements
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

structure Leg (d : District g W I) (e : District g W' J) (n : ℕ)
    (R : (I → g.clock.Color) → (J → g.clock.Color) → Prop) (t : Tempo U) (t' : Tempo V)
    (x : Tandem g U V) (i : H.Pad U) (j : H'.Pad V) : Prop where
  left : H.Here d n t x.src i
  right : H'.Here e n t' x.tgt j
  weld : Ramp.Weld R x.src.toRamp x.tgt.toRamp

lemma Leg.mated (h : Leg d e n R t t' x i j) : x.Mated d e n R :=
  ⟨h.left.pal, h.right.pal, h.weld⟩


variable [Serre.Available.{0}] {D : Depot L} {b : U.Branch V}
    {s : Shift (H.years I) b (H'.years J)} {r : Face → ℝ}

open _root_.CategoryTheory


structure Pact (D : Depot L) (q : Fuel) (d : District g W I) (e : District g W' J)
    (n : ℕ) (R : (I → g.clock.Color) → (J → g.clock.Color) → Prop)
    (s : Shift (H.years I) b (H'.years J)) (r : Face → ℝ) : Prop where
  src : H.RushHour D U q d
  tgt : H'.RushHour D V q e
  law : D.Law
  cross {x : Tandem g U V} : x.Mated d e n R →
    s.Crossing ⊤ ⊤ (H.coupon I) (H'.coupon J) g.dimensions
      (H.bureau.patch d x.src.toRamp) (H'.bureau.patch e x.tgt.toRamp) x.shape x.shape r

abbrev go (x : Tandem g U V) (D : Depot L) (s : Shift (H.years I) b (H'.years J))
    (e : District g W' J) (i : H.Pad U) (j : H'.Pad V) :
    (H.hub D x.src.shape i).C ⟶ (H'.hub D x.tgt.shape j).C :=
  D.dispatch s (H'.bureau.patch e x.tgt.toRamp) x.shape x.shape i j

def Square (D : Depot L) (d : District g W I) (e : District g W' J) (n : ℕ)
    (s : Shift (H.years I) b (H'.years J))
    (x y : Tandem g U V) (i : H.Pad U) (j : H'.Pad V) (k : H.Pad U) (l : H'.Pad V) : Prop :=
  H.through D d n x.src y.src i k ≫ y.go D s e k l =
    x.go D s e i j ≫ H'.through D e n x.tgt y.tgt j l

end Tandem
end OAI.NumberTheory.Langlands.ArithmeticShtukas
