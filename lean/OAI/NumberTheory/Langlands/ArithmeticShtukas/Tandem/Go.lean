module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem.Pact

/-!
# Earning delivery status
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

variable {b : U.Branch V}

lemma Leg.roll (a : Leg d e n R t t' x i j) (u : t.roll b ≤ t') :
    i.tempo.roll b ≤ j.tempo := by rw [a.left.time, a.right.time]; exact u

lemma Leg.ramp (a : Leg d e n R t t' x i j) (b : U.Branch V) :
    OnRamp b ⊤ ⊤ (H.bureau.patch d x.src.toRamp) x.shape x.shape i := by
  refine ⟨a.left.apt, ?_⟩
  rw [a.left.time]
  exact a.left.valid.play _

variable [Serre.Available.{0}] {D : Depot L}
    {s : Shift (H.years I) b (H'.years J)} {r : Face → ℝ}

open _root_.CategoryTheory

namespace Pact

variable (p : Pact D q d e n R s r) (u : t.roll b ≤ t')
    (a : Leg d e n R t t' x i j) (c : Leg d e n R t t' y k l)

include p u a

lemma delivers :
    s.Delivers (H.coupon I) (H'.coupon J) g.dimensions (H'.bureau.patch e x.tgt.toRamp)
      x.shape x.shape i j (r x.shape) :=
  (p.cross a.mated).delivers (a.ramp b) a.right.apt (a.roll u)

end Pact
end Tandem
end OAI.NumberTheory.Langlands.ArithmeticShtukas
