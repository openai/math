module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Daytrip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit

/-!
# Sustained transit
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

variable {D : Depot L}

namespace Traffic

variable {u : Traffic R G s} {q : Fuel}
variable {b : U.Branch V} {h : J → s.Packet → TimeGroup K}
    {δ : g.d.Leg → ℝ} {c : LongPlan g K J}

structure Express (u : Traffic R G s) (D : Depot L) (q : Fuel) (S : Finset Nat.Primes) : Prop
    extends u.Transit D q S where
  daytrip : R.Daytrip D q
  gUp : GUp G q s
  gRad {I : Type} (U : UFrame I) : G.Radiant D U (g.district s I)

namespace Express

variable (w : u.Express D q S)
include w

lemma bright (U : UFrame I) : G.Bright D U q (g.district s I) :=
  ⟨w.rush U, w.gRad U⟩

lemma parade {M : Type} {J : M → Type} {X : UFrame M} {V : ∀ k, UFrame (J k)}
    {f : (X.bind V).Reindex U} (ci : X.CI) (bij : Function.Bijective f) :
    G.Parade D q (g.district s I) (fun k => g.district s (J k)) f :=
  ⟨⟨.of_forall fun _ => .generic, ci, bij⟩, w.law, w.bright U,
    .of_forall fun k => w.bright (V k)⟩

end Express
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
