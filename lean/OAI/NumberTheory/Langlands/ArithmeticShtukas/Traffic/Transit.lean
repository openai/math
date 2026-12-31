module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drive
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem.Pact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Open.Air
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court

/-!
# Mobility credentials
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

structure Transit (u : Traffic R G s) (D : Depot L) (q : Fuel) (S : Finset Nat.Primes) : Prop
    extends u.Open S where
  rush {I : Type} (U : UFrame I) : G.RushHour D U q (g.district s I)
  drive : R.Drive D q
  law : D.Law

namespace Transit

open Tandem

variable (h₀ : u.Transit D q S)
include h₀

lemma weavePact (hw : g.Weave s V h) (d : g.DriftTo s V h 0 δ)
    (b : U.Branch V) (n) :
    Pact D q (g.district s I) (g.district s J) n (g.Weft s b h)
      (u.weave b h) (slotScale (g.clock.vol δ)) where
  src := h₀.rush U
  tgt := h₀.rush V
  law := h₀.law
  cross x := {
    left := (h₀.rush U).full x.src.eligible
    right := (h₀.rush V).full x.tgt.eligible
    ignited := h₀.woven b hw
    lets := (h₀.weave hw (by exact ⟨rfl, x.weld⟩) d x.src.eligible x.tgt.eligible).lets ⊤ ⊤
  }

lemma flyPact (hf : g.Flight S s b h c) (ok : c.OK V)
    (d : g.DriftTo s V h c.r δ) (n) :
    Pact D q (g.district s I) (County.long c).district n (g.Weft s b h)
      (u.fly b h) (slotScale (g.clock.vol δ)) where
  src := h₀.rush U
  tgt := h₀.drive.rush ok
  law := h₀.law
  cross x := {
    left := (h₀.rush U).full x.src.eligible
    right := (h₀.drive.rush (c := .long c) (U := V) ok).full x.tgt.eligible
    ignited := h₀.flying (hf.flyable ok)
    lets := (h₀.fly hf (by exact ⟨rfl, x.weld⟩) d x.src.eligible ⟨x.tgt.eligible, ok⟩).lets ⊤ ⊤
  }

end Transit
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
