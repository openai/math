module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.LagShelf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Expedition

/-!
# Billing desk at the primary campaign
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

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

variable {δ : g.d.Leg → ℝ} {d : H → g.d.Leg → ℝ}
variable {q : Fuel} {t : Tempo V} {i j : R.Pad V}

namespace Service

structure Desk (f : Donor K) (Q : Service g.setup L f.p) (r : Q.RHitch R)
    (a : Q.film.Tariff D) : Prop where
  ok : Q.ROvation f r
  theta : Q.scope.theta = g.frob f.F
  lodge : Q.LagLodge a

variable {f : Donor K} {Q : Service g.setup L f.p} {r : Q.RHitch R} {a : Q.film.Tariff D}

namespace Desk

variable (o : Q.Desk f r a)

lemma shelf {c : County g K J} {w : LongVisit g K J}
    {n : ℕ} {z : Palette g.clock V}
    (hv : c.LitBerth V z.toRamp w δ) (vf : w.d = f)
    (pal : c.district.Pal n z) (μ : J → Multiplier) :
    Q.RShelf o.ok.guide a c V μ z.toRamp z.shape (Q.landing w z.toRamp)
      (slotScale (g.clock.vol δ)) :=
  o.ok.lagShelf o.theta o.lodge hv vf (.full pal.stars pal.slots) μ

lemma ticket {c : County g K J} {w : LongVisit g K J}
    {n : ℕ} {z : Palette g.clock V}
    (hv : c.LitBerth V z.toRamp w δ) (vf : w.d = f)
    (hi : R.At c.district n z i) (μ : J → Multiplier) :
    Q.RSlip o.ok.guide a μ z.shape z.shape (Q.landing w z.toRamp) i (g.clock.vol δ) := by
  have e := (o.shelf hv vf hi.pal μ).ticket hi.apt
  rw [slotScale_single _ hi.pal.slots] at e
  exact e

end Desk
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
