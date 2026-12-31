module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sortie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Register.DueMove
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ExactPickup

/-!
# Desk for pickups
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
variable {q : Fuel} {t : Tempo V} {i : G.Pad U} {j j' : R.Pad V}

variable {u : Traffic R G s} {b : U.Branch V} {C : Camp M v}

open Traffic

open scoped MotionKit
variable {Ξ : Galaxy g K} {o : Payroll D R Ξ} {m : H → Ξ.Table}

namespace Service

structure Billing (f : Donor K) (Q : Service g.setup L f.p)
    (u : Traffic R G s) (q : Fuel) (S : Finset Nat.Primes)
    (r : Q.RHitch R) (h : Q.GHitch K G s)
    (a : Q.film.Tariff D) (o : Payroll D R Ξ) : Prop
    extends Q.Register f q r a o where
  transit : u.Transit D q S
  gamma : Q.GOvation f S h
  relay : Q.Relay f u S r h
  trial : Q.Trial f h a

namespace Billing

variable [MotionKit] {Q : Service g.setup L x.d.p} {r : Q.RHitch R}
    {h : Q.GHitch K G s} {a : Q.film.Tariff D}
variable (o₀ : Q.Billing x.d u q S r h a o)
    (start : Runway G b p i t) (f : M.Sortie S b v x δ p)
include o₀ start f

lemma exact_fee (hj : R.Here (M.solo v x).grounds p.slot t (M.flag p x.lag) j) (μ) :
    ((M.solo v x).arc u D b p i x x.lag j).pull
      (Q.receivable M x r a (μ ∘ b.base) p x.lag j) =
    (Q.tips x.d h a).read μ p i := by
  obtain ⟨_, air⟩ := (f.touch hj).delivers start o₀.transit
  have he := exact_pickup o₀.ok o₀.theta f.soars.prime o₀.gamma o₀.relay o₀.day.law
    o₀.lodge o₀.trial f.short start.apt μ f.soars rfl f.fresh f.lit air
  exact he

lemma also_fee (ci : X.CI) (main : M.Main t) (meets : M.Meets b)
    (τ : M.Sojourn v x δ p d)
    (j₀ : (M.solo v x).Touch R S b t p x d j) (μ) :
    ((M.solo v x).arc u D b p i x d j).pull
      (Q.receivable M x r a (μ ∘ b.base) p d j) =
    (Q.tips x.d h a).read μ p i := by
  obtain ⟨k, hk⟩ := f.secure.flag f.opens o₀.day ci f.short (M.steady j₀.endpt.valid main)
  have relocate := (f.touch hk.toHere).relocate start o₀.transit j₀
  obtain ⟨c, hc⟩ := meets.descend μ
  have move := o₀.move f.toSojourn ci τ hk j₀.endpt c
  rw [hc] at move
  unfold Camp.arc
  erw [relocate, (o₀.charge τ j₀.endpt _).pull_comp, move]
  exact o₀.exact_fee start f hk.toHere μ

end Billing
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
