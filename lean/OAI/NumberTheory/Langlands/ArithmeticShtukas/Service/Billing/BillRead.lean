module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Billing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Postcard

/-!
# Billing reads postcards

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

namespace Service.Billing

variable [MotionKit] {Q : Service g.setup L x.d.p} {r : Q.RHitch R}
    {h : Q.GHitch K G s} {a : Q.film.Tariff D}
variable (o₀ : Q.Billing x.d u q S r h a o)
    (start : Runway G b p i t) (f : M.Sortie S b v x δ p)
include o₀ start f

lemma reads (ci : X.CI) {c : H → Multiplier} {μ : I → Multiplier}
    (eq : c ∘ M.row = μ ∘ b.base)
    {a₀} (post : (M.solo v x).Postcard o u S b t p i c m x a₀) (hd) :
    Tendsto (fun k => m k x.d hd (Ξ.refund x.d hd (x.turns k)))
      X.f (𝓝 (g.amp δ * (Q.tips x.d h a).read μ p i a₀)) := by
  obtain ⟨j, hj, pr⟩ := post
  have lim := o₀.limit_due f.toSojourn o₀.day.law ci hj.banner o₀.cash hd pr
  rw [eq] at lim
  rw [← o₀.exact_fee start f hj.banner.toHere μ, ← Complex.real_smul]
  exact lim

end Service.Billing
end OAI.NumberTheory.Langlands.ArithmeticShtukas
