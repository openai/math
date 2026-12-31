module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Postcard

/-!
# Reading postcards of primary journeys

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

namespace Traffic

structure Album (u : Traffic R G s) (o : Payroll D R Ξ) (q : Fuel) (S : Finset Nat.Primes)
    (p : Spark g) (i : G.Pad U) (μ : I → Multiplier)
    (Y : Donor K → (G.hub D p.face i).C.Obj → ℂ) : Prop
    extends u.Outing o q S where
  short : p.Short
  apt : G.GApt (p.ramp I) i
  charge : ∀ d : Donor K, d.p ∉ S →
    IsCharge (C := (G.hub D p.face i).C.triCat) (Y d)
  reads {J H : Type} {V : UFrame J} {X : UFrame H} {M : Manifest V X}
      {b : U.Branch V} {t : Tempo V} {c : H → Multiplier} {v x δ a m} :
    X.CI → Runway G b p i t → c ∘ M.row = μ ∘ b.base →
    M.Sortie (s := s) S b v x δ p →
    (M.solo v x).Postcard o u S b t p i c m x a →
    ∀ hd, Tendsto (fun k => m k x.d hd (Ξ.refund x.d hd (x.turns k)))
      X.f (𝓝 (g.amp δ * Y x.d a))

end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
