module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Relay.ChainClaim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.StraightSlip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.LagShelf
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.PathSpark
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Exact landing claim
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


variable {d : Donor K} {Q : Service g.setup L d.p} {r : Q.RHitch R} {h : Q.GHitch K G s} {a : Q.film.Tariff D}
variable {u : Traffic R G s} {b : U.Branch V} {z : Lander g K s J}
    {i : G.Pad U} {j : R.Pad V} {c : County g K J}

variable {p : Spark g} {δ : g.d.Leg → ℝ}

omit [Serre.Available] in
lemma landing_spin (V : UFrame J) (z : Lander g K s J) (p : Spark g) :
    Q.landing z.visit (p.spin V z.lag).toRamp =
      fun j => g.plainLag Q.scope (z.k j ∘ s.pack) p.colors := by
  have e : z.visit.foldRamp (p.spin V z.lag).toRamp = p.ramp J :=
    Lander.foldRamp_spin (r := .id V) (x := z) (p := p)
  funext j
  unfold landing
  rw [e]
  rfl

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [Lab.BookLaw]

lemma exact_pickup (ρ : Q.ROvation d r) (θ : Q.scope.theta = g.frob d.F)
    (hd : d.p ∉ S) (γ : Q.GOvation d S h)
    (rel : Q.Relay d u S r h)
    (l : D.Law) (lodge : Q.LagLodge a) (trial : Q.Trial d h a)
    (hp : p.Short) (hi : G.GApt (p.ramp I) i) (μ : I → Multiplier)
    (hz : g.Soars S s b z) (zd : z.d = d) (fresh : Lags.Fresh b z.k)
    (hv : c.LitBerth V (p.spin V z.lag).toRamp z.visit δ)
    {v : ℝ}
    (air : (u.fly b z.motion).Delivers (G.coupon I) (R.coupon J) g.dimensions
      (R.rPatch c (p.spin V z.lag).toRamp) p.face p.face i j v) :
    (D.dispatch (u.fly b z.motion) (R.rPatch c (p.spin V z.lag).toRamp)
      p.face p.face i j).pull
      (Q.toll r a (μ ∘ b.base) p.face (p.spin V z.lag).toRamp z.visit j) =
      (Q.tips d h a).read μ p i := by
  subst d
  rw [trial μ hp hi fresh]
  unfold toll
  have shelf := ρ.lagShelf θ lodge hv rfl
    (.full (p.spin_stars V z.lag) p.slots) (μ ∘ b.base)
  rw [landing_spin] at shelf ⊢
  have e := rel.previous l hz rfl (x := (p.spin V z.lag).toRamp) air shelf
    (γ.straight_slip lodge hd hp hi fresh (μ ∘ b.base))
  exact e

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
