module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RShelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Counter.ReceiptDispatch
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far

/-!
# Matching claims through airborne relay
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

variable {d : Donor K} {r : Q.RHitch R} {h : Q.GHitch K G s} {a : Q.film.Tariff D}
variable {u : Traffic R G s} {b : U.Branch V} {z : Lander g K s J}
    {i : G.Pad U} {j : R.Pad V} {c : County g K J}

variable {Q}

lemma Relay.meter (rel : Q.Relay d u S r h)
    (hz : g.Soars S s b z) (zd : z.d = d) (μ : J → Multiplier) :
    (u.fly b z.motion).Chains (Q.rMeter r V μ)
      (Q.gMeter h b z.motion μ) := by
  have far : (Draw.after V).Far (Draw.width μ) :=
    Eventually.of_forall (Draw.tendsto _ _)
  have far' : (tail (Draw.after V)).Far (Draw.width μ ∘ Sigma.fst) :=
    far.post _
  exact rel hz zd far'


variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [Lab.BookLaw]

lemma Relay.previous (rel : Q.Relay d u S r h)
    {α : r.Guide} {β : h.Guide} {μ : J → Multiplier} {y : ℕ → g.setup.QuakeShape}
    {x : Ramp g.clock J} {T : J → Terrain Q.scope y} {rate : Face → ℝ} {v w : ℝ}
    (l : D.Law) (hz : g.Soars S s b z) (zd : z.d = d)
    (air : (u.fly b z.motion).Delivers (G.coupon I) (R.coupon J) g.dimensions
      (R.rPatch c x) x.shape x.shape i j v)
    (shelf : Q.RShelf α a c V μ x x.shape T rate)
    (slip : Q.GSlip β a b z.motion μ x.shape x.shape T i w) :
    (D.dispatch (u.fly b z.motion) (R.rPatch c x) x.shape x.shape i j).pull
      (Q.rClaim r a μ x.shape x.shape T j) =
    Q.gClaim h a b z.motion μ x.shape x.shape T i := by
  have e := shelf.counter.previous l (rel.meter hz zd μ) air slip.receipt.shot
  exact e

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
