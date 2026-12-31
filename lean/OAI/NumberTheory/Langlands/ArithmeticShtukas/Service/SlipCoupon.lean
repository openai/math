module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Slip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lit
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt

/-!
# Bounds transferred by slip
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

open Rush.Film Lab

variable {y : ℕ → g.setup.QuakeShape}
variable {r : Q.RHitch R} {h : Q.GHitch K G s}

variable {Q} {a : Q.film.Tariff D} {A B : Face} {v : ℝ}
variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

omit [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] in
lemma LagLodge.stock {X : Col → g.clock.Color}
    (l : Q.LagLodge a) (light : Lights (g := g) P A B X) :
    ∃ M, ∀ k w, 0 ≤ k → 1 ≤ w →
      a.Coupon (g.clock.totalDim / 2) M A B (g.plainLag Q.scope k X) w := by
  obtain ⟨M, s⟩ := l light
  have t : Tendsto (fun _ : Unit => X) (pure ()) (nearLights (g := g) B X) :=
    tendsto_comap_iff.mpr tendsto_const_nhds
  exact ⟨M, t.eventually s⟩

namespace RSlip

variable {α : r.Guide} {c : I → Multiplier} {T : I → Terrain Q.scope y}
    {i : R.Pad U} (u : Q.RSlip α a c A B T i v)
include u

lemma coupon (l : D.Law) {M : ℝ} {m : ℕ}
    (hf : ∀ᶠ i in U.f, ∀ w ≥ 1, a.Coupon m M A B (T i) w) (n : ℝ) (hn : 0 < n) :
    (R.hub D A i).Funds (n • (orth A).base) (M / n^m * v) (Q.rClaim r a c A B T i) := by
  have hw : (Draw.after U).Far (Draw.width c) :=
    Eventually.of_forall (Draw.tendsto U c)
  refine u.receipt.funds l ?_ ?_
  · rw [mem_ctube, map_smul]
    exact (mem_ctube.mp ((orth A).tube_subset_ctube ((orth A).base_mem))).smul hn.le
  · filter_upwards [(Draw.after U).tendsto.eventually hf,
      hw.lim.eventually (eventually_ge_atTop 1)] with j hj hw'
    exact (hj _ hw').funds n hn

end RSlip
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
