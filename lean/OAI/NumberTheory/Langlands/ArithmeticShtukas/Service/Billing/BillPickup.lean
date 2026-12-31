module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Billing

/-!
# Pickup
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

lemma Billing.pickup [MotionKit] {e : Donor K} {Q : Service g.setup L e.p}
    {r : Q.RHitch R} {h : Q.GHitch K G s} {a : Q.film.Tariff D}
    (w : Q.Billing e u q S r h a o) :
    Q.Pickup S u e r h a := by
  intro I J H U V X b M x y v c p i j lead land ramp
    ci meets eq park park' soars fresh hp tw hi hj time main
  subst e
  obtain ⟨δ, hd⟩ := park.ref
  have f := M.sortie hp park hd soars fresh
  have τ : M.Sojourn v x δ p y.lag :=
    ⟨f.toExpedition, Camp.right.opens (Camp.opens M park'), hp⟩
  have start : Runway G b p i j.tempo := ⟨hp, hi, time⟩
  have touch : (M.solo v x).Touch R S b j.tempo p x y.lag j :=
    ⟨f.flight, f.secure.land, tw, ⟨⟨τ.pal, hj⟩, rfl⟩⟩
  have z := w.also_fee start f ci main meets τ touch c
  exact z

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
