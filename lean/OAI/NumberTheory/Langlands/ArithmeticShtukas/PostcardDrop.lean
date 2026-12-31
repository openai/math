module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Postcard
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Flew.FlewDrop
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.ProspectMove

/-!
# Postcards under sharing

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

variable {C' : Camp M v}

namespace Camp.Arrival

omit [Serre.Available] in
lemma retreat (h : C.Arrival R S b t p x j) (sub : C.Shares C') (h' : C'.Secure) (w : RUp R q) :
    C'.Arrival R S b t p x j :=
  ⟨h', sub.retain w h.banner, h.touch.retreat sub.land w⟩

lemma arc [MotionKit] (h : C.Arrival R S b t p x j) (sub : C.Shares C')
    (w : u.Transit D q S) (start : Runway G b p i t) :
    C.arc u D b p i x x.lag j = C'.arc u D b p i x x.lag j :=
  h.touch.arc_drop sub.land start w

end Camp.Arrival

namespace Traffic.Outing

variable [MotionKit] (w : u.Outing o q S)
include w

lemma retreat (start : Runway G b p i t) (sub : C.Shares C') (h' : C'.Secure) {c a}
    (h : C.Postcard o u S b t p i c m x a) :
    C'.Postcard o u S b t p i c m x a := by
  obtain ⟨j, hj, pr⟩ := h
  rw [hj.arc sub w.transit start] at pr
  exact ⟨j, hj.retreat sub h' w.day.toRUp, pr⟩


lemma postcard (ci : X.CI) (hj : C.Arrival R S b t p x j)
    (i : G.Pad U) (c : H → Multiplier) (a) :
    ∃ m, C.Postcard o u S b t p i c m x a ∧ ∀ᶠ k in X.f, Ξ.Horizontal (m k) := by
  obtain ⟨m, hm⟩ := o.prospect_exists w.day hj.secure hj.banner ci c
    ((C.arc u D b p i x x.lag j).h.obj a)
  exact ⟨m, ⟨j, hj, hm⟩, hm.horizontal w.day hj.secure hj.banner w.horizontal⟩

end Traffic.Outing
end OAI.NumberTheory.Langlands.ArithmeticShtukas
