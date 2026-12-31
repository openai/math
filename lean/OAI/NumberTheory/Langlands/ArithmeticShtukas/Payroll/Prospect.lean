module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FlyFlag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Proxy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Crosswalk
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.ShadowMove

/-!
# Projected tables of row salaries, up to proxy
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

namespace Payroll

variable {C C' : Camp M v} {q : Fuel} {t : Tempo V}
    {n : ℕ} {a b : Palette g.clock V} {i j : R.Pad V}
    {z₀ : H → g.d.Leg → ℝ}

variable {Ξ : Galaxy g K} {o : Payroll D R Ξ}
    {c : H → Multiplier} {m : H → Ξ.Table}

open _root_.CategoryTheory

def Prospect (o : Payroll D R Ξ) (M : Manifest V X) (v : H → Vista g K)
    (c : H → Multiplier) (m : H → Ξ.Table) (t : Tempo V) (a : Palette g.clock V)
    (i : R.Pad V) (u : (R.hub D a.shape i).C.Obj) : Prop :=
  ∃ w, R.Proxy D (M.beat t) a.shape i u w ∧
    ∀ᶠ k in X.f, ∀ d hd A,
      m k d hd A =
        o.pay (v k) (c k) (M.patch a k) (M.post R i k) d hd A (w k)

lemma Prospect.iso {u u'} (h : o.Prospect M v c m t a i u) (e : u ≅ u') :
    o.Prospect M v c m t a i u' := by
  obtain ⟨w, p, hw⟩ := h
  exact ⟨w, p.iso e, hw⟩

end Payroll
end OAI.NumberTheory.Langlands.ArithmeticShtukas
