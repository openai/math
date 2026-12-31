module

public import OAI.NumberTheory.Langlands.BlochKato.Ding
public import OAI.NumberTheory.Langlands.BlochKato.EnergyAPI

/-!
# Chain defect

Integrable and pays χ budget across primes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Model _root_.MeasureTheory Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {M : F.Model} {R : Radar F} {p : Nat.Primes}
  {n : ℕ} {C : FlagChain F.Generic n}

namespace Transverse

/-- Good point for chain. -/
def Intact (g : Gap F) (M : F.Model) (C : FlagChain F.Generic n) : Prop :=
  ∀ i, ding g M (C.lo i) (C.hi i) ≠ ⊤

lemma link (hc : ∀ i, F.Regular (C.cut i)) (i) : F.Cell (C.lo i) (C.hi i) :=
  (hc _).cell (hc _) (C.le i)

end Transverse

open Transverse

namespace Radar

lemma defect_ding (z : PhasePair G p) :
    R.defect M C p z = ∑ i, (ding (R.j p z) M (C.lo i) (C.hi i)).toReal := rfl

namespace JetLaws

variable [F.Sound] [RRAPI]

lemma intact (k : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible)
    (hc : ∀ i, F.Regular (C.cut i)) :
    ∀ᵐ z ∂legMeasure G p, Intact (R.j p z) M C :=
  ae_all_iff.mpr fun i => k.ding_local hp hm (link hc i)

lemma defect_integrable (k : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible)
    (hc : ∀ i, F.Regular (C.cut i)) :
    Integrable (R.defect M C p) (legMeasure G p) :=
  integrable_finsetSum _ fun i _ => k.ding_integrable hp hm (link hc i)

lemma defect_cost (k : R.JetLaws) (hm : M.Admissible) (hc : ∀ i, F.Regular (C.cut i))
    (S : Finset Nat.Primes) (hs : ∀ p ∈ S, p ∈ B.good) :
    ∑ p ∈ S, ∫ z, R.defect M C p z ∂(legMeasure G p) ≤
      (∑ i, (M.chiOn (C.lo i) (C.hi i)).toReal) - M.chi.toReal := by
  have bot : M.euler ⊥ ⊥ = 0 := by
    simp [euler, chiOn, resid, hilb, poly, polar, chargesOn]
  change _ ≤ (∑ i, M.euler (C.lo i) (C.hi i)) - M.euler ⊥ ⊤
  have e := C.sum_sub (M.euler ⊥)
  rw [bot,sub_zero] at e
  rw [← e, ← Finset.sum_sub_distrib]
  simp only [defect_ding]
  refine Eq.trans_le (Finset.sum_congr rfl fun p hp => integral_finsetSum _
    (fun i _ => k.ding_integrable (hs p hp) hm (link hc i))) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ =>
    (k.cost_sum_real S hs (k.ding_finite hm (link hc i))).trans_eq (k.ding_J hm (link hc i))

end JetLaws
end Radar
end OAI.NumberTheory.Langlands.BlochKato
