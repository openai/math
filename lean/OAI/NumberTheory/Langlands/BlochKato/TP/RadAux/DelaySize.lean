module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Delay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Size
public import Mathlib.RingTheory.Nilpotent.Defs
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy
import Mathlib.Basic.ENNReal.Operations

/-!
# Zero-cost delay theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped ENNReal

theorem RadAux.larger {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
    {A B : AddSubgroup X} (ha : E.Tidy A) (hb : E.Stable (B : Set X))
    (h : A ≤ B) (k : E.size B ≤ E.size A) : B = A := by
  refine le_antisymm (ha.stone.reflect ha.compact ?_) h
  let S := hb.submodule B.zero_mem (fun _ ha _ hb => B.sub_mem ha hb)
  have eq : E.h (B : Set X) A + E.size A = E.size B := by
    rw [show E.size B = E.length S from (E.length_submodule S).symm]
    exact E.h_add_h S ha.stable ⟨0,A.zero_mem⟩ h
  exact (ENNReal.add_left_inj ha.finite).mp (by rw [eq, zero_add]; exact k.antisymm (E.size_mono h))

namespace RadAux.Delay

variable {R : Type} [CommRing R] (D : Delay R) {E : Point} [Module E.R R]

theorem no_lag [IsReduced R]
    (hp : ∀ (m : E.M) (x : R) (n : ℕ), m • x^n = (m • x)^n)
    (ht : ∀ n hn i, E.Tidy (D.entry n hn i))
    (hl : ∀ i, (⨅ n, ⨅ hn, E.size (D.entry n hn i)) ≤ E.size (D.entry 1 one_pos 0)) :
    D.lag = D.entry 1 one_pos 0 := by
  refine larger (ht ..) ?_ D.le_lag ?_
  · intro m x hx
    obtain ⟨i, hx⟩ := hx
    refine ⟨i, fun n hn => ?_⟩
    rw [← hp]
    exact (ht n hn i).stable m (hx n hn)
  · refine E.h_le.mpr fun x hx => ?_
    obtain ⟨i, hx⟩ := hx
    refine le_trans (le_iInf₂ fun n hn => ?_) (hl i)
    refine le_trans ?_ (E.le_h (A := (D.entry n hn i : Set R)) (hx n hn) _)
    refine E.valid.anti fun m hm => ?_
    rw [Set.mem_ofPred, hp] at hm
    exact (pow_eq_zero_iff hn.ne').mp hm

end RadAux.Delay
end OAI.NumberTheory.Langlands.BlochKato.TP
