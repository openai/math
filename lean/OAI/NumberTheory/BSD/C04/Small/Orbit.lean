module

public import OAI.NumberTheory.BSD.AG.Jet.Unary
public import OAI.NumberTheory.BSD.AG.Metric.UnaryDefs
import OAI.NumberTheory.BSD.AG.Metric.Unary
import OAI.NumberTheory.BSD.C04.Pivot
import OAI.NumberTheory.BSD.C04.Small.OrbitBound

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness Module UnaryShift

variable (E : Geo) (n : ℕ) [NeZero n]

local notation "S" => Sects E 1 n

/-- From one section (say a peak section), just by translations we can
build a basis well-conditioned in the sup metric. -/
public theorem unaryOrbit (g : AutC) (f : S) (hf : 1 ≤ supS E n (.inf g) f) :
    ∃ b : Basis (Fin n) ℂ S,
      (∀ i, ∃ T : Pt, ∃ L : S ≃ₗ[ℂ] S, b i = L f ∧
        (∀ w x P, feeS E 1 n w (L x) P = feeS E 1 n w x (P + T)) ∧
        (∀ x P, unaryOrder E n P (L x) = unaryOrder E n (P + T) x)) ∧
      ∀ i x, ‖g (b.repr x i)‖ ≤ n * supS E n (.inf g) x := by
  have hn : finrank ℂ S = n := by
    rw [finrank_Sects] <;> simp [Nat.pos_of_neZero n]
  have hf0 : f ≠ 0 := by
    rintro rfl
    norm_num at hf
  obtain ⟨b, hb, hb'⟩ := basis_subset_bounded (finBasisOfFinrankEq ℂ S hn)
    (World.inf g).v _ (Set.finite_range _) (span E f hf0)
  refine ⟨b, fun i => ?_, fun i x => ?_⟩
  · obtain ⟨t,ht⟩ := hb i
    refine ⟨t, shift E t, ht.symm, fun w => fee E w t, fun x P => ?_⟩
    obtain ⟨c,hc,e⟩ := UnaryShift.trace E t x P
    have hs : E.T.Sec n 0 (raiseS E 1 n x) := by simpa using mem_Sects.mp x.property
    rw [unaryOrder, unaryOrder, e]
    have hc0 : analyticOrderAt (fun _ => c) (0:ℂ) = 0 :=
      analyticAt_const.analyticOrderAt_eq_zero.mpr hc
    simpa only [hc0, zero_add] using!
      analyticOrderAt_mul (analyticAt_const (v := c)) (hs.hol (P + t).up).ana
  · rw [← mul_one (n:ℝ)]
    refine orbit (.inf g) (fun f => feeS_le_supS _ f.property) f
      (zero_lt_one.trans_le hf) (b.coord i) zero_le_one ?_ x
    intro t
    rw [one_mul]
    exact (hb' _ ⟨t,rfl⟩ i).trans hf

end OAI.NumberTheory.BSD.AG
