module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
public import Mathlib.RingTheory.PowerSeries.Inverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ExpFamily

/-!
# Growth of Taylor data

Closure properties and bounds across all weights.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open PowerSeries

theorem Pencil.exists_term_bound (P : Pencil) [P.IsArith] (x : P.Point) :
    ∃ p : Pole, p.IsPin ∧ 0 ≤ p ∧
      ∀ (v : AbsPlace) (m : P.Mon) (n : ℕ),
        v.abs ((P.term x m).coeff n) ≤ Real.exp (((n:ℝ) + P.weight m + 1) * p (.inl v)) := by
  have h : SeriesFamily P.weight (P.term x) := by
    unfold PencilData.term
    refine SeriesFamily.mul (.mul ?_ ?_) ?_
    · exact SeriesFamily.choose (fun m : P.Mon => m.gen) (g := fun g _ => P.tGen x g)
        (fun g => SeriesFamily.const (Pencil.IsArith.growth_tGen _ g))
    · refine ((SeriesFamily.powers (Pencil.IsArith.growth_tX x)).comp
        (fun m : P.Mon => m.x)).mono ?_
      intro i
      simp [PencilData.weight]
      omega
    · refine ((SeriesFamily.powers (Pencil.IsArith.growth_tY x)).comp
        (fun m : P.Mon => m.y)).mono ?_
      intro i
      simp [PencilData.weight]
  obtain ⟨p,hp,h0,hb⟩ := h
  exact ⟨p,hp,h0,fun v m n => by rw [add_comm (n:ℝ), ← Nat.cast_add]; exact hb v (m,n)⟩

namespace SeriesGrowth

variable {s t : Qbar⟦X⟧}

theorem of_finite_range (h : (Set.range (fun n => s.coeff n)).Finite) : SeriesGrowth s := by
  have := h.fintype
  rw [seriesGrowth_iff]
  exact ExpFamily.choose (fun i => (⟨_,Set.mem_range_self i⟩ : Set.range (fun n => s.coeff n)))
    (fun x => ExpFamily.const x.1)

protected theorem C (x : Qbar) : SeriesGrowth (C x) := by
  apply of_finite_range
  apply ((Set.finite_singleton x).insert 0).subset
  rintro _ ⟨i,rfl⟩
  simp only [coeff_C]; split <;> simp

theorem zero : SeriesGrowth 0 := by simpa using SeriesGrowth.C 0

theorem one : SeriesGrowth 1 := by simpa using SeriesGrowth.C 1

protected theorem X : SeriesGrowth X := by
  apply of_finite_range
  apply ((Set.finite_singleton (1:Qbar)).insert 0).subset
  rintro _ ⟨i,rfl⟩
  simp only [coeff_X]; split <;> simp

theorem neg (hs : SeriesGrowth s) : SeriesGrowth (-s) := by
  rw [seriesGrowth_iff] at *
  simpa only [map_neg] using hs.neg

theorem add (hs : SeriesGrowth s) (ht : SeriesGrowth t) : SeriesGrowth (s + t) := by
  rw [seriesGrowth_iff] at *
  simpa only [map_add] using hs.add ht

theorem sub (hs : SeriesGrowth s) (ht : SeriesGrowth t) : SeriesGrowth (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

theorem mul (hs : SeriesGrowth s) (ht : SeriesGrowth t) : SeriesGrowth (s * t) :=
  ((SeriesFamily.const (w := id) hs).mul (.const ht)).growth 0

theorem pow (hs : SeriesGrowth s) (n : ℕ) : SeriesGrowth (s ^ n) :=
  (SeriesFamily.powers hs).growth n

theorem sum {ι : Type*} {a : Finset ι} {f : ι → Qbar⟦X⟧}
    (h : ∀ i ∈ a, SeriesGrowth (f i)) : SeriesGrowth (∑ i ∈ a, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem prod {ι : Type*} {a : Finset ι} {f : ι → Qbar⟦X⟧}
    (h : ∀ i ∈ a, SeriesGrowth (f i)) : SeriesGrowth (∏ i ∈ a, f i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h

theorem smul (hs : SeriesGrowth s) (x : Qbar) : SeriesGrowth (x • s) := by
  rw [Algebra.smul_def]
  exact (SeriesGrowth.C x).mul hs

theorem power_bound (hs : SeriesGrowth s) :
    ∃ p : Pole, p.IsPin ∧ 0 ≤ p ∧
      ∀ (v : AbsPlace) (n i : ℕ),
        v.abs ((s ^ n).coeff i) ≤ Real.exp (((n:ℝ) + i + 1) * p (.inl v)) := by
  obtain ⟨p,hp,h0,hb⟩ := SeriesFamily.powers hs
  exact ⟨p,hp,h0,fun v n i => by rw [← Nat.cast_add]; exact hb v (n,i)⟩

end SeriesGrowth

private theorem inv_coeff (s : Qbar⟦X⟧) (n : ℕ) :
    (s⁻¹).coeff n =
      s.constantCoeff⁻¹ * ∑ i : Fin (n+1),
        ((1 - C s.constantCoeff⁻¹ * s) ^ i.val).coeff n := by
  by_cases hz : s.constantCoeff = 0
  · simp [hz, PowerSeries.inv_eq_zero.mpr hz]
  let c := C s.constantCoeff⁻¹
  let t := 1 - c * s
  let S := ∑ i ∈ Finset.range (n+1), t ^ i
  have h : S * c = s⁻¹ - t ^ (n+1) * s⁻¹ := by
    have hg : S * (c*s) = 1 - t ^ (n+1) := by
      rw [show c*s = 1-t by simp [t]]
      exact geom_sum_mul_neg _ _
    rw [← one_sub_mul, ← hg, mul_assoc, mul_assoc, PowerSeries.mul_inv_cancel _ hz, mul_one]
  have ht : X ∣ t := by simp [X_dvd_iff,t,c,hz]
  have hd : X ^ (n+1) ∣ t ^ (n+1) * s⁻¹ :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _
  have := congrArg (coeff n) h
  rw [map_sub,X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n),sub_zero] at this
  rw [← this, mul_comm S, coeff_C_mul, map_sum,
    Fin.sum_univ_eq_sum_range (fun i => (t ^ i).coeff n)]

theorem SeriesGrowth.inv {s : Qbar⟦X⟧} (hs : SeriesGrowth s) : SeriesGrowth s⁻¹ := by
  rw [seriesGrowth_iff]
  simp_rw [inv_coeff]
  refine (ExpFamily.const _).mul (ExpFamily.sum 1 (fun i => by simp) ?_)
  have h := SeriesFamily.powers (SeriesGrowth.one.sub
    ((SeriesGrowth.C s.constantCoeff⁻¹).mul hs))
  refine (ExpFamily.comp h (fun x : Σ i : ℕ, Fin (i+1) => (x.2.val,x.1))).scale 2 ?_
  intro x
  change x.2.val + x.1 ≤ 2*(x.1 + 1)
  omega

theorem SeriesAtLevel.inv {s : Qbar⟦X⟧} {F : Level} (hs : SeriesAtLevel s F) :
    SeriesAtLevel s⁻¹ F := by
  have hc : s.constantCoeff⁻¹ ∈ F.toIntermediateField := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact F.toIntermediateField.inv_mem (hs _)
  intro i
  rw [inv_coeff]
  refine mul_mem hc (sum_mem (fun j _ => ?_))
  exact ((SeriesAtLevel.one.sub ((SeriesAtLevel.C hc).mul hs)).pow _ i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
