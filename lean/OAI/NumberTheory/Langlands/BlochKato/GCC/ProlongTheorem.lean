module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Curve
public import OAI.NumberTheory.Langlands.Prime
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Compatible.Good
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Square
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Component
import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalWeil.Degree

/-!
# Compact comparison: prolongations
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Prolongation WeilDegree
variable {W : Type} [Group W] [TopologicalSpace W] [GalCompact W] [ComponentArtin W]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [FullLocal K] [FullLocalBasic K] [FullLocalMoveFinite K] [GenuineWeil K]
    [PeriodRings] [LocalWDData]
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (A : Label p W)
    {c : Cover K W}

variable {ι A}
    (cor : Corresponds ι A c)
    (full : Full A)
    (act : Actuation K ι)

include cor full act

section Level
variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    {r : W →ₜ* G} (hr : Function.Surjective r)
    {v : FinPlace ℚ}

include hr

private theorem curve_iff
    (P : Prolong K (.id ℚ) v)
    (g : Good ι A r v) (z : ZF K (.id ℚ)) (hz : z ∈ P.D)
    (ht : z.1.toAdd = Real.log v.q) (x) :
    Specified ι A r P.loc x ↔ ConnectedConj x (r (c.π z.2)) := by
  rw [← SetLike.mem_coe, ← P.range_genuineLocFin] at hz
  obtain ⟨y,rfl⟩ := hz
  rw [P.time_genuineLocFin, LocalWeil.ntime_apply_na, FinPlace.resCard_comp,
    ← LocalWeil.deg_eq] at ht
  have hy : deg y.1 = 1 := by
    have h : (deg y.1 : ℝ) = 1 :=
      mul_right_cancel₀ (Place.finite_period_pos v).ne' (by rw [one_mul]; exact ht)
    exact_mod_cast h
  exact Compatible.specified_iff K full hr (compatible r c P cor act) g y hy x

private theorem compare (P P' : Prolong K (.id ℚ) v)
    (g : Good ι A r v)
    {F : Type} [Field F] [NumberField F]
    (e : ClosureHom ℚ F) (he : ComponentField r e)
    (same : P.pt.place e = P'.pt.place e) (x) :
    Specified ι A r P.loc x ↔ Specified ι A r P'.loc x := by
  obtain ⟨w₀,hw₀⟩ := (PlacePt.place_eq_place ..).mp same
  obtain ⟨w, hw⟩ := ZF.subtype_surjective K (.id ℚ) (ZF.subtype K e w₀)
  rw [← hw] at hw₀
  obtain ⟨z,hz,ht⟩ := exists_curve_frob K P
  let z' := w * z * w⁻¹
  have ht' : z'.1.toAdd = Real.log v.q := by
    simpa [z', add_comm] using ht
  have hz' : z' ∈ P'.D := by
    change ZF.subtype K _ z • P.pt = P.pt at hz
    change ZF.subtype K _ (w * z * w⁻¹) • P'.pt = P'.pt
    rw [← hw₀, map_mul, map_inv, map_mul, mul_smul, inv_smul_smul, mul_smul, hz]
  have hc : ConnectedConj (r (c.π z.2)) (r (c.π z'.2)) := by
    refine ⟨r (c.π w.2), (he _).mp ?_, ?_⟩
    · rw [c.mem_iff, show (w.2 : K) = w₀.2 from congrArg Prod.snd hw]
      exact w₀.2.2
    · rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]
      rfl
  rw [curve_iff cor full act hr P g z hz ht, curve_iff cor full act hr P' g z' hz' ht']
  exact ⟨(·.trans hc), (·.trans hc.symm)⟩

private theorem level : AtPrime ι A r c v where
  pair l := by
    obtain ⟨P,rfl⟩ := exists_prolong K l
    exact ⟨_, compatible _ c P cor act⟩
  good _ _ h := h.good_iff full hr
  specified _ _ h := Compatible.specified_iff K full hr h
  curve P g z hz ht :=
    (curve_iff cor full act hr P g z hz ht _).mpr (.refl _)
  same_place := by
    intro E _ _ e l l' s t hf g h
    obtain ⟨P,rfl⟩ := exists_prolong K l
    obtain ⟨Q,rfl⟩ := exists_prolong K l'
    exact compare cor full act hr P Q g e hf
      (by rw [s.curve_place, t.curve_place, h])

end Level

/-- At any normalized compact cover, all prolonged-prime assertions. -/
theorem prolonged [PrimeDistribution K] : Prolonged ι A c where
  globalPair _ l := by
    obtain ⟨P,rfl⟩ := exists_prolong K l
    exact ⟨_, compatible _ c P cor act⟩
  level r hr := by
    refine ⟨?_, fun _ => level cor full act hr⟩
    filter_upwards [eventually_goodPrime_ker (r.comp c.π)] with v hv
    let P := Prolong.std K (.id ℚ) v
    refine ((compatible r c P cor act).good_iff full hr).mpr ?_
    intro y hy
    have ht : (P.genuineLocFin y).1 = 1 := by
      apply Multiplicative.toAdd.injective
      rw [P.time_genuineLocFin, LocalWeil.ntime_apply_na, ← LocalWeil.deg_eq,
        hy, Int.cast_zero, zero_mul]
      rfl
    apply (goodPrime_iff ..).mp hv P.pt P.place (P.genuineLocFin y).2
    rw [← ht]
    exact P.genuineLocFin_mem y

end OAI.NumberTheory.Langlands.BlochKato.GCC
