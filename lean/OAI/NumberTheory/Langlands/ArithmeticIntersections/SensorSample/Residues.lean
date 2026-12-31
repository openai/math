module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.UniformMod.Uniform
public import OAI.NumberTheory.Langlands.LabelFinite
public import Mathlib.NumberTheory.NumberField.House
import OAI.ArithmeticGeometry.Langlands.House.Geometry

/-!
# A short simultaneous residue observable

To achieve uniform residue through prescribed digit levels at finitely many
places we sum independent representatives (P1 sensors, proof of
`sensors:height` and "Adding several digits"). They need **not** be
independent as residue readings of the final sum; in particular no need to
bound representatives modulo the product ideal.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open ArithmeticGeometry.Langlands

open _root_.NumberField Module

variable {F : Type} [Field F] [NumberField F]
local notation "D" => finrank ℚ F

public theorem exists_residue_lift {R : Type} [CommRing R] {I J : Ideal R} (h : IsCoprime I J)
    (x : R ⧸ J) : ∃ a ∈ I, Ideal.Quotient.mk J a = x := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hc : c ∈ I ⊔ J := (Ideal.isCoprime_iff_sup_eq.mp h).symm ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hc
  exact ⟨a, ha, by rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]⟩

open scoped nonZeroDivisors in
private theorem exists_short_residue {B : ℝ} (h : House.SmallSpan F B)
    {I J : Ideal (𝓞 F)} (hi : I ≠ 0) (hj : J ≠ 0) (hc : IsCoprime I J)
    (x : 𝓞 F ⧸ J) :
    ∃ a ∈ I, Ideal.Quotient.mk J a = x ∧
      house (a : F) ≤ (D * B)^2 * I.absNorm ^ (D : ℝ)⁻¹ * J.absNorm ^ (D : ℝ)⁻¹ := by
  obtain ⟨c, hci, rfl⟩ := exists_residue_lift hc x
  have hne : ((I * J : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hi hj)
  obtain ⟨y, hy, hb⟩ := h.representative hne ((algebraMap _ F) c)
  obtain ⟨d, hd, he⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
  refine ⟨c - d, I.sub_mem hci (Ideal.mul_le_left hd), ?_, ?_⟩
  · rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right hd), sub_zero]
  · rw [RingOfIntegers.coe_eq_algebraMap, map_sub, he, sub_sub_cancel]
    rw [House.radius, FractionalIdeal.coeIdeal_absNorm, map_mul, Rat.cast_natCast,
      Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at hb
    exact hb

variable (F)

/-- The simultaneous residue observable, valued in an auxiliary fixed ideal. -/
public theorem exists_residues_in (I : Ideal (𝓞 F)) (hi : I ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (FinPlace F)) (m : FinPlace F → ℕ),
      (∀ w ∈ s, IsCoprime I w.asIdeal) →
      ∃ (A : Lab finiteKit) (y : A → 𝓞 F),
        (∀ w ∈ s, UniformMod y w (m w)) ∧
        (∀ a, y a ∈ I) ∧
        ∀ a, house (y a : F) ≤ C * ∑ w ∈ s, (w.q : ℝ) ^ ((m w : ℝ) / D) := by
  classical
  obtain ⟨B, hB, h⟩ := House.exists_smallSpan F
  refine ⟨(D * B)^2 * I.absNorm ^ (D : ℝ)⁻¹, ?_, ?_⟩
  · have : I.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hi
    have : 0 < D := finrank_pos
    positivity
  intro s m
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨Lab.ofFinite Unit, fun _ => 0, by simp, fun _ => I.zero_mem,
      fun _ => by simp [House.house_zero]⟩
  | @insert w s hw ih =>
    intro hc
    obtain ⟨A, y, hy, hi', hb⟩ := ih (fun v hv => hc _ (Finset.mem_insert_of_mem hv))
    let J := w.asIdeal ^ m w
    have hj : J ≠ 0 := pow_ne_zero _ w.ne_bot
    have : Finite (𝓞 F ⧸ J) :=
      (Ideal.absNorm_ne_zero_iff _).mp (mt Ideal.absNorm_eq_zero_iff.mp hj)
    choose z hzi he hzb using exists_short_residue h hi hj
      ((hc w (Finset.mem_insert_self ..)).pow_right)
    refine ⟨(Lab.ofFinite (𝓞 F ⧸ J)).prod A, fun p => z p.1 + y p.2, ?_,
      fun p => I.add_mem (hzi p.1) (hi' p.2), ?_⟩
    · have hz : UniformMod z w (m w) := by
        change Equip (fun x => Ideal.Quotient.mk J (z x))
        simp_rw [he]
        exact Equip.equiv (Equiv.refl _)
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hz.add y
      · exact (hy v hv).add' z
    · intro p
      specialize hzb p.1
      rw [show J.absNorm = w.q ^ m w from map_pow .., Nat.cast_pow,
        ← Real.rpow_natCast_mul (by positivity), ← div_eq_mul_inv] at hzb
      rw [Finset.sum_insert hw, mul_add]
      exact (house_add_le (z p.1 : F) (y p.2 : F)).trans (add_le_add hzb (hb p.2))

/-- Simultaneous residue observable, for the height estimate of sensor queries. -/
public theorem exists_residues :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (FinPlace F)) (m : FinPlace F → ℕ),
      ∃ (A : Lab finiteKit) (y : A → 𝓞 F),
        (∀ w ∈ s, UniformMod y w (m w)) ∧
        ∀ a, house (y a : F) ≤ C * ∑ w ∈ s, (w.q : ℝ) ^ ((m w : ℝ) / D) := by
  obtain ⟨C, hC, h⟩ := exists_residues_in F 1 one_ne_zero
  refine ⟨C, hC, fun s m => ?_⟩
  obtain ⟨A, y, hy, -, hb⟩ := h s m (by simp [Ideal.isCoprime_iff_sup_eq])
  exact ⟨A, y, hy, hb⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
