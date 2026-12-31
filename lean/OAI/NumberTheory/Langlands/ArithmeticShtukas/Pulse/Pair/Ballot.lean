module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Make
public import OAI.NumberTheory.Langlands.Fr.Path
public import OAI.ArithmeticGeometry.Langlands.IntegerMap
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation

/-! Extension of the primitive reading to the local lattice. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open LatticeModifications Period Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}
  {L : Lines ι E} {i : ι}

open Fr
variable {Λ : Period ι} {p : Nat.Primes}
local notation "Q" => ℚ_[p.val]
local notation "Ω" => Cp p.val
local notation "O" => unitBall Ω
local notation "g" => Λ.fin p.val

namespace Scale

open ArithmeticGeometry.Langlands

variable (s : Scale Λ.rat L i) (κ : s.F →+* Cp p.val)

def wave : (ι → Q) →ₗ[Q] Ω where
  toFun x := κ s.c * ∑ j, κ (GField.incl s.incl (L.coeff.val i j)) * algebraMap Q Ω (x j)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    rw [RingHom.id_apply, Algebra.smul_def a (A := Ω), mul_left_comm _ (κ s.c),
      Finset.mul_sum (a := algebraMap Q Ω a)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]

lemma wave_rat (x : Λ.rat) : wave s κ (place Q x) = κ (s.y x) := by
  simp [wave, place_apply, s.eval, Lines.coord, mulVec, dotProduct]

lemma wave_col (j : ι) :
    wave s κ (ratCol g j) = κ s.c * ∑ k,
      κ (GField.incl s.incl (L.coeff.val i k)) * algebraMap Q Ω ((g).val k j) := by
  simp [wave, ratCol, lin_apply]

lemma wave_lat (x : lat g) : wave s κ x ∈ O := by
  have h : IsClosed {x | ‖wave s κ x‖ ≤ 1} :=
    isClosed_le (wave s κ).continuous_of_finiteDimensional.norm continuous_const
  apply h.closure_subset
  have e := Λ.denseRat x.property
  refine closure_mono ?_ e
  rintro _ ⟨z, hz, rfl⟩
  rw [Set.mem_ofPred_eq, wave_rat s κ ⟨z, hz⟩]
  exact norm_integer_le_one _ _

def signal : lat g →+ O where
  toFun x := ⟨wave s κ x, s.wave_lat κ x⟩
  map_add' _ _ := Subtype.ext (map_add (wave s κ) _ _)
  map_zero' := Subtype.ext (map_zero (wave s κ))

lemma signal_rat (x : Λ.rat) :
    s.signal κ ⟨place Q x, x.property p.val⟩ = integerMap κ (s.y x) :=
  Subtype.ext (s.wave_rat κ x)

abbrev col (j : ι) := s.signal κ (ratCol g j)

lemma cols : Ideal.span (Set.range (s.col κ)) = ⊤ := by
  have gen (x : lat g) : s.signal κ x ∈ Ideal.span (Set.range (s.col κ)) := by
    let u := (lin g).symm x.val
    let a (j : ι) : O := ⟨algebraMap Q Ω (u j), by
      change ‖_‖ ≤ 1
      rw [norm_algebraMap']
      exact (norm_le_pi_norm u j).trans (mem_lat.mp x.property)⟩
    have e : x.val = ∑ j, u j • (ratCol g j).val := by
      change _ = ∑ j, u j • lin g _
      simp only [← map_smul, ← map_sum]
      apply (lin g).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      change u = _
      ext; simp [Finset.sum_apply, Pi.single_apply]
    have f : s.signal κ x = ∑ j, a j * s.col κ j := by
      refine Subtype.ext (show s.wave κ x = _ from ?_)
      change _ = (O).subtype _
      rw [e, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Algebra.smul_def]; rfl
    rw [f]
    exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  apply top_unique
  rw [← Ideal.map_top (integerMap κ), ← s.prim]
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  change integerMap κ (s.y x) ∈ Ideal.span (Set.range (s.col κ))
  rw [← signal_rat]
  exact gen _

lemma of_row (H : GL ι O) (k : ι) (d : Ω)
    (h : ∀ j, (s.col κ j).val = d * H.val k j) :
    ∃ u : (O)ˣ, ∀ j, H.val k j = u.val * s.col κ j := by
  let b : O := ∑ j, s.col κ j * H.inv j k
  have val : (O).subtype b = d := by
    have hh j : (O).subtype (s.col κ j) = d * (O).subtype (H.val k j) := h j
    unfold b
    simp only [map_sum, map_mul, hh, mul_assoc, ← Finset.mul_sum]
    simp only [← map_mul, ← map_sum, ← Matrix.mul_apply, H.val_inv]
    rw [Matrix.one_apply_eq, map_one, mul_one]
  have eq (j : ι) : s.col κ j = b * H.val k j := by
    apply Subtype.ext
    rw [h]
    exact congrArg (· * (H.val k j).val) val.symm
  have ub : Ideal.span {b} = ⊤ := by
    apply top_unique
    rw [← s.cols κ]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨_, eq j⟩
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_top.mp ub
  exact ⟨u⁻¹, fun j => by rw [eq, ← hu, Units.inv_mul_cancel_left]⟩

end Scale

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
