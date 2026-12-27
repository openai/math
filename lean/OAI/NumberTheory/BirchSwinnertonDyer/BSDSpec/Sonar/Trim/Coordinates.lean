module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Realization

/-!
# Coordinate reduction for lists of voices

Selected representatives with bounded coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim

open Set MeasureTheory Filter Choir
open scoped Topology

open Abelian
open scoped InnerProductSpace

variable {I : Type} [Fintype I] (X : I → Voice)

/-- Coordinates and section for the quotient by the radical. -/
structure Ruler where
  dim : ℕ
  sound : (I → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin dim)
  play : EuclideanSpace ℂ (Fin dim) →ₗ[ℂ] I → ℂ
  pairing (a b) : pairing X a b = ⟪sound b, sound a⟫_ℂ
  section_play (x) : sound (play x) = x

theorem ruler_exists : Nonempty (Ruler X) := by
  suffices ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (f : (I → ℂ) →ₗ[ℂ] V),
      (∀ a b, pairing X a b = ⟪f b, f a⟫_ℂ) → Nonempty (Ruler X) by
    obtain ⟨K, _, f, hf⟩ := euclidean X
    exact this (EuclideanSpace ℂ K) f hf
  intro V _ _ _ f hf
  let e := (stdOrthonormalBasis ℂ f.range).repr
  let s := e.toLinearEquiv.toLinearMap ∘ₗ f.rangeRestrict
  have hs : Function.Surjective s := e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨p, hp⟩ := s.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  exact ⟨⟨_, s, p, fun a b => (hf a b).trans
    (e.inner_map_map (f.rangeRestrict b) (f.rangeRestrict a)).symm, DFunLike.congr_fun hp⟩⟩

def ruler := (ruler_exists X).some

abbrev Holes := Fin (ruler X).dim
abbrev Notes := EuclideanSpace ℂ (Holes X)

def writeNotes : (I → ℂ) →ₗ[ℂ] Notes X := (ruler X).sound
def readNotes : Notes X →ₗ[ℂ] I → ℂ := (ruler X).play

lemma write_read (x) : writeNotes X (readNotes X x) = x := (ruler X).section_play x

lemma pairing_write (a b) :
    pairing X a b = ⟪writeNotes X b, writeNotes X a⟫_ℂ :=
  (ruler X).pairing a b

lemma h_write (a) : ‖writeNotes X a‖ = h X a := by
  rw [h, pairing_write]
  exact norm_eq_sqrt_re_inner (𝕜 := ℂ) _

lemma h_nonneg (a) : 0 ≤ h X a := Real.sqrt_nonneg _

lemma h_read (x) : h X (readNotes X x) = ‖x‖ := by rw [← h_write, write_read]

lemma h_sq (a) : h X a ^ 2 = (pairing X a a).re := by
  rw [pairing_write, ← h_write]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

lemma pairing_self (a) : pairing X a a = (h X a : ℂ) ^ 2 := by
  rw [pairing_write, inner_self_eq_norm_sq_to_K, h_write]
  rfl

lemma norm_pairing_le (a b) : ‖pairing X a b‖ ≤ h X a * h X b := by
  rw [pairing_write, ← h_write, ← h_write, mul_comm]
  exact norm_inner_le_norm ..

lemma h_zero : h X 0 = 0 := by rw [← h_write, map_zero, norm_zero]

lemma h_smul (c : ℂ) (a) : h X (c • a) = ‖c‖ * h X a := by
  rw [← h_write, map_smul, norm_smul, h_write]

lemma h_add (a b) : h X (a + b) ≤ h X a + h X b := by
  rw [← h_write, ← h_write, ← h_write, map_add]
  exact norm_add_le ..

lemma mix_add (a b) : mix X (a+b) = mix X a + mix X b :=
  funext fun _ => by simp [mix, add_mul, Finset.sum_add_distrib]

lemma mix_smul (c : ℂ) (a) : mix X (c • a) = c • mix X a :=
  funext fun _ => by simp [mix, mul_assoc, Finset.mul_sum]

def mixes : (I → ℂ) →ₗ[ℂ] ℂ → ℂ where
  toFun := mix X
  map_add' := mix_add X
  map_smul' := mix_smul X

lemma mix_zero : mix X 0 = 0 := map_zero (mixes X)

lemma mix_sub (a b) : mix X (a-b) = mix X a - mix X b := map_sub (mixes X) a b

lemma mix_of_rad {X : I → Voice} {a} (ha : h X a = 0) : mix X a = 0 :=
  radical_mix X a (by rw [← h_sq, ha]; simp)

/-- Selected representative modulo the radical. -/
def patch (a) := readNotes X (writeNotes X a)

lemma write_patch (a) : writeNotes X (patch X a) = writeNotes X a :=
  write_read ..

lemma h_patch (a) : h X (patch X a) = h X a := by rw [patch, h_read, h_write]

lemma patch_rad (a) : h X (patch X a - a) = 0 := by
  rw [← h_write, map_sub, write_patch, sub_self, norm_zero]

lemma pairing_patch_left (a b) : pairing X (patch X a) b = pairing X a b := by
  rw [pairing_write, pairing_write, write_patch]

lemma pairing_patch_right (a b) : pairing X a (patch X b) = pairing X a b := by
  rw [pairing_write, pairing_write, write_patch]

lemma mix_patch (a) : mix X (patch X a) = mix X a := by
  rw [← sub_eq_zero, ← mix_sub]
  exact mix_of_rad (patch_rad ..)

theorem patch_bound : ∃ C : ℝ, 0 < C ∧ ∀ a, (∑ i, ‖patch X a i‖) ≤ C * h X a := by
  let R := LinearMap.toContinuousLinearMap (readNotes X)
  refine ⟨Fintype.card I * ‖R‖ + 1, by positivity, fun a => ?_⟩
  rw [← h_write, add_mul, mul_assoc]
  refine (Finset.sum_le_sum (fun i _ =>
    (norm_le_pi_norm _ i).trans (R.le_opNorm (writeNotes X a)))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_add_of_nonneg_right (by positivity)

def pitchKey (k : Holes X) := readNotes X (EuclideanSpace.basisFun _ ℂ k)

lemma h_pitchKey (k) : h X (pitchKey X k) = 1 := by
  rw [pitchKey, h_read, OrthonormalBasis.norm_eq_one]

lemma read_eq (x) : readNotes X x = ∑ k, x k • pitchKey X k := by
  simp only [pitchKey, ← map_smul, ← map_sum]
  exact congrArg _ ((EuclideanSpace.basisFun _ ℂ).sum_repr x).symm

lemma patch_eq (a) : patch X a = ∑ k, (writeNotes X a) k • pitchKey X k := read_eq ..

lemma note_bound (a k) : ‖(writeNotes X a) k‖ ≤ h X a := by
  rw [← h_write]
  exact PiLp.norm_apply_le ..

lemma mix_pitchKey (a z) : mix X a z = ∑ k, (writeNotes X a) k * mix X (pitchKey X k) z := by
  rw [← mix_patch, patch_eq]
  change mixes X _ _ = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

lemma tone_add (a b) : tone X (a+b) = tone X a + tone X b :=
  funext fun _ => funext fun _ => by simp [tone, add_mul, Finset.sum_add_distrib]

lemma tone_smul (c : ℂ) (a) : tone X (c • a) = c • tone X a :=
  funext fun _ => funext fun _ => by simp [tone, mul_assoc, Finset.mul_sum]

def plays : (I → ℂ) →ₗ[ℂ] FinitePrime ℚ → ℕ → ℂ where
  toFun := tone X
  map_add' := tone_add X
  map_smul' := tone_smul X

lemma tone_zero : tone X 0 = 0 := map_zero (plays X)

lemma tone_sub (a b) : tone X (a-b) = tone X a - tone X b := map_sub (plays X) a b

lemma tone_of_rad {X : I → Voice} {a} (ha : h X a = 0) : tone X a = 0 :=
  funext fun v => funext fun j => radical_tones X a (by rw [← h_sq, ha]; simp) v j

lemma tone_patch (a) : tone X (patch X a) = tone X a := by
  rw [← sub_eq_zero, ← tone_sub]
  exact tone_of_rad (patch_rad ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim
