module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Normal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock.Binary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# From rational times to all wires

Prefix candidates and comparison.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ProbabilityTheory MeasureTheory
open scoped NNRat

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K] [Measured K]
  [LengthComplete K] [TensorMeasured K]

/-- First Gaussian flags at rational times. -/
structure Pieces (F : Frame c K) where
  x (t : ℚ≥0) : F.Flag (c.binary t)
  law t : (x t).law = gaussianReal 0 (c.binary t).duration.toNNReal
  add {s t r : ℚ≥0} : s+t = r →
    ∀ e : F.Iso ((c.binary s).tensor (c.binary t)) (c.binary r),
      carry e.toIsoA (F.pack _ _ (x s) (x t)) = x r

variable {F : Frame c K} {X Y : PureWire c}

omit [LengthComplete K] [TensorMeasured K] in
theorem Frame.Iso.same (h : F.Valid) (e : F.Iso X Y) : X.Same Y :=
  ⟨e.matches', by rw [← h.len_obj, ← h.len_obj]; exact (len K).iso e.toIsoA⟩

namespace Pieces

variable (p : Pieces F)

theorem dist_zero (t : ℚ≥0) :
    dist (p.x t) 0 ^ 2 = (c.binary t).duration := by
  rw [Score2.dist_eq, Score2.toScore_zero, Score.d2_zero_sq,
    gaussian_pair _ zero_le_one (c.binary t).duration_nonneg, one_mul]
  simp [p.law]

theorem x_zero : p.x 0 = 0 := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, p.dist_zero]
  simp

/-- Prefix candidate at time t. -/
@[expose] def Fragment (t : ℚ≥0) (f : F.Flag X) : Prop :=
  ∃ Y, ∃ e : F.Iso ((c.binary t).tensor Y) X, carry e.toIsoA (F.pack _ _ (p.x t) 0) = f

variable (h : F.Valid)
include h

theorem fragment (t : ℚ≥0) : p.Fragment t (p.x t) := by
  obtain ⟨e⟩ := h.exists_iso (show ((c.binary t).tensor (c.binary 0)).Same (c.binary t) by
    simpa using c.same_binary_add t 0)
  exact ⟨_, e, by simpa only [p.x_zero] using p.add (add_zero t) e⟩

theorem fragment_zero (X : PureWire c) : p.Fragment 0 (0 : F.Flag X) := by
  obtain ⟨i⟩ := h.exists_iso c.same_binary_zero
  refine ⟨_, h.toLaw.trans (h.toLaw.tensor i (h.toLaw.refl X)) (h.toLaw.lunitIso X), ?_⟩
  rw [p.x_zero, Frame.pack_zero_zero, carry_zero]

variable {p} {s t : ℚ≥0} {f : F.Flag X} {g : F.Flag Y}

theorem Fragment.carry_iso (hf : p.Fragment t f) (i : F.Iso X Y) :
    p.Fragment t (carry i.toIsoA f) := by
  obtain ⟨Z, e, rfl⟩ := hf
  exact ⟨_, h.toLaw.trans e i, carry_trans e.toIsoA _ i.toIsoA⟩

omit [TensorMeasured K] in
private theorem refl_carry (f : F.Flag X) :
    carry (h.toLaw.refl X).toIsoA f = f :=
  carry_refl _

private theorem frag_iff (i : F.Iso X Y) :
    p.Fragment t f ↔ p.Fragment t (carry i.toIsoA f) := by
  refine ⟨fun hf => hf.carry_iso h i, fun hf => ?_⟩
  rw [← carry_symm_carry i.toIsoA f]
  exact hf.carry_iso h i.symm

theorem Fragment.append (hf : p.Fragment t f) (Y : PureWire c) :
    p.Fragment t (F.pack X Y f 0) := by
  obtain ⟨Z, e, rfl⟩ := hf
  rw [← refl_carry h (0 : F.Flag Y), ← h.pack_nat, ← frag_iff h,
    frag_iff h (h.toLaw.assocIso ..), h.pack_assoc, Frame.pack_zero_zero]
  exact ⟨_, h.toLaw.refl _, carry_refl _⟩

theorem Fragment.prepend (hg : p.Fragment t g) (s : ℚ≥0) :
    p.Fragment (s+t) (F.pack _ _ (p.x s) g) := by
  obtain ⟨i⟩ := h.exists_iso (c.same_binary_add s t)
  obtain ⟨Z, e, rfl⟩ := hg
  rw [← refl_carry h (p.x s), ← h.pack_nat, ← frag_iff h,
    ← h.pack_assoc, ← frag_iff h, frag_iff h (h.toLaw.tensor i (h.toLaw.refl Z)),
    h.pack_nat, p.add rfl, carry_zero]
  exact (p.fragment h _).append h Z

theorem Fragment.pack (hf : p.Fragment s f) (hg : p.Fragment t g) :
    p.Fragment (s+t) (F.pack _ _ f g) := by
  obtain ⟨Z, e, rfl⟩ := hf
  rw [← refl_carry h g, ← h.pack_nat, ← frag_iff h,
    frag_iff h (h.toLaw.assocIso ..), h.pack_assoc]
  apply Fragment.prepend h
  rw [frag_iff h (h.toLaw.braidIso ..), h.pack_braid]
  exact hg.append h _

theorem Fragment.law (hf : p.Fragment s f) :
    f.law = ENNReal.ofReal X.mass • gaussianReal 0 (c.binary s).duration.toNNReal := by
  obtain ⟨Z, e, rfl⟩ := hf
  rw [law_carry, Frame.pack_zero, Frame.left, law_carry, ← (e.same h).mass,
    PureWire.mass_tensor, Clock.mass_binary, one_mul]
  unfold Score2.cyl
  rw [RankHom.toScore_mapScore2, RankHom.law_mapScore, p.law,
    IndepPair.leftHom_scale, Sb.rk_top, h.len_obj]

theorem Fragment.duration_le (hf : p.Fragment s f) :
    (c.binary s).duration ≤ X.duration := by
  obtain ⟨Z, e, -⟩ := hf
  rw [← (e.same h).duration, PureWire.duration_tensor]
  exact le_add_of_nonneg_right Z.duration_nonneg

theorem Fragment.error {f : F.Flag (c.binary t)} (hf : p.Fragment s f) :
    dist (p.x t) f ^ 2 = (c.binary t).duration - (c.binary s).duration := by
  have le := hf.duration_le h
  rw [Clock.duration_binary, Clock.duration_binary] at le
  have le' : s ≤ t := by
    exact_mod_cast le_of_mul_le_mul_right le
      (Real.log_pos (by norm_num : (1:ℝ)<2))
  obtain ⟨r, rfl⟩ := exists_add_of_le le'
  obtain ⟨Y, e, rfl⟩ := hf
  have a := c.same_binary_add s r
  obtain ⟨i⟩ := h.exists_iso ((PureWire.Same.refl _).cancel_left
    (by simp) (a.trans (e.same h).symm))
  let g := h.toLaw.tensor (h.toLaw.refl _) i
    (X := c.binary s)
  have eq := p.add (s := s) (t := r) rfl (h.toLaw.trans g e)
  change carry (g.toIsoA.trans e.toIsoA) _ = _ at eq
  rw [← eq, carry_trans, dist_carry]
  dsimp only [g]
  rw [h.pack_nat, refl_carry h, h.dist_pack_right, Clock.mass_binary, Real.sqrt_one, one_mul,
    ← carry_zero i.toIsoA, dist_carry, p.dist_zero, ← a.duration, PureWire.duration_tensor,
    add_sub_cancel_left]

omit h in
theorem duration_dense (c : Clock I) {a b : ℝ} (ha : 0 ≤ a) (lt : a < b) :
    ∃ s : ℚ≥0, a < (c.binary s).duration ∧ (c.binary s).duration < b := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right p).mpr lt)
  refine ⟨⟨r, by exact_mod_cast (div_nonneg ha p.le).trans hr.le⟩, ?_⟩
  erw [Clock.duration_binary, NNRat.cast_mk]
  exact ⟨(div_lt_iff₀ p).mp hr, (lt_div_iff₀ p).mp hr'⟩

theorem Fragment.compare {g : F.Flag X} (hf : p.Fragment s f) (hg : p.Fragment t g) :
    dist f g ^ 2 ≤ 2 * X.mass *
      ((X.duration - (c.binary s).duration) + (X.duration - (c.binary t).duration)) := by
  rcases X.mass_nonneg.eq_or_lt with z|pos
  · rw [h.flag_unique z.symm f g, dist_self, ← z]; simp
  apply le_of_forall_pos_le_add
  intro ε hp
  obtain ⟨r, lo, hi⟩ := duration_dense c X.duration_nonneg
    (lt_add_of_pos_right _ (show 0 < ε / (4 * X.mass) by positivity))
  obtain ⟨Y, e⟩ := PureWire.exists_complement lo pos
  obtain ⟨i⟩ := h.exists_iso e
  have a := ((hf.append h Y).carry_iso h i).error h
  have b := ((hg.append h Y).carry_iso h i).error h
  have aux (x y z : F.Flag (c.binary r)) :
      dist y z ^ 2 ≤ 2 * (dist x y ^ 2 + dist x z ^ 2) := by
    rw [dist_comm x y]
    exact (pow_le_pow_left₀ dist_nonneg (dist_triangle y x z) 2).trans (by
      linarith [sq_nonneg (dist y x - dist x z)])
  have e₁ := aux (p.x r) (carry i.toIsoA (F.pack _ _ f 0)) (carry i.toIsoA (F.pack _ _ g 0))
  rw [dist_carry, h.dist_pack_left, mul_pow, Real.sq_sqrt Y.mass_nonneg, a, b] at e₁
  have e₂ := mul_le_mul_of_nonneg_left e₁ pos.le
  rw [← mul_assoc, ← PureWire.mass_tensor, e.mass, Clock.mass_binary, one_mul] at e₂
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)] at hi
  linear_combination e₂ + hi.le

end Pieces
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
