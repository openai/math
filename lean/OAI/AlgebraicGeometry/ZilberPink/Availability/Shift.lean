module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Length

/-!
# Case shifts and gauge reset
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [M : World] [Arith M]
variable {i j t : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]
  [DecidableEq t] [Fintype t]
variable {k β : ★ℝ}
variable {X : Case i} {Y : Case j} {Z : Case t} {m n v : ℕ}

lemma lg_twoRaised (k : ★ℝ) (n : ★ℤ) :
    lg k (twoRaised n).val = Grid.zoom (sLog k) (n * sLog 2) := by
  simp only [lg,twoRaised,Units.val_mk0]
  rw [← RealAPI.rpow_zcast,abs_of_pos (RealAPI.rpow_pos_of_pos (by norm_num) _),
    RealAPI.log_rpow (by norm_num)]

lemma twoRaised_neg (n : ★ℤ) : twoRaised (-n) = (twoRaised n)⁻¹ := by
  ext
  simp only [twoRaised,Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [← RealAPI.rpow_zcast,coeZR,map_neg,RealAPI.rpow_neg (by norm_num),← RealAPI.rpow_zcast]
  rfl

lemma twoRaised_pos (n : ★ℤ) : 0 < (twoRaised n).val := by
  simp only [twoRaised, Units.val_mk0]
  rw [← RealAPI.rpow_zcast]
  exact RealAPI.rpow_pos_of_pos (by norm_num) _

lemma dilate_val (x : (★ℝ)ˣ) (D : GL i (★ℝ)) : (dilate x D).val = x.val • D.val := rfl

lemma dilate_inv (x : (★ℝ)ˣ) (D : GL i (★ℝ)) : (dilate x D)⁻¹ = dilate x⁻¹ D⁻¹ := by
  rfl

variable [Giant k]

lemma Both.dilate {a b : ℝ} {x : (★ℝ)ˣ} {D : GL i (★ℝ)}
    (h : Both (Cost k a) D) (e : |lg k x.val| ≤ realEmbed b) :
    Both (Cost k (b+a)) (Availability.dilate x D) := by
  obtain ⟨l,r⟩ := abs_le'.mp e
  have c : Holds (Cost k b) x.val := (lg_cost Giant.huge x.ne_zero b).mpr l
  have d : Holds (Cost k b) x⁻¹.val := (lg_cost Giant.huge (x⁻¹).ne_zero b).mpr
    ((congrArg (lg k) (Units.val_inv_eq_inv_val x)).trans (lg_inv _) |>.trans_le r)
  exact ⟨h.val.smul c,h.back.smul d⟩

namespace Case

lemma Costs.shift (h : X.Costs k m) {z : ★ℤ} (c : |lg k (twoRaised z).val| ≤ n) :
    (X.shift z).Costs k (n+m) := by
  rw [← map_natCast realEmbed n] at c
  exact ⟨h.active.mono (by omega),h.dormant.mono (by omega),
    by rw [Nat.cast_add]; exact h.gauge.dilate c⟩

lemma Good.shift (h : X.Good k) {z : ★ℤ} (c : Limited (lg k (twoRaised z).val)) :
    (X.shift z).Good k := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,c⟩ := c
  exact (h.shift c).good

omit [Giant k] in
lemma shift_back (X : Case i) (z : ★ℤ) : (X.shift z).shift (-z) = X := by
  simp [shift,dilate,twoRaised_neg]

lemma Costs.shift_gaze {Y : Case i} (a : X.Costs k m) (b : Y.Costs k n)
    {z : ★ℤ} (e : lg k (twoRaised z).val ≤ -(n + (m : ★ℝ))) :
    ComparisonGauge (Subpower k) (X.shift z).D Y.D 1 := by
  have c : Holds (Cost k (-((n : ℝ) + m))) (twoRaised z).val :=
    (lg_cost Giant.huge (twoRaised z).ne_zero _).mpr (by simpa using e)
  have p := (b.gauge.back.mul a.gauge.val).smul c
  rw [neg_add_cancel] at p
  unfold ComparisonGauge
  rw [Matrix.mul_one,show (X.shift z).D.val = _ from dilate_val _ _,Matrix.mul_smul]
  exact p

lemma onto_merge [Giant (swell k β)] {Y : Case i}
    (a : Y.F ≤ X.F) (b : Y.G ≤ X.G)
    (g : ComparisonGauge (Subpower k) X.D Y.D 1) :
    (X.sum Y).Onto k β (X.regauge Y.D) (fromCols 1 1) := by
  have map : (fromCols (1 : Matrix i i (★ℝ)) (1 : Matrix i i _)).map cxMap = fromCols 1 1 := by
    rw [fromCols_map, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨MaxEntry.one.fromCols MaxEntry.one,?_,?_,g.cols ComparisonGauge.id,
    matInr i i _, ?_, ComparisonGauge.iff.mpr ⟨_,max_inr,msq_matInr X.D.val Y.D.val⟩⟩
  · rw [map]; refine ⟨matInl i i _,⟨?_,maps_rows Maps.one Maps.zero, maps_cols Maps.one ?_⟩,
      max_inl⟩
    · rw [mul_matInl]; rfl
    · rwa [← push_le,push_one]
  · rw [map]; refine ⟨matInl i i _,⟨?_,maps_rows Maps.one Maps.zero,maps_cols Maps.one ?_⟩,
      max_inl⟩
    · rw [mul_matInl]; rfl
    · rwa [← push_le,push_one]
  · rw [mul_matInr]; rfl

end Case

end OAI.AlgebraicGeometry.ZilberPink.Availability
