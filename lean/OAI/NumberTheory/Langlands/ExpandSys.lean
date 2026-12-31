module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.Expand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
import OAI.NumberTheory.Langlands.ArrayBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.ExpandSimilarity
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-! # Repeating across an array in the completed local system -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Packet Mat

variable {R : Arith}

theorem ArithmeticIntersections.Arith.Bundle.rank_array (A : R.Bundle) (d : Mat) :
    (A.array d).rank = Fintype.card (Idx d) * A.rank := by
  have h := A.arrayRank.top_mat d
  change (len R.G).sb ⊤ = _ • (len R.G).sb ⊤ at h
  rw [Length.sb_top, Length.sb_top, nsmul_eq_mul] at h
  exact h

section
variable (d : Mat) [Nonempty (Idx d)]

noncomputable abbrev Row.array (A : Row R.B) (d : Mat) [Nonempty (Idx d)] : Row R.B :=
  (A.bdl.array d).row (by rw [Bundle.rank_array]; exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) A.rank_pos_bdl)

theorem Row.dim_array (A : Row R.B) :
    (A.array d).dim = Fintype.card (Idx d) * A.dim :=
  A.bdl.rank_array d

end

namespace ArithmeticIntersections.Arith.Place

variable [LMS.CompletionTheory.{0}] (v : R.Place) {A : Row R.B} (d : Mat) [Nonempty (Idx d)]

private theorem exists_expand :
    ∃ f : v.system A → v.system (A.array d),
      Continuous f ∧ ∀ x : v.Lat A.bdl, f x.pt = Lat.pt (x.expand d) :=
  have he := (Lat.isUniformEmbedding_pt (v := v) (A := A)).isUniformInducing
  have hu := (Lat.isUniformEmbedding_pt (A := A.array d)).uniformContinuous.comp
    (Lat.similarity_expand (v := v) (A := A.bdl) d).lipschitz.uniformContinuous
  ⟨_, (uniformContinuous_uniformly_extend he (v.denseRange_pt _) hu).continuous,
    uniformly_extend_of_ind he (v.denseRange_pt _) hu⟩

noncomputable def expand : v.system A → v.system (A.array d) :=
  (v.exists_expand d).choose

theorem continuous_expand : Continuous (v.expand (A := A) d) :=
  (v.exists_expand d).choose_spec.1

theorem expand_pt (x : v.Lat A.bdl) :
    v.expand d x.pt = Lat.pt (x.expand d) :=
  (v.exists_expand d).choose_spec.2 x

@[simp] theorem dist_expand (x y : v.system A) :
    dist (v.expand d x) (v.expand d y) = dist x y := by
  refine (v.denseRange_pt A).induction_on₂
    (p := fun x y => dist (v.expand d x) (v.expand d y) = dist x y)
    (isClosed_eq (((v.continuous_expand d).comp continuous_fst).dist
      ((v.continuous_expand d).comp continuous_snd)) (continuous_fst.dist continuous_snd))
    (fun x y => ?_) x y
  rw [expand_pt, expand_pt, Lat.dist_pt, Lat.dist_pt, A.dim_array d,
    (Lat.similarity_expand d).dist x y, Real.sqrt_mul (Nat.cast_nonneg _),
    mul_div_mul_left _ _ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))]

@[simp] theorem rk_expand (x : v.system A) : Ranked.rk (v.expand d x) = Ranked.rk x := by
  induction x using (v.denseRange_pt A).induction_on with
  | hp =>
    exact isClosed_eq (BTMetric.continuous_rk.comp (v.continuous_expand d)) BTMetric.continuous_rk
  | ih x =>
    rw [expand_pt, Lat.rank_pt, Lat.rank_pt, Lat.rk_expand, Row.dim_array,
      mul_div_mul_left _ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']

theorem expand_shift (x : v.system A) (t : ℝ) :
    v.expand d (BT.shift x t) = BT.shift (v.expand d x) t := by
  induction x using (v.denseRange_pt A).induction_on with
  | hp =>
    exact isClosed_eq ((v.continuous_expand d).comp
      (BTMetric.continuous_shift.comp (continuous_id.prodMk continuous_const)))
      (BTMetric.continuous_shift.comp ((v.continuous_expand d).prodMk continuous_const))
  | ih => rw [← Lat.pt_shift, expand_pt, expand_pt, ← Lat.pt_shift, Lat.expand_shift]

omit [LMS.CompletionTheory] in
theorem Lat.expand_one {v : R.Place} {B : R.Bundle} (x : v.Lat B) :
    x.expand one = x := by
  refine (x.expands one).unique ?_
  have he (i : Idx one) : (fun _ => i) = id := Subsingleton.elim ..
  constructor
  · intro i
    rw [pr, he, pull_id, AF.map_aid]
    exact admits_aid.mpr le_rfl
  · intro i
    rw [iota, he, push_id, AF.map_aid]
    exact admits_aid.mpr le_rfl

theorem expand_one (x : v.system A) : v.expand one x = x := by
  induction x using (v.denseRange_pt A).induction_on with
  | hp => exact isClosed_eq (v.continuous_expand one) continuous_id
  | ih => rw [expand_pt, Lat.expand_one]; rfl

end ArithmeticIntersections.Arith.Place
end OAI.NumberTheory.Langlands
