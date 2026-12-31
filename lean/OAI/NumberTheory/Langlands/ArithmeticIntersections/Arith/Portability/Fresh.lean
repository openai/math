module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Modify
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import Mathlib.Order.Filter.Cocardinal

/-! # Finding fresh places -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open _root_.MeasureTheory Set
open scoped Ac

open Filter Topology
open scoped RankMetric

variable {R : Arith} [Full R] {ι : Type} [HaveCanSpec]
  {v : ι → R.Place} (cop : Pairwise fun i j ↦ (v i).Coprime (v j))

variable {Q : R.Bundle}

omit [HaveCanSpec] in
private theorem samples (F : Score Q.Cut) :
    ∃ X : ℚ × ℕ → Q.Cut, (∀ j, Q.Rational (X j)) ∧ ∀ t, F.gt t ∈ closure (range X) := by
  choose x hx ht using fun q : ℚ ↦ mem_closure_iff_seq_limit.mp (Q.dense (F.gt q))
  refine ⟨fun j ↦ x j.1 j.2, fun j ↦ hx j.1 j.2, fun t ↦ ?_⟩
  obtain ⟨u,_,hu,ht'⟩ := Real.exists_seq_rat_strictAnti_tendsto t
  apply isClosed_closure.mem_of_tendsto
    ((F.tendsto_gt_right t).comp (tendsto_nhdsWithin_iff.mpr ⟨ht',.of_forall hu⟩))
  exact .of_forall fun n ↦ mem_closure_of_tendsto (ht (u n))
    (.of_forall fun m ↦ ⟨(u n,m),rfl⟩)

include cop

/-- Preservation of a meet at cocountably many places, even for windows
with arbitrary dependence. -/
private theorem exact_pair (a b : ι → ℝ) {X Y : Q.Cut} (hx : Q.Rational X) (hy : Q.Rational Y) :
    ∀ᶠ i in cocountable,
      let f := (v i).canSpec.sp (a i) (b i) Q
      f (X ⊓ Y) = f X ⊓ f Y := by
  let E i := (v i).weight * (v i).canSpec.excess (a i) (b i) Q X Y
  have hs : Summable E :=
    summable_of_sum_le
      (fun i ↦ mul_nonneg (v i).weight_pos.le ((v i).canSpec.excess_nonneg ..))
      (fun t ↦ sum_weight_mul_excess_le cop _ t a b hx hy)
  have hz : ∀ᶠ i in cocountable, E i = 0 := mem_cocountable.mpr hs.countable_support
  filter_upwards [hz] with i hi
  have h := (mul_eq_zero.mp hi).resolve_left (v i).weight_pos.ne'
  rw [Specialization.excess, sub_eq_zero,
      ← (v i).canSpec.len_sp, Place.len, Place.len,
      div_left_inj' (v i).weight_pos.ne'] at h
  by_contra ne
  exact (R.deg_strictMono (lt_of_le_of_ne
    (le_inf ((v i).canSpec.sp_mono _ _ Q inf_le_left)
      ((v i).canSpec.sp_mono _ _ Q inf_le_right)) ne)).ne h.symm

private theorem fresh [Uncountable ι] (F G : Score Q.Cut)
    (hc : ∀ t, IsCompl (F.ge (-t)) (G.gt t)) :
    ∃ i, ∀ a b, a < b →
      let P := (v i).canSpec.prism Q
      P.strip a b (G.gt a) ⊓ P.strip a b (F.gt (-a)) ≤ shift 0 a := by
  by_contra! hn
  choose a b hab bad using hn
  obtain ⟨X,hX,cX⟩ := samples G
  obtain ⟨Y,hY,cY⟩ := samples F
  have : (cocountable (α := ι)).NeBot :=
    neBot_iff.mpr fun h ↦ by
      have := mem_cocountable.mp (show (∅ : Set ι) ∈ cocountable by rw [h]; exact mem_bot)
      exact not_countable_univ (by simpa using this)
  have : CountableInterFilter (cocountable (α := ι)) :=
    CardinalInterFilter.toCountableInterFilter _ Cardinal.aleph0_lt_aleph_one
  obtain ⟨i,he⟩ := (eventually_countable_forall.mpr fun x ↦
    eventually_countable_forall.mpr fun y ↦ exact_pair cop a b (hX x) (hY y)).exists
  let f := (v i).canSpec.sp (a i) (b i) Q
  have h : Continuous f := (v i).canSpec.continuous_sp ..
  have hh : (G.gt (a i), F.gt (-(a i))) ∈ closure (range X ×ˢ range Y) := by
    rw [closure_prod_eq]; exact ⟨cX _, cY _⟩
  have e : f (G.gt (a i) ⊓ F.gt (-(a i))) = f (G.gt (a i)) ⊓ f (F.gt (-(a i))) := by
    refine closure_minimal ?_ (isClosed_eq (h.comp (continuous_fst.inf continuous_snd))
      ((h.comp continuous_fst).inf (h.comp continuous_snd))) hh
    rintro ⟨_,_⟩ ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    exact he x y
  rw [((hc _).symm.disjoint.mono_right (F.gt_le_ge _)).eq_bot] at e
  have strip := (v i).canSpec.strip_prism Q (hab i).le
  apply bad i
  dsimp only
  rw [← ((v i).canSpec.prism Q).strip_bot (a i) (b i), strip, strip, strip]
  unfold Specialization.strip
  rw [← Place.grow_inf]
  exact le_of_eq (congrArg _ e.symm)

theorem via_places [Uncountable ι] [FormComplete R] (hw : ∀ i, (v i).weight = 1)
    {V : Set R.Place} (hv : ∀ i, ∀ w ∈ V, (v i).Coprime w)
    {c : ℝ} {G : Score Q.Cut} (hc : ∀ t, IsCompl ((Q.hn.addConst (-c)).ge (-t)) (G.gt t)) :
    Nonempty (Correction Q Q.slope V c) := by
  obtain ⟨i,h⟩ := fresh cop _ _ hc
  exact modify (v i).canSpec (hw i) rfl hc h (hv i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
