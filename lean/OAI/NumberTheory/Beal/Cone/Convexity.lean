module
public import OAI.NumberTheory.Beal.Cone.Costs

public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical Topology

/-- Convex function bounded above far right. -/
theorem antitone_of_convex_bdd {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hb : atTop.IsBoundedUnder (· ≤ ·) f) : Antitone f := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨M,hM⟩ := hb
  change ∀ᶠ z in atTop, f z ≤ M at hM
  have hinf : Tendsto (fun z : ℝ => z-y) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hq : (f y - f x)/(y-x) ≤ 0 := by
    apply ge_of_tendsto ((tendsto_const_nhds (x := M - f y)).div_atTop hinf)
    filter_upwards [hM, eventually_gt_atTop y] with z hz hyz
    exact (hf.slope_mono_adjacent trivial trivial h hyz).trans <|
      div_le_div_of_nonneg_right (sub_le_sub_right hz _) (sub_nonneg.mpr hyz.le)
  rwa [div_le_iff₀ (sub_pos.mpr h), zero_mul, sub_nonpos] at hq

variable {X Y : Type} [Finite X]

theorem Body.taps_eq_sum (L : PriceModel) (s : Finset Plane) (f : X → Y) :
    taps L s f = ∑ a ∈ s, tap L a f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.sum_insert h, ← Finset.singleton_union, taps_union, taps_singleton, ih]

theorem Rows.view_backs (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) =
      ∑ i, ∑ a ∈ (R.tag i).rear, tap L (r • a) (fun x => R.equiv x i) := by
  unfold backs
  rw [← map_view, view_join, sum_map]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Body.taps, Body.taps_eq_sum, sum_map]
  simp only [map_tap]

variable {L : PriceModel}

theorem Body.slide_backed (b : Body L X) (R : Rows X) (t x y : ℝ) :
    Slide t (b.backed R x) (b.backed R y) (b.backed R ((1-t)*x + t*y)) := by
  simp only [backed, Rows.view_backs]
  refine .add (.refl _) (slide_sum _ (fun i _ => slide_sum _ (fun a _ => ?_)))
  rw [add_smul, mul_smul, mul_smul]
  exact slide_tap ..

theorem Body.stage_convex_of_slide (b : Body L X) (R : Rows X)
    (h : ∀ {t} {b₀ b₁ bm : Body L X}, Slide t b₀ b₁ bm → t ∈ Set.Icc 0 1 →
      b₀.Sep → b₁.Sep → bm.Sep → bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord) :
    ConvexOn ℝ Set.univ (fun r => (b.backed R r).ord - r * R.base) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht he
  have hst : s = 1-t := by linarith only [he]
  subst s
  dsimp only [smul_eq_mul]
  refine (sub_le_sub_right (h (b.slide_backed R t x y) ⟨ht,by linarith only [hs]⟩
    (sep_backed ..) (sep_backed ..) (sep_backed ..)) _).trans ?_
  exact le_of_eq (by ring)

theorem Costs.stage_antitone [Costs] [Nonempty X] {b : Body L X} (R : Rows X) (hb : b.Sep) :
    Antitone (fun r => (b.backed R r).ord - r * R.base) :=
  antitone_of_convex_bdd (b.stage_convex_of_slide R Costs.ord_slide)
    (Costs.tendsto_cost R hb).isBoundedUnder_le

end OAI.NumberTheory.Beal.Cone
