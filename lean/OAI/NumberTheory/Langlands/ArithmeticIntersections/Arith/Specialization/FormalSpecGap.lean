module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue

/-! # Deep gaps control generic specialization -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open CategoryTheory.Langlands
open scoped Ac
open Filter Topology

variable {R : Arith} {v : R.Place} [v.Central] (s : Specialization v) [s.Good]
variable [GenericSeed.{0}] {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
  {F : AF v.Tors D} (h : F.LocalExact)

abbrev toGen (A B : R.Bundle) (f : Mor A.obj B.obj) :=
  (Langlands.gen D).map (h.fb.map (v.formalMap f))

variable (A B : R.Bundle) (f : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut)

/-- Gap for generic cuts after mapping by f is as desired. -/
def GapAt : Prop :=
  gap ((toGen h A B f).push (s.spGen h A X)) (s.spGen h B Y) = gap ((A.map B f).push X) Y

theorem tendsto_spT_gap :
    Tendsto (fun d =>
       gap (F.sub (((win d).map (v.formalMap f)).push (s.spT A X d))) (F.sub (s.spT B Y d)) / d)
      atTop (𝓝 (gap ((toGen h A B f).push (s.spGen h A X)) (s.spGen h B Y))) := by
  simpa only [genRed_spGen, h.exact.sub_push] using!
    tendsto_gap_push_genRed (h.fb.map (v.formalMap f)) (s.spGen h A X) (s.spGen h B Y)

section
variable (l : R.C → ℝ) (k : ∀ W, len D (F W) = l (v.forget W))
  (iso : ∀ {U V}, IsoA U V → l U = l V)
include k iso h

omit [GenericSeed] [LengthComplete D] in
theorem rk_sub_forget {U : v.Tors} (Z : Sb U) :
    rk (F.sub Z) = l (v.forget.sub Z).obj := by
  have g : v.forget.Exact := v.torsSub.incl_exact
  calc
    _ = len D (F Z.obj) := (len D).rk_monic (h.exact.map_monic Z.incl_monic)
    _ = l (v.forget Z.obj) := k _
    _ = _ := iso ((g.map_monic Z.incl_monic).iso
      (v.forget.sub Z).incl_monic (by rw [Sb.range_incl]; rfl))

theorem tendsto_gap_len :
    Tendsto (fun d =>
      let x := ((v.reduce (-d) 0).map f).push (s.sp (-d) 0 A X)
      let y := s.sp (-d) 0 B Y
      (l x.obj - l (x ⊓ y).obj) / d) atTop
      (𝓝 (gap ((toGen h A B f).push (s.spGen h A X)) (s.spGen h B Y))) := by
  apply (s.tendsto_spT_gap h A B f X Y).congr
  intro d
  have g : v.forget.Exact := v.torsSub.incl_exact
  rw [gap,← h.exact.sub_inf,rk_sub_forget h l k iso,rk_sub_forget h l k iso,
    g.sub_inf,g.sub_push,forget_spT,forget_spT]
  rfl

end

theorem tendsto_gap_eval (e : v.Eval) (k : ∀ W, len D (F W) = e.length W) :
    Tendsto (fun d =>
      e.gap (((v.reduce (-d) 0).map f).push (s.sp (-d) 0 A X)) (s.sp (-d) 0 B Y) / d)
      atTop (𝓝 (gap ((toGen h A B f).push (s.spGen h A X)) (s.spGen h B Y))) :=
  s.tendsto_gap_len h A B f X Y e.len k e.isState.iso

theorem gapAt_eval_iff (e : v.Eval) (k : ∀ W, len D (F W) = e.length W) :
    s.GapAt h A B f X Y ↔ Tendsto (fun d =>
      e.gap (((v.reduce (-d) 0).map f).push (s.sp (-d) 0 A X)) (s.sp (-d) 0 B Y) / d)
      atTop (𝓝 (gap ((A.map B f).push X) Y)) :=
  ⟨fun z => z ▸ s.tendsto_gap_eval h A B f X Y e k,
   tendsto_nhds_unique (s.tendsto_gap_eval h A B f X Y e k)⟩

variable {s h A B f X Y}

theorem GapAt.plus (hg : s.GapAt h A B f X Y) (r : s.SpGenRank h) :
    s.spGen h B ((A.map B f).push X ⊔ Y) =
      (toGen h A B f).push (s.spGen h A X) ⊔ s.spGen h B Y := by
  symm
  apply eq_of_le_of_rk_ge
  · exact sup_le (Mor.sends_iff_push.mp (s.spGen_sends h A X B f _
      (Mor.sends_iff_push.mpr le_sup_left))) (s.spGen_mono h B le_sup_right)
  unfold GapAt at hg
  rw [gap_eq,gap_eq,r, ← r B (_ ⊔ _),sub_left_inj] at hg
  exact hg.ge

theorem GapAt.minus (hg : s.GapAt h A B f X Y) (r : s.SpGenRank h) :
    s.spGen h A (X ⊓ (A.map B f).pull Y) =
      s.spGen h A X ⊓ (toGen h A B f).pull (s.spGen h B Y) := by
  apply eq_of_le_of_rk_ge
  · exact le_inf (s.spGen_mono h A inf_le_left) (s.spGen_sends h A _ B f Y (Mor.sends_iff_pull.mpr inf_le_right))
  unfold GapAt at hg
  rw [Mor.gap_gc, Mor.gap_gc, gap,gap,r, ← r A (_ ⊓ _),sub_right_inj] at hg
  exact hg.le

variable (s h A B f X Y)

omit [v.Central] [GenericSeed] in
theorem gap_sp_total (a b : ℝ) :
    gap (((v.reduce a b).map f).push (s.sp a b A X)) (s.sp a b B Y) / v.weight =
      width a b * gap ((A.map B f).push X) Y - s.excessMap a b A B f X Y := by
  rw [gap_eq, sub_div, gap_eq, s.excessMap_eq, mul_sub]
  erw [← s.len_sp a b B Y,sub_sub_sub_cancel_left]
  rfl

omit [v.Central] [GenericSeed] in
theorem tendsto_gap_total [R.IsDense] [R.Excess] :
    Tendsto (fun d =>
      gap (((v.reduce (-d) 0).map f).push (s.sp (-d) 0 A X)) (s.sp (-d) 0 B Y) / v.weight / d)
      atTop (𝓝 (gap ((A.map B f).push X) Y)) := by
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  obtain ⟨a,k⟩ := excessMap_wide f (K := {(X,Y)}) isCompact_singleton (half_pos he)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (a/v.weight)] with d hd hd'
  have m : width (-d) 0 = d := by simp [width,hd.le]
  specialize k s (-d) 0 (by rw [m,mul_comm]; exact (div_le_iff₀ v.weight_pos).mp hd')
    X Y rfl
  rw [m] at k
  have z := s.excessMap_nonneg (-d) 0 A B f X Y
  rw [Real.dist_eq, gap_sp_total,m,sub_div,mul_div_cancel_left₀ _ hd.ne',sub_right_comm,
    sub_self,zero_sub,abs_neg,abs_of_nonneg (div_nonneg z hd.le)]
  exact lt_of_le_of_lt ((div_le_iff₀' hd).mpr k) (half_lt_self he)

theorem gapAt_scales [R.IsDense] [R.Excess] (k : F.Scales 1) :
    s.GapAt h A B f X Y := by
  have m (U) : len D (F U) = v.len (v.forget U) := k.len_eq _
  refine tendsto_nhds_unique ?_ (s.tendsto_gap_total A B f X Y)
  simp_rw [gap, sub_div (c := v.weight)]
  exact s.tendsto_gap_len h A B f X Y v.len m v.len_iso

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
