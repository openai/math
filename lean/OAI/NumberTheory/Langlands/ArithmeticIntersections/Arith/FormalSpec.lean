module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalLat
public import OAI.NumberTheory.Langlands.AF.LocalExact.LocalExactFG
public import OAI.CategoryTheory.Langlands.GenRedGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.CategoryTheory.Langlands.SaturatedDown

/-!
# Specialization into local generic cuts

All cuts specialize to saturated subbundles. Also do this after applying
a local-exact passage. This does not require a global-to-local functor on
generic categories; that theorem uses the density hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

theorem Place.tailDrop_slide {R : Arith} (v : R.Place)
    {d e : ℝ} (h : d ≤ e) (X : R.C) :
    v.tailDrop h X = v.slide (-e) 0 (-d) 0 X := by
  apply (v.cutTail_epic e X).cancel.mp
  rw [v.cut_tailDrop,Place.cutTail,Place.cutTail,Mor.seq_assoc,
    v.proj_slide_suffix (neg_le_neg h)]

namespace Specialization

open CategoryTheory.Langlands

variable {R : Arith} {v : R.Place} [v.Central] (s : Specialization v) [s.Good]

section
variable (A : R.Bundle) (X : A.Cut)

omit [s.Good] in
/-- Local version of window specialization. -/
def spT (d : ℝ) : Sb (win d (v.formal A)) :=
  (v.formalWinSb A d).symm (s.sp (-d) 0 A X)

omit [s.Good] in
theorem forget_spT (d : ℝ) : v.forget.sub (s.spT A X d) = s.sp (-d) 0 A X := by
  rw [v.forget_sub]
  exact (v.formalWinSb A d).apply_symm_apply _

theorem sb_spT (d : ℝ) : (len v.Tors).sb (s.spT A X d) = max d 0 * rk X := by
  change v.len (v.forget _) = _
  rw [spT,Place.len,R.deg_iso (v.formalWinSbIso A d _), ← Place.len,s.len_sp,Sb.rk_eq]
  simp only [width,zero_sub,neg_neg]; rfl

theorem down_spT {d e : ℝ} (h : d ≤ e) :
    (down (v.formal A) h).push (s.spT A X e) = s.spT A X d := by
  rcases le_total d 0 with k|k
  · exact sb_win_nonpos k ..
  apply v.forgetSb.injective
  rw [← v.forget_sub, ← v.forget_sub]
  rw [(show v.forget.Exact from v.torsSub.incl_exact).sub_push,forget_spT,forget_spT]
  change (v.tailDrop h A.obj).push _ = _
  rw [v.tailDrop_slide]
  exact s.slide_suffix_push_sp (neg_le_neg h) (neg_nonpos.mpr k) _ _

theorem saturated_spT : Saturated (s.spT A X) :=
  saturated_of_down (len_faithful _) _ (s.down_spT A X) (s.sb_spT A X)

theorem spT_mono (d : ℝ) {X Y : A.Cut} (e : X ≤ Y) : s.spT A X d ≤ s.spT A Y d :=
  (v.formalWinSb A d).symm.monotone (s.sp_mono _ _ A e)

theorem spT_sends (B : R.Bundle) (u : Mor A.obj B.obj)
    (Y : B.Cut) (hu : (A.map B u).Sends X Y) (d : ℝ) :
    ((win d).map (v.formalMap u)).Sends (s.spT A X d) (s.spT B Y d) :=
  Mor.sends_iff_push.mpr (s.push_sp_le _ _ A B u (Mor.sends_iff_push.mp hu))

end

variable [GenericSeed.{0}] {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
  {F : AF v.Tors D} (h : F.LocalExact)

variable (A : R.Bundle) (X : A.Cut)

/-- Cut in local generic fiber after passage. -/
def spGen : Sb (Langlands.gen D (h.fb (v.formal A))) :=
  ((Langlands.gen D).map (h.fb.map (s.saturated_spT A X).incl)).range

theorem genRed_spGen (d : ℝ) :
    genRed d (s.spGen h A X) = F.sub (s.spT A X d) := by
  rw [spGen, genRed_range (h.strictMono (s.saturated_spT A X).short.mono)]
  exact (h.exact.sub_range (s.spT A X d).incl).symm.trans
    (congrArg F.sub (s.spT A X d).range_incl)

theorem spGen_mono : Monotone (s.spGen h A) := by
  intro X Y e
  rw [← genRed_le_iff]
  intro d
  rw [genRed_spGen,genRed_spGen]
  exact F.sub_mono (s.spT_mono A d e)

@[simp] theorem spGen_top : s.spGen h A ⊤ = ⊤ := by
  apply (genRedIso _).injective
  apply Subtype.ext
  funext d
  simp only [genRedIso_apply,genRed_spGen,genRed_top,spT,sp_top,map_top,AF.sub_top]

@[simp] theorem spGen_bot : s.spGen h A ⊥ = ⊥ := by
  apply (genRedIso _).injective
  apply Subtype.ext
  funext d
  simp only [genRedIso_apply,genRed_spGen,genRed_bot,spT,sp_bot,map_bot,AF.sub_bot]

theorem spGen_sends (B : R.Bundle) (u : Mor A.obj B.obj)
    (Y : B.Cut) (hu : (A.map B u).Sends X Y) :
    ((Langlands.gen D).map (h.fb.map (v.formalMap u))).Sends (s.spGen h A X) (s.spGen h B Y) := by
  rw [gen_sends_iff]
  intro d
  rw [genRed_spGen,genRed_spGen]
  exact F.map_sends (s.spT_sends A X B u Y hu d)

/-- Rank preservation after passage. -/
def SpGenRank : Prop := ∀ (A : R.Bundle) (X : A.Cut), rk (s.spGen h A X) = rk X

def spGenMono (r : s.SpGenRank h) :
    RankMono A.Cut (Sb (Langlands.gen D (h.fb (v.formal A)))) where
  toFun := s.spGen h A
  monotone := s.spGen_mono h A
  map_top := s.spGen_top h A
  map_bot := s.spGen_bot h A
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply X := (r A X).trans (one_mul _).symm

@[simp] theorem spGenMono_apply (r : s.SpGenRank h) :
    s.spGenMono h A r X = s.spGen h A X := rfl

@[simp] theorem spGenMono_scale (r : s.SpGenRank h) :
    (s.spGenMono h A r).scale = 1 := rfl

theorem rk_spGen :
    rk (s.spGen h A X) = len D (F (s.spT A X 1).obj) := by
  have m := rk_genRed 1 (s.spGen h A X)
  rw [genRed_spGen,max_eq_left zero_le_one,one_mul,Sb.rk_eq] at m
  rw [← m]
  exact (len D).rk_monic (h.exact.map_monic (s.spT A X 1).incl_monic)

theorem spGenRank_scales (k : F.Scales 1) : s.SpGenRank h := by
  intro A X
  rw [rk_spGen,k.len_eq, ← Length.sb,s.sb_spT]
  simp

omit [GenericSeed] in
theorem sb_spT_eval [EvalRank] (e : v.Eval) (d : ℝ) :
    e.length.sb (s.spT A X d) = max d 0 * rk X := by
  change e.len (v.forget (s.spT A X d).obj) = _
  rw [spT,e.isState.iso (v.formalWinSbIso A d _),e.len_sp,Sb.rk_eq]
  simp only [width,zero_sub,neg_neg]; rfl

theorem spGenRank_eval [EvalRank] (e : v.Eval) (k : ∀ Y, len D (F Y) = e.length Y) :
    s.SpGenRank h := by
  intro A X
  rw [rk_spGen,k, ← Length.sb,s.sb_spT_eval]
  simp

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
