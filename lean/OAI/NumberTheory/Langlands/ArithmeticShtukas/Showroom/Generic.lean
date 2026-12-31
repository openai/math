module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame
public import OAI.NumberTheory.Langlands.Low.Generic
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.CategoryTheory.Langlands.SaturatedDown
import OAI.CategoryTheory.Langlands.ReductionTensor

/-! # Specialize generic cuts along a frame -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Filter Topology Low

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
  {B D : Cloud} [B.Central] [D.Central] {I : Type}

abbrev Stage.Gen (R : Stage B) (X : B.N) := Sb (gen R.C (R.F X))

abbrev GenRaw {N : Ac.{0}} [Tensor N] (R : Stage B) (f : I → TFun N B.N)
    (X : N) := ∀ i, R.Gen (f i X)

namespace Frame

open CategoryTheory.Langlands

variable {S : Stage D} {R : Stage B} {U : UFrame I} {f : I → TFun D.N B.N}
  (G : Frame S R U f) {X Y : D.N} (p q : GenRaw R f X)

def genStitch : S.Gen X :=
  (genRedIso (S.F X)).symm ⟨fun d => G.stitch (fun i => genRed d (p i)), by
    constructor <;> intro a b h
    · rw [← G.up_pull]
      exact congrArg G.stitch (funext fun i => genRed_up (p i) h)
    · rw [← G.down_push]
      exact congrArg G.stitch (funext fun i => genRed_down (p i) h)⟩

lemma genRed_genStitch (d) :
    genRed d (G.genStitch p) = G.stitch (fun i => genRed d (p i)) := by
  rw [genStitch, ← genRedIso_apply, OrderIso.apply_symm_apply]


lemma eq_genStitch {q : S.Gen X}
    (h : ∀ d : ℝ, 0 < d → genRed d q = G.stitch (fun i => genRed d (p i))) :
    q = G.genStitch p := by
  apply (genRedIso (S.F X)).injective
  refine Subtype.ext (funext fun d => ?_)
  obtain hd|hd := lt_or_ge 0 d
  · rw [genRedIso_apply,genRedIso_apply,G.genRed_genStitch,h d hd]
  · exact sb_win_nonpos hd ..

lemma genStitch_top (X) : G.genStitch (⊤ : GenRaw R f X) = ⊤ := by
  symm; apply G.eq_genStitch
  intro d _
  simp only [Pi.top_apply, genRed_top]
  exact (G.top d X).symm

lemma genStitch_bot (X) : G.genStitch (⊥ : GenRaw R f X) = ⊥ := by
  symm; apply G.eq_genStitch
  intro d _
  simp only [Pi.bot_apply, genRed_bot]
  exact (G.bot d X).symm

lemma tendsto_rank_genStitch : Tendsto (fun i => rk (p i)) U.f (𝓝 (rk (G.genStitch p))) := by
  have h : Tendsto (fun i => rk (genRed 1 (p i))) U.f (𝓝 (rk (genRed 1 (G.genStitch p)))) := by
    rw [G.genRed_genStitch]
    exact G.length _
  simpa only [rk_genRed,max_eq_left (by norm_num : (0:ℝ) ≤ 1), one_mul] using h

lemma eventually_gap_push_genStitch (q : GenRaw R f Y) (g : Mor X Y)
    {a : ℝ} (h : a < gap (((gen S.C).map (S.F.map g)).push (G.genStitch p)) (G.genStitch q)) :
    ∀ᶠ i in U.f, a < gap (((gen R.C).map (R.F.map ((f i).map g))).push (p i)) (q i) := by
  obtain ⟨d,hd,t⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_gap_push_genRed ..).eventually (lt_mem_nhds h))).exists
  have h₁ : d * a < gap (((eval S.F d).map g).push (genRed d (G.genStitch p))) (genRed d (G.genStitch q)) :=
    (mul_comm ..).trans_lt ((lt_div_iff₀ hd).mp t)
  rw [G.genRed_genStitch,G.genRed_genStitch,← G.push] at h₁
  filter_upwards [(G.gap_lim ..).eventually (lt_mem_nhds h₁)] with i hi
  have h₂ := gap_push_genRed_le (R.F.map ((f i).map g)) (p i) (q i) d
  rw [max_eq_left hd.le] at h₂
  exact (mul_lt_mul_iff_right₀ hd).mp (lt_of_lt_of_le hi h₂)


lemma eventually_gap_genStitch
    {a : ℝ} (h : a < gap (G.genStitch p) (G.genStitch q)) :
    ∀ᶠ i in U.f, a < gap (p i) (q i) := by
  simpa using G.eventually_gap_push_genStitch p q (aid X) (a := a) (by simpa using h)

lemma inc_genStitch {p : GenRaw R f X} {q : GenRaw R f Y} (g : Mor X Y)
    (h : ∀ᶠ i in U.f, ((gen R.C).map (R.F.map ((f i).map g))).push (p i) ≤ q i) :
    ((gen S.C).map (S.F.map g)).push (G.genStitch p) ≤ G.genStitch q := by
  refine gap_eq_zero.mp (le_antisymm (not_lt.mp fun a => ?_) (gap_nonneg ..))
  obtain ⟨i,hi,e⟩ := ((G.eventually_gap_push_genStitch p q g a).and h).exists
  exact hi.ne' (gap_eq_zero.mpr e)

lemma mono_genStitch {p q : GenRaw R f X} (h : ∀ᶠ i in U.f, p i ≤ q i) :
    G.genStitch p ≤ G.genStitch q := by
  simpa using G.inc_genStitch (p := p) (q := q) (aid X) (by simpa using h)

lemma genStitch_tensor (q : GenRaw R f Y) :
    G.genStitch (fun i => ((gen R.C).map (R.F.map ((f i).mul X Y).hom)).push
      (((gen R.C).map (R.F.mul _ _).hom).push ((p i).tensor (q i)))) =
      ((gen S.C).map (S.F.mul X Y).hom).push ((G.genStitch p).tensor (G.genStitch q)) := by
  symm; apply G.eq_genStitch; intro d hd

  rw [genRed_push (S.F.mul X Y).hom_isIso.strictMono,genRed_tensor,
    G.genRed_genStitch,G.genRed_genStitch]
  refine (G.rectangle hd _ _).symm.trans (congrArg G.stitch (funext fun i => ?_))
  rw [genRed_push (R.F.map_isIso ((f i).mul X Y).hom_isIso).strictMono,
    genRed_push (R.F.mul _ _).hom_isIso.strictMono, genRed_tensor]
  rfl

lemma genStitch_cyl (Y) :
    G.genStitch (fun i => ((gen R.C).map (R.F.map ((f i).mul X Y).hom)).push
      ((genPort R.F).cyl (f i Y) (p i))) =
      (genPort S.F).cyl Y (G.genStitch p) := by
  simp only [genPort_cyl]
  rw [← G.genStitch_top Y]
  exact G.genStitch_tensor p ⊤

end Frame
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
