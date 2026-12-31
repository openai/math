module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.ScaleSystem
public import OAI.NumberTheory.Langlands.Base.ScaleSector
import OAI.NumberTheory.Langlands.Budget
import OAI.NumberTheory.Langlands.LMS.Resize.ResizeLaws

/-! # Validity after resizing -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
open Arith Selection Meters PhysSG

variable {B : Base} [HaveSun] [EvalSimplex] [Full B.R]
    (c : PosReal) [Full (B.scale c).R] {T : PlaceTower} (P : Portable B T)

local notation "gen" => B.R.genericResize c

omit [HaveSun] [EvalSimplex] in
lemma prior_mul (w : PosReal) (x : ℝ) : c.val^2 * ((prior c w).val * x) = w.val * x := by
  have := c.prop
  change c.val^2 * ((w.val/(c.val*c.val)) * x) = _
  field_simp

omit [HaveSun] [EvalSimplex] in
private lemma gauss {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS C} {r}
    (f : LMS.Resize (0 : S.Section) r T) {A} (x : S A)
    (h : displacement 0 x = ProbabilityTheory.gaussianReal 0 (dist x 0 ^ 2).toNNReal) :
    displacement 0 (f x) = ProbabilityTheory.gaussianReal 0 (dist (f x) 0 ^ 2).toNNReal := by
  rw [← show f (0 : S A) = 0 from f.map_center _,dist_comm]
  exact f.gaussian (by rw [h,dist_comm])

lemma bill (w : PosReal) (i : Reading) (b : ℝ)
    (e : LevelBudget ((P.run (prior c w)).shot i) ((prior c w).val * b)) :
    LevelBudget (((P.rescale c).run w).shot i) (w.val * b) := by
  let : Full (B.R.scale c) := inferInstanceAs (Full (B.scale c).R)
  rw [← prior_mul c]
  exact e.scale c

lemma scaled_twin {a b w : PosReal} (e : a + b = w) (i : Reading)
    (h : Twin P (RateAtlas.addRebase e (c*c)) i) :
    Twin (P.rescale c) e i :=
  (scaled_pair P.regs (gen) e _ _ _).trans (congrArg (fun x => gen x) h)

section
variable {P} (h : Timber P)
include h

lemma scaled_test [EvalRank] (w : PosReal) {p} (e : ((B.scale c).prime p).Eval)
    {L} {x y : (Physical.script T).T p L} {b : ℝ}
    (g : let f := (P.run (prior c w)).castEval ((places B c p).eval.symm e)
         dist (f.eval x) (f.eval y) ^ 2 = (prior c w).val * b) :
    let f := ((P.rescale c).run w).castEval e
    dist (f.eval x) (f.eval y) ^ 2 = w.val * b := by
  dsimp only at g ⊢
  rw [cast_eval c w h, cast_eval c w h]
  erw [LMS.Resize.dist_eq,mul_pow,g]
  exact prior_mul ..

private lemma scaled_lines (w : PosReal) :
    LineReq ((P.rescale c).run w).line (fun L => w.val * Physical.rate L) := by
  let : Full (B.R.scale c) := inferInstanceAs (Full (B.scale c).R)
  have g := h.lines (prior c w)
  let F := P.slotRegs (prior c w)
  let G := (P.rescale c).slotRegs w
  refine ⟨scaled_rail w (gen) g.rail,?_,?_,?_⟩
  · intro L
    change dist (gen _) 0 ^ 2 = _
    erw [(gen).dist_zero, mul_pow,g.speed]
    exact prior_mul ..
  · intro L t
    exact gauss (gen) _ (g.gaussian L t)
  · intro L t
    refine le_antisymm ?_ (rowCost_nonneg _ (G.neutral _) _)
    rw [← EReal.coe_zero]
    apply LevelBudget.cost (G.dim L) (G.neutral L) _ le_rfl
    rw [← mul_zero (c.val^2)]
    exact (level_zero (F.dim L) (F.neutral L) (g.clear L t)).scale c

lemma scaled_timber [EvalRank] : Timber (P.rescale c) where
  lines := scaled_lines c h
  states w p := (h.states (prior c w) p).rescale w (places B c p)
  line w p L t := by
    rw [casting_anchor,h.line]
    rfl
  sample w p i := (Horizon.regular_rescale w (places B c p) _ _).mpr (h.sample _ p i)
  shot w p i t := by
    rw [casting_shot]
    exact (Horizon.regular_rescale w (places B c p) _ _).mpr (h.shot _ p i t)
  sample_sq w {_} e i := by
    rw [eval_sample c w h]
    erw [LMS.Resize.dist_zero, mul_pow, h.sample_sq]
    exact prior_mul ..
  test w {_} e {_ _ _ _} t := scaled_test c h w e (h.test (prior c w) ((places B c _).eval.symm e) t)
  line_gate e t :=
    (scaled_act P.regs (gen) e _).trans (congrArg (fun x => gen x) (h.line_gate _ t))
  regular p {a b X _} _ {x} := by
    let s := places B c p
    let F := P.slotRegs (prior c a)
    obtain ⟨x,rfl⟩ := (s.resize.bijective (F.row X)).2 x
    intro hx
    erw [scaled_act P.regs s.resize]
    exact (Horizon.regular_rescale b s _ _).mpr
      (h.regular p _ ((Horizon.regular_rescale a s _ _).mp hx))
  line_pair {_ _ _} e L t := (scaled_pair P.regs (gen) e L _ _).trans
    (congrArg (fun x => gen x) (h.line_pair (RateAtlas.addRebase e (c*c)) L t))
  sample_pair {_ _ _} e {p} i := (scaled_pair P.regs (places B c p).resize e _ _ _).trans
    (congrArg (fun x => (places B c p).resize x) (h.sample_pair (RateAtlas.addRebase e (c*c)) i))
  shot_sq w i := by
    change dist (gen _) 0 ^ 2 = _
    erw [(gen).dist_zero, mul_pow,h.shot_sq]
    exact prior_mul ..
  shotGaussian w i := gauss (gen) _ (h.shotGaussian _ i)

end

theorem Correct.rescale [B.Regular] [HaveGroupingKit] [EvalRank]
    {P : Portable B T} (h : P.Correct) : (P.rescale c).Correct := by
  have g := scaled_timber c h.timber
  have lev w : ((P.rescale c).run w).Level w :=
    fun i b hb => bill c P w i b (h.level _ i b hb)
  refine ⟨?_,?_,lev,g.coherent (fun e i => scaled_twin c P e i (h.twin _ _)),g.states,
    ?_,g.line,g.sample,g.shot⟩
  · intro w
    let G := (P.rescale c).slotRegs w
    refine ⟨g.lines w,fun _ => g.smooth w,fun _ => g.sampleGaussian w,g.shotGaussian w,?_⟩
    intro i b hb
    refine LevelBudget.cost (G.dim _) (G.neutral _) (lev w i _ hb) ?_
    obtain ⟨k,rfl⟩ := hb
    exact mul_nonneg w.prop.le k.bill_nonneg
  · intro w p hp ω _ _ x y _ req sector
    let s := places B c p
    rw [show (B.scale c).sectors ω = B.sectors (s.eval.symm ω) from
      funext fun F => B.sector_scale c (s.len_back ω) F] at sector
    exact scaled_test c h.timber w ω (h.correct _ hp _ req sector)
  · intro w p K L x hx
    let s := places B c p
    obtain ⟨y,hy,eq⟩ := h.paste (prior c w) p K (fun j => EN.unzoom (x j)) hx
    refine ⟨EN.unzoom.symm y,hy,fun ω => ?_⟩
    rw [B.sector_scale c (s.len_back ω)]
    exact congrArg (EN.unzoom (c := c)).symm (eq (s.eval.symm ω))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
