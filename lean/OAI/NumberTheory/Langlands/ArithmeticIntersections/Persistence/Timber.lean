module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run.Parcel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear
import OAI.NumberTheory.Langlands.RadialEnd
import OAI.NumberTheory.Langlands.Budget
import OAI.NumberTheory.Langlands.ConeLine

/-! # Components without the field tests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Selection Arith Meters PhysSG ProbabilityTheory

variable {B : Base} [HaveSun] [Full B.R] {T : PlaceTower} (P : Portable B T)

/-- Requirements not involving particular coefficient fields plus
normalization for placeholder flags. -/
structure Timber : Prop where
  lines (w : PosReal) : LineReq (P.run w).line (fun L => w.val * Physical.rate L)
  states (w p) : (P.states w p).Valid
  line (w p L t) : ((P.run w).casting p).anchor L t = (P.states w p).rep.line L t
  sample (w p) (i : Physical.samples.Name p) : (P.states w p).Regular ((P.run w).sample i)
  sample_sq (w) {p} (e : (B.prime p).Eval) (i : Physical.samples.Name p) :
    dist ((P.run w).eval e i) 0 ^ 2 = w.val * Physical.samples.sq i
  test (w) {p} (e : (B.prime p).Eval) {L} {x y : (Physical.script T).T p L} {b} :
    Physical.Test T .always x y b →
      dist (((P.run w).castEval e).eval x) (((P.run w).castEval e).eval y) ^ 2 = w.val * b
  line_gate {a b} {L M : Lab finiteKit} (g : GA (slot a L) (slot b M)) (t) :
    B.R.generic.act (P.regs.iso g) ((P.run a).line L t) = (P.run b).line M t
  regular (p) {a b} {L M : Lab finiteKit} (g : GA (slot a L) (slot b M))
      {x : (B.prime p).system (P.row a L)} :
    (P.states a p).Regular x →
    (P.states b p).Regular ((B.prime p).system.act (P.regs.iso g) x)
  line_pair {a b w : PosReal} (h : a + b = w) (L t) :
    Pairs P.regs h L B.R.generic (fun v => (P.run v).line L t)
  sample_pair {a b w : PosReal} (h : a + b = w) {p} (i : Physical.samples.Name p) :
    Pairs P.regs h (Physical.samples.lab i) (B.prime p).system (fun v => (P.run v).sample i)
  -- The following fields can use placeholders for absent readings, at each rate
  shot (w p i t) : (P.states w p).Regular (((P.run w).casting p).shot i t)
  shot_sq (w i) : dist ((P.run w).shot i) 0 ^ 2 = w.val * Physical.shots.mass i
  shotGaussian (w i) : displacement 0 ((P.run w).shot i) =
    gaussianReal 0 (dist ((P.run w).shot i) 0 ^ 2).toNNReal

def Twin {a b w : PosReal} (h : a + b = w) (j : Reading) : Prop :=
  Pairs P.regs h j.lab B.R.generic (fun v => (P.run v).shot j)

namespace Timber
variable {P} (h : Timber P)
include h

lemma coherent (ht : ∀ {a b w : PosReal} (e : a + b = w) j, Twin P e j) :
    P.Coherent :=
  ⟨h.line_gate,h.regular,fun e => ⟨h.line_pair e,ht e,h.sample_pair e⟩⟩

lemma smooth (w) {p} (i : Physical.samples.Name p) :
    (B.prime p).sections.Good ((P.run w).sample i) := by
  obtain ⟨x,hx,eq⟩ := h.sample w p i
  rw [← eq]
  exact (h.states w p).sections x hx

lemma sampleGaussian (w) {p} (e : (B.prime p).Eval) (i : Physical.samples.Name p) :
    displacement 0 ((P.run w).eval e i) =
      gaussianReal 0 (dist ((P.run w).eval e i) 0 ^ 2).toNNReal := by
  obtain ⟨x,hx,eq⟩ := h.sample w p i
  rw [Run.eval, ← eq, (h.states w p).eval _ _ hx,
    ← ((P.states w p).image e).map_zero, (h.states w p).law]
  rw [EN.Print.dist_eq]
  simp [dist_comm]

lemma anchor_dist [EvalRank] (w) {p} (e : (B.prime p).Eval) (L t) :
    dist (EN.anchor ((P.states w p).fiber e) L t) 0 =
      dist ((P.run w).line L t) 0 := by
  let d := P.states w p
  have hd := h.states w p
  have h0 := hd.good.reg_zero L
  have line : (B.prime p).canSun ((P.run w).line L t) = d.rep (EN.warm 0 t) := h.line ..
  have eq := congrArg (fun x => (B.prime p).sections.rep x e) line
  rw [(B.prime p).rep_canSun,hd.eval _ _ (hd.good.reg_warm t h0),
    hd.good.eval_warm _ t h0,hd.good.eval_zero] at eq
  simpa [EN.anchor, LMS.Solar.dist_zero, eq.symm] using
    (((P.states w p).image e).dist_eq (EN.warm (A := L) 0 t) 0).symm

end Timber

lemma Portable.Correct.timber [EvalRank] {P : Portable B T} (h : P.Correct) :
    Timber P := by
  have rd w := Run.ready (h.fired w) (h.correct w) Set.univ_nonempty
  exact ⟨fun w => (h.fired w).lines,h.states,h.line,h.sample,
    fun w => (rd w).sample_sq trivial,
    fun w _ _ _ _ _ _ e => h.correct w trivial _ (.test e) trivial,
    h.coherent.line,h.coherent.regular,
    fun e => (h.coherent.joined e).line,fun e => (h.coherent.joined e).sample,
    h.shot,fun w => (rd w).shot_sq,fun w => (h.fired w).shotGaussian⟩

lemma Portable.Correct.twin {P : Portable B T} (h : P.Correct) {a b w : PosReal}
    (e : a + b = w) (j) : Twin P e j := (h.coherent.joined e).shot j

omit [HaveSun] in
private theorem cost_pos (j : Reading) : 0 < Physical.rate j.lab := by
  let i : j.lab := Classical.ofNonempty
  obtain ⟨v⟩ := inhabitedFinPlace j.F
  obtain ⟨f,-,h⟩ := j.active v
  have : Nontrivial (↥j.lab) :=
    ⟨f i,i,fun e => h i (by rw [e,sub_self]; exact v.asIdeal.zero_mem)⟩
  exact Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := ↥j.lab))

/-- In padding for the shot slots of Timber, can meet all normalization and
regularity requirements, with any nonnegative reserve bill. -/
theorem placeholder (w : PosReal) (j : Reading)
    (F : Regs finiteKit.groupoid B.R)
    {c : ∀ L, ℝ → B.R.generic (F.row L)}
    (lines : LineReq c (fun L => w.val * Physical.rate L))
    (D : ∀ p, Horizon (B.prime p) F)
    (states : ∀ p, (D p).Valid)
    (line : ∀ p L t, (B.prime p).canSun (c L t) = (D p).rep.line L t) :
    ∃ x : B.R.generic (F.row j.lab),
      (∀ p (t : NNReal), (D p).Regular ((B.prime p).canSun (dilate t.val x))) ∧
      dist x 0 ^ 2 = w.val * j.width ∧
      displacement 0 x = gaussianReal 0 (dist x 0 ^ 2).toNNReal ∧
      (∀ H, 0 ≤ H → LevelBudget x H) := by
  let s := √(j.width / Physical.rate j.lab)
  refine ⟨c j.lab s,?_,?_,lines.gaussian ..,?_⟩
  · intro p t
    have eq := (lines.rail.line j.lab).coneLine_eq (lines.rail.zero _)
    rw [← eq, dilate_coneLine _ _ t.prop, eq, line]
    exact ⟨_,(states p).good.reg_warm _ ((states p).good.reg_zero _),rfl⟩
  · have h := lines.rail.line j.lab s 0
    rw [lines.rail.zero, sub_zero] at h
    rw [h,mul_pow,sq_abs,lines.speed]
    have hj := j.width_pos
    have hr := cost_pos j
    rw [show s ^ 2 = _ from Real.sq_sqrt (div_nonneg hj.le hr.le)]
    field_simp
  · intro H hH t
    exact (level_zero (F.dim _) (F.neutral _) (lines.clear _ _) t).trans
      (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hH (gaussianPDFReal_nonneg ..)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
