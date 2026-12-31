module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Brief
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Beam
public import OAI.NumberTheory.Langlands.ED.Mix.MixKernel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Arithmetic glint calculations (interface)

The kernel inequality interface is `ForkLaw`. We also give glint
transport by beams here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ED ED.Division FundamentalCurve.Forms
open scoped Ac

variable {R S : Arith} {k : Type} [Field k] [Division] [Algebra K0 k]
  {s : k →+* R.k} {t : k →+* S.k} {m : AddMap R S} {r c b : ℝ}

namespace Glint

variable {x : Glint s}

lemma D_rank (x : Glint s) (W) : (x.D W).rank = x.rank := R.rank_iso (x.e W)

lemma Good.pos (hx : x.Good) : 0 < x.rank := hx.brief.pos

lemma Good.deg (hx : x.Good) (W) : (x.D W).deg = x.slope W * x.rank :=
  (div_mul_cancel₀ _ hx.pos.ne').symm

lemma Good.rat_move (hx : x.Good) (U W) (a : x.A) :
    (x.D U).Rat (x.D W) (x.move U W a) :=
  (hx.rat _).seq ((hx.brief.rational a).seq (hx.rat _).inv)

lemma Good.rat_eval (hx : x.Good) {U W} (a : Arrow U W) :
    (x.D U).Rat (x.D W) (x.eval a) := hx.rat_move ..

lemma rank_map (x : Glint s) (h : Beam s t m r c b) :
    (x.map m h.between).rank = r * x.rank := h.bundle_rank _

lemma Good.slope_map (hx : x.Good) (h : Beam s t m r c b) (U) :
    (x.map m h.between).slope U = c * x.slope U + b := by
  rw [slope, x.rank_map h, div_eq_iff (mul_ne_zero h.rp.ne' hx.pos.ne')]
  change (m.bundle (x.D U)).deg = _
  rw [h.bundle_deg, D_rank, hx.deg]
  ring

omit [Division] in
private lemma relGraph {C D : Ac} [Abel C] [Abel D] (F : AF C D) {X Y : C} (f : Mor X Y) :
    F.relMap f.asRel = (F.map f).asRel := by
  rw [AF.relMap, RelA.sb_asRel, AF.sub_graph]
  exact RelA.ofSb_sb (F.map f).asRel

lemma Good.map (hx : x.Good) (h : Beam s t m r c b) :
    (x.map m h.between).Good where
  brief := Signal.Good.map hx.brief h
  rat W := m.rat (hx.rat W)
  rel a := by
    rw [eval_map]
    change m.g.relMap (x.D.rel a) = _
    rw [hx.rel]
    exact relGraph ..

lemma Integral.map {U W} {a : Arrow U W} (ha : x.Integral a) (h : Between s t m) :
    (x.map m h).Integral a := by
  rw [Integral, eval_map]
  exact m.integral_bundle_map _ _ ha

lemma Pass.map {neg} {τ : Mix.Test neg} (hx : x.Pass τ) (h : Between s t m) :
    (x.map m h).Pass τ where
  f a i := (hx.f a i).map h
  g i a := (hx.g i a).map h

variable {T : Arith}

lemma Good.post_seq (hx : x.Good) (m : AddMap R S) (n : AddMap S T) :
    x.D.post (m.seq n) = (x.D.post m).post n := by
  let b := fun W => n.bundle (m.bundle (x.D W))
  let make (i : ∀ W, IsoA (T.η (b W).obj) (b W).gen)
      (relations : ∀ {U W}, Arrow U W → RelA (b U).gen (b W).gen) : RelDiagram Unit T :=
    ⟨fun W => { b W with iso := i W }, @relations⟩
  change make (fun W => ((m.seq n).bundle (x.D W)).iso)
      (fun a => (m.seq n).g.relMap (x.D.rel a)) =
    make (fun W => (b W).iso) (fun a => n.g.relMap (m.g.relMap (x.D.rel a)))
  refine congrArg₂ make (funext fun _ => m.seq_bundle_iso n _) ?_
  funext _ _ a
  rw [hx.rel, relGraph, relGraph, relGraph]
  rfl

variable [Points k] [Points.FramesAPI k]

section
variable [Points.HeightAPI k] [Signal.Prices s] [Signal.Prices t]

lemma Good.cost_map (hx : x.Good) (h : Beam s t m r c b) :
    (x.map m h.between).cost = c * x.cost := hx.brief.q_map h _

lemma Good.slack_map (hx : x.Good) (h : Beam s t m r c b) :
    (x.map m h.between).slack = c * x.slack := by
  unfold slack
  rw [hx.slope_map h, hx.slope_map h, hx.cost_map h]
  ring

end

/-- Numerical mixed calculation envelope, target `center`. -/
def ForkEstimate (rank degree : ℝ) (d : EReal) (center xslack yslack : ℝ) : Prop :=
  0 < rank ∧ d = ↑(rank * degree) ∧
  center - xslack - yslack ≤ degree ∧ degree ≤ center + xslack

structure ForkData {neg} (τ : Mix.Test neg) (x y : Glint s) : Prop where
  rank : τ.rank x.D y.D = x.rank * y.rank
  estimate : ∃ degree, ForkEstimate (x.rank * y.rank) degree (τ.degree x.D y.D)
    (x.slope 0 + y.slope 0 - x.both y.toBrief neg) x.slack y.slack

end Glint

variable [Points k] [Points.FramesAPI k]

/-- Kernel inequality interface. -/
class ForkLaw (s : k →+* R.k) : Prop where
  fork {neg} {τ : Mix.Test neg} {x y : Glint s} (hx : x.Good) (hy : y.Good)
      (px : x.Pass τ) (py : y.Pass τ) : Glint.ForkData τ x y

lemma Glint.Pass.slack_nonneg [ForkLaw s] {neg} {τ : Mix.Test neg} {x : Glint s}
    (px : x.Pass τ) (hx : x.Good) : 0 ≤ x.slack := by
  obtain ⟨_, -, -, h₁, h₂⟩ := (ForkLaw.fork hx hx px px).estimate
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
