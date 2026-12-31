module

public import OAI.NumberTheory.Langlands.Air
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TensorSignal

/-!
# Dancing pairs

Joint coefficient ring and frames, mixed row costs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Brief

open ED Mix Division FundamentalCurve Forms _root_.CategoryTheory
open scoped Ac

variable {R : Arith} {k : Type} [Field k] [Division] [Algebra K0 k]
  {s : k →+* R.k} (x y : Brief s)

abbrev stage := (x.act.tensor y.act).air

abbrev duet := (x.act.tensor y.act).openAir

abbrev sndL : x.A ⟶ x.stage y := Meter.left _ _ ≫ (x.act.tensor y.act).inc

abbrev sndR : y.A ⟶ x.stage y := Meter.right _ _ ≫ (x.act.tensor y.act).inc

abbrev xFrame := x.frame.map (x.sndL y).hom

abbrev yFrame := y.frame.map (x.sndR y).hom

def Dance (p : Framed k Two (x.stage y)) : Prop :=
  p.Splits (x.xFrame y) (x.yFrame y)

lemma duet_left (a : x.A) :
    (x.duet y).hom (x.sndL y a) = (x.act.hom a ▷ₐ y.act.carrier.gen) :=
  ((x.act.tensor y.act).hom_inc _).trans (x.act.hom_tensor_left ..)

lemma duet_right (a : y.A) :
    (x.duet y).hom (x.sndR y a) = (x.act.carrier.gen ◁ₐ y.act.hom a) :=
  ((x.act.tensor y.act).hom_inc _).trans (x.act.hom_tensor_right ..)

variable [Signal.Prices s]

variable {x y} (hx : x.Good) (hy : y.Good)
include hx hy

lemma duet_good : (x.duet y).Good := (hx.tensor hy).openAir

lemma duet_wide : Edifice.Wide k (x.stage y) := (hx.tensor hy).air_wide

lemma dance [Framed.FlatProductLaw] : ∃ p, x.Dance y p :=
  Framed.FlatProductLaw.exists_splits (hx.tensor hy).air_many _ _

omit hx hy

variable [Points k] [Points.FramesAPI k]

omit [Signal.Prices s] in
lemma phi_duet {p} (hp : x.Dance y p) (a b) :
    p.phi (Sum.elim a b) =
      Phi.map (x.act.tensor y.act).inc
        (Phi.map (Meter.left _ _) (x.frame.phi a) + Phi.map (Meter.right _ _) (y.frame.phi b)) := by
  rw [Framed.Splits.phi hp, xFrame, yFrame, Framed.phi_map, Framed.phi_map,
    map_add, ← Phi.map_comp, ← Phi.map_comp]
  rfl

variable [Points.HeightAPI k]

include hx hy

lemma q_duet_L (a) : (x.duet y).q ((x.xFrame y).phi a) = x.act.q (x.frame.phi a) := by
  rw [xFrame, Framed.phi_map]
  change (x.duet y).q (Phi.map (Meter.left _ _ ≫ _) _) = _
  rw [Phi.map_comp]
  exact ((hx.tensor hy).q_inc _).trans (hx.q_tensor_left hy _)

lemma q_duet_R (a) : (x.duet y).q ((x.yFrame y).phi a) = y.act.q (y.frame.phi a) := by
  rw [yFrame, Framed.phi_map]
  change (x.duet y).q (Phi.map (Meter.right _ _ ≫ _) _) = _
  rw [Phi.map_comp]
  exact ((hx.tensor hy).q_inc _).trans (hx.q_tensor_right hy _)

lemma q_duet {p} (hp : x.Dance y p) (a b) :
    (x.duet y).q (p.phi (Sum.elim a b)) =
      x.act.q (x.frame.phi a) + y.act.q (y.frame.phi b) +
        2 * x.act.cross y.act (x.frame.phi a) (y.frame.phi b) := by
  rw [phi_duet hp, duet, (hx.tensor hy).q_inc, RatPSD.add,
    hx.q_tensor_left hy, hx.q_tensor_right hy]
  rfl

omit hx hy [Signal.Prices s] [Points.HeightAPI k] [Division] [Algebra K0 k] [Points k]
    [Points.FramesAPI k] in
private lemma sq_neg {E : Type} [AddCommGroup E] [Module ℚ E] (q : RatPSD E) (v : E) :
    q (-v) = q v := by simpa using q.smul (-1) v

lemma q_signed {p} (hp : x.Dance y p) (neg) :
    2 * (x.duet y).q (p.phi (signed neg)) = x.both y neg := by
  rw [signed, q_duet hx hy hp, both]
  cases neg
  · rfl
  · simp only [↓reduceIte, map_neg, sq_neg, Signal.cross, cost, pt, cross, mul_neg, neg_mul]

omit hx hy


omit [Signal.Prices s] [Points.HeightAPI k] in
lemma q_aux (x : Brief s) : x.act.q (x.frame.phi auxRow) = 2 * x.cost := by
  have e : auxRow = 1 + GaussRat.I • (1 : Unit → GaussRat) := by funext; simp [auxRow]
  have h (p) : x.act.q (Phi.i p) = x.act.q p := Reading.q_i ..
  rw [e, map_add, Framed.phi_I]
  let p := x.frame.phi 1
  change x.act.q (p + Phi.i p) = 2 * x.act.q p
  have he := h (p + Phi.i p)
  rw [map_add, Phi.i_i, add_comm _ (-p), RatPSD.add, RatPSD.add, sq_neg,
    map_neg, LinearMap.neg_apply] at he
  rw [RatPSD.add]
  linarith only [he, h p]

variable [RateLaw s]
include hx hy

lemma pair_signed {p} (hp : x.Dance y p) (neg) (W) :
    (duet_good hx hy).dais.Pair (p.nib W (signed neg)) (x.both y neg) := by
  rw [← q_signed hx hy hp]
  exact (hx.tensor hy).rate ..

lemma pair_L (W) :
    (duet_good hx hy).dais.Pair ((x.xFrame y).nib W auxRow) (4*x.cost) := by
  rw [show 4*x.cost = 2*(2*x.cost) by ring, ← q_aux, ← q_duet_L hx hy]
  exact (hx.tensor hy).rate ..

lemma pair_R (W) :
    (duet_good hx hy).dais.Pair ((x.yFrame y).nib W auxRow) (4*y.cost) := by
  rw [show 4*y.cost = 2*(2*y.cost) by ring, ← q_aux, ← q_duet_R hx hy]
  exact (hx.tensor hy).rate ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Brief

namespace OAI.NumberTheory.Langlands.ED.Mix.Test

open Division ArithmeticIntersections Arith FundamentalCurve Edifice

variable {k : Type} [Field k] [Division] [Algebra K0 k]

private def additive {d A : Type} [Fintype d] [CommRing A] [Algebra k A]
    (p : Framed k d A) {U W : Width d} : Arrow U W →+ A where
  toFun := p.eval
  map_add' := p.eval_add
  map_zero' := by
    apply add_right_cancel (b := p.eval (0 : Arrow U W))
    rw [← p.eval_add, add_zero, zero_add]

variable {R : Arith} {s : k →+* R.k}
  {neg} (t : Mix.Test neg) (x y : Brief s)

def fc (a : t.N) (i : Bool) : x.stage y := (x.xFrame y).eval (t.f a i)
def gc (j : Bool) (a : t.N) : x.stage y := (x.yFrame y).eval (t.g j a)

lemma rows_fc (i j) :
    ∃ a, ∀ i', t.fc x y a i' = if i = i' then (x.xFrame y).nib 0 auxRow j else 0 := by
  obtain ⟨a,h⟩ := t.rows i j
  refine ⟨a, fun i' => ?_⟩
  rw [fc, h]
  split
  · cases j <;> rfl
  · exact map_zero (additive (U := 0) (W := four) (x.xFrame y))

variable {x y}

private lemma castEval (p : Framed k Two (x.stage y)) {U V W : Width Two} (h : V = W)
    (a : Arrow U V) : p.eval (castArrow rfl h a) = p.eval a := by subst h; rfl

lemma factor_cost {p} (hp : x.Dance y p) (j i) :
    ∑ a, t.fc x y a i * t.gc x y j a =
      tilt (p.nib base (signed neg)) i * p.nib (mixed neg) (signed (!neg)) j := by
  have eq : p.eval (matrix neg j i) = ∑ a, t.fc x y a i * t.gc x y j a := by
    change additive p _ = _
    rw [← t.factor, map_sum]
    exact Finset.sum_congr rfl fun _ _ => hp _ _
  rw [← eq, matrix, p.eval_comp]
  congr 1
  · cases i
    · exact map_neg (additive p) _
    · rfl
  · cases j <;> exact castEval p (mixed_flip neg) _

end OAI.NumberTheory.Langlands.ED.Mix.Test
