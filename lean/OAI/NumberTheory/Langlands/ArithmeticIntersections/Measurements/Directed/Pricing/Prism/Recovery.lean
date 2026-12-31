module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Plain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Plus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Clock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Program
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Battery

@[expose] public section

noncomputable section

/-!
# Deriving curve bounds from stack tests.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

open Curvature ProbabilityTheory Classical
open scoped NNReal

/-- Needed geometric lemmas. -/
structure KitGeom : Prop where
  curve : CurveTheorem
  curved : CurvedTheorem
  star : StarTheorem
  recover : RecoveryTheorem

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H} [TableLaw w] {p : Plain H}
variable {ι : Type} [Finite ι] [Nonempty ι] {s : Shape}
variable (geom : KitGeom) (pr : Projection w p)
include geom pr

namespace Projection

lemma ratCurve (e : s.pos ≃ ι) (d : ι → Letter) {g : RatGate (dims d)}
    (hg : involution g) {x : ι → H} {v} (motion : w.b.Motion w.t e d g x v) :
    RatCurve p g (points x) v := by
  intro h hh _ _ le
  constructor
  · exact sub_nonneg.mpr (pr.baseline x hh.le hg)
  refine geom.curve (small := small w e d x) (l := w.t.u) (n := w.t.n)
    (S := slots w.t) (T := fun k i => titles w.t k i)
    (J := day w.t) ?_ hg (hh.trans_le le)
  exact {
    tendsto := w.t.top
    card_J := .of_forall fun _ => Nat.card_fin _
    card_S := fun _ => .of_forall fun _ => card_slots ..
    card_T := fun _ => .of_forall fun _ => card_titles ..
    mono := small_mono
    add := small_add
    zero := small_zero
    stack := fun _ _ => bin_stack pr e g x hh.le
    tail := fun _ _ _ => tail_small (y := fun _ => powers g) motion
  }

theorem curved (e : s.pos ≃ ι) (d : ι → Letter) {g : RatGate (dims d)}
    (hg : involution g) {x : ι → H} {v} (motion : w.b.Motion w.t e d g x v) :
    Curved p g (points x) v := by
  let i : ι := Classical.arbitrary _
  refine geom.curved pr.law i ?_ ?_ (pr.ratCurve geom e d hg motion)
  · intro h hh
    rw [points, points, pr.vertical, zero_sub, abs_neg, abs_of_pos hh]
  · intro j
    exact ⟨√(w.g.d (x i) (x j)^2+0^2), fun h => (pr.upper ..).trans_eq
      (congrArg (fun y => √(_ + y^2)) (sub_self h))⟩

abbrev bits (ι : Type) : ι → Letter := fun _ => bit

variable {g : Curvature.Gate ι}

omit geom pr [Nonempty ι] in
lemma perm_involution (hg : Function.Involutive g) :
    involution (d := dims (bits ι)) (permMatrix g) := by
  intro y x
  let := Fintype.ofFinite (ι → Bool)
  change (∑ᶠ z : ι → Bool, _) = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_eq_single (g x)]
  · simp [permMatrix,hg x]
  · intro z hz; simp [permMatrix,hz]

omit geom pr [Zero H] [Nonempty ι] in
lemma perm_cost (g : Curvature.Gate ι) (x y : ι → H × ℝ) :
    ratCost (d := dims (bits ι)) p (permMatrix g) x y = cost p g x y := by
  unfold ratCost cost
  congr 1
  symm
  apply Tensor.Price.eval_pad _ (fun a => (a,g a)) (fun _ _ _ => Iff.rfl)
  · simp [permMatrix]
  · rintro ⟨a,b⟩ h
    have hb : b ≠ g a := by rintro rfl; exact h ⟨_,rfl⟩
    simp [permMatrix,hb]

lemma curve_bits (e : s.pos ≃ ι) (hg : Function.Involutive g) {x : ι → H} {v}
    (motion : w.b.Motion w.t e (bits ι) (permMatrix g) x v) :
    Curve p g (points x) v := by
  intro h hh _ le
  have ent : entropy (dims (bits ι)) = Nat.card ι * log 2 := by
    let := Fintype.ofFinite ι
    change (∑ᶠ _ : ι, log (Nat.card Bool)) = _
    rw [finsum_eq_sum_of_fintype]
    simp [Nat.card_eq_fintype_card]
  rw [← perm_cost, ← ent]
  exact (pr.ratCurve geom _ _ (perm_involution hg) motion h hh le).2

end Projection

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# Bit matrices: the swap is the categorical braiding;
the star matrix is the one in the strong-star property.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

open Projection Curvature Classical ProbabilityTheory
open scoped NNReal

abbrev duo := Shape.pair .leaf .leaf

def duoE : duo.pos ≃ Bool where
  toFun := Sum.elim (fun _ => true) (fun _ => false)
  invFun i := if i then .inl () else .inr ()
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

abbrev trio := Shape.pair .leaf duo

def trioE : trio.pos ≃ Option Bool where
  toFun := Sum.elim (fun _ => none) (Sum.elim (fun _ => some false) (fun _ => some true))
  invFun
    | none => .inl ()
    | some false => .inr (.inl ())
    | some true => .inr (.inr ())
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

lemma lifted {ι J : Type} [Finite J] (g : Curvature.Gate ι) (y x : Cells ι J) :
    powers (d := dims (bits ι)) (permMatrix g) y x =
      if y = copies g x then 1 else 0 := by
  let := Fintype.ofFinite J
  rw [powers, Matrix.of_apply, finprod_eq_prod_of_fintype]
  split
  · next h =>
      subst y
      apply Finset.prod_eq_one
      intro j _
      exact ite_eq_left rfl
  · next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      exact ite_eq_right fun e => hj (congrFun e i)

variable {I : Type}

section
variable (t : Timer I) (i : I)

abbrev two (x : (t.bit i).box.Ix × (t.bit i).box.Ix) : Bool → t.Bits i
  | true => (t.bit i).index x.1
  | false => (t.bit i).index x.2

private lemma index_two (x) : (theater t duoE (bits Bool) i).index x = two t i x := by
  funext j; cases j <;> rfl

lemma swap_two (x y) :
    (two t i y = copies swap (two t i x)) ↔ x = y.swap := by
  constructor
  · intro h
    exact Prod.ext ((t.bit i).index.injective (congrFun h false).symm)
      ((t.bit i).index.injective (congrFun h true).symm)
  · rintro rfl
    funext j; cases j <;> rfl

abbrev three (x : t.Bits i × t.Bits i × t.Bits i) : Option Bool → t.Bits i
  | none => x.1
  | some false => x.2.1
  | some true => x.2.2

private lemma index_three (x) :
    (theater t trioE (bits (Option Bool)) i).index x =
      three t i ((t.starBit i).index x) := by
  funext j; rcases j with _|(_|_) <;> rfl

private lemma bit_iff (p q : Prop) (a : Decidable p) (b : Decidable q) (h : p ↔ q) :
    @ite ℚ p a 1 0 = @ite ℚ q b 1 0 := by
  obtain rfl := propext h
  rw [Subsingleton.elim a b]

lemma star_three (x y) :
    powers (d := dims (bits (Option Bool))) (permMatrix starGate) (three t i y) (three t i x) =
      t.starMatrix i y x := by
  rw [lifted, Timer.starMatrix,Matrix.of_apply]
  refine bit_iff _ _ _ _ ⟨fun h => ?_, fun h => ?_⟩
  · exact Prod.ext (congrFun h none) (Prod.ext (congrFun h (some false)) (congrFun h (some true)))
  · subst y; funext j; rcases j with _|(_|_) <;> rfl

variable (C : Ac.{0}) [Tensor C] [QLinear C] {H : Type}

private lemma swap_map (x : Bool → H) :
    showOn t duoE (bits Bool) x C i (powers (permMatrix swap)) =
      (tBraid ((t.bit i).box.obj C) ((t.bit i).box.obj C)).hom := by
  let B := (t.bit i).box
  refine Eq.trans ?_ (Box.mat_of_proj C (B.prod B) (B.prod B) (fun z => (z.2,z.1)) _
    (fun _ => Box.braid_proj ..))
  change Box.mat C (B.prod B) (B.prod B) ((powers _).submatrix
    (theater t duoE (bits Bool) i).index (theater t duoE (bits Bool) i).index) = _
  apply congrArg
  ext a b
  rw [Matrix.submatrix_apply,index_two,index_two,lifted,Matrix.of_apply]
  exact bit_iff _ _ _ _ (swap_two ..)

private lemma star_map (x : Option Bool → H) :
    showOn t trioE (bits (Option Bool)) x C i (powers (permMatrix starGate)) =
      (t.starBit i).mat C (t.starBit i) (t.starMatrix i) := by
  unfold Box.Model.mat
  change Box.mat C _ _ ((powers _).submatrix
    (theater t trioE _ i).index (theater t trioE _ i).index) = _
  apply congrArg
  ext a b
  rw [Matrix.submatrix_apply,index_three,index_three,star_three]
  rfl
end

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable (w : World I C H)

lemma swap_motion (x : Bool → H) :
    w.b.Motion w.t duoE (bits Bool) (permMatrix swap) x
      (2 * log 2 * w.g.d (x true) (x false) ^ 2).toNNReal := by
  let A : Rack I C H := w.t.bitRack (x true)
  let B : Rack I C H := w.t.bitRack (x false)
  have va : w.Valid A := main_valid w.t bit
  have vb : w.Valid B := main_valid w.t bit
  let e := Link.braid vb va
  have s : w.Safe (A.pair B) (B.pair A) (fun _ => aid _) :=
    ⟨va.pair vb, vb.pair va, rfl, temp_id ..⟩
  let f := fun i => showOn w.t duoE (bits Bool) x C i (powers (permMatrix swap))
  have he : (f : Arr (A.pair B).obj (A.pair B).obj) = fun i => aid _ ≫ₐ e.map i :=
    funext fun i => (swap_map ..).trans (Mor.aid_seq _).symm
  change w.b.call (A.pair B) (A.pair B) f = _
  rw [he, e.call_post s]
  funext a
  refine (w.wire.exchange (main_valid w.t bit) (x true) (x false) a).trans ?_
  rw [show (main w.t bit).energy = spend _ _ from rfl, spend_duration]
  have m := main_mass w.t bit w.k (x true)
  exact (congrArg (fun z : ℝ => z^2 * _) m).trans (by rw [one_pow,one_mul])

lemma star_motion (x : Option Bool → H) (h : x none = 0) {v}
    (motion : w.b.StarMotion w.t (x (some false)) (x (some true)) v) :
    w.b.Motion w.t trioE (bits (Option Bool)) (permMatrix starGate) x v := by
  let A (z : H) : Rack I C H := .pair (w.t.bitRack z)
    (.pair (w.t.bitRack (x (some false))) (w.t.bitRack (x (some true))))
  change w.b.call (A (x none)) (A (x none)) _ = _
  let f := fun i => (w.t.starBit i).mat C (w.t.starBit i) (w.t.starMatrix i)
  trans w.b.call (A (x none)) (A (x none)) f
  · exact congrArg _ (funext fun i => star_map ..)
  · exact (congrArg (fun z => w.b.call (A z) (A z) f) h).trans motion

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# Recovery of cone distances and star opposition using ordinary tensor geometry.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

open Curvature Projection Classical
open scoped NNReal RealInnerProductSpace

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H} [TableLaw w] {p : Plain H}
variable (geom : KitGeom) (pr : Projection w p)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Set E} {put : E → H} (cone : Eucone w.g.d S put)

abbrev site (put : E → H) (x : E) (t : ℝ) := (put x,t)

include geom pr cone

namespace Projection

lemma wedge : Wedge p S (site put) where
  zero_mem := cone.zero_mem
  add_mem := cone.add_mem
  smul_mem := cone.smul_mem
  law := pr.law
  vertical x _ := pr.vertical (put x)
  upper x hx y hy t u := by
    apply (pr.upper ..).trans_eq
    unfold Gap.dist site
    dsimp
    rw [cone.distance hx hy]
  exchange x hx := by
    have c := pr.curve_bits geom duoE swap_involutive (swap_motion w (put ∘ x))
    rw [toNNReal_of_nonneg (by positivity)] at c
    rw [← cone.distance (hx _) (hx _)]
    exact c

lemma starCurve (x : Bool → E) {v : ℝ≥0}
    (m : w.b.StarMotion w.t (put (x false)) (put (x true)) v) :
    Curve p starGate (stars (site put) x) v :=
  pr.curve_bits geom trioE starGate_involutive
    (star_motion w (fun i => put (i.elim 0 x)) cone.put_zero m)

variable [FiniteDimensional ℝ E] {x y : E}

lemma cone_width (hx : x ∈ S) (hy : y ∈ S) (u v : ℝ) :
    (market w).score.width {(put x,u),(put y,v)} = √(‖x-y‖ ^ 2 + (u-v) ^ 2) := by
  have h := (geom.recover (pr.wedge geom cone)).exact_gap x hx y hy u v
  rw [Curvature.d, gap, pr.width] at h
  exact h

variable (hx : x ∈ S) (hy : y ∈ S) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
include hx hy nx ny

lemma opposed (star : w.b.Star w.t (put x) (put y)) : x+y = 0 := by
  let z := (cond · y x)
  refine (geom.recover (pr.wedge geom cone)).antipodal z
    (by rintro (_|_); exact hx; exact hy) (by rintro (_|_); exact nx; exact ny) ?_
  obtain ⟨v,hv,m⟩ := star
  have c := pr.starCurve geom cone z (v := v.toNNReal) m
  rw [toNNReal_of_nonneg ((by positivity : 0 ≤ 2 * log 2).trans hv)] at c
  exact fun t ht hw => (c t ht hw).mono hv

lemma rigidity {θ} (h : θ ∈ Set.Icc 0 π) (ip : ⟪x,y⟫ = cos θ)
    {v} (motion : w.b.StarMotion w.t (put x) (put y) v) :
    (v : ℝ) ≤ 2 * log 2 * (1 - (π - θ - sin θ) / (4 * π)) := by
  let z := (cond · y x)
  exact geom.star (pr.wedge geom cone) z (by rintro (_|_); exact hx; exact hy)
    (by rintro (_|_); exact nx; exact ny) θ h ip _ (pr.starCurve geom cone z motion)

end Projection

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
