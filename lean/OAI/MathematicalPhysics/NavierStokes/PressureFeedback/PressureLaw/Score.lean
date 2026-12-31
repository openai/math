module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Families
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PlaneKinematics
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.MixedJetsWithExtraDerivative
import OAI.LinearAlgebra.CrossProduct.Adjugate

/-!
# Column operations on fields

`Performs.op` for each column operator from Fields packages its
basic properties, parameterized by a scene (its coefficients). E.g.:

* `Performs.passive`. Scene `id`, the lantern itself.
* `Performs.reduce`. Scene `g.scene` = pair of lantern and A.
* `Performs.cmd`. Scene `basicScene (L,u)` = lantern and label direction.
* `Performs.extend`, `Performs.cmdTF`. Scene `planeScene (L,u)` additionally
  includes the screen and both length factors.

The following are all immediate on a suitable board and with a regular scene:

* `.natural` linearity, regularity, support (`Natural` has many methods)
* `.eq_column` if scenes also agree on a column (even without regularity)
* `.store_var` families (even with varying scenes)
* `.tab` estimates. If coefficients cost P ≥ 1 and input costs A,
  result costs `P^n * A` (n specific to the operator).
* `.bill` family estimates
* `.pair` estimates with differences
* `.extra` estimate also pricing one extra spatial derivative

Under the hood: a logical-relations style argument. We exploit the
linearity in payload and polynomial in scene structure across
many proofs, via abstract closure properties in `Staff`.
-/

open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Bookkeeping for the column operators: scores

The reductions in Fields are polynomial expressions,
linear in a source ("payload"), using pointwise operations and
time integration. Some coefficients, e.g. frames and length
factors, are nonlinear quantities taken as inputs to this algebra.

To keep the proofs small we certify the expressions once and
then specialize. We give the closure rules of a predicate that
such expressions will automatically satisfy. We will interpret
them in several ways to keep track of regularity, support, linearity,
behavior under totals, quantitative estimates, comparisons.

There is no syntax for the expressions. The predicate works on
indexed families so that, e.g., the prices attached to one expression
can encode the smallness of differences between two geometries.

Two gradings: role (coefficient or payload-linear) and upper bound
on degree in coefficients (for prices).
-/

inductive Role
  | coef
  | load

open Role

/-- An additive predicate on families with values in E. -/
structure Line (I X E : Type) [NormedAddCommGroup E] where
  has : Role → ℕ → (I → X → E) → Prop
  raise : ∀ {k m f}, has k m f → ∀ n, has k (m + n) f
  add : ∀ {k m f g}, has k m f → has k m g → has k m (fun i x => f i x + g i x)
  neg : ∀ {k m f}, has k m f → has k m (fun i x => -f i x)

/-- Rules for the pointwise operations. -/
structure Staff (I X : Type) where
  line :
    ∀ {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
      [NormedSpace 𝓡 E] [ModelVectorSpace E E₀],
    Line I X E
  number {c : 𝓡} : ‖c‖ ≤ 1 → line.has coef 0 (fun _ _ => c)
  times {k m n} {f g : I → X → 𝓡} :
    line.has k m f → line.has coef n g → line.has k (m + n) (fun i x => f i x * g i x)
  split
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
      [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F]
      [NormedSpace 𝓡 F] [ModelVectorSpace F F₀]
    {k m} {f : I → X → E × F} :
    line.has k m f → line.has k m (fun i x => (f i x).1) ∧ line.has k m (fun i x => (f i x).2)
  triple_iff
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
      [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {k m} {f : I → X → Fin 3 → E} :
    line.has k m f ↔ ∀ j, line.has k m (fun i x => f i x j)

/- Optional cache of instances in the Staff judgments. -/
namespace Quick
scoped instance (priority := high) : ModelVectorSpace 𝓡 _ := inferInstance
scoped instance (priority := high) : ModelVectorSpace AsymptoticVector3 _ := inferInstance
scoped instance (priority := high) : ModelVectorSpace AsymptoticMatrix3 _ := inferInstance
scoped instance (priority := high) : ModelVectorSpace Event _ := inferInstance
scoped instance (priority := high) : ModelVectorSpace Lamp _ := inferInstance
scoped instance (priority := high) : ModelVectorSpace (Lamp × AsymptoticMatrix3) _ := inferInstance
end Quick

open scoped Quick

section

variable
  {C : Type} {C₀ : ℕ → Type} [Model C C₀] [NormedAddCommGroup C]
    [NormedSpace 𝓡 C] [ModelVectorSpace C C₀]
  {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
  {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F]
    [NormedSpace 𝓡 F] [ModelVectorSpace F F₀]

section
variable {I X : Type}

/-- Family judgment. -/
abbrev Staff.Has (s : Staff I X) (k : Role) (m : ℕ) (f : I → X → E) : Prop :=
  s.line.has k m f

/-- Additional closure of the payload role under time integration with the selected anchors. -/
def Staff.Pumps (s : Staff I Event) (a : I → 𝓡) : Prop :=
  ∀ {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {m} {f : I → FieldOn E},
    s.Has load m f → s.Has load m (fun i => integrate (a i) (f i))

/-- An operator satisfying all such rules. `scene` supplies its
coefficient inputs from its parameters Z. -/
def Performs {Z : Type} (scene : Z → FieldOn C)
    (T : Z → 𝓡 → FieldOn E → FieldOn F) (d : ℕ) : Prop :=
  ∀ {I : Type} {s : Staff I Event} {a : I → 𝓡} {z : I → Z}
    {f : I → FieldOn E} {m},
    s.Pumps a → s.Has coef 1 (fun i => scene (z i)) →
    s.Has load m f → s.Has load (m + d) (fun i => T (z i) (a i) (f i))

namespace Staff

/-- Right- or left-weight product. -/
inductive Mix : Role → ℕ → Role → ℕ → Role → ℕ → Prop
  | r {k m n} : Mix k m coef n k (m + n)
  | l {k m n} : Mix coef n k m k (m + n)

namespace Has

variable {s : Staff I X} {k l r : Role} {m n d : ℕ}
variable {f g : I → X → E}

theorem up (h : s.Has k m f) (n : ℕ) : s.Has k (m + n) f :=
  s.line.raise h n

theorem add (h : s.Has k m f) (j : s.Has k m g) : s.Has k m (fun i x => f i x + g i x) :=
  s.line.add h j

theorem neg (h : s.Has k m f) : s.Has k m (fun i x => -f i x) :=
  s.line.neg h

theorem sub (h : s.Has k m f) (j : s.Has k m g) : s.Has k m (fun i x => f i x - g i x) := by
  simp only [sub_eq_add_neg]
  exact h.add j.neg

theorem fst {f : I → X → E × F} (h : s.Has k m f) :
    s.Has k m (fun i x => (f i x).1) :=
  (s.split h).1

theorem snd {f : I → X → E × F} (h : s.Has k m f) :
    s.Has k m (fun i x => (f i x).2) :=
  (s.split h).2

theorem mul {f g : I → X → 𝓡} (h : s.Has k m f) (j : s.Has l n g)
    (w : Mix k m l n r d) : s.Has r d (fun i x => f i x * g i x) := by
  cases w
  · exact s.times h j
  · simp only [mul_comm (f _ _)]
    exact s.times j h

theorem vec {f : I → X → AsymptoticVector3}
    (h : ∀ a, s.Has k m (fun i x => f i x a)) :
    s.Has k m f :=
  s.triple_iff.mpr h

theorem app {f : I → X → AsymptoticVector3} (h : s.Has k m f) (a : Fin 3) :
    s.Has k m (fun i x => f i x a) :=
  s.triple_iff.mp h a

theorem mat {f : I → X → AsymptoticMatrix3}
    (h : ∀ a b, s.Has k m (fun i x => f i x a b)) :
    s.Has k m f :=
  s.triple_iff.mpr (fun a => s.triple_iff.mpr (h a))

theorem row {f : I → X → AsymptoticMatrix3} (h : s.Has k m f) (a : Fin 3) :
    s.Has k m (fun i x => f i x a) :=
  s.triple_iff.mp h a

theorem entry {f : I → X → AsymptoticMatrix3} (h : s.Has k m f) (a b : Fin 3) :
    s.Has k m (fun i x => f i x a b) :=
  (h.row a).app b

theorem sum3 {f : I → X → Fin 3 → 𝓡}
    (h : ∀ a, s.Has k m (fun i x => f i x a)) :
    s.Has k m (fun i x => ∑ a, f i x a) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

variable {p : I → X → 𝓡} {v w : I → X → AsymptoticVector3} {A B : I → X → AsymptoticMatrix3}

theorem one : s.Has coef 0 (fun _ _ => (1 : AsymptoticMatrix3)) := by
  refine mat (fun a b => s.number ?_)
  rw [Matrix.one_apply]
  split <;> simp

theorem smulVec (h : s.Has k m p) (j : s.Has l n v)
    (e : Mix k m l n r d) : s.Has r d (fun i x => p i x • v i x) :=
  vec (fun a => h.mul (j.app a) e)

theorem smul (h : s.Has k m p) (j : s.Has l n A)
    (e : Mix k m l n r d) : s.Has r d (fun i x => p i x • A i x) :=
  mat (fun a b => h.mul (j.entry a b) e)

theorem transpose (h : s.Has k m A) : s.Has k m (fun i x => (A i x)ᵀ) :=
  mat (fun a b => h.entry b a)

theorem trace (h : s.Has k m A) : s.Has k m (fun i x => (A i x).trace) :=
  sum3 (fun a => h.entry a a)

theorem dot (h : s.Has k m v) (j : s.Has l n w)
    (e : Mix k m l n r d) : s.Has r d (fun i x => v i x ⬝ᵥ w i x) :=
  sum3 (fun a => (h.app a).mul (j.app a) e)

theorem matMul (h : s.Has k m A) (j : s.Has l n B)
    (e : Mix k m l n r d) : s.Has r d (fun i x => A i x * B i x) :=
  mat fun a b => (h.row a).dot (j.transpose.row b) e

theorem mulVec (h : s.Has k m A) (j : s.Has l n v)
    (e : Mix k m l n r d) : s.Has r d (fun i x => A i x *ᵥ v i x) :=
  vec fun a => (h.row a).dot j e

theorem outer (h : s.Has k m v) (j : s.Has l n w)
    (e : Mix k m l n r d) :
    s.Has r d (fun i x => Matrix.vecMulVec (v i x) (w i x)) :=
  mat (fun a b => (h.app a).mul (j.app b) e)

theorem cross (h : s.Has k m v) (j : s.Has l n w)
    (e : Mix k m l n r d) :
    s.Has r d (fun i x => crossProduct (v i x) (w i x)) := by
  refine vec fun a => ?_
  simp only [CrossMatrix.cross_product_apply]
  exact ((h.app _).mul (j.app _) e).sub ((h.app _).mul (j.app _) e)

theorem adjugate (h : s.Has coef m A) :
    s.Has coef (m + m) (fun i x => (A i x).adjugate) := by
  refine mat (fun a b => ?_)
  simp only [CrossMatrix.adjugate_eq_cross]
  have t := h.transpose.row
  exact ((t _).cross (t _) .r).app b

end Has
end Staff

end

/-!
## Linearity and regularity of scored operators

We use three interpretations:

* families indexed by `Index`
* two copies to test dependence only on the column
* three copies to test linearity in payloads (in the form needed
  by Natural).
-/

section

open scoped Interval

variable {b : Board} {I : Type}

namespace Staff

/-- Jointly regular families. -/
def family {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (I : Type) [Index I] (U : Set X) : Staff I X where
  line := {
    has := fun _ _ => Store U
    raise := fun h _ => h
    add := fun h j => h.add j
    neg := fun h => h.neg
  }
  number _ := Store.const (.const _)
  times := fun h j => Store.mul h j
  split := by
    dsimp only
    exact fun h => ⟨h.fst, h.snd⟩
  triple_iff := by
    dsimp only
    exact ⟨fun h j => h.joint.apply j, fun h => RegularOn.pi fun j => (h j).joint⟩

theorem pump_family [Index I] (hb : b.OK) {a : I → 𝓡}
    (ha : Varies a) (hu : ∀ i, a i ∈ b.U) : (family I b.dom).Pumps a := by
  intro _ _ _ _ _ _ _ _ h
  exact Store.integrateVar h hb ha hu

/-- Two copies, agreeing on a column. -/
private def column (a t : 𝓡) (x : AsymptoticVector3) : Staff Bool Event where
  line := {
    has := fun _ _ f => ∀ s ∈ [[a, t]], f false (s, x) = f true (s, x)
    raise := fun h _ => h
    add := fun h j s hs => congrArg₂ (· + ·) (h s hs) (j s hs)
    neg := fun h s hs => congrArg Neg.neg (h s hs)
  }
  number _ := fun _ _ => rfl
  times := fun h j s hs => congrArg₂ (· * ·) (h s hs) (j s hs)
  split :=
    fun h => ⟨fun s hs => congrArg Prod.fst (h s hs), fun s hs => congrArg Prod.snd (h s hs)⟩
  triple_iff :=
    ⟨fun h j s hs => congrFun (h s hs) j, fun h s hs => funext fun j => h j s hs⟩

private theorem pump_column (a t x) : (column a t x).Pumps (fun _ => a) := by
  intro _ _ _ _ _ _ _ _ h s hs
  exact intervalIntegral_congr fun u hu => h u (uIcc_subset_uIcc_left hs hu)

/-! ### Three copies. Third must agree with the weighted sum on the
board. Coefficients agree across the copies (both trivial weights). -/

private def weight (c d : 𝓡) (k : Role) (u v : 𝓡) : Prop :=
  match k with
  | .coef => (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1)
  | .load => u = c ∧ v = d

private structure Triple (b : Board) (c d : 𝓡) (k : Role)
    (f : Option Bool → FieldOn E) : Prop where
  reg : ∀ i, RegularOn (f (some i)) b.dom
  mix : ∀ {u v}, weight c d k u v → ∀ p ∈ b.dom,
    f none p = u • f (some false) p + v • f (some true) p

omit [ModelVectorSpace E E₀] in
private theorem triple_same {c d : 𝓡} {f : FieldOn E}
    (h : RegularOn f b.dom) : Triple b c d coef (fun _ => f) :=
  ⟨fun _ => h, by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) p hp <;> simp⟩

private def linear (b : Board) (c d : 𝓡) : Staff (Option Bool) Event where
  line := {
    has := fun k _ => Triple b c d k
    raise := fun h _ => h
    add := fun h j => ⟨fun i => (h.reg i).add (j.reg i), by
      intro u v w p hp
      rw [h.mix w p hp, j.mix w p hp, smul_add, smul_add]
      exact add_add_add_comm ..⟩
    neg := fun h => ⟨fun i => (h.reg i).neg, by
      intro u v w p hp
      rw [h.mix w p hp, neg_add, smul_neg, smul_neg]⟩
  }
  number _ := triple_same (.const _)
  times := by
    dsimp only
    intro k m n f g h j
    refine ⟨fun i => (h.reg i).mul (j.reg i), ?_⟩
    intro u v w p hp
    have l : g none p = g (some false) p := by
      simpa using j.mix (.inl ⟨rfl, rfl⟩) p hp
    have r : g none p = g (some true) p := by
      simpa using j.mix (.inr ⟨rfl, rfl⟩) p hp
    rw [h.mix w p hp, ← l, ← r, add_mul, smul_mul_assoc, smul_mul_assoc]
  split := by
    dsimp only
    exact fun h => ⟨⟨fun i => (h.reg i).fst, fun w p hp => congrArg Prod.fst (h.mix w p hp)⟩,
        ⟨fun i => (h.reg i).snd, fun w p hp => congrArg Prod.snd (h.mix w p hp)⟩⟩
  triple_iff := by
    dsimp only
    exact ⟨fun h j => ⟨fun i => (h.reg i).apply j,
        fun w p hp => congrFun (h.mix w p hp) j⟩,
      fun h => ⟨fun i => .pi (fun j => (h j).reg i),
        fun w p hp => funext fun j => (h j).mix w p hp⟩⟩

private theorem pump_linear (hb : b.OK) {a : 𝓡} (ha : a ∈ b.U) (c d) :
    (linear b c d).Pumps (fun _ => a) := by
  intro D _ _ _ _ _ m f h
  change Triple b c d load f at h
  refine ⟨fun i => reg_integrate hb (h.reg i) ha, ?_⟩
  rintro u v w p hp
  have sub := hb.interval.uIcc_subset ha hp.1
  have ni i := (reg_column (h.reg i) hp.2).ni.mono sub
  unfold integrate interval
  rw [← intervalIntegral_smul (ni _), ← intervalIntegral_smul
    (ni _), ← intervalIntegral_add ((NearlyInternalOn.const _).smul (ni _))
    ((NearlyInternalOn.const _).smul (ni _))]
  exact intervalIntegral_congr fun _ hs => h.mix w _ ⟨sub hs, hp.2⟩

end Staff

namespace Performs

variable {Z : Type} {scene : Z → FieldOn C}
  {T : Z → 𝓡 → FieldOn E → FieldOn F} {n : ℕ}

theorem store_var [Index I] (h : Performs scene T n) (hb : b.OK)
    {a : I → 𝓡} (ha : Varies a) (hu : ∀ i, a i ∈ b.U)
    {z : I → Z} {f : I → FieldOn E}
    (hz : Store b.dom (fun i => scene (z i))) (hf : Store b.dom f) :
    Store b.dom (fun i => T (z i) (a i) (f i)) :=
  h (m := 0) (z := z) (f := f) (Staff.pump_family hb ha hu) hz hf

variable {a : 𝓡} {z z' : Z} {f g : FieldOn E}

theorem eq_column (h : Performs scene T n) {t : 𝓡} {x : AsymptoticVector3}
    (hz : ∀ s ∈ [[a, t]], scene z (s, x) = scene z' (s, x))
    (hf : ∀ s ∈ [[a, t]], f (s, x) = g (s, x)) :
    T z a f (t, x) = T z' a g (t, x) :=
  h (m := 0) (z := fun i => cond i z' z) (f := fun i => cond i g f)
    (Staff.pump_column a t x) hz hf t right_mem_uIcc

theorem natural (h : Performs scene T n) (hb : b.OK) (ha : a ∈ b.U)
    (hz : RegularOn (scene z) b.dom) :
    Natural b a (T z a) := by
  -- Test linearity with three copies.
  have lin {f g} (hf : RegularOn f b.dom) (hg : RegularOn g b.dom) (c d : 𝓡) :
      EqOn (T z a (c • f + d • g)) (c • T z a f + d • T z a g) b.dom := by
    let r : Option Bool → FieldOn E
      | some false => f
      | some true => g
      | none => c • f + d • g
    have rel : Staff.Triple b c d load (fun i => T z a (r i)) := by
      refine h (m := 0) (z := fun _ => z) (f := r) (Staff.pump_linear hb ha c d)
        (Staff.triple_same hz) ⟨?_, ?_⟩
      · intro i
        cases i
        · exact hf
        · exact hg
      · rintro u v ⟨rfl, rfl⟩ p hp
        rfl
    exact fun _ => rel.mix ⟨rfl, rfl⟩ _
  refine {
    board := hb
    anchor := ha
    eq _ _ e := h.eq_column (fun _ _ => rfl) e
    isOpen := hb.isOpen
    store hf := h.store_var hb (.const a) (fun _ => ha) (z := fun _ => z) (.const hz) hf
    congr e _ hp := h.eq_column (fun _ _ => rfl) fun _ hs =>
      e ⟨hb.interval.uIcc_subset ha hp.1 hs, hp.2⟩
    add hf hg := by simpa using lin hf hg 1 1
    smul hf c := by simpa using lin hf hf c 0
    inside _ hf := .of_zero fun p hp hn => ?_
  }
  have e0 : EqOn (T z a 0) 0 b.dom := by
    simpa using lin (.const 0) (.const 0) 0 0
  refine (h.eq_column (fun _ _ => rfl) ?_).trans (e0 hp)
  exact fun _ hs => hf.zero_at ⟨hb.interval.uIcc_subset ha hp.1 hs, hp.2⟩ hn

end Performs

theorem natural_integrate (hb : b.OK) {a} (ha : a ∈ b.U) :
    Natural b a (integrate (E := E) a) := by
  have p : Performs (fun _ : Unit => fun _ => (0 : 𝓡)) (fun _ => integrate (E := E)) 0 :=
    fun pump _ => pump
  exact p.natural hb ha (z := ()) (.const _)

end

/-!
## Quantitative scores
-/

section

def price (P A : ℝ) (k : Role) (m : ℕ) : ℝ :=
  match k with
  | coef => P ^ m
  | load => P ^ m * A

variable {P A : ℝ}

omit [Scale] in
theorem price_raise (hP : 1 ≤ P) (hA : 0 ≤ A) (k : Role) (m n : ℕ) :
    price P A k m ≤ price P A k (m + n) := by
  have h := pow_le_pow_right₀ hP (Nat.le_add_right m n)
  cases k
  · exact h
  · exact mul_le_mul_of_nonneg_right h hA

omit [Scale] in
theorem price_add (P A : ℝ) (k : Role) (m n : ℕ) :
    price P A k (m + n) = price P A k m * price P A coef n := by
  cases k
  · exact pow_add P m n
  · exact (congrArg (· * A) (pow_add P m n)).trans (mul_right_comm ..)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

namespace Staff

/-- Estimates including an extra derivative. -/
def plus {b : Box X} (ho : IsOpen b.U) (J : Set X) (w : X)
    (hP : 1 ≤ P) (hA : 0 ≤ A) : Staff Unit X where
  line := {
    has := fun k m f => PlusTab b J w (f ()) (price P A k m)
    raise := fun h n => h.mono (price_raise hP hA _ _ n)
    add := fun h j => (h.add j).mono (max_le le_rfl le_rfl)
    neg := fun h => h.neg
  }
  number hc := (PlusTab.const ho _).mono (hc.trans_eq (pow_zero _).symm)
  times := by
    dsimp only
    intro _ _ _ _ _ h j
    exact (h.mul j).mono (price_add ..).symm.le
  split := by
    dsimp only
    exact fun h => ⟨h.fst, h.snd⟩
  triple_iff := by
    dsimp only
    exact ⟨fun h => h.apply, fun h => PlusTab.pi ho (h 0).nonneg h⟩

theorem pump_plus {p : Board} {d : Drum}
    (hp : p.OK) (hd : d.OK p) (K : Set AsymptoticVector3)
      (v : AsymptoticVector3) (hP : 1 ≤ P) (hA : 0 ≤ A)
    {a : 𝓡} (ha : a ∈ d.span) :
    (plus (b := d.box p) hp.isOpen (Prod.snd ⁻¹' K) (0, v) hP hA).Pumps (fun _ => a) := by
  intro _ _ _ _ _ _ m f h
  change Extra d p K v (f ()) _ at h
  exact h.integrate hp hd ha

end Staff

variable {p : Board} {d : Drum}
variable {Z : Type} {scene : Z → FieldOn C}
  {T : Z → 𝓡 → FieldOn E → FieldOn F} {n : ℕ}
variable {a : 𝓡} {z : Z} {f : FieldOn E}

theorem Performs.extra (h : Performs scene T n) (hp : p.OK) (hd : d.OK p) (ha : a ∈ d.span)
    {K : Set AsymptoticVector3} {v : AsymptoticVector3} (hP : 1 ≤ P)
    (hz : Extra d p K v (scene z) P) (hf : Extra d p K v f A) :
    Extra d p K v (T z a f) (P ^ n * A) := by
  have t : Extra d p K v (T z a f) (P ^ (0 + n) * A) :=
    h (m := 0) (z := fun _ => z) (f := fun _ => f)
      (Staff.pump_plus hp hd K v hP hf.nonneg ha)
      (hz.mono (pow_one _).symm.le)
      (hf.mono (show A ≤ P ^ 0 * A by rw [pow_zero, one_mul]))
  rwa [Nat.zero_add] at t

theorem Performs.tab (h : Performs scene T n) (hp : p.OK) (hd : d.OK p) (ha : a ∈ d.span)
    (hP : 1 ≤ P) (hz : Tab (d.box p) (scene z) P) (hf : Tab (d.box p) f A) :
    Tab (d.box p) (T z a f) (P ^ n * A) :=
  (h.extra hp hd ha (K := ∅) (v := 0) hP
    (.of_thin hp.isOpen hz fun _ _ _ h => h.elim)
    (.of_thin hp.isOpen hf fun _ _ _ h => h.elim)).tab

variable {δ : ℝ}

namespace Staff

def pairs (b : Box X) (hδ : 0 ≤ δ)
    (hP : 1 ≤ P) (hA : 0 ≤ A) : Staff Bool X where
  line := {
    has := fun k m f => PairTab b (f false) (f true) δ (price P A k m)
    raise := fun h n => h.mono (price_raise hP hA _ _ n)
    add := fun h j => (h.add j).mono (max_le le_rfl le_rfl)
    neg := fun h => h.neg
  }
  number hc := (PairTab.const hδ _).mono (hc.trans_eq (pow_zero _).symm)
  times := by
    dsimp only
    intro _ _ _ _ _ h j
    exact (h.mul j).mono (price_add ..).symm.le
  split := by
    dsimp only
    exact fun h => ⟨h.fst, h.snd⟩
  triple_iff := by
    dsimp only
    exact ⟨fun h => h.apply, fun h => PairTab.pi hδ (h 0).left.nonneg h⟩

theorem pump_pairs (hp : p.OK) (hd : d.OK p)
    (hδ : 0 ≤ δ) (hP : 1 ≤ P) (hA : 0 ≤ A) (ha : a ∈ d.span) :
    (pairs (d.box p) hδ hP hA).Pumps (fun _ => a) := by
  intro _ _ _ _ _ _ m f h
  change PairTab (d.box p) (f false) (f true) _ _ at h
  exact h.integrate hp hd ha

end Staff

theorem Performs.pair {z' : Z} {f' : FieldOn E}
    (h : Performs scene T n) (hp : p.OK) (hd : d.OK p) (ha : a ∈ d.span)
    (hP : 1 ≤ P)
    (hz : PairTab (d.box p) (scene z) (scene z') δ P)
    (hf : PairTab (d.box p) f f' δ A) :
    PairTab (d.box p) (T z a f) (T z' a f') δ (P ^ n * A) := by
  have t : PairTab (d.box p) (T z a f) (T z' a f') δ (P ^ (0 + n) * A) :=
    h (m := 0) (z := fun i => cond i z' z) (f := fun i => cond i f' f)
      (Staff.pump_pairs hp hd hz.nonneg hP hf.left.nonneg ha)
      (hz.mono (pow_one _).symm.le)
      (hf.mono (show A ≤ P ^ 0 * A by rw [pow_zero, one_mul]))
  rwa [Nat.zero_add] at t

end

variable {b : Board} {d : Drum} {a : 𝓡}

namespace Performs

variable {Z : Type} {scene : Z → FieldOn C}
  {T : Z → 𝓡 → FieldOn E → FieldOn F} {n : ℕ}
variable {I : Type} [Index I] {z : I → Z} {f : I → FieldOn E}

theorem store (h : Performs scene T n) (hb : b.OK) (ha : a ∈ b.U)
    (hz : Store b.dom (fun i => scene (z i))) (hf : Store b.dom f) :
    Store b.dom (fun i => T (z i) a (f i)) :=
  h.store_var hb (.const _) (fun _ => ha) hz hf

theorem bill (h : Performs scene T n) (hb : b.OK) (hd : d.OK b) (ha : a ∈ d.span)
    {P A : ℝ} (hP : 1 ≤ P)
    (hz : Bill (d.box b) (fun i => scene (z i)) P)
    (hf : Bill (d.box b) f A) :
    Bill (d.box b) (fun i => T (z i) a (f i)) (P ^ n * A) :=
  ⟨h.store hb (hd.subset ha) hz.store hf.store,
   fun i => h.tab hb hd ha hP (hz.tab i) (hf.tab i)⟩

end Performs

end

/-!
## Scores for the reductions
-/

namespace Staff.Has

variable {I X : Type} {s : Staff I X} {k : Role} {m : ℕ}
variable {L : I → X → Lamp} {A S : I → X → AsymptoticMatrix3} {v w : I → X → AsymptoticVector3}

theorem V (h : s.Has coef 1 L) : s.Has coef 1 (fun i x => (L i x).V) :=
  h.fst.fst

theorem Av (h : s.Has coef 1 L) : s.Has coef 1 (fun i x => (L i x).Av) :=
  h.fst.snd

theorem N (h : s.Has coef 1 L) : s.Has coef 1 (fun i x => (L i x).N) :=
  h.snd.fst

theorem C (h : s.Has coef 1 L) : s.Has coef 1 (fun i x => (L i x).C) :=
  h.snd.snd.fst

theorem n (h : s.Has coef 1 L) : s.Has coef 1 (fun i x => (L i x).n) :=
  h.snd.snd.snd

theorem G (h : s.Has coef 1 L) : s.Has coef 2 (fun i x => (L i x).G) :=
  h.V.adjugate.transpose

theorem normal (h : s.Has coef 1 L) : s.Has coef 2 (fun i x => (L i x).normal) :=
  h.n.outer h.n .r

theorem wedge {d} (h : s.Has k m v) (j : s.Has coef d w) :
    s.Has k (m + d) (fun i x => wedge (v i x) (w i x)) :=
  (h.outer j .r).sub (j.outer h .l)

theorem contract (h : s.Has coef 1 A) (j : s.Has k m S) :
    s.Has k (m + 1) (fun i x => contract (A i x) (S i x)) :=
  (h.transpose.matMul j .l).trace

theorem termR (h : s.Has coef 1 A) (j : s.Has k m S) :
    s.Has k (m + 1) (fun i x => termR (A i x) (S i x)) :=
  (h.matMul j .l).sub (j.matMul h.transpose .r)

theorem two_score : s.Has coef 0 (fun _ _ => (2 : 𝓡)) :=
  s.number (norm_ofNat_col 2).le

theorem inv_num (d : ℕ) [d.AtLeastTwo] : s.Has coef 0 (fun _ _ => (ofNat(d) : 𝓡)⁻¹) :=
  s.number (by rw [norm_inv, norm_ofNat_col, inv_one])

theorem skew (h : s.Has k m S) :
    s.Has k m (fun i x => skew (S i x)) :=
  (inv_num 2).smul (h.sub h.transpose) .l

theorem lead (h : s.Has coef 1 L) (j : s.Has k m S) :
    s.Has k (m + 2) (fun i x => (L i x).lead (S i x)) :=
  let t := j.mulVec h.N .r
  ((j.up 2).sub (t.wedge h.C)).sub
    ((h.C.dot t .l).smul one .r)

theorem dC (h : s.Has coef 1 L) : s.Has coef 4 (fun i x => (L i x).dC) :=
  ((two_score.mul (h.Av.contract h.normal) .l).smulVec h.C .r).sub
    ((h.Av.mulVec h.C .r).up 2)

theorem lag (h : s.Has coef 1 L) (p : s.Has k m v) :
    s.Has k (m + 4) (fun i x => (L i x).lag (v i x)) :=
  let w := h.Av.mulVec p .l
  let u := (p.wedge h.dC).sub ((w.wedge h.C).up 2)
  let t := (p.dot h.dC .r).sub ((w.dot h.C .r).up 2)
  (u.add ((h.Av.termR (p.wedge h.C)).up 2)).add (t.smul one .r)

end Staff.Has

namespace Performs

open Staff.Has

theorem passive : Performs id Lantern.passive 3 :=
  fun hp h j =>
    h.G.mulVec (hp (h.V.transpose.mulVec j .l)) .l

theorem bay : Performs id Lantern.bay 3 :=
  fun hp h j =>
    h.V.mulVec (hp (h.G.transpose.mulVec j .l)) .l

theorem carry : Performs id Lantern.carry 4 :=
  fun hp h j => passive hp h (j.mulVec h.N .r).neg

theorem redK : Performs id Lantern.redK 5 :=
  fun hp h j => (carry hp h j).wedge h.C

theorem redD : Performs id Lantern.redD 5 :=
  fun hp h j => ((carry hp h j).dot h.C .r).neg

theorem red : Performs id Lantern.red 8 :=
  fun hp h j => ((h.lead j).up 6).add (h.lag (carry hp h j))

theorem traceCost : Performs id Lantern.traceCost 5 :=
  fun hp h j =>
    (two_score.neg.mul (h.N.dot h.N .r) .l).mul
      (hp ((h.C.dot h.C .r).mul (h.Av.contract j) .l)) .l

theorem crown : Performs id Lantern.crown 7 :=
  fun hp h j => (j.up 7).add ((traceCost hp h j).smul h.normal .r)

theorem bloom : Performs id Lantern.bloom 15 :=
  fun hp h j => red hp h (crown hp h j)

end Performs

/-- Coefficients supplied to actual reduction. -/
def Vie.scene (g : Vie) (p : Event) : Lamp × AsymptoticMatrix3 :=
  (g.L p, g.A p)

namespace Performs

open Staff.Has

theorem rebate : Performs Vie.scene Vie.rebate 6 :=
  fun hp h j => (h.snd.sub h.fst.Av).termR (redK hp h.fst j)

theorem symmetrize : Performs Vie.scene Vie.symmetrize 1 :=
  fun hp h j => ((j.sub j.skew).up 1).add (h.snd.termR (hp j.skew.neg))

theorem reduce : Performs Vie.scene Vie.reduce 9 :=
  fun hp h j =>
    let t := symmetrize hp h j
    (red hp h.fst t).add ((rebate hp h t).up 2)

theorem reduceK : Performs Vie.scene Vie.reduceK 6 :=
  fun hp h j => ((hp j.skew.neg).up 6).add (redK hp h.fst (symmetrize hp h j))

theorem reduceD : Performs Vie.scene Vie.reduceD 6 :=
  fun hp h j => redD hp h.fst (symmetrize hp h j)

theorem compensate : Performs Vie.scene Vie.compensate 7 :=
  fun hp h j =>
    let t := symmetrize hp h j
    (t.up 6).add (rebate hp h t)

theorem furnish : Performs Vie.scene Vie.furnish 8 := by
  intro I s a z f m hp h j
  have t := compensate hp h j
  unfold Vie.furnish
  simp only [div_eq_mul_inv]
  exact (t.up 1).sub ((((t.trace.up 1).add
    (two_score.mul (hp (h.fst.Av.contract t)) .l)).mul (inv_num 3) .r).smul one .r)

theorem craft : Performs Vie.scene Vie.craft 10 :=
  fun hp h j =>
    let t := furnish hp h j
    (t.up 2).sub (t.trace.smul h.fst.normal .r)

end Performs

/-!
## Scores for the plane operations
-/

namespace Staff.Has

variable {I X : Type} {s : Staff I X}
variable {L : I → X → Lamp} {u : I → X → AsymptoticVector3}

theorem w (h : s.Has coef 1 L) (j : s.Has coef 1 u) :
    s.Has coef 3 (fun i x => (L i x).w (u i x)) :=
  h.n.cross (h.V.mulVec j .r) .r

theorem modeD (h : s.Has coef 1 L) (j : s.Has coef 1 u) :
    s.Has coef 8 (fun i x => (L i x).modeD (u i x)) :=
  let v := h.w j
  ((v.outer v .r).up 2).sub ((v.dot v .r).smul h.normal .r)

theorem modeM (h : s.Has coef 1 L) (j : s.Has coef 1 u) :
    s.Has coef 4 (fun i x => (L i x).modeM (u i x)) :=
  let v := h.w j
  (v.outer h.n .r).add (h.n.outer v .r)

theorem birth {k m} {f : I → X → Duo}
    (h : s.Has coef 1 L) (j : s.Has coef 1 u) (hf : s.Has k m f) :
    s.Has k (m + 8) (fun i x => (L i x).birth (u i x) (f i x)) :=
  (hf.fst.smul (h.modeD j) .r).add (hf.snd.smul ((h.modeM j).up 4) .r)

end Staff.Has

abbrev BeamSetup := Lantern × (AsymptoticVector3 → AsymptoticVector3)

/-- Coefficients for birth and cmd. -/
def basicScene (z : BeamSetup) (p : Event) : Lamp × AsymptoticVector3 :=
  (z.1 p, z.2 p.2)

abbrev BeamCost := (Lamp × AsymptoticVector3) × (AsymptoticMatrix3 × Duo)

/-- Include length factors to use TF operators. -/
def planeScene (z : BeamSetup) (p : Event) : BeamCost :=
  let d := z.1.direction z.2 p
  (basicScene z p, screen d, clen d, (clen d)⁻¹)

namespace Quick
scoped instance (priority := high) : ModelVectorSpace Duo _ := inferInstance
scoped instance (priority := high) : ModelVectorSpace (Lamp × AsymptoticVector3) _ := inferInstance
scoped instance (priority := high) : ModelVectorSpace BeamCost _ := inferInstance
end Quick

open scoped Quick

namespace Performs
open Staff.Has

theorem birth :
    Performs basicScene (fun z _ => z.1.birth z.2) 8 :=
  fun _ h j => h.fst.birth h.snd j

theorem cmd :
    Performs basicScene (fun z a => z.1.cmd a z.2) 23 :=
  fun hp h j => bloom hp h.fst (birth hp h j)

theorem tf :
    Performs planeScene (fun z _ => z.1.tf z.2) 1 := by
  intro I s a z f m hp h j
  unfold Lantern.tf planeTF
  simp only [div_eq_mul_inv]
  exact (j.up 1).sub ((j.trace.mul (inv_num 2) .r).smul h.snd.fst .r)

theorem extend :
    Performs planeScene (fun z a => z.1.extend a z.2) 4 := by
  intro I s a z f m hp h j
  unfold Lantern.extend planeExtend
  simp only [div_eq_mul_inv]
  have t := hp ((h.fst.fst.Av.contract j).mul h.snd.snd.snd .r)
  exact (j.up 4).sub ((h.snd.snd.fst.mul t .l).smul h.snd.fst .r)

theorem cmdTF :
    Performs planeScene (fun z a => z.1.cmdTF a z.2) 12 :=
  fun hp h j => red hp h.fst.fst (extend hp h j)

theorem script :
    Performs planeScene (fun z a => z.1.script a z.2) 16 :=
  fun hp h j => tf hp h (crown hp h.fst.fst (birth hp h.fst j))

end Performs

theorem Vie.OK.reg_scene {b : Board} {g : Vie} (h : g.OK b) : RegularOn g.scene b.dom :=
  h.regL.prod h.regA

/-! ## Pointwise facts about lead and birth -/

namespace Lamp

variable (l : Lamp) (u : AsymptoticVector3)

theorem birth_add (a b) : l.birth u (a + b) = l.birth u a + l.birth u b := by
  simp only [birth, Prod.fst_add, Prod.snd_add, add_smul]
  exact add_add_add_comm ..

theorem birth_smul (c : 𝓡) (a) : l.birth u (c • a) = c • l.birth u a := by
  simp only [birth, smul_add, smul_smul]
  rfl

theorem birth_zero : l.birth u 0 = 0 := by
  simp [birth]

open Matrix

theorem lead_add (A B) : l.lead (A + B) = l.lead A + l.lead B := by
  simp only [lead, wedge, add_mulVec, dotProduct_add, add_vecMulVec, vecMulVec_add, add_smul]
  abel

theorem lead_smul (c : 𝓡) (A) : l.lead (c • A) = c • l.lead A := by
  simp only [lead, wedge, smul_mulVec, dotProduct_smul, smul_vecMulVec, vecMulVec_smul,
    smul_sub, smul_smul]
  rfl

end Lamp

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {U : Set X} {L : X → Lamp}

theorem reg_lead {f : X → AsymptoticMatrix3} (hL : RegularOn L U) (hf : RegularOn f U) :
    RegularOn (fun x => (L x).lead (f x)) U :=
  have h : Store U (fun (_ : Unit) x => (L x).lead (f x)) :=
    Staff.Has.lead (s := Staff.family Unit U) (k := load) (m := 0)
      (L := fun _ => L) (S := fun _ => f) (Store.const hL) (Store.const hf)
  h.slice ()

theorem reg_birth {u : X → AsymptoticVector3} {f : X → Duo}
    (hL : RegularOn L U) (hu : RegularOn u U) (hf : RegularOn f U) :
    RegularOn (fun x => (L x).birth (u x) (f x)) U :=
  have h : Store U (fun (_ : Unit) x => (L x).birth (u x) (f x)) :=
    Staff.Has.birth (s := Staff.family Unit U) (k := load) (m := 0)
      (L := fun _ => L) (u := fun _ => u) (f := fun _ => f)
      (Store.const hL) (Store.const hu) (Store.const hf)
  h.slice ()

end

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
