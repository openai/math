module

public import OAI.CategoryTheory.Langlands.SingularAPI
public import OAI.NumberTheory.Langlands.Biscore.Biscore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
public import Mathlib.Analysis.Convex.Function

/-!
# Local calls colored by horizontal charges

P1 measurements:D:rectangle etc., after opposition. The colors are generated
from split clear scores. This allows the local scores to be represented
(in the limit) by actual bounded automorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac _root_.Topology
open Filter

variable {R : Arith} [Coherent R]

namespace Bundle

/-- A pair of opposite clear scores on a neutral bundle. -/
structure ClearAxis (X : R.Bundle) extends Biscore X.Cut where
  neutral : X.Neutral
  pos_L1 : pos.L1
  neg_L1 : neg.L1
  pos_clear : ∀ t, X.Clear (pos.ge t)
  neg_clear : ∀ t, X.Clear (neg.ge t)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {X Y : R.Bundle}

def ClearAxis.point (P : X.ClearAxis) (x : ℝ) : Score X.Cut :=
  if 0 ≤ x then P.pos.scale x else P.neg.scale (-x)

/-- A vector space of colors, built from clear axes by linear maps and tensors. -/
inductive Canvas : (A : R.Bundle) → (V → Score A.Cut) → Prop
  | zero (A) : Canvas A (fun _ => 0)
  | axis {A} (P : A.ClearAxis) (ℓ : V →ₗ[ℝ] ℝ) : Canvas A (fun z => P.point (ℓ z))
  | tensor {A B F G} : Canvas A F → Canvas B G →
      Canvas (A.tensor B) (fun z => (F z).tensor (G z))

/-- Single admissible horizontal colors. -/
inductive Paintable : (A : R.Bundle) → Score A.Cut → Prop
  | zero (A) : Paintable A 0
  | axis {A} (P : A.ClearAxis) (z) : Paintable A (P.point z)
  | tensor {A B F G} : Paintable A F → Paintable B G → Paintable (A.tensor B) (F.tensor G)

lemma Canvas.paintable {F} (h : X.Canvas F) (z : V) : X.Paintable (F z) := by
  induction h with
  | zero => exact .zero _
  | axis => exact .axis ..
  | tensor _ _ ih jh => exact .tensor ih jh

end Bundle

namespace Place

open CategoryTheory

/-! ### Definition via limiting boosts

Choose boosts by an intrinsic property of domination against integral projectors.
It is proved by constructing integral cells.
-/

variable (v : R.Place) [v.Central]

/-- Sequence of boosts. -/
structure Paint (X : R.Bundle) where
  boost : ℕ → IsoA (v.atL X.inB) (v.atL X.inB)

namespace Paint

variable {v} {X Y : R.Bundle}

instance : Zero (v.Paint X) := ⟨⟨fun _ => .refl _⟩⟩

/-- Cauchy in evaluation calls, uniformly. -/
def Valid (A : v.Paint X) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ e,
    v.singCall e ((A.boost n).hom ≫ₐ (A.boost m).inv) 0 ≤ ε

def call (A : v.Paint X) (B : v.Paint Y) (e : v.Eval)
    (f : Mor (v.atL X.inB) (v.atL Y.inB)) (t : ℝ) : ℝ :=
  limUnder atTop fun n =>
    v.singCall e ((A.boost n).hom ≫ₐ f ≫ₐ (B.boost n).inv) t

structure Colored (A : v.Paint X) (F : Score X.Cut) : Prop where
  valid : A.Valid
  out (p : Mor X.inB X.inB) (t) (h : (R.gen.map p).ScoreCost F 0 t) (e) :
    A.call 0 e (v.atL.map p) t = 0
  into (p : Mor X.inB X.inB) (t) (h : (R.gen.map p).ScoreCost 0 F t) (e) :
    (0 : v.Paint X).call A e (v.atL.map p) t = 0

end Paint

def paint (X : R.Bundle) (F : Score X.Cut) : v.Paint X :=
  letI : Nonempty (v.Paint X) := ⟨0⟩
  Classical.epsilon fun A => A.Colored F

/-- Local call with horizontal charges. Use when X.Paintable F, Y.Paintable G. -/
def cellCall (e : v.Eval) (X Y : R.Bundle) (F : Score X.Cut) (G : Score Y.Cut)
    (f : Mor (v.atL X.inB) (v.atL Y.inB)) (t : ℝ) : ℝ :=
  (v.paint X F).call (v.paint Y G) e f t

structure CallShape (c : ℝ → ℝ) : Prop where
  nonneg (x) : 0 ≤ c x
  anti : Antitone c
  continuous : Continuous c
  tendsto : Tendsto c atTop (𝓝 0)
  convex : ConvexOn ℝ Set.univ c

structure CellRules [SlopeTensor R] : Prop where

  shape (e) {X Y : R.Bundle} {F G} (hF : X.Paintable F) (hG : Y.Paintable G) (f) :
    CallShape (v.cellCall e X Y F G f)
  cont {X Y : R.Bundle} {F G} (hF : X.Paintable F) (hG : Y.Paintable G)
      (f) (t) : Continuous fun e => v.cellCall e X Y F G f t

  flat (e) (X Y : R.Bundle) (f) : v.cellCall e X Y 0 0 f = v.singCall e f
  zero (e) {X Y : R.Bundle} {F G} (hF : X.Paintable F) (hG : Y.Paintable G) (t) :
    v.cellCall e X Y F G 0 t = 0
  id (e) {X : R.Bundle} {F} (hF : X.Paintable F) (t) :
    v.cellCall e X X F F (aid _) t = X.rank * max (-t) 0
  add (e) {X Y : R.Bundle} {F G} (hF : X.Paintable F) (hG : Y.Paintable G)
      (f g t) :
    v.cellCall e X Y F G (f+g) t ≤ v.cellCall e X Y F G f t + v.cellCall e X Y F G g t
  neg (e) {X Y : R.Bundle} {F G} (hF : X.Paintable F) (hG : Y.Paintable G) (f) :
    v.cellCall e X Y F G (-f) = v.cellCall e X Y F G f
  seq (e) {X Y Z : R.Bundle} {F G H}
      (hF : X.Paintable F) (hG : Y.Paintable G) (hH : Z.Paintable H)
      (f g s t) :
    v.cellCall e X Z F H (f ≫ₐ g) (s+t) ≤
      v.cellCall e X Y F G f s + v.cellCall e Y Z G H g t

  spectator (e) {X Y Z : R.Bundle} {F G H}
      (hF : X.Paintable F) (hG : Y.Paintable G) (hH : Z.Paintable H) (f) (t) :
    v.cellCall e (X.tensor Z) (Y.tensor Z) (F.tensor H) (G.tensor H)
      (f ▷ₐ v.atL Z.inB) t = Z.rank * v.cellCall e X Y F G f t
  tensor (e) {X Y Z W : R.Bundle} {F G H K}
      (hF : X.Paintable F) (hG : Y.Paintable G) (hH : Z.Paintable H)
      (hK : W.Paintable K)
      {f g s t} (hf : 0 < v.cellCall e X Y F G f s) (hg : 0 < v.cellCall e Z W H K g t) :
    0 < v.cellCall e (X.tensor Z) (Y.tensor W) (F.tensor H) (G.tensor K) (f ⊗ₐ g) (s+t)

  dom (e) {X Y : R.Bundle} {F G} (hF : X.Paintable F) (hG : Y.Paintable G)
      {p : Mor X.inB Y.inB} {t} (hp : (R.gen.map p).ScoreCost F G t) :
    v.cellCall e X Y F G (v.atL.map p) t = 0
  rendering (e) {X Y : R.Bundle} {F G} (hF : X.Paintable F) (hG : Y.Paintable G)
      {p : Mor X.gen Y.gen} (hp : Rendering.Can v.atL X Y p)
      (hb : v.HasBound (Rendering.showArrow v.atL X Y p) 0)
      {t} (hc : p.ScoreCost F G t) :
    v.cellCall e X Y F G (Rendering.showArrow v.atL X Y p) t = 0
  agree (e) {X Y : R.Bundle} {F G} (hF : X.Paintable F) (hG : Y.Paintable G)
      (hX : X.Neutral) (hY : Y.Neutral) (p : Mor X.inB Y.inB) (t) :
    v.cellCall e X Y F G (v.atL.map p) t = 0 ↔ (R.gen.map p).ScoreCost F G t

  changeColor (e) {V : Type} [AddCommGroup V] [Module ℝ V] {X : R.Bundle} {F}
      (hF : X.Canvas F) (z z' : V) :
    v.cellCall e X X (F z) (F z') (aid _) = Langlands.singCall (F z) (F z') (aid _)

  convex (e) {V : Type} [AddCommGroup V] [Module ℝ V] {X Y : R.Bundle} {F G}
      (hF : X.Canvas (V := V) F) (hG : Y.Canvas (V := V) G) (f) :
    Convex ℝ {z : V × ℝ | v.cellCall e X Y (F z.1) (G z.1) f z.2 = 0}

end Place

class CellAPI (R : Arith) [Coherent R] [SlopeTensor R] : Prop where
  cell (v : R.Place) [v.Central] : v.CellRules

namespace Place
export CellAPI (cell)
end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
