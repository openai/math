module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Flex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Specialize

@[expose] public section

noncomputable section

/-!
# Fixed bundle summands for the product formula
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Clips
open scoped Ac NNReal
open Tensor (Format)

variable {R : Arith}

/-- A chosen bundle biproduct at each wire. -/
structure Stair (W : Set R.Place) (A : Bank) where
  block : A.Cells R.B
  sum : Piles A block
  bounded : ∀ i, Bundle.BoundedSlopes (sum.wire i)

namespace Stair

variable {W : Set R.Place} {A B : Bank}
  (X : Stair W A) (Y : Stair W B) {L : Type}

abbrev g : Piles A (fun i j => (R.bound W).incl (X.block i j)) :=
  fun i => (R.bound W).incl.mapBipro (X.sum i)

abbrev l (v : W) [v.val.Central] : Piles A (fun i j => v.val.atL (X.block i j)) :=
  fun i => v.val.atL.mapBipro (X.sum i)

abbrev obj : R.boundCat W := X.g.obj

abbrev printG (f : L → Mor X.obj Y.obj) := stamp X.g.base Y.g.base f

private theorem gMap (s : Shape) {x : s.pos → R.B} (f : ∀ i, Mor (x i) (x i)) :
    (R.bound W).incl.map (s.map f) = s.map (fun i => (R.bound W).incl.map (f i)) := by
  induction s with
  | one => exact (R.bound W).incl.map_aid _
  | leaf => rfl
  | pair a b ih jh =>
    erw [Shape.map_pair, Shape.map_pair,
      ← ih (fun i => f (.inl i)), ← jh (fun i => f (.inr i))]
    apply Subtype.ext
    exact Bundle.map_tensor _ _ _ _ _ _

private theorem g_print (j : A.labels) : X.g.moving X.g j =
    (R.bound W).incl.map (X.sum.moving X.sum j) := by
  unfold Piles.moving
  erw [gMap]
  exact congrArg _ (funext fun i => ((R.bound W).incl.map_seq _ _).symm)

private theorem paid (j : A.labels) :
    Bundle.Budget X.obj X.obj (X.g.moving X.g j).1 0 := by
  rw [g_print]
  exact (Bundle.integral_map _ _ _).budget

variable {f : L → Mor X.obj Y.obj}

theorem budget {ι} [Fintype ι] {t : Tour W ι} {D b}
    (h : ∀ i, t.Budget (f i) D b) (j) : t.Budget (X.printG Y f j) D b := by
  obtain ⟨hf,k,g⟩ := h j.2.1
  refine ⟨?_,k,g⟩
  simpa only [add_zero,zero_add] using! (X.paid j.1).seq (hf.seq (Y.paid j.2.2))

variable [SlopeTensor R] (v : W) [v.val.Central]

private theorem lMap (s : Shape) {x : s.pos → R.B} (f : ∀ i, Mor (x i) (x i)) :
    v.val.atL.map (s.map f) = s.map (fun i => v.val.atL.map (f i)) := by
  induction s with
  | one => exact v.val.atL.map_aid _
  | leaf => rfl
  | pair a b ih jh =>
    erw [Shape.map_pair, Shape.map_pair,
      ← ih (fun i => f (.inl i)), ← jh (fun i => f (.inr i))]
    exact v.val.atL_tensor_map _ _

private theorem l_print (j : A.labels) : (X.l v).moving (X.l v) j =
    v.val.atL.map (X.sum.moving X.sum j) := by
  unfold Piles.moving
  erw [lMap]
  exact congrArg _ (funext fun i => (v.val.atL.map_seq _ _).symm)

theorem show_print (f : L → Mor X.obj Y.obj) (j) :
    atPlace v (X.printG Y f j) =
      stamp (X.l v).base (Y.l v).base (fun i => atPlace v (f i)) j := by
  change atPlace v (X.g.moving X.g j.1 ≫ₐ f j.2.1 ≫ₐ Y.g.moving Y.g j.2.2) =
    (X.l v).moving (X.l v) j.1 ≫ₐ atPlace v (f j.2.1) ≫ₐ (Y.l v).moving (Y.l v) j.2.2
  erw [g_print, g_print, l_print, l_print, atPlace_seq, atPlace_seq, atPlace_incl, atPlace_incl]
  rfl

private theorem l_paid (j : A.labels) :
    v.val.HasBound ((X.l v).moving (X.l v) j) 0 := by
  rw [l_print]
  exact v.val.hasBound_atL _

theorem bound (h : ∀ i, v.val.HasBound (atPlace v (f i)) 0) (j) :
    v.val.HasBound (atPlace v (X.printG Y f j)) 0 := by
  rw [show_print]
  simpa only [add_zero] using!
    (X.l_paid v j.1).seq ((h j.2.1).seq (Y.l_paid v j.2.2))

end Stair

/-- Per-instance layout and scoring. -/
structure Ticket (A B : Bank) (N L : Type) where
  src : A.pos → ℝ
  tgt : B.pos → ℝ
  format : Format (Book N) L
  score : L → ℝ
  inp : A.Weights
  out : B.Weights

variable {A B : Bank} {N L : Type} (d : Ticket A B N L)

abbrev Ticket.framed :=
  (A.pinsAt (RayStar N) d.src).prod (d.format.prod (B.pinsAt _ d.tgt))

abbrev Ticket.charge := A.charge B d.inp d.out d.score

theorem charge_ok {C : Ac.{0}} [Tensor C] {good : C → Prop} {x : A.pos → C} {y : B.pos → C}
    (a : Mask A x) (b : Mask B y)
    {f : L → Mor (A.shape.eval x) (B.shape.eval y)}
    (h : Allowed good (A.ports x d.src) (B.ports y d.tgt) d.format d.score f) :
    Allowed good (A.ports x d.src) (B.ports y d.tgt) d.framed d.charge (stamp a b f) where
  source := h.source
  target := h.target
  scores := (Flex.sites_score _ d.inp).prod (h.scores.prod (Flex.sites_score _ d.out).neg)
  runs i := (Runs.shape (fun j => a j (i.1 j)) 1 1 (le_refl d.src)).seq
    ((h.runs i.2.1).seq (Runs.shape (fun j => b j (i.2.2 j)) 1 1 (le_refl d.tgt)))

namespace Stair

variable {W : Set R.Place} (X : Stair W A) (Y : Stair W B)
  [Finite L] [SlopeTensor R] [∀ v : W, v.val.Central]

/-- Generic boosted price with wires in a common HN palette.
See also the bridge with `boosted` in the full generic category. -/
def day (q : System W N) (f : L → Mor X.obj Y.obj) (c : ℝ≥0)
    (d : Ticket A B N L) : WithBot ℝ :=
  q.gen.val ((X.g.ports d.src).paint c) ((Y.g.ports d.tgt).paint c)
    d.framed d.charge (X.printG Y f)

def night (q : System W N) (f : L → Mor X.obj Y.obj) (v : W)
    (w : q.world v) (d : Ticket A B N L) : WithBot ℝ :=
  boosted (q.loc v w) (X.l v).base (Y.l v).base d.src d.tgt d.inp d.out
    d.format d.score (fun i => atPlace v (f i))

theorem night_eq (q : System W N) (f : L → Mor X.obj Y.obj)
    (v : W) (w : q.world v) :
    X.night Y q f v w d =
      (q.loc v w).val ((X.l v).ports d.src) ((Y.l v).ports d.tgt)
        d.framed d.charge (fun i => atPlace v (X.printG Y f i)) := by
  exact congrArg ((q.loc v w).val _ _ _ _) (funext (X.show_print Y v f)).symm

theorem domination {q : System W N} {r} (hq : q.Law r)
    {f : L → Mor X.obj Y.obj} (v : W) (w : q.world v)
    (hs : d.format.LocalSum d.score)
    (hf : ∀ i, Runs (X.g.ports d.src) (Y.g.ports d.tgt) (f i))
    (h : ∀ i, v.val.HasBound (atPlace v (f i)) 0) :
    X.night Y q f v w d ≤ X.day Y q f 0 d := by
  rw [night_eq]
  exact hq.dom v w (charge_ok d X.g.base Y.g.base ⟨X.bounded,Y.bounded,hs,hf⟩)
    (X.bound Y v h)

end Stair

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

/-!
# Product formula with wire shifts
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Clips
open scoped Ac NNReal
open Tensor (Format)

variable {R : Arith} {W : Set R.Place} {ι : Type} [Fintype ι] {t : Tour W ι}

def Mean (t : Tour W ι) {E : Type} [AddCommMonoid E] [Module ℝ E]
    (z y : E) (x : ι → E) : Prop :=
  t.total • z = t.bonus • y + ∑ i, t.wt i • x i

theorem Mean.linear {E F : Type} [AddCommMonoid E] [AddCommMonoid F] [Module ℝ E] [Module ℝ F]
    {z y : E} {x : ι → E} (h : Mean t z y x) (f : E →ₗ[ℝ] F) :
    Mean t (f z) (f y) (fun i => f (x i)) := by
  unfold Mean at *
  simpa using congrArg f h

variable {A B : Bank} {N L S : Type}

private theorem layout {P Q} {z y : Config P Q S L} {x : ι → Config P Q S L}
    (h : Mean t z y x) : Mean t z.layout y.layout (fun i => (x i).layout) :=
  h.linear ⟨⟨Config.layout, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private theorem score {P Q} {z y : Config P Q S L} {x : ι → Config P Q S L}
    (h : Mean t z y x) (i : L) :
    t.total * z.score i = t.bonus * y.score i + ∑ j, t.wt j * (x j).score i :=
  h.linear ⟨⟨fun x => x.score i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def Ticket.make (F : Format S L) (a : S → Apt N) (z : Flex A B S L) :
    Ticket A B N L :=
  ⟨z.core.tin, z.core.tout, z.core.format F a, z.core.score, z.inp, z.out⟩

namespace Stair

open Analysis.Langlands

variable [SlopeTensor R] [∀ v : W, v.val.Central] (X : Stair W A) (Y : Stair W B)

structure Route (t : Tour W ι) (f : L → Mor X.obj Y.obj) (F : Format S L)
    (z y : Flex A B S L) (x : ι → Flex A B S L) (D : R.Twist) (b : ι → ℝ) : Prop where
  mean : Mean t z y x
  zscores : F.LocalSum z.core.score
  yscores : F.LocalSum y.core.score
  xscores (i) : F.LocalSum (x i).core.score
  zruns : z.Runs X.g.wire Y.g.wire f
  yruns : 0 < t.bonus → y.Runs X.g.wire Y.g.wire f
  xruns (i) : (x i).Runs (X.l (t.spot i)).wire (Y.l (t.spot i)).wire
    (fun j => atPlace (t.spot i) (f j))
  budget (j) : t.Budget (f j) D b

variable {F : Format S L} {f : L → Mor X.obj Y.obj} {z y : Flex A B S L}
  {x : ι → Flex A B S L} {D : R.Twist} {b : ι → ℝ}

theorem accepted (h : X.Route Y t f F z y x D b) (r : ℝ) :
    t.Accepts r (X.g.ports 0) (Y.g.ports 0) (Flex.arena A B F) (X.printG Y f)
      (Flex.expand z) (Flex.expand y) (fun i => Flex.expand (x i))
      (fun _ => D) (fun _ => b) (r * t.outside D b) where
  source := X.bounded
  target := Y.bounded
  layout := layout (h.mean.linear Flex.expand)
  zscores := z.scores h.zscores
  yscores := y.scores h.yscores
  xscores i := (x i).scores (h.xscores i)
  zruns := z.runs _ _ h.zruns
  yruns e := y.runs _ _ (h.yruns e)
  xruns i := by
    erw [funext (X.show_print Y (t.spot i) f)]
    exact (x i).runs _ _ (h.xruns i)
  symmetric := .const _
  budget := X.budget Y h.budget
  pays j := by rw [score (h.mean.linear Flex.expand)]

variable [Finite L]

def nightMean (q : System W N) (f : L → Mor X.obj Y.obj) (v : W)
    (d : Ticket A B N L) : EReal :=
  eIntegral (q.world v).law (fun w => wExtend (X.night Y q f v w d))

private theorem night_expand (q : System W N) (v : W) (o : Apt N) (a : S → Apt N) :
    X.nightMean Y q f v (.make F a z) =
      q.expected v (X.g.ports 0) (Y.g.ports 0) (Flex.arena A B F) (Flex.home A B o a)
        (X.printG Y f) (Flex.expand z) := by
  unfold nightMean System.expected
  refine congrArg _ (funext fun w => congrArg _ ?_)
  erw [night_eq,Price.placed,Flex.format]
  rfl

private theorem day_expand (q : System W N) (c) (o : Apt N) (a : S → Apt N) :
    X.day Y q f c (.make F a z) =
      q.gen.placed ((X.g.ports 0).paint c) ((Y.g.ports 0).paint c)
        (Flex.arena A B F) (Flex.home A B o a) (X.printG Y f) (Flex.expand z) := by
  rw [day,Price.placed,Flex.format]
  rfl

theorem voyage [Nontrivial N] {q : System W N} {r} (hq : q.Law r)
    (h : X.Route Y t f F z y x D b) (a : S → Apt N) :
    ↑t.total * wExtend (X.day Y q f t.color (.make F a z)) ≤
      ↑t.bonus * wExtend (X.day Y q f 0 (.make F a y)) +
      (∑ i, ↑(t.wt i) * X.nightMean Y q f (t.spot i) (.make F a (x i))) +
      ↑(r * t.outside D b) := by
  obtain ⟨c,d,cd⟩ := exists_pair_ne N
  let o : Apt N := ⟨c,d,cd⟩
  simp_rw [day_expand X Y q _ o, night_expand X Y q _ o]
  exact hq.pf (X.accepted Y h r) _

end Stair

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
