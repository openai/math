import OAI.Geometry.Skein.CouponArray.ActiveFactorization
import OAI.Geometry.Skein.CouponArray.VertexLabels

/-!
A map between families of arrays specifies decorated bars into each output. The induced action
respects identity and composition.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle

abbrev EdgeColor := Color (Rectangles .plain)

/-- Labeled array with all cells feasible. -/
structure Layout (P : Topology.Prism) (a : ArrayIdx) where
  frame : Labels P a
  feasible (i : Cell a) : (frame.edge i).Feasible
  pp (i : Cell a) : BackgroundPlot (frame.edge i).background

namespace Layout
variable {P Q R : Topology.Prism} {a : ArrayIdx}

lemma ext {x y : Layout P a} (e : x.frame = y.frame) : x = y := by
  cases x; cases y; cases e; rfl

def pull (x : Layout P a) (r : Q ⟶ P) : Layout Q a where
  frame := x.frame.pull r
  feasible i := (x.feasible i).pull r
  pp i := (x.pp i).reindex (Topology.Prism.piecewiseLinear r)

lemma pull_id (x : Layout P a) : x.pull (𝟙 P) = x := rfl

def color (x : Layout P a) (H : Decoration) (i : Cell a) : Color (Rectangles H) P :=
  ⟨(), (x.frame.edge i).background, x.feasible i, x.pp i⟩

abbrev edgeColor (x : Layout P a) := x.color .plain

end Layout

structure LayoutAction where
  act {P a b} (f : BarFamily P a b) : Layout P a → Layout P b
  act_id {P a} (x : Layout P a) :
    act (.id ..) x = x
  act_act {P a b c} (g : BarFamily P b c) (f : BarFamily P a b) (x : Layout P a) :
    act g (act f x) = act (f.seq g) x
  pull_act {P Q a b} (r : Q ⟶ P) (f : BarFamily P a b) (x : Layout P a) :
    (act f x).pull r = act (f.pull r) (x.pull r)

namespace LayoutAction

def layouts (v : LayoutAction) : ArraySystem where
  atP := Layout
  act := v.act
  pull r x := x.pull r
  pull_id := Layout.pull_id
  pull_pull _ _ _ := rfl
  act_id := v.act_id
  act_act := v.act_act
  pull_act := v.pull_act

variable {P Q : Topology.Prism} {a b c : ArrayIdx}

abbrev Acts (v : LayoutAction) (f : BarFamily P a b) (x : Layout P a) (y : Layout P b) :=
  v.act f x = y

variable {v : LayoutAction} {f : BarFamily P a b} {g : BarFamily P b c}
  {x : Layout P a} {y : Layout P b} {z : Layout P c}

lemma Acts.seq (a : v.Acts f x y) (b : v.Acts g y z) :
    v.Acts (f.seq g) x z := (v.act_act g f x).symm.trans ((congrArg (v.act g) a).trans b)

lemma Acts.pull (a : v.Acts f x y) (r : Q ⟶ P) :
    v.Acts (f.pull r) (x.pull r) (y.pull r) :=
  (v.pull_act r f x).symm.trans (congrArg (fun w => Layout.pull w r) a)

end LayoutAction

def selectOperation {P : Topology.Prism} {H : Decoration} {I : Type}
    (b : I → Color (Rectangles H) P) (i : I) (c : Color (Rectangles H) P) (e : b i = c) :
    Operation b c :=
  e ▸ Operation.var b i

structure ArrayAction extends LayoutAction where
  single (P : Topology.Prism) : Function.Bijective (fun x : Layout P (1, 1) => x.edgeColor (0, 0))
  available {P : Topology.Prism} (c : EdgeColor P) : Nonempty (ObjectFamily c)
  induce {P a b} {f : BarFamily P a b} {x y} (e : toLayoutAction.Acts f x y)
    (j : Cell b) : Operation x.edgeColor (y.edgeColor j)
  used {P a b} {f : BarFamily P a b} {x y} (e : toLayoutAction.Acts f x y)
    (j : Cell b) : (induce e j).used = {i | f.hit i j}
  inert {P a b} {f : BarFamily P a b} {x y} (e : toLayoutAction.Acts f x y)
    (i j) (h : f.Inert) (s : f.hit i j) :
    ∃ t : x.edgeColor i = y.edgeColor j,
      induce e j = selectOperation x.edgeColor i (y.edgeColor j) t
  pull {P Q a b} {f : BarFamily P a b} {x y} (e : toLayoutAction.Acts f x y)
    (r : Q ⟶ P) (j : Cell b) :
    induce (e.pull r) j = (induce e j).pull r
  seq {P a b c} {f : BarFamily P a b} {g : BarFamily P b c} {x y z}
    (e : toLayoutAction.Acts f x y) (e' : toLayoutAction.Acts g y z)
    (d : DisjointUses (induce e)) (k : Cell c) :
    induce (e.seq e') k = (induce e' k).sub (induce e) d

namespace ArrayAction
variable {P Q : Topology.Prism} {a b : ArrayIdx} {f : BarFamily P a b} {x : Layout P a}
  {y : Layout P b}

lemma disjointUses (v : ArrayAction) (e : v.Acts f x y) : DisjointUses (v.induce e) := by
  intro j j' i a b
  rw [v.used] at a b
  exact f.right a b

end ArrayAction

variable {P Q : Topology.Prism} {a b c : ArrayIdx}

lemma Bar.Inert.pull {f : BarFamily P a b} (h : f.Inert) (r : Q ⟶ P) : (f.pull r).Inert :=
  h.placementHom ..

abbrev Layout.Cast (x : Layout P a) := ∀ i, ObjectFamily (x.edgeColor i)

lemma ArrayAction.induce_id (v : ArrayAction) (x : Layout P a) (j) :
    v.induce (v.act_id x) j = Operation.var x.edgeColor j :=
  let ⟨_, e⟩ := v.inert (v.act_id x) j j .id ((Bar.id_hit ..).mpr rfl)
  e

structure LabeledLayout (P : Topology.Prism) (a : ArrayIdx) where
  layout : Layout P a
  cast : layout.Cast

def LabeledLayout.pull (t : LabeledLayout P a) (r : Q ⟶ P) : LabeledLayout Q a :=
  ⟨t.layout.pull r, fun i => (t.cast i).pull r⟩

namespace ArrayAction
variable (v : ArrayAction)

def mapNames {f : BarFamily P a b} {x y} (e : v.Acts f x y) (s : x.Cast) : y.Cast :=
  fun j => (v.induce e j).evaluate s

lemma mapNames_id (x : Layout P a) (s : x.Cast) :
    v.mapNames (v.act_id x) s = s := by
  funext j; rw [mapNames, v.induce_id]; rfl

lemma mapNames_seq {f : BarFamily P a b} {g : BarFamily P b c} {x y z}
    (e : v.Acts f x y) (d : v.Acts g y z) (s : x.Cast) :
    v.mapNames (e.seq d) s = v.mapNames d (v.mapNames e s) := by
  funext j; rw [mapNames, v.seq e d (v.disjointUses e)]; rfl

lemma mapNames_pull {f : BarFamily P a b} {x y} (e : v.Acts f x y) (s : x.Cast) (r : Q ⟶ P) :
    v.mapNames (e.pull r) (fun i => (s i).pull r) =
      fun j => (v.mapNames e s j).pull r := by
  funext j; rw [mapNames, v.pull]; rfl

def actOnLayout (f : BarFamily P a b) (t : LabeledLayout P a) : LabeledLayout P b :=
  ⟨v.act f t.layout, v.mapNames (f := f) rfl t.cast⟩

lemma actOnLayout_eq (f : BarFamily P a b) (t : LabeledLayout P a)
    {y} (e : v.Acts f t.layout y) :
    v.actOnLayout f t = ⟨y, v.mapNames e t.cast⟩ := by cases e; rfl

/-- X of fully marked arrays. -/
def labeledLayouts : ArraySystem where
  atP := LabeledLayout
  act := v.actOnLayout
  pull r t := t.pull r
  pull_id _ := rfl
  pull_pull _ _ _ := rfl
  act_id t := by
    rw [v.actOnLayout_eq _ t (v.act_id _), v.mapNames_id]
  act_act g f t := by
    have e : v.Acts f t.layout (v.act f t.layout) := rfl
    have d : v.Acts g (v.act f t.layout) (v.act g (v.act f t.layout)) := rfl
    rw [v.actOnLayout_eq _ t (e.seq d), v.mapNames_seq]; rfl
  pull_act r f t := by
    have e : v.Acts f t.layout (v.act f t.layout) := rfl
    exact ((v.actOnLayout_eq _ (t.pull r) (e.pull r)).trans
      (congrArg (LabeledLayout.mk _) (v.mapNames_pull e t.cast r))).symm

end ArrayAction

end

end OAI.Geometry.Skein.CouponArray

/-! A `ArrayFamily` is a finite collection of arrays. -/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

/-! ## A small universe of finite types -/

structure IndexCodes where
  Code : Type
  El : Code → Type
  [finite (c : Code) : Finite (El c)]

attribute [instance] IndexCodes.finite

inductive IndexCodes.ExtensionCode (B : IndexCodes)
| sub (c : B.Code) (T : Set (B.El c))
| rows (c : B.Code) (n : B.El c → ℕ)
| cells (c : B.Code) (a : B.El c → ArrayIdx)

def indexCodes : ℕ → IndexCodes :=
  Nat.rec ⟨ℕ, Fin⟩ fun _ B =>
    { Code := B.ExtensionCode
      El := fun
        | .sub _ T => T
        | .rows _ n => Σ i, Fin (n i)
        | .cells _ a => Σ i, Cell (a i)
      finite := by intro c; cases c <;> dsimp <;> infer_instance }

/-- An index in a small universe of finite types. -/
structure FiniteIndex where
  level : ℕ
  code : (indexCodes level).Code

namespace FiniteIndex

def Ty (c : FiniteIndex) := (indexCodes c.level).El c.code

instance : CoeSort FiniteIndex Type := ⟨Ty⟩

instance (c : FiniteIndex) : Finite c.Ty := IndexCodes.finite _ _

def fin (n : ℕ) : FiniteIndex := ⟨0, n⟩

def sub (c : FiniteIndex) (T : Set c) : FiniteIndex :=
  ⟨c.level+1, IndexCodes.ExtensionCode.sub (B := indexCodes c.level) c.code T⟩

def rows (c : FiniteIndex) (n : c → ℕ) : FiniteIndex :=
  ⟨c.level+1, IndexCodes.ExtensionCode.rows (B := indexCodes c.level) c.code n⟩

def cells (c : FiniteIndex) (a : c → ArrayIdx) : FiniteIndex :=
  ⟨c.level+1, IndexCodes.ExtensionCode.cells (B := indexCodes c.level) c.code a⟩

end FiniteIndex

structure ArrayFamily where
  idx : FiniteIndex
  dim : idx → ArrayIdx

namespace ArrayFamily

abbrev Cells (A : ArrayFamily) := Σ i : A.idx, Cell (A.dim i)

def empty : ArrayFamily := ⟨.fin 0, fun _ => (1, 1)⟩

def singleton (a : ArrayIdx) : ArrayFamily := ⟨.fin 1, fun _ => a⟩

abbrev only : Fin 1 := 0

abbrev unit := singleton (1, 1)

abbrev unitCell : Cell (1, 1) := (0, 0)

abbrev star : unit.Cells := ⟨only, unitCell⟩

def band (I : FiniteIndex) : ArrayFamily := ⟨I, fun _ => (1, 1)⟩

theorem singleton_idx_eq_only {a} (i : (singleton a).idx) : i = only :=
  @Subsingleton.elim (Fin 1) _ _ _

theorem unique_pin (i : Cell (1, 1)) : i = unitCell :=
  @Subsingleton.elim (Fin 1 × Fin 1) _ _ _

theorem unique_star (i : unit.Cells) : i = star := by
  rcases i with ⟨i, c⟩
  obtain rfl := singleton_idx_eq_only i
  obtain rfl := unique_pin c
  rfl

def bandCells (I : FiniteIndex) : I ≃ (band I).Cells where
  toFun i := ⟨i, unitCell⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := Sigma.ext rfl (heq_of_eq (unique_pin _).symm)

end ArrayFamily

structure DecoratedBar (H : Decoration) (P : Topology.Prism) (a b : ArrayIdx) where
  bar : BarFamily P a b
  decorationAt {i j} : bar.hit i j → H.Plot P

variable {H : Decoration} {P Q R : Topology.Prism} {a b c d : ArrayIdx}

namespace DecoratedBar

def plain (H : Decoration) (f : BarFamily P a b) : DecoratedBar H P a b :=
  ⟨f, fun _ => 1⟩

theorem ext {v w : DecoratedBar H P a b} (e : v.bar = w.bar)
    (h : ∀ {i j} (p : v.bar.hit i j) (q : w.bar.hit i j), v.decorationAt p = w.decorationAt q) :
    v = w := by
  cases v; cases w; cases e
  congr
  funext i j p
  exact h p p

abbrev id (H : Decoration) (P : Topology.Prism) (a : ArrayIdx) : DecoratedBar H P a a :=
  plain H (.id ..)

def pull (v : DecoratedBar H P a b) (r : Q ⟶ P) : DecoratedBar H Q a b :=
  ⟨v.bar.pull r, fun p => (v.decorationAt p).shift r⟩

def seq (v : DecoratedBar H P a b) (w : DecoratedBar H P b c) : DecoratedBar H P a c :=
  ⟨v.bar.seq w.bar, fun p =>
    let h := ((v.bar.seq_hit w.bar ..).mp p).choose_spec
    w.decorationAt h.2 * v.decorationAt h.1⟩

theorem decorationAt_seq (v : DecoratedBar H P a b) (w : DecoratedBar H P b c) {i j k}
    (p : v.bar.hit i j) (q : w.bar.hit j k) :
    (v.seq w).decorationAt ((v.bar.seq_hit w.bar i k).mpr ⟨j, p, q⟩) =
      w.decorationAt q * v.decorationAt p := by
  have h : ∃ l, v.bar.hit i l ∧ w.bar.hit l k := ⟨j, p, q⟩
  have e := v.bar.right p h.choose_spec.1
  subst j
  rfl

theorem id_seq (v : DecoratedBar H P a b) : (id ..).seq v = v := by
  refine ext v.bar.id_seq ?_
  intro i j _ q
  exact (decorationAt_seq (id ..) v ((Bar.id_hit ..).mpr rfl) q).trans (mul_one _)

theorem seq_id (v : DecoratedBar H P a b) : v.seq (.id ..) = v := by
  refine ext v.bar.seq_id ?_
  intro i j _ q
  exact (decorationAt_seq v (id ..) q ((Bar.id_hit ..).mpr rfl)).trans (one_mul _)

theorem assoc (v : DecoratedBar H P a b) (w : DecoratedBar H P b c) (t : DecoratedBar H P c d) :
    (v.seq w).seq t = v.seq (w.seq t) := by
  refine ext (v.bar.assoc ..) ?_
  intro i l h _
  obtain ⟨k, hk, r⟩ := ((v.seq w).bar.seq_hit t.bar ..).mp h
  obtain ⟨j, p, q⟩ := (v.bar.seq_hit w.bar ..).mp hk
  rw [decorationAt_seq _ t hk r, decorationAt_seq v w p q,
    decorationAt_seq v (w.seq t) p ((w.bar.seq_hit t.bar ..).mpr ⟨k, q, r⟩), decorationAt_seq w t q r, mul_assoc]

theorem pull_seq (v : DecoratedBar H P a b) (w : DecoratedBar H P b c) (r : Q ⟶ P) :
    (v.seq w).pull r = (v.pull r).seq (w.pull r) := rfl

def TrivialMap (v : DecoratedBar H P a b) := ∀ ⦃i j⦄ (p : v.bar.hit i j), v.decorationAt p = 1

variable {v : DecoratedBar H P a b} {w : DecoratedBar H P b c}

theorem TrivialMap.pull (h : v.TrivialMap) (r : Q ⟶ P) : (v.pull r).TrivialMap :=
  fun _ _ p => congrArg (fun x => Decoration.Plot.shift x r) (h p)

theorem TrivialMap.seq (h : v.TrivialMap) (k : w.TrivialMap) : (v.seq w).TrivialMap := by
  intro i l p
  obtain ⟨j, x, y⟩ := (v.bar.seq_hit w.bar ..).mp p
  rw [decorationAt_seq v w x y, h, k, mul_one]

theorem TrivialMap.ext {v' : DecoratedBar H P a b} (h : v.TrivialMap) (h' : v'.TrivialMap)
    (e : v.bar = v'.bar) : v = v' :=
  DecoratedBar.ext e (fun p q => (h p).trans (h' q).symm)

theorem plain_seq (H : Decoration) (f : BarFamily P a b) (g : BarFamily P b c) :
    (plain H f).seq (plain H g) = plain H (f.seq g) :=
  TrivialMap.ext (.seq (fun _ _ _ => rfl) (fun _ _ _ => rfl)) (fun _ _ _ => rfl) rfl

def Select (v : DecoratedBar H P a b) := v.bar.Inert ∧ v.TrivialMap

theorem Select.id : (id H P a).Select := ⟨.id, fun _ _ _ => rfl⟩

theorem Select.seq (h : v.Select) (k : w.Select) : (v.seq w).Select :=
  ⟨h.1.seq k.1, h.2.seq k.2⟩

theorem Select.pull (h : v.Select) (r : Q ⟶ P) : (v.pull r).Select :=
  ⟨h.1.pull r, h.2.pull r⟩

end DecoratedBar

structure Component (H : Decoration) (P : Topology.Prism) (A : ArrayFamily) (b : ArrayIdx) where
  src : A.idx
  decoratedBar : DecoratedBar H P (A.dim src) b

structure ArrayMap (H : Decoration) (P : Topology.Prism) (A B : ArrayFamily) where
  part (j : B.idx) : Component H P A (B.dim j)

variable {A B C D : ArrayFamily}

namespace ArrayMap

theorem ext {f g : ArrayMap H P A B} (h : ∀ j, f.part j = g.part j) : f = g := by
  cases f; cases g; cases funext h; rfl

abbrev src (f : ArrayMap H P A B) (j : B.idx) := (f.part j).src

abbrev decoratedBar (f : ArrayMap H P A B) (j : B.idx) := (f.part j).decoratedBar

abbrev bar (f : ArrayMap H P A B) (j : B.idx) := (f.decoratedBar j).bar

def id (H : Decoration) (P : Topology.Prism) (A : ArrayFamily) : ArrayMap H P A A :=
  ⟨fun j => ⟨j, .id ..⟩⟩

def seq (f : ArrayMap H P A B) (g : ArrayMap H P B C) : ArrayMap H P A C :=
  ⟨fun k => ⟨_, (f.decoratedBar (g.src k)).seq (g.decoratedBar k)⟩⟩

def pull (f : ArrayMap H P A B) (r : Q ⟶ P) : ArrayMap H Q A B :=
  ⟨fun j => ⟨_, (f.decoratedBar j).pull r⟩⟩

theorem id_seq (f : ArrayMap H P A B) : (id ..).seq f = f :=
  ext fun j => congrArg (Component.mk _) (f.decoratedBar j).id_seq

theorem seq_id (f : ArrayMap H P A B) : f.seq (.id ..) = f :=
  ext fun j => congrArg (Component.mk _) (f.decoratedBar j).seq_id

theorem assoc (f : ArrayMap H P A B) (g : ArrayMap H P B C) (h : ArrayMap H P C D) :
    (f.seq g).seq h = f.seq (g.seq h) :=
  ext fun _ => congrArg (Component.mk _) (DecoratedBar.assoc ..)

theorem pull_pull (f : ArrayMap H P A B) (r : Q ⟶ P) (s : R ⟶ Q) :
    (f.pull r).pull s = f.pull (s ≫ r) := rfl

theorem seq_pull (f : ArrayMap H P A B) (g : ArrayMap H P B C) (r : Q ⟶ P) :
    (f.seq g).pull r = (f.pull r).seq (g.pull r) := rfl

def hit (f : ArrayMap H P A B) (x : A.Cells) (y : B.Cells) : Prop :=
  ∃ i, (f.bar y.1).hit i y.2 ∧ x = ⟨f.src y.1, i⟩

variable {f : ArrayMap H P A B} {g : ArrayMap H P B C} {x : A.Cells} {y : B.Cells} {z : C.Cells}

theorem src_hit (h : f.hit x y) : x.1 = f.src y.1 := by
  rcases h with ⟨i, _, rfl⟩; rfl

theorem hit_iff (f : ArrayMap H P A B) (y : B.Cells) (i) :
    f.hit ⟨f.src y.1, i⟩ y ↔ (f.bar y.1).hit i y.2 := by
  simp [hit]

theorem unique_hit {y' : B.Cells} (h : f.hit x y) (h' : f.hit x y') (e : y.1 = y'.1) :
    y = y' := by
  rcases h with ⟨i, hi, rfl⟩
  rcases y with ⟨j, a⟩; rcases y' with ⟨k, b⟩; cases e
  obtain rfl := (f.bar j).right hi ((f.hit_iff ..).mp h')
  rfl

theorem id_hit (x y : A.Cells) : (id H P A).hit x y ↔ x = y := by
  simp [hit, id, bar, decoratedBar, src, DecoratedBar.id, DecoratedBar.plain]

theorem seq_hit (f : ArrayMap H P A B) (g : ArrayMap H P B C) (x z) :
    (f.seq g).hit x z ↔ ∃ y, f.hit x y ∧ g.hit y z := by
  constructor
  · rintro ⟨i, h, rfl⟩
    obtain ⟨j, h, k⟩ := ((f.bar (g.src z.1)).seq_hit (g.bar z.1) ..).mp h
    exact ⟨⟨_, j⟩, ⟨i, h, rfl⟩, j, k, rfl⟩
  · rintro ⟨y, h, j, k, rfl⟩
    rcases h with ⟨i, h, rfl⟩
    exact ⟨i, ((f.bar _).seq_hit (g.bar _) ..).mpr ⟨j, h, k⟩, rfl⟩

def decorationAt (f : ArrayMap H P A B) (h : f.hit x y) : H.Plot P :=
  (f.decoratedBar y.1).decorationAt h.choose_spec.1

theorem decorationAt_hit (f : ArrayMap H P A B) (y : B.Cells) {i}
    (h : (f.bar y.1).hit i y.2) :
    f.decorationAt ((f.hit_iff y i).mpr h) = (f.decoratedBar y.1).decorationAt h := by
  have p := (f.hit_iff y i).mpr h
  suffices ∀ j (k : (f.bar y.1).hit j y.2),
      (⟨f.src y.1, i⟩ : A.Cells) = ⟨f.src y.1, j⟩ →
      (f.decoratedBar y.1).decorationAt k = (f.decoratedBar y.1).decorationAt h from
    this _ p.choose_spec.1 p.choose_spec.2
  rintro _ _ e
  cases e
  rfl

theorem decorationAt_seq (h : f.hit x y) (k : g.hit y z) :
    (f.seq g).decorationAt ((seq_hit f g x z).mpr ⟨y, h, k⟩) =
      g.decorationAt k * f.decorationAt h := by
  rcases k with ⟨j, k, rfl⟩
  rcases h with ⟨i, h, rfl⟩
  have p : ((f.seq g).bar z.1).hit i z.2 :=
    ((f.bar _).seq_hit (g.bar _) ..).mpr ⟨j, h, k⟩
  rw [decorationAt_hit _ z p, decorationAt_hit g z k, decorationAt_hit f ⟨_, j⟩ h]
  exact DecoratedBar.decorationAt_seq _ _ h k

def Linear (f : ArrayMap H P A B) : Prop :=
  ∀ ⦃x y y'⦄, f.hit x y → f.hit x y' → y = y'

theorem linear_of_injective (e : Function.Injective f.src) : f.Linear :=
  fun _ _ _ h k => unique_hit h k (e ((src_hit h).symm.trans (src_hit k)))

theorem Linear.id : (id H P A).Linear :=
  linear_of_injective (fun _ _ h => h)

theorem Linear.seq (hf : f.Linear) (hg : g.Linear) : (f.seq g).Linear := by
  intro _ _ _
  rw [seq_hit, seq_hit]
  rintro ⟨_, p, q⟩ ⟨_, p', q'⟩
  obtain rfl := hf p p'
  exact hg q q'

theorem Linear.pull (hf : f.Linear) (r : Q ⟶ P) : (f.pull r).Linear := hf

/-- Uses every input cell. -/
def Exhaust (f : ArrayMap H P A B) : Prop :=
  ∀ x, ∃ y, f.hit x y

theorem Exhaust.id : (id H P A).Exhaust := fun _ => ⟨_, (id_hit ..).mpr rfl⟩

theorem Exhaust.cancel (hg : g.Exhaust) (h : (f.seq g).Linear) : f.Linear := by
  intro x y y' p p'
  obtain ⟨z, q⟩ := hg y
  obtain ⟨z', q'⟩ := hg y'
  obtain rfl := h ((seq_hit ..).mpr ⟨_, p, q⟩) ((seq_hit ..).mpr ⟨_, p', q'⟩)
  exact unique_hit p p' ((src_hit q).trans (src_hit q').symm)

def Select (f : ArrayMap H P A B) : Prop := ∀ j, (f.decoratedBar j).Select

theorem Select.id : (id H P A).Select := fun _ => .id

theorem Select.seq (hf : f.Select) (hg : g.Select) : (f.seq g).Select :=
  fun j => (hf _).seq (hg j)

theorem Select.pull (hf : f.Select) (r : Q ⟶ P) : (f.pull r).Select :=
  fun _ => (hf _).pull r

theorem Select.left (hf : f.Select) (y : B.Cells) : ∃! x, f.hit x y := by
  obtain ⟨i, h, u⟩ := (hf y.1).1.left y.2
  exact ⟨_, (hit_iff ..).mpr h, fun _ ⟨j, k, e⟩ => e.trans (by rw [u j k])⟩

theorem Select.cancel (hf : f.Select) (h : (f.seq g).Linear) : g.Linear := by
  intro y z z' q q'
  obtain ⟨x, p, _⟩ := hf.left y
  exact h ((seq_hit ..).mpr ⟨_, p, q⟩) ((seq_hit ..).mpr ⟨_, p, q'⟩)

theorem Select.decorationAt (hf : f.Select) (p : f.hit x y) : f.decorationAt p = 1 := (hf _).2 _

open ArrayFamily

/-- Any list of cell extractions. -/
def selectCells (H : Decoration) (P : Topology.Prism) {I : FiniteIndex} (u : I → A.Cells) :
    ArrayMap H P A (band I) :=
  ⟨fun j => ⟨(u j).1, .plain H (.cell _ _ (u j).2)⟩⟩

variable {I : FiniteIndex} (u : I → A.Cells)

theorem pins_hit (x : A.Cells) (y : (band I).Cells) :
    (selectCells H P u).hit x y ↔ x = u y.1 := by
  change (∃ i, (Bar.cell (Disk P) (Height P) (u y.1).2).hit i y.2 ∧ x = ⟨_, i⟩) ↔ _
  simp [Bar.cell_hit]

theorem select_pins : (selectCells H P u).Select :=
  fun _ => ⟨Bar.inert_cell _, fun _ _ _ => rfl⟩

theorem linear_pins (h : Function.Injective u) : (selectCells H P u).Linear := by
  intro x y y' p q
  apply unique_hit p q
  rw [pins_hit] at p q
  exact h (p.symm.trans q)

theorem Select.pins (h : f.Select) (t : I → B.Cells) (k : ∀ j, f.hit (u j) (t j)) :
    f.seq (selectCells H P t) = selectCells H P u := by
  apply ext
  intro j
  change ⟨_, (f.decoratedBar (t j).1).seq (.plain H (.cell _ _ (t j).2))⟩ =
    (⟨(u j).1, .plain H (.cell _ _ (u j).2)⟩ : Component H P A (1, 1))

  obtain ⟨i, p, e⟩ := k j
  rw [e]
  apply congrArg (Component.mk _)
  exact DecoratedBar.TrivialMap.ext (.seq (h _).2 (fun _ _ _ => rfl)) (fun _ _ _ => rfl)
    ((h _).1.cell p)

abbrev cell (H : Decoration) (P : Topology.Prism) (x : A.Cells) : ArrayMap H P A unit :=
  selectCells H P (I := .fin 1) (fun _ => x)

theorem cell_hit (x x' : A.Cells) (y : unit.Cells) :
    (cell H P x).hit x' y ↔ x' = x := pins_hit _ _ _

theorem select_cell (x : A.Cells) : (cell H P x).Select := select_pins _

theorem linear_cell (x : A.Cells) : (cell H P x).Linear :=
  linear_pins _ (fun _ _ _ => @Subsingleton.elim (Fin 1) _ _ _)

theorem Select.cell (hf : f.Select) (p : f.hit x y) :
    f.seq (cell H P y) = cell H P x :=
  Select.pins _ hf _ (fun _ => p)

end ArrayMap

namespace ArraySystem

variable (X : ArraySystem)

abbrev Arrays (P : Topology.Prism) (A : ArrayFamily) := ∀ i, X.atP P (A.dim i)

def mapArrays (f : ArrayMap H P A B) (x : X.Arrays P A) : X.Arrays P B :=
  fun j => X.act (f.bar j) (x (f.src j))

def pullArrays (r : Q ⟶ P) (x : X.Arrays P A) : X.Arrays Q A := fun i => X.pull r (x i)

theorem verticalBar_id (x : X.Arrays P A) : X.pullArrays (𝟙 _) x = x :=
  funext fun _ => X.pull_id _

theorem verticalBar_verticalBar (s : R ⟶ Q) (r : Q ⟶ P) (x : X.Arrays P A) :
    X.pullArrays s (X.pullArrays r x) = X.pullArrays (s ≫ r) x :=
  funext fun _ => X.pull_pull ..

theorem mapArrays_id (H : Decoration) (x : X.Arrays P A) : X.mapArrays (.id H P A) x = x :=
  funext fun _ => X.act_id _

theorem mapArrays_mapArrays (g : ArrayMap H P B C) (f : ArrayMap H P A B) (x : X.Arrays P A) :
    X.mapArrays g (X.mapArrays f x) = X.mapArrays (f.seq g) x :=
  funext fun _ => X.act_act ..

theorem pullArrays_mapArrays (r : Q ⟶ P) (f : ArrayMap H P A B) (x : X.Arrays P A) :
    X.pullArrays r (X.mapArrays f x) = X.mapArrays (f.pull r) (X.pullArrays r x) :=
  funext fun _ => X.pull_act ..

variable {X} {Y : ArraySystem}

def Hom.maps (h : X ⟶ Y) (x : X.Arrays P A) : Y.Arrays P A := fun i => h.on (x i)

theorem Hom.maps_mapArrays (h : X ⟶ Y) (f : ArrayMap H P A B) (x : X.Arrays P A) :
    h.maps (X.mapArrays f x) = Y.mapArrays f (h.maps x) :=
  funext fun _ => h.act ..

theorem Hom.maps_verticalBar (h : X ⟶ Y) (r : Q ⟶ P) (x : X.Arrays P A) :
    h.maps (X.pullArrays r x) = Y.pullArrays r (h.maps x) :=
  funext fun _ => h.pull ..

end ArraySystem

end

end OAI.Geometry.Skein.CouponArray
