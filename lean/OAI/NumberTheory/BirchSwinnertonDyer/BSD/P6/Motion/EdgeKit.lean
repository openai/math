module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Functors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Interface of motion tests

We will apply this on a compact placement set `D`, with actions built
from the masks of a path. The precision quotient of edge arrows is a
bimodule (`edge`) on each vertex category. Its interface includes
reindexing, external products on disjoint supports and distinguished
actions on free objects of placement-independent size.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v u

namespace BSD.P6.Motion
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C]

/-- Parameters for a motion test with row index set `I`.
The full index set is `I × D`. -/
structure Base (W : C) (I : Type) where
  u : I → ℝ
  prec : I → ℝ := fun _ => 0
  strict : Bool := true
  S : Subalgebra ℝ (End W) := ⊤

variable {W : C} {I J K : Type}

abbrev row (f : J → I) {D : Type} (p : J × D) : I × D := (f p.1, p.2)

namespace Base
variable (A : Base W I)

abbrev arch (D : Type) : Arch W (I × D) where
  u p := A.u p.1
  prec p := A.prec p.1
  strict := A.strict
  S _ := A.S.toSubring

abbrev pull (f : J → I) : Base W J where
  u j := A.u (f j)
  prec j := A.prec (f j)
  strict := A.strict
  S := A.S

abbrev exact : Base W I := { A with strict := true, prec := fun _ => 0 }

abbrev withSupport (S : Subalgebra ℝ (End W)) : Base W I := { A with S := S }

/-- Reindexing and possibly weakening. -/
structure Change (f : J → I) (B : Base W J) : Prop where
  poly : Poly B.u (fun j => A.u (f j))
  support : A.S ≤ B.S
  precision : A.strict = false → B.strict = false ∧ ∀ j, B.prec j ≤ A.prec (f j)

theorem Change.refl : A.Change (fun i => i) A :=
  ⟨.refl _, le_rfl, fun h => ⟨h,fun _ => le_rfl⟩⟩

theorem changePull (f : J → I) : A.Change f (A.pull f) :=
  ⟨.refl _, le_rfl, fun h => ⟨h,fun _ => le_rfl⟩⟩

theorem fromExact : A.exact.Change (fun i => i) A :=
  ⟨.refl _, le_rfl, by simp⟩

theorem changeSupport {S : Subalgebra ℝ (End W)} (h : A.S ≤ S) :
    A.Change (fun i => i) (A.withSupport S) :=
  ⟨.refl _, h, fun hs => ⟨hs, fun _ => le_rfl⟩⟩

/-- Compatible tensor factors. -/
structure External (B E : Base W I) : Prop where
  left : A.Change (fun i => i) E
  right : B.Change (fun i => i) E
  commute : ∀ a ∈ A.S, ∀ b ∈ B.S, Commute a b

abbrev Static (s : I → Log.Shape) : Prop := MSize A.u s

variable {A}

theorem Change.trans {B : Base W J} {E : Base W K} {f : J → I} {g : K → J}
    (r : A.Change f B) (s : B.Change g E) :
    A.Change (fun k => f (g k)) E where
  poly := s.poly.trans (r.poly.comp g)
  support := r.support.trans s.support
  precision h :=
    let hs := s.precision (r.precision h).1
    ⟨hs.1, fun k => (hs.2 k).trans ((r.precision h).2 (g k))⟩

theorem External.swap {B E : Base W I} (t : A.External B E) :
    B.External A E :=
  ⟨t.right,t.left,fun b hb a ha => (t.commute a ha b hb).symm⟩

theorem Change.static {B : Base W J} {f : J → I} (r : A.Change f B)
    {s : I → Log.Shape} (hs : A.Static s) : B.Static (fun j => s (f j)) :=
  r.poly.trans (hs.comp f)

theorem External.static {B E : Base W I} (t : A.External B E)
    {s z : I → Log.Shape} (hs : A.Static s) (hz : B.Static z) : E.Static (s*z) :=
  (t.left.static hs).mul (t.right.static hz)

variable [CostCat C]

theorem Change.reindex {B : Base W J} {f : J → I}
    (r : A.Change f B) (D : Type) :
    Reindex (A.arch D).ctrl (row f) (B.arch D).ctrl :=
  ((A.arch D).rePull (row f)).trans
    (((A.pull f).arch D).weaken (B.arch D) (r.poly.comp Prod.fst)
      (fun _ => r.support)
      (fun h => ⟨(r.precision h).1, fun j => (r.precision h).2 j.1⟩))

theorem External.kron {B E : Base W I} (t : A.External B E) (D : Type) :
    Kronecker (A.arch D).ctrl (B.arch D).ctrl (E.arch D).ctrl :=
  Arch.kronecker _ _ _ (t.left.reindex D) (t.right.reindex D) (fun _ => t.commute)

variable (A)
abbrev Cat (D : Type) := (A.arch D).Cat
abbrev FCat (D : Type) := FMat (A.arch D).ctrl

abbrev staticObj (D : Type) {s : I → Log.Shape} (hs : A.Static s) : A.FCat D :=
  ⟨fun p => s p.1, hs.pull Prod.fst⟩

end Base

variable [CostCat C]

/-- The edge interface. `raw` is on free shapes; `edge` below is on projectives.
External products give action on tensor factors (not tensor product of
square-zero extensions). -/
structure EdgeKit (W : C) (D : Type) where
  raw {I : Type} (A : Base W I) : Bimod.{v} (A.FCat D)
  precise {I : Type} (A : Base W I) : (raw A).Precise
  mask {I : Type} (A : Base W I) {s : I → Log.Shape} (hs : A.Static s) :
    (raw A).Hom (A.staticObj D hs) (A.staticObj D hs)
  generate {I : Type} (A : Base W I) {X Y} (a : (raw A).Hom X Y) :
    ∃ s : I → Log.Shape, ∃ hs : A.Static s, ∃ f g,
      (raw A).post ((raw A).pre f (mask A hs)) g = a
  scalar {I : Type} (A : Base W I) {s z : I → Log.Shape} (hs : A.Static s) (hz : A.Static z)
    (f : A.staticObj D hs ⟶ A.staticObj D hz)
    (hf : ∀ i (x : z i) (y : s i), ∃ c : ℝ, ∀ d, f.mat (i,d) x y = algebraMap ℝ (End W) c) :
    (raw A).Equivar f (mask A hs) (mask A hz)
  pullRaw {I J : Type} {A : Base W I} {B : Base W J} {f : J → I}
    (r : A.Change f B) : Bimod.Map (raw A) (raw B) (r.reindex D).fmat
  pullMask {I J : Type} {A : Base W I} {B : Base W J} {f : J → I}
    (r : A.Change f B) {s : I → Log.Shape} (hs : A.Static s) :
    (pullRaw r).edge (mask A hs) = mask B (r.static hs)
  tensorRaw {I : Type} {A B E : Base W I} (t : A.External B E) :
    Bimod.Map₂ (raw A) (raw B) (raw E) (t.kron D).fobj (t.kron D).fmap
  tensorMask {I : Type} {A B E : Base W I} (t : A.External B E)
    {s z : I → Log.Shape} (hs : A.Static s) (hz : B.Static z) :
    (tensorRaw t).edge (mask A hs) (mask B hz) = mask E (t.static hs hz)
  supportReflects {I : Type} (A : Base W I) {S} (h : A.S ≤ S) {X Y} :
    Function.Injective ((pullRaw (A.changeSupport h)).edge (X := X) (Y := Y))

namespace EdgeKit

variable {D : Type} (G : EdgeKit W D)

/-- Edge bimodule on controlled projectives. -/
abbrev edge (A : Base W I) : Bimod (A.Cat D) := (G.raw A).projs (G.precise A)

/-- Reindexing, support enlargement and precision reduction. -/
@[instance_reducible] def pull {A : Base W I} {B : Base W J} {f : J → I} (r : A.Change f B) :
    Bimod.Map (G.edge A) (G.edge B) (r.reindex D).functor :=
  (G.pullRaw r).projs (G.precise _) (G.precise _)

/-- External products. -/
@[instance_reducible] def tensor {A B E : Base W I} (t : A.External B E) :
    Bimod.Map₂ (G.edge A) (G.edge B) (G.edge E) (t.kron D).obj (t.kron D).map :=
  (G.tensorRaw t).projs (G.precise _) (G.precise _) (G.precise _)

attribute [simp] pullMask tensorMask

@[simp] theorem pullRaw_refl {A : Base W I} {X Y}
    (a : (G.raw A).Hom X Y) : (G.pullRaw (.refl A)).edge a = a := by
  obtain ⟨s, hs, f, g, rfl⟩ := G.generate A a
  rw [Bimod.Map.post, Bimod.Map.pre, pullMask]
  rfl

theorem pullRaw_trans {A : Base W I} {B : Base W J} {E : Base W K}
    {f : J → I} {g : K → J} (r : A.Change f B) (s : B.Change g E)
    {X Y} (a : (G.raw A).Hom X Y) :
    (G.pullRaw s).edge ((G.pullRaw r).edge a) = (G.pullRaw (r.trans s)).edge a := by
  obtain ⟨_, hs, p, q, rfl⟩ := G.generate A a
  simp only [Bimod.Map.post, Bimod.Map.pre, pullMask]
  rfl

@[simp] theorem pull_refl {A : Base W I} {X Y} (a : (G.edge A).Hom X Y) :
    (G.pull (.refl A)).edge a = a :=
  Subtype.ext (G.pullRaw_refl a.val)

theorem pull_trans {A : Base W I} {B : Base W J} {E : Base W K}
    {f : J → I} {g : K → J} (r : A.Change f B) (s : B.Change g E)
    {X Y} (a : (G.edge A).Hom X Y) :
    (G.pull s).edge ((G.pull r).edge a) = (G.pull (r.trans s)).edge a :=
  Subtype.ext (G.pullRaw_trans r s a.val)

theorem pullRaw_tensor {A B E : Base W I} {A' B' E' : Base W J} {f : J → I}
    (t : A.External B E) (t' : A'.External B' E') (r : A.Change f A')
    (s : B.Change f B') (q : E.Change f E')
    {X Y U V} (a : (G.raw A).Hom X Y) (b : (G.raw B).Hom U V) :
    (G.pullRaw q).edge ((G.tensorRaw t).edge a b) =
      (G.tensorRaw t').edge ((G.pullRaw r).edge a) ((G.pullRaw s).edge b) := by
  obtain ⟨_, ha, p, p', rfl⟩ := G.generate A a
  obtain ⟨_, hb, k, k', rfl⟩ := G.generate B b
  simp only [Bimod.Map.post, Bimod.Map.pre, Bimod.Map₂.post, Bimod.Map₂.pre,
    pullMask, tensorMask]
  rfl

theorem pull_tensor {A B E : Base W I} {A' B' E' : Base W J} {f : J → I}
    (t : A.External B E) (t' : A'.External B' E') (r : A.Change f A')
    (s : B.Change f B') (q : E.Change f E')
    {X Y U V} (a : (G.edge A).Hom X Y) (b : (G.edge B).Hom U V) :
    (G.pull q).edge ((G.tensor t).edge a b) =
      (G.tensor t').edge ((G.pull r).edge a) ((G.pull s).edge b) :=
  Subtype.ext (G.pullRaw_tensor t t' r s q a.val b.val)

end EdgeKit

end BSD.P6.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
