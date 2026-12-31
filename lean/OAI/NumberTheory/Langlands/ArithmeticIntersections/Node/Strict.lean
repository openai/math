module

public import OAI.NumberTheory.Langlands.LabelRows
public import OAI.NumberTheory.Langlands.Row.Limit.RowLimit

/-!
# Strictifying the row diagram

To take the node limit, we use the ordinary row-limit LMS theorem. Care
is needed: labelled sums involve arbitrary gate choices, not strictly
compatible with taking representatives. Our route is to strictify. Here
and in `Mesh.StrictLimit` we give a criterion constructing the row limit via a
strict diagram on row arrows. Construction of this strict diagram in the
case we need will be separate.

The target object of each row is given by evaluating its expression
(`LabelCat` keeps the free object syntax). We assert eventual compatibility
of arrow maps with composition, biproduct and tensor structure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open Filter LabelCat
open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C] {G : SG.{0,0}}
variable (u : Ultrafilter I) (L : LabelCat C G) [L.Law]
variable (D : I → Ac.{0}) [∀ i, Tensor (D i)] [∀ i, Rows (D i)]

/-- Levelwise assignment of atoms of the labelled category. -/
abbrev Assignment (_L : LabelCat C G) (D : I → Ac.{0}) := ∀ i, C → G → D i

namespace Assignment

variable {L D}
omit [Rows C] [L.Law] [∀ i, Rows (D i)] in
@[instance_reducible] def eval (k : Assignment L D) (X : L.cat) (i) : D i :=
  Expr.eval (k i) (Obj.expr X)

/-- Arrow array type (at object level). -/
abbrev Arrow (k : Assignment L D) (X Y : L.cat) :=
  ∀ i, Mor (k.eval X i) (k.eval Y i)

end Assignment

/-- Data part of a strict row-level realization in an ultrapower. -/
structure Mesh where
  atom : Assignment L D
  grade (A : Row L.cat) (i) : Rows.Grade (D i)
  map (A B : Row L.cat) (i) :
    Mor A.obj B.obj →+ Mor (atom.eval A.obj i) (atom.eval B.obj i)

namespace Mesh
variable {L D}

/-- Strict mesh laws generating row-structural compatibility. -/
structure Strict (M : Mesh L D) : Prop where
  active_dim (A) : ∀ᶠ i in u,
    Rows.Active (M.grade A i) (M.atom.eval A.obj i) ∧
    Rows.dim (M.grade A i) (M.atom.eval A.obj i) = A.dim
  same {A B} (h : Row.Same A B) : ∀ᶠ i in u, M.grade A i = M.grade B i
  one : ∀ᶠ i in u, M.grade 1 i = 1
  mul (A B) : ∀ᶠ i in u, M.grade (A * B) i = M.grade A i * M.grade B i
  sum {A B} (h : Row.Same A B) : ∀ᶠ i in u, M.grade h.sum i = M.grade A i
  id (A) : ∀ᶠ i in u, M.map A A i (aid _) = aid _
  seq (A B E : Row L.cat) (f : Mor A.obj B.obj) (g : Mor B.obj E.obj) :
    ∀ᶠ i in u, M.map A E i (f ≫ₐ g) = M.map A B i f ≫ₐ M.map B E i g
  tensor (A B E H : Row L.cat) (f : Mor A.obj B.obj) (g : Mor E.obj H.obj) :
    ∀ᶠ i in u, M.map (A * E) (B * H) i (f ⊗ₐ g) = M.map A B i f ⊗ₐ M.map E H i g
  inl {A B} (h : Row.Same A B) : ∀ᶠ i in u, M.map A h.sum i bip.inl = bip.inl
  inr {A B} (h : Row.Same A B) : ∀ᶠ i in u, M.map B h.sum i bip.inr = bip.inr
  assoc (A B E) : ∀ᶠ i in u,
    M.map (A * B * E) (A * (B * E)) i (tAssoc _ _ _).hom = (tAssoc _ _ _).hom
  braid (A B) : ∀ᶠ i in u, M.map (A * B) (B * A) i (tBraid _ _).hom = (tBraid _ _).hom
  lunit (A) : ∀ᶠ i in u, M.map (1 * A) A i (tLUnit _).hom = (tLUnit _).hom
  runit (A) : ∀ᶠ i in u, M.map (A * 1) A i (tRUnit _).hom = (tRUnit _).hom

namespace Strict
variable {u} {M : Mesh L D} {A B E H : Row L.cat}

/-- A row arrow is painted by this array. -/
def Paint (_ : M.Strict u) (A B : Row L.cat) (f : Mor A.obj B.obj)
    (x : M.atom.Arrow A.obj B.obj) : Prop :=
  ∀ᶠ i in u, M.map A B i f = x i

variable (S : M.Strict u)

lemma map_paint (f : Mor A.obj B.obj) : S.Paint A B f (fun i => M.map A B i f) :=
  .of_forall fun _ => rfl

lemma zero (A B) : S.Paint A B 0 (fun _ => 0) :=
  .of_forall fun _ => map_zero _

lemma pid (A) : S.Paint A A (aid _) (fun _ => aid _) := S.id A

lemma pinl (h : A.Same B) : S.Paint A h.sum bip.inl (fun _ => bip.inl) := S.inl h
lemma pinr (h : A.Same B) : S.Paint B h.sum bip.inr (fun _ => bip.inr) := S.inr h

namespace Paint
variable {S}

lemma seq {f x g y} (p : S.Paint A B f x) (q : S.Paint B E g y) :
    S.Paint A E (f ≫ₐ g) (fun i => x i ≫ₐ y i) := by
  filter_upwards [p, q, S.seq A B E f g] with i hp hq h
  rw [h, hp, hq]

lemma tensor {f x g y} (p : S.Paint A B f x) (q : S.Paint E H g y) :
    S.Paint (A * E) (B * H) (f ⊗ₐ g) (fun i => x i ⊗ₐ y i) := by
  filter_upwards [p, q, S.tensor A B E H f g] with i hp hq h
  rw [h, hp, hq]
  rfl

lemma add {f x g y} (p : S.Paint A B f x) (q : S.Paint A B g y) :
    S.Paint A B (f + g) (fun i => x i + y i) := by
  filter_upwards [p, q] with i hp hq
  rw [map_add, hp, hq]

lemma of_in (h : A.Same B) {f : Mor h.sum.obj E.obj} {x : M.atom.Arrow h.sum.obj E.obj}
    (l : S.Paint A E (bip.inl ≫ₐ f) (fun i => bip.inl ≫ₐ x i))
    (r : S.Paint B E (bip.inr ≫ₐ f) (fun i => bip.inr ≫ₐ x i)) :
    S.Paint h.sum E f x := by
  filter_upwards [l, r, S.inl h, S.inr h, S.seq A h.sum E bip.inl f, S.seq B h.sum E bip.inr f]
    with i pl pr il ir sl sr
  rw [sl, il] at pl
  rw [sr, ir] at pr
  exact bip.ext_out pl pr

lemma congr {f x g y} (p : S.Paint A B f x) (h : g = f) (k : ∀ i, y i = x i) :
    S.Paint A B g y := by rwa [h, funext k]

end Paint

lemma pfst (h : A.Same B) : S.Paint h.sum A bip.fst (fun _ => bip.fst) := by
  apply Paint.of_in h
  · exact (S.pid A).congr (bip.inl_fst ..) (fun _ => bip.inl_fst ..)
  · exact (S.zero B A).congr (bip.inr_fst ..) (fun _ => bip.inr_fst ..)

lemma psnd (h : A.Same B) : S.Paint h.sum B bip.snd (fun _ => bip.snd) := by
  apply Paint.of_in h
  · exact (S.zero A B).congr (bip.inl_snd ..) (fun _ => bip.inl_snd ..)
  · exact (S.pid B).congr (bip.inr_snd ..) (fun _ => bip.inr_snd ..)

namespace Paint
variable {S}
lemma lift (h : A.Same B) {f x g y} (p : S.Paint E A f x) (q : S.Paint E B g y) :
    S.Paint E h.sum (bip.lift f g) (fun i => bip.lift (x i) (y i)) :=
  (p.seq (S.pinl h)).add (q.seq (S.pinr h))

lemma map (h : A.Same B) (k : E.Same H) {f x g y} (p : S.Paint A E f x) (q : S.Paint B H g y) :
    S.Paint h.sum k.sum (bip.map f g) (fun i => bip.map (x i) (y i)) :=
  lift k ((S.pfst h).seq p) ((S.psnd h).seq q)
end Paint

lemma swap (h : A.Same B) :
    S.Paint h.sum h.symm.sum (bip.swap _ _).hom (fun _ => (bip.swap _ _).hom) :=
  (S.psnd h).lift _ (S.pfst h)

lemma sumAssoc (h : A.Same B) (k : B.Same E) :
    S.Paint (h.sumLeft k).sum (h.sumRight k).sum (bip.assoc _ _ _).hom
      (fun _ => (bip.assoc _ _ _).hom) :=
  Paint.lift _ ((S.pfst (h.sumLeft k)).seq (S.pfst h))
    (Paint.lift k ((S.pfst (h.sumLeft k)).seq (S.psnd h)) (S.psnd _))

lemma shear (A) :
    S.Paint (Row.Same.refl A).sum (Row.Same.refl A).sum (bip.shear (aid _)).hom
      (fun _ => (bip.shear (aid _)).hom) :=
  Paint.lift _ (S.pfst _) ((S.psnd _).add ((S.pfst _).seq (S.pid _)))

lemma sumMul (h : A.Same B) (E) :
    S.Paint (h.sum * E) (h.mul (.refl E)).sum
      ((tRight _).bipIso _ _).hom (fun _ => ((tRight _).bipIso _ _).hom) :=
  Paint.lift _ ((S.pfst h).tensor (S.pid E)) ((S.psnd h).tensor (S.pid E))

lemma mulSum (A) (h : B.Same E) :
    S.Paint (A * h.sum) ((Row.Same.refl A).mul h).sum
      ((tLeft _).bipIso _ _).hom (fun _ => ((tLeft _).bipIso _ _).hom) :=
  Paint.lift _ ((S.pid A).tensor (S.pfst h)) ((S.pid A).tensor (S.psnd h))

end Strict
end Mesh
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
