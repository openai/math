module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Half
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Hom

/-!
# Bidiagrams, iterated sections and Fubini

We first work abstractly with bidiagrams (diagrams in the left and right
blocks of axes, the actions commuting). This file defines taking sections
in one variable: given correctness on the right (`Ready`), for each
right width `V`, get a left diagram `row V`. Taking sections on the
left too gives iterated sections. Under correctness again these enjoy
a universal property implying the Fubini theorem.

The main example, at the end of this file, is `d.bi s` for `d` on the
total axes. We construct a map from its sections into iterated sections.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

/-! ## Bidiagrams -/

/-- Diagram in two variables. -/
structure BiRep (P : Shape) (Q : Shape) (C : Stage) where
  right (i : P.Vtx) : Rep Q C
  map {i i'} (a) (h : P.Has i a i') : right i ⟶ᵣ right i'
  map_one (i) : map 1 (P.has_one i) = (right i).id
  map_mul {i i' i'' a b} (h : P.Has i a i') (k : P.Has i' b i'') :
    map (a * b) (P.has_mul h k) = (map b k).comp (map a h)

variable {P : Shape} {Q : Shape} {C : Stage}

namespace BiRep

variable (B : BiRep P Q C)

@[implicit_reducible] def left (j : Q.Vtx) : Rep P C where
  obj i := (B.right i).obj j
  map a h := (B.map a h).app j
  map_one i := by rw [B.map_one]; rfl
  map_mul h k := by rw [B.map_mul h k]; rfl

def map' {j j'} (b) (k : Q.Has j b j') : B.left j ⟶ᵣ B.left j' where
  app i := (B.right i).map b k
  naturality a h := ((B.map a h).naturality b k).symm

@[implicit_reducible] def flip : BiRep Q P C where
  right := B.left
  map := B.map'
  map_one j := Rep.Hom.ext_app fun i => (B.right i).map_one j
  map_mul h k := Rep.Hom.ext_app fun i => (B.right i).map_mul h k

theorem left_flip (i) : B.flip.left i = B.right i := rfl
theorem right_flip (j) : B.flip.right j = B.left j := rfl
@[simp] theorem flip_flip : B.flip.flip = B := rfl

end BiRep

abbrev GShape (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)] :=
  FShape M ι DFace.Tiny

/-- Bidiagram on grid shapes. -/
abbrev BiG (M : MarkAlg) (ι κ : Bool → Type) [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
    (C : Stage) :=
  BiRep (GShape M ι) (GShape M κ) C

variable {M : MarkAlg}
variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]

namespace BiRep

/-! ## Rows of sections -/

section
variable {ok : DFace κ → Prop} (B : BiRep P (FShape M κ ok) C)

/-- Right restrictions as morphisms of left diagrams. -/
def resR {q q' : {f // ok f}} (k : q ≤ q') (V) :
    B.left ⟨q,V⟩ ⟶ᵣ B.left ⟨q',V⟩ :=
  B.map' 1 ⟨k, by simp⟩

theorem resR_app {q q' : {f // ok f}} (k : q ≤ q') (V) (i) :
    (B.resR k V).app i = (B.right i).res k V := rfl

/-- Right operators as morphisms of left diagrams. -/
def opR (q : {f // ok f}) (b : FLbl M κ) (V V') :
    B.left ⟨q,V⟩ ⟶ᵣ B.left ⟨q,V'⟩ where
  app i := ((B.right i).op q b).run V V'
  naturality a h := ((B.map a h).naturality_op q b V V').symm

theorem opR_app (q : {f // ok f}) (b) (V V') (i) :
    (B.opR q b V V').app i = ((B.right i).op q b).run V V' := rfl

end
variable (B : BiRep P (GShape M κ) C)

/-- Has sections for each right diagram. -/
def Ready : Prop := ∀ i, (B.right i).HasSections

namespace Ready

variable {B} (H : B.Ready)

/-- Extend on the right by sections. -/
@[implicit_reducible]
def extend : BiRep P (FShape M κ (fun _ => True)) C where
  right i := (B.right i).sections
  map a h := (H _).map (B.map a h)
  map_one i := by rw [B.map_one, (H i).map_id]
  map_mul {i i' i'' a b} h k := by
    rw [B.map_mul h k, (H i').map_comp (H i'')]

/-- Row of compatible sections on the right at width V. -/
@[implicit_reducible] def row (V : DWidth κ) : Rep P C :=
  H.extend.left ⟨⟨⊥, trivial⟩, V⟩

theorem obj_row (V) (i) :
    (H.row V).obj i = (B.right i).sect ⊥ V := rfl

/-- Evaluate at a tiny right face. -/
def eval (q : PCFace κ) (V) : H.row V ⟶ᵣ B.left ⟨q,V⟩ where
  app i := (B.right i).seval q bot_le V
  naturality a h := (H _).eval_map (B.map a h) ⊥ V q bot_le

theorem eval_app (q : PCFace κ) (V) (i) :
    (H.eval q V).app i = (B.right i).seval q bot_le V := rfl

theorem resR_eval {q q' : PCFace κ} (k : q ≤ q') (V) :
    (B.resR k V).comp (H.eval q V) = H.eval q' V :=
  Rep.Hom.ext_app fun i => (B.right i).res_eval bot_le k V

/-- Right multiplication. -/
def act (b : FLbl M κ) (V V') : H.row V ⟶ᵣ H.row V' :=
  H.extend.opR ⟨⊥,trivial⟩ b V V'

theorem act_app (b : FLbl M κ) (V V') (i) :
    (H.act b V V').app i = ((B.right i).sop ⊥ b).run V V' := rfl

theorem eval_act (q : PCFace κ) (b) (V V') :
    (H.eval q V').comp (H.act b V V') = (B.opR q b V V').comp (H.eval q V) :=
  Rep.Hom.ext_app fun i => (B.right i).eval_sop b q bot_le V V'

end Ready

/-! ## Iterated sections -/

end BiRep

namespace BiRep

variable (B : BiG M ι κ C)

/-- Compatible tuple in two variables. -/
structure Tuple (U : DWidth ι) (V : DWidth κ) (X : C.Obj) where
  app (p : PCFace ι) (q : PCFace κ) : X ⟶ₒ (B.right ⟨p,U⟩).cell q V
  compat_left {p p' : PCFace ι} (h : p ≤ p') (q : PCFace κ) :
    (B.left ⟨q,V⟩).res h U ∘ₒ app p q = app p' q
  compat_right (p : PCFace ι) {q q' : PCFace κ} (k : q ≤ q') :
    (B.right ⟨p,U⟩).res k V ∘ₒ app p q = app p q'

variable {B} {X : C.Obj} {U : DWidth ι} {V : DWidth κ}

/-- Switch order. -/
def Tuple.flip (t : B.Tuple U V X) : B.flip.Tuple V U X where
  app q p := t.app p q
  compat_left k p := t.compat_right p k
  compat_right q _ _ h := t.compat_left h q

namespace Ready

variable (H : B.Ready)

/-- Sections of the row diagram: iterated sections. -/
@[implicit_reducible] def iter (U : DWidth ι) (V : DWidth κ) : C.Obj :=
  (H.row V).sect ⊥ U

/-- Iterated evaluation. -/
def ieval (p : PCFace ι) (q : PCFace κ) (U) (V) :
    H.iter U V ⟶ₒ (B.right ⟨p,U⟩).cell q V :=
  (H.eval q V).app ⟨p,U⟩ ∘ₒ (H.row V).seval p bot_le U

theorem ieval_ext {x y : H.iter U V}
    (h : ∀ p q, H.ieval p q U V x = H.ieval p q U V y) : x = y :=
  (H.row V).eval_ext fun p _ => (B.right ⟨p,U⟩).eval_ext fun q _ => h p q

theorem ieval_joint {a b : X ⟶ₒ H.iter U V}
    (h : ∀ p q, H.ieval p q U V ∘ₒ a = H.ieval p q U V ∘ₒ b) : a = b := by
  ext x
  exact H.ieval_ext fun p q => DFunLike.congr_fun (h p q) x

/-- Iterated evaluations are compatible. -/
def tuple (U) (V) : B.Tuple U V (H.iter U V) where
  app p q := H.ieval p q U V
  compat_left h q := by
    rw [ieval, ← Obj.Hom.assoc, ← (H.eval q V).naturality_res, Obj.Hom.assoc, Rep.res_eval]
    rfl
  compat_right p _ _ k := by
    rw [ieval, eval_app, ← Obj.Hom.assoc, Rep.res_eval]
    rfl

/-- Act by a left label. -/
def actL (a : FLbl M ι) (U U') (V) : H.iter U V ⟶ₒ H.iter U' V :=
  ((H.row V).sop ⊥ a).run U U'

theorem ieval_actL (p : PCFace ι) (q : PCFace κ) (a) (U U') (V) :
    H.ieval p q U' V ∘ₒ H.actL a U U' V =
      ((B.left ⟨q,V⟩).op p a).run U U' ∘ₒ H.ieval p q U V := by
  rw [ieval, actL, Obj.Hom.assoc, Rep.eval_sop, ← Obj.Hom.assoc,
    (H.eval q V).naturality_op]
  rfl

/-- Has sections twice. -/
def Again : Prop :=
  ∀ V, (H.row V).HasSections

namespace Again

variable {H} (J : H.Again)

/-- Act by a right label. -/
def actR (b : FLbl M κ) (U) (V V') : H.iter U V ⟶ₒ H.iter U V' :=
  ((J V').map (H.act b V V')).app ⟨⟨⊥,trivial⟩, U⟩

theorem ieval_actR (p : PCFace ι) (q : PCFace κ) (b) (U) (V V') :
    H.ieval p q U V' ∘ₒ J.actR b U V V' =
      ((B.right ⟨p,U⟩).op q b).run V V' ∘ₒ H.ieval p q U V := by
  rw [ieval, actR, Obj.Hom.assoc, (J V').eval_map _ ⊥,
    ← Obj.Hom.assoc, eval_app, act_app, Rep.eval_sop]
  rfl

variable (t : B.Tuple U V X)
include J

theorem exists_assemble :
    ∃ x : X ⟶ₒ H.iter U V, ∀ p q, H.ieval p q U V ∘ₒ x = t.app p q := by
  have h (p : PCFace ι) :
      ∃ y : X ⟶ₒ (H.row V).cell p U,
        ∀ q, (H.eval q V).app ⟨p,U⟩ ∘ₒ y = t.app p q := by
    obtain ⟨y, hy⟩ := (H ⟨p,U⟩).exists_assemble (f := ⊥) (fun q _ => t.app p q)
      (fun _ _ _ k => t.compat_right p k)
    exact ⟨y, fun q => hy q bot_le⟩
  choose y hy using h
  have ht : (H.row V).Compatible (f := ⊥) (fun p _ => y p) := by
    intro p p' _ hp
    apply (B.right ⟨p',U⟩).eval_joint
    intro q k
    change (H.eval q V).app ⟨p',U⟩ ∘ₒ _ = (H.eval q V).app ⟨p',U⟩ ∘ₒ y p'
    rw [← Obj.Hom.assoc, Rep.Hom.naturality_res, Obj.Hom.assoc, hy, hy, t.compat_left]
  obtain ⟨x, hx⟩ := (J V).exists_assemble _ ht
  exact ⟨x, fun p q => by rw [ieval, Obj.Hom.assoc, hx, hy]⟩

/-- From a tuple to an arrow into iterated sections. -/
def assemble : X ⟶ₒ H.iter U V :=
  (J.exists_assemble t).choose

theorem ieval_assemble (p q) :
    H.ieval p q U V ∘ₒ J.assemble t = t.app p q :=
  (J.exists_assemble t).choose_spec p q

theorem iter_vol_ge (H' : B.flip.Ready) (U) (V) :
    (H'.iter V U).vol ≤ (H.iter U V).vol := by
  obtain ⟨x, hx⟩ := J.exists_assemble (H'.tuple V U).flip
  suffices h : Function.Injective x from
    (Obj.Hom.len_map_of_injective h ⊤).symm.trans_le (Obj.Cut.len_le_vol _)
  intro u v h
  refine H'.ieval_ext fun q p => ?_
  change (H'.tuple V U).flip.app p q u = (H'.tuple V U).flip.app p q v
  rw [← hx, Obj.Hom.comp_apply, Obj.Hom.comp_apply, h]

/-- Length is independent of order of taking sections. -/
theorem fubini {H' : B.flip.Ready} (J' : H'.Again) (U) (V) :
    (H.iter U V).vol = (H'.iter V U).vol :=
  le_antisymm (J'.iter_vol_ge H V U) (J.iter_vol_ge H' U V)

end Again
end Ready

variable (B)

/-- Bigrid. Holding right face and width fixed gives a grid, and vice versa. -/
structure Grid (k : C.Scalars Kalg) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  left (q : PCFace κ) (V) : (B.left ⟨q,V⟩).Grid k (m * q.val.cap V)
  right (p : PCFace ι) (U) : (B.right ⟨p,U⟩).Grid k (m * p.val.cap U)

variable {B}

theorem Grid.flip {k m} (h : B.Grid k m) : B.flip.Grid k m :=
  ⟨h.nonneg, h.right, h.left⟩

end BiRep

/-! ## Splitting -/

namespace Rep

/-- Restrict along a shape mapping in two variables.
Both sets of labels act uniformly, hence automatically commute. -/
@[implicit_reducible] def biPre {R : Shape} (D : Rep R C)
    (v : P.Vtx → Q.Vtx → R.Vtx)
    (l : P.Lbl →* R.Lbl) (r : Q.Lbl →* R.Lbl)
    (hl : ∀ j {i i' a}, P.Has i a i' → R.Has (v i j) (l a) (v i' j))
    (hr : ∀ i {j j' b}, Q.Has j b j' → R.Has (v i j) (r b) (v i j')) :
    BiRep P Q C where
  right i := D.pre ⟨v i, r, hr i⟩
  map {i i'} a h :=
    D.preMap ⟨v i, r, hr i⟩ ⟨v i', r, hr i'⟩ rfl (l a) (fun j => hl j h)
  map_one i := Hom.ext_app fun j =>
    (D.pre (P := P) ⟨fun i => v i j, l, hl j⟩).map_one i
  map_mul h k := Hom.ext_app fun j =>
    (D.pre (P := P) ⟨fun i => v i j, l, hl j⟩).map_mul h k

variable (d : GDiag M σ C) (s : DSplit ι κ σ)

/-- Total sections restricted to joined faces. -/
@[implicit_reducible] def bi : BiG M ι κ C :=
  d.sections.biPre
    (fun i j => ⟨⟨s.joinFace i.face.val j.face.val, trivial⟩, s.joinWidth i.width j.width⟩)
    (FLbl.liftHom s.left) (FLbl.liftHom s.right)
    (fun j => ((s.frameLeft j.face.val j.width).shape M).has)
    (fun i => ((s.frameRight i.face.val i.width).shape M).has)

theorem left_bi (q) (V) :
    (d.bi s).left ⟨q,V⟩ = d.splitLeft s q.val V := rfl

theorem right_bi (p) (U) :
    (d.bi s).right ⟨p,U⟩ = d.splitRight s p.val U := rfl

theorem res_bi_left {p p' : PCFace ι} (h : p ≤ p') (q : PCFace κ) (U) (V) :
    ((d.bi s).left ⟨q,V⟩).res h U =
      d.sres (s.joinFace_mono (show p.val ≤ p'.val from h) (le_refl q.val))
        (s.joinWidth U V) :=
  d.res_splitLeft s q.val V h U

theorem res_bi_right (p : PCFace ι) {q q' : PCFace κ} (h : q ≤ q') (U) (V) :
    ((d.bi s).right ⟨p,U⟩).res h V =
      d.sres (s.joinFace_mono (le_refl p.val) (show q.val ≤ q'.val from h))
        (s.joinWidth U V) :=
  d.res_splitRight s p.val U h V

theorem op_bi_left (p : PCFace ι) (q : PCFace κ) (a) (U U') (V) :
    (((d.bi s).left ⟨q,V⟩).op p a).run U U' =
      (d.sop (s.joinFace p.val q.val) (a.lift s.left)).run
        (s.joinWidth U V) (s.joinWidth U' V) :=
  d.op_run_splitLeft s q.val V p a U U'

theorem op_bi_right (p : PCFace ι) (q : PCFace κ) (b) (U) (V V') :
    (((d.bi s).right ⟨p,U⟩).op q b).run V V' =
      (d.sop (s.joinFace p.val q.val) (b.lift s.right)).run
        (s.joinWidth U V) (s.joinWidth U V') :=
  d.op_run_splitRight s p.val U q b V V'

/-- Restricting a section gives a compatible tuple. -/
def biTuple (U) (V) :
    (d.bi s).Tuple U V (d.sect ⊥ (s.joinWidth U V)) where
  app p q := d.sres (g := s.joinFace p.val q.val) bot_le (s.joinWidth U V)
  compat_left h q := by
    rw [res_bi_left, ← sres_trans]
  compat_right p _ _ k := by
    rw [res_bi_right, ← sres_trans]

end Rep

namespace BiRep.Ready.Again

variable {d : GDiag M σ C} {s : DSplit ι κ σ} {H : (d.bi s).Ready} (J : H.Again)

/-- Comparison map into iterated sections. -/
def split (U) (V) : d.sect ⊥ (s.joinWidth U V) ⟶ₒ H.iter U V :=
  J.assemble (d.biTuple s U V)

theorem ieval_split (p : PCFace ι) (q : PCFace κ) (U) (V) :
    H.ieval p q U V ∘ₒ J.split U V =
      d.sres (g := s.joinFace p.val q.val) bot_le (s.joinWidth U V) :=
  J.ieval_assemble (d.biTuple s U V) p q

theorem ieval_split_apply (p : PCFace ι) (q : PCFace κ) (U) (V) (x) :
    H.ieval p q U V (J.split U V x) =
      d.sres (g := s.joinFace p.val q.val) bot_le (s.joinWidth U V) x :=
  DFunLike.congr_fun (J.ieval_split p q U V) x

theorem split_left (a : FLbl M ι) (U U') (V) :
    J.split U' V ∘ₒ
        (d.sop ⊥ (a.lift s.left)).run (s.joinWidth U V) (s.joinWidth U' V) =
      H.actL a U U' V ∘ₒ J.split U V := by
  apply H.ieval_joint
  intro p q
  rw [← Obj.Hom.assoc, ieval_split, d.sres_sop]
  symm
  rw [← Obj.Hom.assoc, H.ieval_actL, Obj.Hom.assoc, ieval_split,
    d.op_bi_left]

theorem split_right (b : FLbl M κ) (U) (V V') :
    J.split U V' ∘ₒ
        (d.sop ⊥ (b.lift s.right)).run (s.joinWidth U V) (s.joinWidth U V') =
      J.actR b U V V' ∘ₒ J.split U V := by
  apply H.ieval_joint
  intro p q
  rw [← Obj.Hom.assoc, ieval_split, d.sres_sop]
  symm
  rw [← Obj.Hom.assoc, J.ieval_actR, Obj.Hom.assoc, ieval_split,
    d.op_bi_right]

end BiRep.Ready.Again

end OAI.NumberTheory.BSD.C05
