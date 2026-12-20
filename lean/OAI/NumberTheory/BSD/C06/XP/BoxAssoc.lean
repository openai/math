module

public import OAI.NumberTheory.BSD.C06.XP.OneSlot
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Ternary split reassociation data

Comparing the left- and right-associated external products on triples
of valid widths (with flexibility on names of intermediate and final
widths). This file centers on the rotation between
12,3-evaluations and 1,23-evaluations. Extension and construction
of witnesses later.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

/-- Partition data, both parenthesizations. -/
structure BoxAssoc (s1 s2 s3 s12 s23 t : Scope) : Prop where
  h12 : FParts₂ s1 s2 s12
  h23 : FParts₂ s2 s3 s23
  left : FParts₂ s12 s3 t
  right : FParts₂ s1 s23 t

/-- Triple of valid widths and names for their sums. -/
@[ext]
structure BoxTriple (s1 s2 s3 : Scope) where
  u : Width
  v : Width
  w : Width
  p : Width
  q : Width
  z : Width
  hu : GoodWidthIn s1 u
  hv : GoodWidthIn s2 v
  hw : GoodWidthIn s3 w
  hp : p = u + v
  hq : q = v + w
  hz : z = p + w

variable {s1 s2 s3 s12 s23 t : Scope}

namespace BoxTriple

def sum {u v w : Width}
    (hu : GoodWidthIn s1 u) (hv : GoodWidthIn s2 v) (hw : GoodWidthIn s3 w) :
    BoxTriple s1 s2 s3 :=
  ⟨u,v,w,u+v,v+w,u+v+w,hu,hv,hw,rfl,rfl,rfl⟩

variable (d : BoxTriple s1 s2 s3)

theorem hz' : d.z = d.u + d.q := by rw [d.hz, d.hp, d.hq, add_assoc]

theorem eta_sum : sum d.hu d.hv d.hw = d := by
  rcases d with ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩
  rfl

end BoxTriple

namespace BoxAssoc

variable (h : BoxAssoc s1 s2 s3 s12 s23 t)

section
include h
variable (d : BoxTriple s1 s2 s3)

theorem validP : GoodWidthIn s12 d.p := d.hp ▸ h.h12.addGoodWidthIn d.hu d.hv
theorem validQ : GoodWidthIn s23 d.q := d.hq ▸ h.h23.addGoodWidthIn d.hv d.hw
theorem validZ : GoodWidthIn t d.z := d.hz ▸ h.left.addGoodWidthIn (h.validP d) d.hw

end

variable {F1 : LexMod (widthChart E s1) C}
variable {F2 : LexMod (widthChart E s2) C}
variable {F3 : LexMod (widthChart E s3) C}
variable {F12 : LexMod (widthChart E s12) C}
variable {F23 : LexMod (widthChart E s23) C}
variable {L R : LexMod (widthChart E t) C}

variable [stage.GradeAPI]
variable (x : IsBox₂ F1 F2 F12) (y : IsBox₂ F2 F3 F23)
  (l : IsBox₂ F12 F3 L) (r : IsBox₂ F1 F23 R)
variable (d d' : BoxTriple s1 s2 s3)

def rotate :
    F12.eval d.p ⊗ₒ F3.eval d.w ≅ₒ F1.eval d.u ⊗ₒ F23.eval d.q :=
  ((x.splitTo h.h12 _ _ _ d.hu d.hv d.hp).tens (.refl _)).trans <|
    (Obj.assoc ..).trans <|
      ((Obj.Iso.refl _).tens (y.splitTo h.h23 _ _ _ d.hv d.hw d.hq)).symm

abbrev splitL :
    L.eval d.z ≅ₒ F12.eval d.p ⊗ₒ F3.eval d.w :=
  l.splitTo h.left _ _ _ (h.validP d) d.hw d.hz

abbrev splitR :
    R.eval d.z ≅ₒ F1.eval d.u ⊗ₒ F23.eval d.q :=
  r.splitTo h.right _ _ _ d.hu (h.validQ d) d.hz'

def refoldL :
    R.eval d.z ≅ₒ F12.eval d.p ⊗ₒ F3.eval d.w :=
  (h.splitR r d).trans (h.rotate x y d).symm

def refoldR :
    L.eval d.z ≅ₒ F1.eval d.u ⊗ₒ F23.eval d.q :=
  (h.splitL l d).trans (h.rotate x y d)

/-- Canonical comparison on triple evaluations. -/
def around :
    L.eval d.z ≅ₒ R.eval d.z :=
  (h.refoldR x y l d).trans (h.splitR r d).symm

variable [EncodeAPI] [MarkAPI]

variable {a b c : MarkVal}

omit [MarkAPI] in
theorem rotate_sq
    (ha : a ∈ marks E (d'.u - d.u))
    (hb : b ∈ marks E (d'.v - d.v))
    (hc : c ∈ marks E (d'.w - d.w)) :
    Sq (h.rotate x y d).hom (h.rotate x y d').hom
      (F12.act _ _ (a*b) ⊗ₕ F3.act _ _ c)
      (F1.act _ _ a ⊗ₕ F23.act _ _ (b*c)) := by
  unfold rotate
  refine (Sq.tens (Sq.mk (x.splitTo_naturality h.h12 _ _ _ d.hu d.hv d.hp
    _ _ _ d'.hu d'.hv d'.hp _ _ ha hb)) (Sq.vid (F3.act d.w d'.w c))).vert ?_
  refine (Sq.mk (Obj.assoc_nat ..)).vert ?_
  apply Sq.vinv
  exact Sq.tens (Sq.vid _) (Sq.mk (y.splitTo_naturality h.h23 _ _ _ d.hv d.hw d.hq
    _ _ _ d'.hv d'.hw d'.hq _ _ hb hc))

omit [MarkAPI] in
theorem splitL_sq
    (ha : a ∈ marks E (d'.p - d.p))
    (hc : c ∈ marks E (d'.w - d.w)) :
    Sq (h.splitL l d).hom (h.splitL l d').hom
      (L.act _ _ (a*c))
      (F12.act _ _ a ⊗ₕ F3.act _ _ c) :=
  ⟨l.splitTo_naturality h.left _ _ _ _ _ _ _ _ _ _ _ _ a c ha hc⟩

omit [MarkAPI] in
theorem splitR_sq
    (ha : a ∈ marks E (d'.u - d.u))
    (hc : c ∈ marks E (d'.q - d.q)) :
    Sq (h.splitR r d).hom (h.splitR r d').hom
      (R.act _ _ (a*c))
      (F1.act _ _ a ⊗ₕ F23.act _ _ c) :=
  ⟨r.splitTo_naturality h.right _ _ _ _ _ _ _ _ _ _ _ _ a c ha hc⟩

theorem refoldL_sq
    (ha : a ∈ marks E (d'.p - d.p))
    (hc : c ∈ marks E (d'.w - d.w)) :
    Sq (h.refoldL x y r d).hom (h.refoldL x y r d').hom
      (R.act _ _ (a*c))
      (F12.act _ _ a ⊗ₕ F3.act _ _ c) := by
  revert a
  refine @(h.h12.marksPure d.hu d.hv d'.hu d'.hv d.hp d'.hp _ ?_ ?_)
  · intro a b ha hb
    rw [mul_assoc]
    exact (h.splitR_sq r d d' ha (mul_mem_marks_sub d.hq d'.hq hb hc)).vert
      (h.rotate_sq x y d d' ha hb hc).vinv
  · intro _ _ _ _ hf hg
    rw [add_mul, act_add, act_add, Obj.Hom.add_tens]
    exact hf.hadd hg

theorem refoldR_sq
    (ha : a ∈ marks E (d'.u - d.u))
    (hc : c ∈ marks E (d'.q - d.q)) :
    Sq (h.refoldR x y l d).hom (h.refoldR x y l d').hom
      (L.act _ _ (a*c))
      (F1.act _ _ a ⊗ₕ F23.act _ _ c) := by
  revert c
  refine @(h.h23.marksPure d.hv d.hw d'.hv d'.hw d.hq d'.hq _ ?_ ?_)
  · intro b c hb hc
    rw [← mul_assoc]
    exact (h.splitL_sq l d d' (mul_mem_marks_sub d.hp d'.hp ha hb) hc).vert
      (h.rotate_sq x y d d' ha hb hc)
  · intro _ _ _ _ hf hg
    rw [mul_add, act_add, act_add, Obj.Hom.tens_add]
    exact hf.hadd hg

theorem around_sq (ha : a ∈ marks E (d'.z - d.z)) :
    Sq (h.around x y l r d).hom (h.around x y l r d').hom
      (L.act _ _ a) (R.act _ _ a) :=
  ⟨h.right.natPure d.hu (h.validQ d) d'.hu (h.validQ d') d.hz' d'.hz'
    (fun _ _ hb hc => ((h.refoldR_sq x y l d d' hb hc).vert
      (h.splitR_sq r d d' hb hc).vinv).w) a ha⟩

end BoxAssoc

/-! ## Grid of triple totals -/

open scoped Pointwise

theorem BoxTriple.range_z :
    Set.range (fun d : BoxTriple s1 s2 s3 => d.z) =
      {w | GoodWidthIn s1 w} + {w | GoodWidthIn s2 w} + {w | GoodWidthIn s3 w} := by
  ext
  simp only [Set.mem_range, Set.mem_add, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨_,⟨_,d.hu,_,d.hv,d.hp.symm⟩,_,d.hw,d.hz.symm⟩
  · rintro ⟨_,⟨_,hu,_,hv,rfl⟩,_,hw,rfl⟩
    exact ⟨.sum hu hv hw,rfl⟩

theorem BoxAssoc.gridZ (h : BoxAssoc s1 s2 s3 s12 s23 t) :
    IsGrid t (Set.range (fun d : BoxTriple s1 s2 s3 => d.z)) := by
  rw [BoxTriple.range_z]
  exact h.left.addGrid (h.h12.addGrid (.all _) (.all _)) (.all _)

end OAI.NumberTheory.BSD.LexMod
