module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Glyph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers.Sweep

/-! # Simultaneous arithmetic depth costs, billed as one category

Use particularly with towers (functors out of `ℕ`) valued in
this category. Each object, arrow or equality can just be given
explicitly lane by lane. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide Depth Rec P2 Shore

/-- L and dry are integral, in regimes L and H respectively;
firm and safe are strong in regimes L and H. Always basic label. -/
inductive Mode | L | dry | firm | safe

variable {R : Realization}

abbrev Bill (m : Mode) {X Y : ℤ → Fog R} (f : ∀ i, X i ⟶ Y i) : Prop :=
  match m with
  | .L => IRWt R.W.tameΛ .L intParam (fun _ => Label.basic) (fun i => (f i).mat)
  | .dry => Dry intParam f
  | .firm => SRWt R.W.tameΛ .L intParam (fun _ => Label.basic) (fun i => (f i).mat)
  | .safe => Safe intParam f

structure Billed (R : Realization) (_m : Mode) where
  obj : ℤ → Fog R
  easy : EasyAt intParam obj

namespace Bill

variable {X Y Z : ℤ → Fog R} {f g : ∀ i, X i ⟶ Y i} {m : Mode}

lemma dry (h : Bill .L f) : Bill .dry f :=
  h.relax (by decide)

lemma firm (h : Bill .L f) : Bill .firm f := h.strong

lemma safe (h : Bill m f) : Bill .safe f := by
  cases m
  · exact h.dry.strong
  · exact h.strong
  · exact h.relax (by decide)
  · exact h

lemma source (h : Bill m f) : EasyAt intParam X := SRWt.isource h.safe
lemma target (h : Bill m f) : EasyAt intParam Y := SRWt.itarget h.safe

lemma congr (h : Bill m f) (e : ∀ i, f i = g i) : Bill m g := (funext e) ▸ h

lemma id (h : EasyAt intParam X) : Bill m (fun i => 𝟙 (X i)) := by
  cases m
  · exact RWt.id h
  · exact RWt.id h
  · exact SRWt.id h
  · exact SRWt.id h

lemma zero (h : EasyAt intParam X) (k : EasyAt intParam Y) :
    Bill m (fun i => (0 : X i ⟶ Y i)) := by
  cases m
  · exact RWt.zero h k
  · exact RWt.zero h k
  · exact SRWt.zero h k
  · exact SRWt.zero h k

lemma add (h : Bill m f) (k : Bill m g) : Bill m (fun i => f i + g i) := by
  cases m
  · exact RWt.add h k
  · exact RWt.add h k
  · exact SRWt.add h k
  · exact SRWt.add h k

lemma neg (h : Bill m f) : Bill m (fun i => -f i) := by
  cases m
  · exact RWt.neg h
  · exact RWt.neg h
  · exact SRWt.neg h
  · exact SRWt.neg h

lemma comp (h : Bill m f) {g : ∀ i, Y i ⟶ Z i} (k : Bill m g) :
    Bill m (fun i => f i ≫ g i) := by
  have e : Label.basic * Label.basic ≤ Label.basic :=
    le_of_eq (by ext <;> simp)
  cases m
  · exact (RWt.comp h k (.const ..) (.const ..)).weaken (fun _ => e)
  · exact (RWt.comp h k (.const ..) (.const ..)).weaken (fun _ => e)
  · exact (SRWt.comp h k (.const ..) (.const ..)).weaken (fun _ => e)
  · exact (SRWt.comp h k (.const ..) (.const ..)).weaken (fun _ => e)

end Bill

namespace Billed

variable {m : Mode}

@[ext]
structure Hom (X Y : Billed R m) where
  app (i) : X.obj i ⟶ Y.obj i
  bill : Bill m app

instance : Category (Billed R m) where
  Hom := Hom
  id X := ⟨_,.id X.easy⟩
  comp f g := ⟨_,Bill.comp f.bill g.bill⟩
  id_comp _ := Hom.ext (funext fun _ => id_comp _)
  comp_id _ := Hom.ext (funext fun _ => comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => assoc ..)

variable {X Y Z : Billed R m}

lemma ext {f g : X ⟶ Y} (e : ∀ i, f.app i = g.app i) : f = g := Hom.ext (funext e)

@[simp] lemma id_app (X : Billed R m) (i) : (𝟙 X : X ⟶ X).app i = 𝟙 _ := rfl
@[simp] lemma comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (i) : (f ≫ g).app i = f.app i ≫ g.app i := rfl

section

local instance : Zero (X ⟶ Y) := ⟨⟨_,.zero X.easy Y.easy⟩⟩
local instance : Add (X ⟶ Y) := ⟨fun f g => ⟨_,Bill.add f.bill g.bill⟩⟩
local instance : Neg (X ⟶ Y) := ⟨fun f => ⟨_,Bill.neg f.bill⟩⟩

instance : Preadditive (Billed R m) where
  homGroup _ _ := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    zero_add _ := ext fun _ => zero_add _
    add_zero _ := ext fun _ => add_zero _
    add_assoc _ _ _ := ext fun _ => add_assoc ..
    neg_add_cancel _ := ext fun _ => neg_add_cancel _
    add_comm _ _ := ext fun _ => add_comm ..
  }
  add_comp _ _ _ _ _ _ := ext fun _ => add_comp ..
  comp_add _ _ _ _ _ _ := ext fun _ => comp_add ..

end

@[simp] lemma zero_app (i) : (0 : X ⟶ Y).app i = 0 := rfl
@[simp] lemma add_app (f g : X ⟶ Y) (i) : (f+g).app i = f.app i + g.app i := rfl
@[simp] lemma neg_app (f : X ⟶ Y) (i) : (-f).app i = -f.app i := rfl

abbrev eval (i : ℤ) : Billed R m ⥤ Fog R where
  obj X := X.obj i
  map f := f.app i

instance (i : ℤ) : (eval (R:=R) (m:=m) i).Additive where
  map_add := by intros; rfl

abbrev damp (R : Realization) : Billed R .L ⥤ Billed R .dry where
  obj X := ⟨_,X.easy⟩
  map f := ⟨_,Bill.dry f.bill⟩

abbrev brine (R : Realization) : Billed R .L ⥤ Billed R .firm where
  obj X := ⟨_,X.easy⟩
  map f := ⟨_,Bill.firm f.bill⟩

abbrev mist (R : Realization) : Billed R m ⥤ Billed R .safe where
  obj X := ⟨_,X.easy⟩
  map f := ⟨_,Bill.safe f.bill⟩

instance : (damp R).Additive where
  map_add := by intros; rfl
instance : (brine R).Additive where
  map_add := by intros; rfl
instance : (mist (m:=m) R).Additive where
  map_add := by intros; rfl

@[instance_reducible]
def split (u : X ⟶ Y) (v : Y ⟶ Z)
    (t : ∀ i, Splitting (u.app i) (v.app i))
    (r : Bill m (fun i => (t i).r)) (s : Bill m (fun i => (t i).s)) :
    Splitting u v where
  r := ⟨_,r⟩
  s := ⟨_,s⟩
  zero := ext fun i => (t i).zero
  i_r := ext fun i => (t i).i_r
  s_p := ext fun i => (t i).s_p
  total := ext fun i => (t i).total

end Billed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers
