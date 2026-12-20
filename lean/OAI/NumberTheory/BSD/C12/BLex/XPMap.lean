module

public import OAI.NumberTheory.BSD.C12.BLex.XPBasic
public import OAI.NumberTheory.BSD.C06.XP.Map

/-!
# Maps of bundle-valued external products

Adapted from the LexMod version. Strict projection `over`, projection
formula for `gen` in suitable geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AC AG Function

variable {A : AC} [A.Tensor] {T : LexChart}
variable {H H' H'' : BLex T A}

section Nary

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X} {F F' F'' : ∀ i, BLex (S i) A}

omit [A.Tensor] in
/-- Extend from a cogenerating family of split bundles, checking only pure arrows. -/
theorem _root_.OAI.NumberTheory.BSD.LexMod.DenseFor.extend_bhom [LexCogenAPI] {X : ι → Space} {p : ∀ i, AG.Hom T.X (X i)}
    (d : LexMod.DenseFor p H.over H'.over) {α : Type*} (U : α → ∀ i, VB (X i))
    (cg : VB.Cogen fun a => LexMod.splitVB p (U a))
    (m : ∀ a, H.on (LexMod.splitVB p (U a)) ⟶ᵦ H'.on (LexMod.splitVB p (U a)))
    (nat : ∀ a b f, m b ∘ᵦ H.hom (LexMod.splitHom p f) = H'.hom (LexMod.splitHom p f) ∘ᵦ m a) :
    ∃ g : H.Hom H', ∀ a, g.on (LexMod.splitVB p (U a)) = m a := by
  obtain ⟨g, hg⟩ := d.extend_hom U cg
    (fun a => (m a).obj) (fun a b f => congrArg Bundle.Hom.obj (nat a b f))
  exact ⟨H.ofHom H' g, fun a => Bundle.Hom.ext (hg a)⟩

namespace XP

variable (x : XP p F H) (y : XP p F' H') (z : XP p F'' H'')

theorem isMap_zero (f : ∀ i, (F i).Hom (F' i)) (i : ι) (hi : f i = 0) :
    x.IsMap y f 0 :=
  x.over.isMap_zero y.over (fun i => (f i).over) i (congrArg Hom.over hi)

variable {x y} in
theorem IsMap.add {f f' : ∀ i, (F i).Hom (F' i)} {h h' : H.Hom H'}
    (w : x.IsMap y f h) (w' : x.IsMap y f' h')
    (g : ∀ i, (F i).Hom (F' i)) (i : ι) (hi : g i = f i + f' i)
    (hn : ∀ j ≠ i, f j = g j ∧ f' j = g j) :
    x.IsMap y g (h + h') :=
  w.over.add w'.over (fun i => (g i).over) i (congrArg Hom.over hi)
    fun j hj => ⟨congrArg Hom.over (hn j hj).1, congrArg Hom.over (hn j hj).2⟩

variable [LexCogenAPI]

theorem isMap_map (d : LexMod.DenseFor p H.over H'.over) (f : ∀ i, (F i).Hom (F' i)) :
    x.IsMap y f (x.map y f) :=
  x.over.isMap_map y.over d (fun i => (f i).over)

section
variable {x y} {f : ∀ i, (F i).Hom (F' i)} {h h' : H.Hom H'}

theorem IsMap.unique (w : x.IsMap y f h) (w' : x.IsMap y f h') (c : LexMod.SplitCogen p) :
    h = h' :=
  Hom.ext (w.over.unique w'.over c)

theorem IsMap.injective_iff (w : x.IsMap y f h) (c : LexMod.SplitCogen p) :
    (∀ V, Injective (h.app V).obj) ↔
      ∀ U : ∀ i, (S i).Obj, Injective (Bundle.Hom.tensor fun i => (f i).app (U i)).obj :=
  w.over.injective_iff c

theorem IsMap.bijective_iff (w : x.IsMap y f h) (c : LexMod.SplitCogen p) :
    (∀ V, Bijective (h.app V).obj) ↔
      ∀ U : ∀ i, (S i).Obj, Bijective (Bundle.Hom.tensor fun i => (f i).app (U i)).obj :=
  w.over.bijective_iff c

end

variable {x y} in
theorem IsMap.eq_map {f : ∀ i, (F i).Hom (F' i)} {h : H.Hom H'}
    (w : x.IsMap y f h) (c : LexMod.SplitCogen p) :
    h = x.map y f :=
  w.unique (x.isMap_map_of_exists y f ⟨h, w⟩) c

theorem map_id (c : LexMod.SplitCogen p) : x.map x (fun i => (F i).id) = H.id :=
  (x.isMap_id.eq_map c).symm

theorem map_zero (c : LexMod.SplitCogen p) (f : ∀ i, (F i).Hom (F' i)) (i : ι) (hi : f i = 0) :
    x.map y f = 0 :=
  ((x.isMap_zero y f i hi).eq_map c).symm

section
variable (d : LexMod.DenseFor p H.over H'.over)
include d

theorem map_comp (d' : LexMod.DenseFor p H'.over H''.over) (g : ∀ i, (F' i).Hom (F'' i))
    (f : ∀ i, (F i).Hom (F' i)) :
    x.map z (fun i => (g i).comp (f i)) = (y.map z g).comp (x.map y f) :=
  (((y.isMap_map z d' g).comp (x.isMap_map y d f)).eq_map d.toSplitCogen).symm

theorem map_add (h f g : ∀ i, (F i).Hom (F' i)) (i : ι) (hi : h i = f i + g i)
    (hn : ∀ j ≠ i, f j = h j ∧ g j = h j) :
    x.map y h = x.map y f + x.map y g :=
  (((x.isMap_map y d f).add (x.isMap_map y d g) h i hi hn).eq_map d.toSplitCogen).symm

theorem map_update_add [DecidableEq ι] (u : ∀ i, (F i).Hom (F' i)) (i : ι)
    (f g : (F i).Hom (F' i)) :
    x.map y (update u i (f + g)) = x.map y (update u i f) + x.map y (update u i g) :=
  x.map_add y d _ _ _ i (by simp) (fun j hj => by simp [hj])

/-- Multilinear product of maps. -/
def mapMulti :
    MultilinearMap ℤ (fun i => (F i).Hom (F' i)) (H.Hom H') where
  toFun := x.map y
  map_update_add' := x.map_update_add y d
  map_update_smul' u i n f :=
    map_zsmul (AddMonoidHom.mk' (fun z => x.map y (update u i z)) (x.map_update_add y d u i)) n f

@[simp] theorem mapMulti_apply (f) : x.mapMulti y d f = x.map y f := rfl

variable (e : ∀ i, (F i).Iso (F' i))

/-- Product of isomorphisms. -/
def mapIso : H.Iso H' :=
  H.ofIso H' (x.over.mapIso y.over d fun i => (e i).over)

@[simp] theorem mapIso_hom : (x.mapIso y d e).hom = x.map y (fun i => (e i).hom) := rfl

theorem isMap_mapIso : x.IsMap y (fun i => (e i).hom) (x.mapIso y d e).hom :=
  x.isMap_map y d _

include d in
theorem map_gen (f : ∀ i, (F i).Hom (F' i)) :
    (x.map y f).gen = x.gen.map y.gen (fun i => (f i).gen) :=
  (x.isMap_map y d f).gen.eq_map d.toSplitCogen

@[simp] theorem mapIso_over :
    (x.mapIso y d e).over =
      x.over.mapIso y.over d (fun i => (e i).over) := rfl

theorem mapIso_gen (dg : LexMod.DenseFor p H.gen H'.gen) :
    (x.mapIso y d e).gen =
      x.gen.mapIso y.gen dg (fun i => (e i).gen) :=
  LexMod.Iso.hom_injective (x.map_gen y d (fun i => (e i).hom))

theorem mapIso_symm_hom :
    (x.mapIso y d e).symm.hom = y.map x (fun i => (e i).symm.hom) :=
  (x.isMap_mapIso y d e).symm.eq_map d.toSplitCogen

end

/-- Canonical comparison for fixed inputs. -/
abbrev compare (x : XP p F H) (y : XP p F H') (d : LexMod.DenseFor p H.over H'.over) : H.Iso H' :=
  x.mapIso y d fun _ => Iso.refl _

theorem isMap_compare (x : XP p F H) (y : XP p F H') (d : LexMod.DenseFor p H.over H'.over) :
    x.IsMap y (fun i => (F i).id) (x.compare y d).hom :=
  x.isMap_map y d _

section

variable [DecidableEq ι] (d₀ : LexMod.DenseFor p H.over H.over) (i : ι)

/-- Map of endomorphism rings from one factor. -/
def mapEnd : (F i).End →+* H.End where
  toFun f := x.map x (update (fun j => (F j).id) i f)
  map_zero' := x.map_zero x d₀.toSplitCogen _ i (by simp)
  map_one' := by
    rw [show (1 : (F i).End) = (F i).id from rfl, update_eq_self]
    exact x.map_id d₀.toSplitCogen
  map_add' := x.map_update_add x d₀ _ i
  map_mul' f g := by
    change _ = (x.map x _).comp (x.map x _)
    rw [← x.map_comp x x d₀ d₀]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j; rw [update_self, update_self, update_self]; rfl
    · simp [hj]

theorem mapEnd_apply (f) :
    x.mapEnd d₀ i f = x.map x (update (fun j => (F j).id) i f) := rfl

end

end XP
end Nary

/-! ## Binary -/

section Binary

variable {S R : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
variable {F F' F'' : BLex S A} {G G' G'' : BLex R A}

omit [A.Tensor] in
theorem _root_.OAI.NumberTheory.BSD.LexMod.SplitDense₂.extend_bhom [LexCogenAPI]
    {X Y : Space} {p : AG.Hom T.X X} {q : AG.Hom T.X Y}
    (d : LexMod.SplitDense₂ p q) {α : Type*} (U : α → VB X) (V : α → VB Y)
    (cg : VB.Cogen fun a => LexMod.splitVB₂ p q (U a) (V a))
    (m : ∀ a, H.on (LexMod.splitVB₂ p q (U a) (V a)) ⟶ᵦ H'.on (LexMod.splitVB₂ p q (U a) (V a)))
    (nat : ∀ a b f g,
      m b ∘ᵦ H.hom (LexMod.splitHom₂ p q f g) = H'.hom (LexMod.splitHom₂ p q f g) ∘ᵦ m a) :
    ∃ h : H.Hom H', ∀ a, h.on (LexMod.splitVB₂ p q (U a) (V a)) = m a := by
  obtain ⟨g, hg⟩ := d.extend_hom (H := H.over) (H' := H'.over) U V cg
    (fun a => (m a).obj) (fun a b f g => congrArg Bundle.Hom.obj (nat a b f g))
  exact ⟨H.ofHom H' g, fun a => Bundle.Hom.ext (hg a)⟩

namespace XP₂

variable (x : XP₂ p q F G H) (y : XP₂ p q F' G' H') (z : XP₂ p q F'' G'' H'')
variable (f : F.Hom F') (g : G.Hom G')

theorem isMap_zero_left : x.IsMap y 0 g 0 :=
  x.over.isMap_zero_left y.over g.over

theorem isMap_zero_right : x.IsMap y f 0 0 :=
  x.over.isMap_zero_right y.over f.over

section
variable {x y f g} {h h' : H.Hom H'}

theorem IsMap.add_left {f' : F.Hom F'} (w : x.IsMap y f g h) (w' : x.IsMap y f' g h') :
    x.IsMap y (f + f') g (h + h') :=
  w.over.add_left w'.over

theorem IsMap.add_right {g' : G.Hom G'} (w : x.IsMap y f g h) (w' : x.IsMap y f g' h') :
    x.IsMap y f (g + g') (h + h') :=
  w.over.add_right w'.over

end

variable [LexCogenAPI]

theorem isMap_map (d : LexMod.SplitDense₂ p q) (f : F.Hom F') (g : G.Hom G') :
    x.IsMap y f g (x.map y f g) :=
  x.over.isMap_map y.over d f.over g.over

section
variable {x y f g} {h h' : H.Hom H'}

theorem IsMap.unique (w : x.IsMap y f g h) (w' : x.IsMap y f g h') (c : LexMod.SplitCogen₂ p q) :
    h = h' :=
  Hom.ext (w.over.unique w'.over c)

theorem IsMap.injective_iff (w : x.IsMap y f g h) (c : LexMod.SplitCogen₂ p q) :
    (∀ V, Injective (h.app V).obj) ↔ ∀ U V, Injective (f.app U ⊗ₕᵦ g.app V).obj :=
  w.over.injective_iff c

theorem IsMap.bijective_iff (w : x.IsMap y f g h) (c : LexMod.SplitCogen₂ p q) :
    (∀ V, Bijective (h.app V).obj) ↔ ∀ U V, Bijective (f.app U ⊗ₕᵦ g.app V).obj :=
  w.over.bijective_iff c

end

variable {x y} in
theorem IsMap.eq_map {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}
    (w : x.IsMap y f g h) (c : LexMod.SplitCogen₂ p q) :
    h = x.map y f g :=
  w.unique (x.isMap_map_of_exists y f g ⟨h, w⟩) c

theorem map_id (c : LexMod.SplitCogen₂ p q) : x.map x F.id G.id = H.id :=
  (x.isMap_id.eq_map c).symm

theorem map_zero_left (c : LexMod.SplitCogen₂ p q) (g : G.Hom G') : x.map y 0 g = 0 :=
  ((x.isMap_zero_left y g).eq_map c).symm

theorem map_zero_right (c : LexMod.SplitCogen₂ p q) (f : F.Hom F') : x.map y f 0 = 0 :=
  ((x.isMap_zero_right y f).eq_map c).symm

section
variable (d : LexMod.SplitDense₂ p q)
include d

theorem map_comp (f' : F'.Hom F'') (g' : G'.Hom G'')
    (f : F.Hom F') (g : G.Hom G') :
    x.map z (f'.comp f) (g'.comp g) = (y.map z f' g').comp (x.map y f g) :=
  (((y.isMap_map z d f' g').comp (x.isMap_map y d f g)).eq_map d.toSplitCogen₂).symm

theorem map_add_left (f f' : F.Hom F') (g : G.Hom G') :
    x.map y (f + f') g = x.map y f g + x.map y f' g :=
  (((x.isMap_map y d f g).add_left (x.isMap_map y d f' g)).eq_map d.toSplitCogen₂).symm

theorem map_add_right (f : F.Hom F') (g g' : G.Hom G') :
    x.map y f (g + g') = x.map y f g + x.map y f g' :=
  (((x.isMap_map y d f g).add_right (x.isMap_map y d f g')).eq_map d.toSplitCogen₂).symm

/-- Biadditive product of maps. -/
def mapAdd : (F.Hom F') →+ (G.Hom G') →+ (H.Hom H') :=
  AddMonoidHom.mk'
    (fun f => AddMonoidHom.mk' (x.map y f) (x.map_add_right y d f))
    (fun f f' => AddMonoidHom.ext (x.map_add_left y d f f'))

theorem mapAdd_apply (f g) : x.mapAdd y d f g = x.map y f g := rfl

variable (a : F.Iso F') (b : G.Iso G')

/-- Product of isomorphisms. -/
def mapIso : H.Iso H' :=
  H.ofIso H' (x.over.mapIso y.over d a.over b.over)

@[simp] theorem mapIso_hom : (x.mapIso y d a b).hom = x.map y a.hom b.hom := rfl

theorem isMap_mapIso : x.IsMap y a.hom b.hom (x.mapIso y d a b).hom :=
  x.isMap_map y d _ _

include d in
theorem map_gen (f : F.Hom F') (g : G.Hom G') :
    (x.map y f g).gen = x.gen.map y.gen f.gen g.gen :=
  (x.isMap_map y d f g).gen.eq_map d.toSplitCogen₂

@[simp] theorem mapIso_over :
    (x.mapIso y d a b).over =
      x.over.mapIso y.over d a.over b.over := rfl

theorem mapIso_gen :
    (x.mapIso y d a b).gen =
      x.gen.mapIso y.gen d a.gen b.gen :=
  LexMod.Iso.hom_injective (x.map_gen y d a.hom b.hom)

theorem mapIso_symm :
    (x.mapIso y d a b).symm = y.mapIso x d a.symm b.symm :=
  Iso.hom_injective ((x.isMap_mapIso y d a b).symm.eq_map d.toSplitCogen₂)

/-- Map of endomorphism rings from first factor. -/
def mapEndLeft : F.End →+* H.End where
  toFun f := x.map x f G.id
  map_zero' := x.map_zero_left x d.toSplitCogen₂ _
  map_one' := x.map_id d.toSplitCogen₂
  map_add' f f' := x.map_add_left x d f f' _
  map_mul' f f' := x.map_comp x x d f G.id f' G.id

/-- Map of endomorphism rings from second factor. -/
def mapEndRight : G.End →+* H.End where
  toFun g := x.map x F.id g
  map_zero' := x.map_zero_right x d.toSplitCogen₂ _
  map_one' := x.map_id d.toSplitCogen₂
  map_add' := x.map_add_right x d _
  map_mul' g g' := x.map_comp x x d F.id g F.id g'

theorem mapEndLeft_apply (f) : x.mapEndLeft d f = x.map x f G.id := rfl

theorem mapEndRight_apply (g) : x.mapEndRight d g = x.map x F.id g := rfl

theorem mapEndLeft_mul_mapEndRight (f g) :
    x.mapEndLeft d f * x.mapEndRight d g = x.map x f g :=
  (x.map_comp x x d f G.id F.id g).symm

theorem mapEnd_commute (f g) :
    Commute (x.mapEndLeft d f) (x.mapEndRight d g) :=
  (x.mapEndLeft_mul_mapEndRight d f g).trans (x.map_comp x x d F.id g f G.id)

end

/-- Canonical comparison for fixed inputs. -/
abbrev compare (x : XP₂ p q F G H) (y : XP₂ p q F G H') (d : LexMod.SplitDense₂ p q) : H.Iso H' :=
  x.mapIso y d (Iso.refl _) (Iso.refl _)

theorem isMap_compare (x : XP₂ p q F G H) (y : XP₂ p q F G H') (d : LexMod.SplitDense₂ p q) :
    x.IsMap y F.id G.id (x.compare y d).hom :=
  x.isMap_map y d _ _

end XP₂
end Binary

end OAI.NumberTheory.BSD.BLex
