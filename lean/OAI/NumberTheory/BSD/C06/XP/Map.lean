module

public import OAI.NumberTheory.BSD.C06.XP.Basic
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.Cat.NAdd
import OAI.NumberTheory.BSD.Cat.NExact
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.ExactIso

/-!
# Maps of external products

In suitable dense geometry (`DenseFor` or `SplitDense₂`), each tuple of maps
induces a unique map, compatibly with identity, composition and addition.
This also gives uniqueness of external products up to canonical isomorphism.
Proof by extension from pure arrows and cogeneration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage AG Function

variable {C : Stage} [C.Tensor] {T : LexChart}
variable {H H' H'' : LexMod T C}

omit [C.Tensor] in
private theorem plus_on (f g : H.Hom H') (A) : (f + g).on A = f.on A + g.on A := rfl

section Nary

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X} {F F' F'' : ∀ i, LexMod (S i) C}

abbrev splitProbes (S : ι → LexChart) (T : LexChart)
    (p : ∀ i, AG.Hom T.X (S i).X) (U : ∀ i, (S i).Obj) : T.Obj :=
  .ofVB (splitVB p fun i => (U i).vb)

theorem SplitCogen.cogen (S : ι → LexChart) (T : LexChart)
    {p : ∀ i, AG.Hom T.X (S i).X} (c : SplitCogen p) :
    Cogen (splitProbes S T p) := by
  intro A
  obtain ⟨U, n, f, h⟩ := c.embed A
  exact ⟨fun i => .ofVB (U i), n, f, h⟩

omit [C.Tensor] in
/-- Extend from a cogenerating family of split bundles, checking only pure arrows. -/
theorem DenseFor.extend_hom [LexCogenAPI] {X : ι → Space} {p : ∀ i, AG.Hom T.X (X i)}
    (d : DenseFor p H H') {α : Type*} (U : α → ∀ i, VB (X i))
    (cg : VB.Cogen fun a => splitVB p (U a))
    (m : ∀ a, H.on (splitVB p (U a)) ⟶ₒ H'.on (splitVB p (U a)))
    (nat : ∀ a b f, m b ∘ₒ H.hom (splitHom p f) = H'.hom (splitHom p f) ∘ₒ m a) :
    ∃ g : H.Hom H', ∀ a, g.on (splitVB p (U a)) = m a :=
  let V : α → T.Obj := fun a => .ofVB (splitVB p (U a))
  let t : (H.restrict V).Hom (H'.restrict V) :=
    ⟨m, fun a b => d.natural (m a) (m b) (nat a b)⟩
  ⟨extendHom V cg t, extendHom_app V cg t⟩

namespace XP

variable (x : XP p F H) (y : XP p F' H') (z : XP p F'' H'')

theorem isMap_zero (f : ∀ i, (F i).Hom (F' i)) (i : ι) (hi : f i = 0) :
    x.IsMap y f 0 := by
  intro U
  rw [Obj.Hom.tensor_zero i (by rw [hi]; rfl), Hom.on, Hom.zero_app, Obj.Hom.comp_zero,
    Obj.Hom.zero_comp]

variable {x y} in
theorem IsMap.add {f f' : ∀ i, (F i).Hom (F' i)} {h h' : H.Hom H'}
    (w : x.IsMap y f h) (w' : x.IsMap y f' h')
    (g : ∀ i, (F i).Hom (F' i)) (i : ι) (hi : g i = f i + f' i)
    (hn : ∀ j ≠ i, f j = g j ∧ f' j = g j) :
    x.IsMap y g (h + h') := by
  intro U
  rw [plus_on, Obj.Hom.comp_add, w, w', ← Obj.Hom.add_comp]
  congr 1
  symm
  exact Obj.Hom.tensor_add i (by rw [hi]; rfl) (fun j hj => by
    rw [(hn j hj).1, (hn j hj).2]; exact ⟨rfl, rfl⟩)

variable [LexCogenAPI]

theorem isMap_map (d : DenseFor p H H') (f : ∀ i, (F i).Hom (F' i)) :
    x.IsMap y f (x.map y f) := by
  obtain ⟨h, w⟩ := d.extend_hom
    (fun (U : ∀ i, (S i).Obj) i => (U i).vb) (d.cogen S T)
    (x.mapApp y f) fun U V a => (x.mapApp_naturality y f U V a).w
  exact x.isMap_map_of_exists y f ⟨h, (isMap_iff ..).mpr w⟩

section
variable {x y} {f : ∀ i, (F i).Hom (F' i)} {h h' : H.Hom H'}

theorem IsMap.unique (w : x.IsMap y f h) (w' : x.IsMap y f h') (c : SplitCogen p) :
    h = h' :=
  Hom.cogen_ext (splitProbes S T p) (c.cogen S T)
    fun U => (w.app U).trans (w'.app U).symm

theorem IsMap.injective_iff (w : x.IsMap y f h) (c : SplitCogen p) :
    (∀ V, Injective (h.app V)) ↔
      ∀ U : ∀ i, (S i).Obj, Injective (Obj.Hom.tensor fun i => (f i).app (U i)) := by
  constructor
  · intro a U; exact (Obj.Hom.injective_iff_of_iso (x.iso U) (y.iso U) (w U)).mp (a _)
  · exact fun a => h.injective_of_cogen _ (c.cogen S T) fun U =>
      (Obj.Hom.injective_iff_of_iso (x.iso U) (y.iso U) (w U)).mpr (a U)

theorem IsMap.bijective_iff (w : x.IsMap y f h) (c : SplitCogen p) :
    (∀ V, Bijective (h.app V)) ↔
      ∀ U : ∀ i, (S i).Obj, Bijective (Obj.Hom.tensor fun i => (f i).app (U i)) := by
  constructor
  · intro a U; exact (Obj.Hom.bijective_iff_of_iso (x.iso U) (y.iso U) (w U)).mp (a _)
  · exact fun a => h.bijective_of_cogen _ (c.cogen S T) fun U =>
      (Obj.Hom.bijective_iff_of_iso (x.iso U) (y.iso U) (w U)).mpr (a U)

end

variable {x y} in
theorem IsMap.eq_map {f : ∀ i, (F i).Hom (F' i)} {h : H.Hom H'}
    (w : x.IsMap y f h) (c : SplitCogen p) :
    h = x.map y f :=
  w.unique (x.isMap_map_of_exists y f ⟨h, w⟩) c

theorem map_id (c : SplitCogen p) : x.map x (fun i => (F i).id) = H.id :=
  (x.isMap_id.eq_map c).symm

theorem map_zero (c : SplitCogen p) (f : ∀ i, (F i).Hom (F' i)) (i : ι) (hi : f i = 0) :
    x.map y f = 0 :=
  ((x.isMap_zero y f i hi).eq_map c).symm

section
variable (d : DenseFor p H H')
include d

theorem map_comp (d' : DenseFor p H' H'') (g : ∀ i, (F' i).Hom (F'' i))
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
  (x.map y fun i => (e i).hom).iso
    (((x.isMap_map y d _).bijective_iff d.toSplitCogen).mpr
      fun U => by exact Obj.Hom.tensor_bijective (fun i => ((e i).app (U i)).bijective))

@[simp] theorem mapIso_hom : (x.mapIso y d e).hom = x.map y (fun i => (e i).hom) := rfl

theorem isMap_mapIso : x.IsMap y (fun i => (e i).hom) (x.mapIso y d e).hom :=
  x.isMap_map y d _

theorem mapIso_symm_hom :
    (x.mapIso y d e).symm.hom = y.map x (fun i => (e i).symm.hom) :=
  (x.isMap_mapIso y d e).symm.eq_map d.toSplitCogen

end

/-- Canonical comparison for fixed inputs. -/
abbrev compare (x : XP p F H) (y : XP p F H') (d : DenseFor p H H') : H.Iso H' :=
  x.mapIso y d fun _ => Iso.refl _

theorem isMap_compare (x : XP p F H) (y : XP p F H') (d : DenseFor p H H') :
    x.IsMap y (fun i => (F i).id) (x.compare y d).hom :=
  x.isMap_map y d _

section

variable [DecidableEq ι] (d₀ : DenseFor p H H) (i : ι)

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
variable {F F' F'' : LexMod S C} {G G' G'' : LexMod R C}

abbrev splitProbes₂ (S R T : LexChart)
    (p : AG.Hom T.X S.X) (q : AG.Hom T.X R.X) (U : S.Obj × R.Obj) : T.Obj :=
  .ofVB (splitVB₂ p q U.1.vb U.2.vb)

theorem SplitCogen₂.cogen (S R T : LexChart)
    {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X} (c : SplitCogen₂ p q) :
    Cogen (splitProbes₂ S R T p q) := by
  intro A
  obtain ⟨U, V, n, f, h⟩ := c.embed A
  exact ⟨(.ofVB U, .ofVB V), n, f, h⟩

omit [C.Tensor] in
theorem SplitDense₂.extend_hom [LexCogenAPI]
    {X Y : Space} {p : AG.Hom T.X X} {q : AG.Hom T.X Y}
    (d : SplitDense₂ p q) {α : Type*} (U : α → VB X) (V : α → VB Y)
    (cg : VB.Cogen fun a => splitVB₂ p q (U a) (V a))
    (m : ∀ a, H.on (splitVB₂ p q (U a) (V a)) ⟶ₒ H'.on (splitVB₂ p q (U a) (V a)))
    (nat : ∀ a b f g,
      m b ∘ₒ H.hom (splitHom₂ p q f g) = H'.hom (splitHom₂ p q f g) ∘ₒ m a) :
    ∃ h : H.Hom H', ∀ a, h.on (splitVB₂ p q (U a) (V a)) = m a := by
  have w (a b) : ∀ f, m b ∘ₒ H.hom f = H'.hom f ∘ₒ m a := by
    refine d.induction _ (nat a b) fun f g hf hg => ?_
    rw [hom_add, hom_add, Obj.Hom.comp_add, Obj.Hom.add_comp, hf, hg]
  let A : α → T.Obj := fun a => .ofVB (splitVB₂ p q (U a) (V a))
  let t : (H.restrict A).Hom (H'.restrict A) := ⟨m, w⟩
  exact ⟨extendHom A cg t, extendHom_app A cg t⟩

namespace XP₂

variable (x : XP₂ p q F G H) (y : XP₂ p q F' G' H') (z : XP₂ p q F'' G'' H'')
variable (f : F.Hom F') (g : G.Hom G')

theorem isMap_zero_left : x.IsMap y 0 g 0 := by
  intro U V
  simp [Hom.on]

theorem isMap_zero_right : x.IsMap y f 0 0 := by
  intro U V
  simp [Hom.on]

section
variable {x y f g} {h h' : H.Hom H'}

theorem IsMap.add_left {f' : F.Hom F'} (w : x.IsMap y f g h) (w' : x.IsMap y f' g h') :
    x.IsMap y (f + f') g (h + h') := by
  intro U V
  rw [plus_on, Hom.add_app, Obj.Hom.add_tens, Obj.Hom.add_comp, Obj.Hom.comp_add, w, w']

theorem IsMap.add_right {g' : G.Hom G'} (w : x.IsMap y f g h) (w' : x.IsMap y f g' h') :
    x.IsMap y f (g + g') (h + h') := by
  intro U V
  rw [plus_on, Hom.add_app, Obj.Hom.tens_add, Obj.Hom.add_comp, Obj.Hom.comp_add, w, w']

end

variable [LexCogenAPI]

theorem isMap_map (d : SplitDense₂ p q) (f : F.Hom F') (g : G.Hom G') :
    x.IsMap y f g (x.map y f g) := by
  obtain ⟨h, w⟩ := d.extend_hom (H := H) (H' := H')
    (fun U : S.Obj × R.Obj => U.1.vb) (fun U => U.2.vb) (d.cogen S R T)
    (fun U => x.mapApp y f g U.1 U.2)
    fun U V a b => (x.mapApp_naturality y f g U.1 V.1 U.2 V.2 a b).w
  exact x.isMap_map_of_exists y f g ⟨h, (isMap_iff ..).mpr fun U V => w (U,V)⟩

section
variable {x y f g} {h h' : H.Hom H'}

theorem IsMap.unique (w : x.IsMap y f g h) (w' : x.IsMap y f g h') (c : SplitCogen₂ p q) :
    h = h' :=
  Hom.cogen_ext (splitProbes₂ S R T p q) (c.cogen S R T)
    fun U => (w.app U.1 U.2).trans (w'.app U.1 U.2).symm

theorem IsMap.injective_iff (w : x.IsMap y f g h) (c : SplitCogen₂ p q) :
    (∀ V, Injective (h.app V)) ↔ ∀ U V, Injective (f.app U ⊗ₕ g.app V) := by
  constructor
  · intro a U V
    exact (Obj.Hom.injective_iff_of_iso (x.iso U V) (y.iso U V) (w U V)).mp (a _)
  · intro a
    refine h.injective_of_cogen _ (c.cogen S R T) ?_
    rintro ⟨U,V⟩
    exact (Obj.Hom.injective_iff_of_iso (x.iso U V) (y.iso U V) (w U V)).mpr (a U V)

theorem IsMap.bijective_iff (w : x.IsMap y f g h) (c : SplitCogen₂ p q) :
    (∀ V, Bijective (h.app V)) ↔ ∀ U V, Bijective (f.app U ⊗ₕ g.app V) := by
  constructor
  · intro a U V
    exact (Obj.Hom.bijective_iff_of_iso (x.iso U V) (y.iso U V) (w U V)).mp (a _)
  · intro a
    refine h.bijective_of_cogen _ (c.cogen S R T) ?_
    rintro ⟨U,V⟩
    exact (Obj.Hom.bijective_iff_of_iso (x.iso U V) (y.iso U V) (w U V)).mpr (a U V)

end

variable {x y} in
theorem IsMap.eq_map {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}
    (w : x.IsMap y f g h) (c : SplitCogen₂ p q) :
    h = x.map y f g :=
  w.unique (x.isMap_map_of_exists y f g ⟨h, w⟩) c

theorem map_id (c : SplitCogen₂ p q) : x.map x F.id G.id = H.id :=
  (x.isMap_id.eq_map c).symm

theorem map_zero_left (c : SplitCogen₂ p q) (g : G.Hom G') : x.map y 0 g = 0 :=
  ((x.isMap_zero_left y g).eq_map c).symm

theorem map_zero_right (c : SplitCogen₂ p q) (f : F.Hom F') : x.map y f 0 = 0 :=
  ((x.isMap_zero_right y f).eq_map c).symm

section
variable (d : SplitDense₂ p q)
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
  (x.map y a.hom b.hom).iso
    (((x.isMap_map y d _ _).bijective_iff d.toSplitCogen₂).mpr
      fun U V => ((a.app U).tens (b.app V)).bijective)

@[simp] theorem mapIso_hom : (x.mapIso y d a b).hom = x.map y a.hom b.hom := rfl

theorem isMap_mapIso : x.IsMap y a.hom b.hom (x.mapIso y d a b).hom :=
  x.isMap_map y d _ _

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
abbrev compare (x : XP₂ p q F G H) (y : XP₂ p q F G H') (d : SplitDense₂ p q) : H.Iso H' :=
  x.mapIso y d (Iso.refl _) (Iso.refl _)

theorem isMap_compare (x : XP₂ p q F G H) (y : XP₂ p q F G H') (d : SplitDense₂ p q) :
    x.IsMap y F.id G.id (x.compare y d).hom :=
  x.isMap_map y d _ _

end XP₂
end Binary

end OAI.NumberTheory.BSD.LexMod
