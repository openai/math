module

public import OAI.NumberTheory.BSD.C12.BLex.XPPush
public import OAI.NumberTheory.BSD.C06.XP.RelBasicOps

/-! Bool conversion, reindexing, singleton, empty external products. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AG AC
open BSD.LexMod.XP (splitBool splitReindex splitOne splitEmpty)

variable {C : AC} {T : LexChart} [C.Tensor]

section Bool

variable {S : Bool → LexChart} {p : ∀ i, AG.Hom T.X (S i).X}
  {F F' : ∀ i, BLex (S i) C} {H H' : BLex T C}

namespace XP

/-- From Bool-indexed to binary. -/
def bool (x : XP p F H) : XP₂ (p false) (p true) (F false) (F true) H where
  «over» := LexMod.XP.bool x.over
  gen := LexMod.XP.bool x.gen
  comm := x.comm.bool

@[simp] theorem bool_over (x : XP p F H) : (bool x).over = LexMod.XP.bool x.over := rfl
@[simp] theorem bool_gen (x : XP p F H) : (bool x).gen = LexMod.XP.bool x.gen := rfl

theorem bool_iso (x : XP p F H) (U : ∀ i, (S i).Obj) :
    x.bool.iso (U false) (U true) =
      (H.homIso (splitBool p fun i => (U i).vb)).symm.trans
        ((x.iso U).trans (Bundle.tensorBool fun i => (F i).obj (U i))) :=
  Bundle.Iso.ext (LexMod.XP.bool_iso x.over U)

theorem isMap_bool (x : XP p F H) (y : XP p F' H')
    (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H') :
    x.bool.IsMap y.bool (f false) (f true) g ↔ x.IsMap y f g :=
  LexMod.XP.isMap_bool x.over y.over (fun i => (f i).over) g.over

theorem bool_injective : Function.Injective (bool (p := p) (F := F) (H := H)) :=
  fun _ _ h => ext (LexMod.XP.bool_injective (congrArg XP₂.over h))

variable (p F H)

/-- From binary to Bool-indexed (with given Bool-indexed data). -/
def ofBool (x : XP₂ (p false) (p true) (F false) (F true) H) : XP p F H where
  «over» := LexMod.XP.ofBool p (fun i => (F i).over) H.over x.over
  gen := LexMod.XP.ofBool p (fun i => (F i).gen) H.gen x.gen
  comm := x.comm.ofBool p (fun i => (F i).link)

@[simp] theorem ofBool_over (x : XP₂ (p false) (p true) (F false) (F true) H) :
    (ofBool p F H x).over = LexMod.XP.ofBool p (fun i => (F i).over) H.over x.over := rfl
@[simp] theorem ofBool_gen (x : XP₂ (p false) (p true) (F false) (F true) H) :
    (ofBool p F H x).gen = LexMod.XP.ofBool p (fun i => (F i).gen) H.gen x.gen := rfl

theorem ofBool_iso (x : XP₂ (p false) (p true) (F false) (F true) H) (U : ∀ i, (S i).Obj) :
    (ofBool p F H x).iso U =
      (H.homIso (splitBool p fun i => (U i).vb)).trans
        ((x.iso (U false) (U true)).trans (Bundle.tensorBool fun i => (F i).obj (U i)).symm) :=
  Bundle.Iso.ext (LexMod.XP.ofBool_iso p (fun i => (F i).over) H.over x.over U)

@[simp] theorem bool_ofBool (x) : (ofBool p F H x).bool = x :=
  XP₂.ext (LexMod.XP.bool_ofBool p (fun i => (F i).over) H.over x.over)

@[simp] theorem ofBool_bool (x : XP p F H) : ofBool p F H x.bool = x :=
  ext (LexMod.XP.ofBool_bool p (fun i => (F i).over) H.over x.over)

def boolEquiv : XP p F H ≃ XP₂ (p false) (p true) (F false) (F true) H :=
  ⟨bool, ofBool p F H, ofBool_bool p F H, bool_ofBool p F H⟩

variable {p F H}

theorem bool_via (x : XP p F H) (U : ∀ i, (S i).Obj) (V : T.Obj) (e) :
    x.bool.via (U false) (U true) V e =
      (x.via U V (e.trans (splitBool p fun i => (U i).vb).symm)).trans
        (Bundle.tensorBool _) :=
  Bundle.Iso.ext (LexMod.XP.bool_via x.over U V e)

theorem bool_base (x : XP p F H) :
    x.bool.base = x.base.trans (Bundle.tensorBool _) :=
  Bundle.Iso.ext (LexMod.XP.bool_base x.over)

variable (p F H)

theorem ofBool_via (x) (U : ∀ i, (S i).Obj) (V : T.Obj) (e) :
    (ofBool p F H x).via U V e =
      (x.via (U false) (U true) V (e.trans (splitBool p fun i => (U i).vb))).trans
        (Bundle.tensorBool fun i => (F i).obj (U i)).symm :=
  Bundle.Iso.ext (LexMod.XP.ofBool_via p (fun i => (F i).over) H.over x.over U V e)

theorem ofBool_base (x) :
    (ofBool p F H x).base = x.base.trans (Bundle.tensorBool fun i => (F i).base).symm :=
  Bundle.Iso.ext (LexMod.XP.ofBool_base p (fun i => (F i).over) H.over x.over)

end XP
end Bool

namespace XP₂

variable {S R : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
variable {F F' : BLex S C} {G G' : BLex R C} {H H' : BLex T C}
variable (x : XP₂ p q F G H) (y : XP₂ p q F' G' H')

/-- From binary to Bool-indexed. Projections via `XP.ofBool`
onto families `fun i => (Bool.rec F G i).over` etc. -/
abbrev toBool : XP (S := Bool.rec S R) (Bool.rec p q) (Bool.rec F G) H :=
  XP.ofBool _ _ _ x

@[simp] theorem bool_toBool : x.toBool.bool = x :=
  XP.bool_ofBool ..

theorem isMap_toBool (f : F.Hom F') (g : G.Hom G') (h : H.Hom H') :
    x.toBool.IsMap y.toBool (Bool.rec f g) h ↔ x.IsMap y f g h := by
  rw [← XP.isMap_bool, bool_toBool, bool_toBool]

theorem congr_via (e : F.Iso F') (f : G.Iso G') (h : H.Iso H')
    (U : S.Obj) (V : R.Obj) (W : T.Obj) (d) :
    (x.congr e f h).via U V W d =
      (h.app W).symm.trans ((x.via U V W d).trans ((e.app U).tens (f.app V))) :=
  Bundle.Iso.ext (LexMod.XP₂.congr_via x.over e.over f.over h.over U V W d)

theorem congr_base (e : F.Iso F') (f : G.Iso G') (h : H.Iso H') :
    (x.congr e f h).base = h.base.symm.trans (x.base.trans (e.base.tens f.base)) :=
  Bundle.Iso.ext (LexMod.XP₂.congr_base x.over e.over f.over h.over)

end XP₂

namespace XP

variable {ι κ : Type} [Finite ι] [Finite κ] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' : ∀ i, BLex (S i) C} {H H' : BLex T C}

section Reindex

variable (e : κ ≃ ι)

/-- External product after an equivalence of indexing types. -/
def reindex (x : XP p F H) (e : κ ≃ ι) :
    XP (fun j => p (e j)) (fun j => F (e j)) H where
  «over» := LexMod.XP.reindex x.over e
  gen := LexMod.XP.reindex x.gen e
  comm := x.comm.reindex e

@[simp] theorem reindex_over (x : XP p F H) (e : κ ≃ ι) :
    (reindex x e).over = LexMod.XP.reindex x.over e := rfl
@[simp] theorem reindex_gen (x : XP p F H) (e : κ ≃ ι) :
    (reindex x e).gen = LexMod.XP.reindex x.gen e := rfl

theorem reindex_iso (x : XP p F H) (U : ∀ i, (S i).Obj) :
    (x.reindex e).iso (fun j => U (e j)) =
      (H.homIso (splitReindex e p fun i => (U i).vb)).trans
        ((x.iso U).trans (Bundle.tensorEquiv e fun i => (F i).obj (U i)).symm) :=
  Bundle.Iso.ext (LexMod.XP.reindex_iso e x.over U)

theorem IsMap.reindex {x : XP p F H} {y : XP p F' H'}
    {f : ∀ i, (F i).Hom (F' i)} {g : H.Hom H'}
    (w : x.IsMap y f g) :
    (x.reindex e).IsMap (y.reindex e) (fun j => f (e j)) g :=
  LexMod.XP.IsMap.reindex e w.over

variable (p F)

/-- Inverse change of indexing. -/
def unreindex (x : XP (fun j => p (e j)) (fun j => F (e j)) H) : XP p F H where
  «over» := LexMod.XP.unreindex p (fun i => (F i).over) e x.over
  gen := LexMod.XP.unreindex p (fun i => (F i).gen) e x.gen
  comm := x.comm.unreindex p (fun i => (F i).link) e

@[simp] theorem unreindex_over (x : XP (fun j => p (e j)) (fun j => F (e j)) H) :
    (unreindex p F e x).over = LexMod.XP.unreindex p (fun i => (F i).over) e x.over := rfl
@[simp] theorem unreindex_gen (x : XP (fun j => p (e j)) (fun j => F (e j)) H) :
    (unreindex p F e x).gen = LexMod.XP.unreindex p (fun i => (F i).gen) e x.gen := rfl

theorem unreindex_iso (x) (U : ∀ i, (S i).Obj) :
    (unreindex (H := H) p F e x).iso U =
      (H.homIso (splitReindex e p fun i => (U i).vb)).symm.trans
        ((x.iso (fun j => U (e j))).trans (Bundle.tensorEquiv e fun i => (F i).obj (U i))) :=
  Bundle.Iso.ext (LexMod.XP.unreindex_iso p (fun i => (F i).over) e x.over U)

@[simp] theorem reindex_unreindex (x) :
    (unreindex (H := H) p F e x).reindex e = x :=
  ext (LexMod.XP.reindex_unreindex p (fun i => (F i).over) e x.over)

variable {p F}

@[simp] theorem unreindex_reindex (x : XP p F H) :
    unreindex p F e (x.reindex e) = x :=
  ext (LexMod.XP.unreindex_reindex e x.over)

theorem isMap_unreindex (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H') (x y) :
    (unreindex p F e x).IsMap (unreindex p F' e y) f g ↔
      x.IsMap y (fun j => f (e j)) g :=
  LexMod.XP.isMap_unreindex e (fun i => (f i).over) g.over x.over y.over

theorem isMap_reindex (x : XP p F H) (y : XP p F' H')
    (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H') :
    (x.reindex e).IsMap (y.reindex e) (fun j => f (e j)) g ↔ x.IsMap y f g :=
  LexMod.XP.isMap_reindex e x.over y.over (fun i => (f i).over) g.over

theorem reindex_via (x : XP p F H) (U : ∀ i, (S i).Obj) (V : T.Obj) (d) :
    (x.reindex e).via (fun j => U (e j)) V d =
      (x.via U V (d.trans (splitReindex e p fun i => (U i).vb))).trans
        (Bundle.tensorEquiv e fun i => (F i).obj (U i)).symm :=
  Bundle.Iso.ext (LexMod.XP.reindex_via e x.over U V d)

theorem reindex_base (x : XP p F H) :
    (x.reindex e).base = x.base.trans (Bundle.tensorEquiv e fun i => (F i).base).symm :=
  Bundle.Iso.ext (LexMod.XP.reindex_base e x.over)

variable (p F)

theorem unreindex_via (x) (U : ∀ i, (S i).Obj) (V : T.Obj) (d) :
    (unreindex (H := H) p F e x).via U V d =
      (x.via (fun j => U (e j)) V (d.trans (splitReindex e p fun i => (U i).vb).symm)).trans
        (Bundle.tensorEquiv e fun i => (F i).obj (U i)) :=
  Bundle.Iso.ext (LexMod.XP.unreindex_via p (fun i => (F i).over) e x.over U V d)

theorem unreindex_base (x) :
    (unreindex (H := H) p F e x).base =
      x.base.trans (Bundle.tensorEquiv e fun i => (F i).base) :=
  Bundle.Iso.ext (LexMod.XP.unreindex_base p (fun i => (F i).over) e x.over)

end Reindex

section Singleton

variable [Unique ι]

variable (q : ∀ i, AG.Hom (S default).X (S i).X)

variable (F)

/-- External product structure given by identity for a one-element index type. -/
def one (h : q default = .id _) : XP q F (F default) where
  «over» := LexMod.XP.one (fun i => (F i).over) q h
  gen := LexMod.XP.one (fun i => (F i).gen) q h
  comm := LexMod.XP.rel_one (fun i => (F i).link) q h

@[simp] theorem one_over (h : q default = .id _) :
    (one F q h).over = LexMod.XP.one (fun i => (F i).over) q h := rfl
@[simp] theorem one_gen (h : q default = .id _) :
    (one F q h).gen = LexMod.XP.one (fun i => (F i).gen) q h := rfl

theorem one_iso (h : q default = .id _) (U : ∀ i, (S i).Obj) :
    (one F q h).iso U =
      ((F default).mapIso (.ofVB _) (U default) (splitOne (fun i => (S i).X) q h fun i => (U i).vb)).trans
        (Bundle.tensorOne fun i => (F i).obj (U i)).symm :=
  Bundle.Iso.ext (LexMod.XP.one_iso (fun i => (F i).over) q h U)

variable {F}

theorem isMap_one (h : q default = .id _) (f : ∀ i, (F i).Hom (F' i)) :
    (one F q h).IsMap (one F' q h) f (f default) :=
  LexMod.XP.isMap_one q h (fun i => (f i).over)

variable (F)

theorem one_via (h : q default = .id _) (U : ∀ i, (S i).Obj)
    (V : (S default).Obj) (e) :
    (one F q h).via U V e =
      ((F default).mapIso V (U default) (e.trans
        (splitOne (fun i => (S i).X) q h fun i => (U i).vb))).trans
        (Bundle.tensorOne fun i => (F i).obj (U i)).symm :=
  Bundle.Iso.ext (LexMod.XP.one_via (fun i => (F i).over) q h U V e)

theorem one_base (h : q default = .id _) :
    (one F q h).base = (Bundle.tensorOne fun i => (F i).base).symm :=
  Bundle.Iso.ext (LexMod.XP.one_base (fun i => (F i).over) q h)

end Singleton

section Empty

variable [IsEmpty ι]

variable (p F H)

/-- External product structure from a base isomorphism for an empty index type. -/
def empty (e : H.base ≅ᵦ C.unit) : XP p F H where
  «over» := LexMod.XP.empty p (fun i => (F i).over) H.over e.obj
  gen := LexMod.XP.empty p (fun i => (F i).gen) H.gen e.fiber
  comm := LexMod.XP.rel_empty p (fun i => (F i).link) e.comm

@[simp] theorem empty_over (e : H.base ≅ᵦ C.unit) :
    (empty p F H e).over = LexMod.XP.empty p (fun i => (F i).over) H.over e.obj := rfl
@[simp] theorem empty_gen (e : H.base ≅ᵦ C.unit) :
    (empty p F H e).gen = LexMod.XP.empty p (fun i => (F i).gen) H.gen e.fiber := rfl

theorem empty_iso (e : H.base ≅ᵦ C.unit) (U : ∀ i, (S i).Obj) :
    (empty p F H e).iso U =
      (H.homIso (splitEmpty p fun i => (U i).vb)).trans
        (e.trans (Bundle.tensorEmpty fun i => (F i).obj (U i)).symm) :=
  Bundle.Iso.ext (LexMod.XP.empty_iso p (fun i => (F i).over) H.over e.obj U)

variable {p F H}

theorem isMap_empty (p : ∀ i, AG.Hom T.X (S i).X)
    (e : H.base ≅ᵦ C.unit) (e' : H'.base ≅ᵦ C.unit)
    (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H')
    (w : e'.hom ∘ᵦ g.base = e.hom) :
    (empty p F H e).IsMap (empty p F' H' e') f g :=
  LexMod.XP.isMap_empty p e.obj e'.obj (fun i => (f i).over) g.over (congrArg Bundle.Hom.obj w)

variable (p F H)

theorem empty_via (e : H.base ≅ᵦ C.unit) (U : ∀ i, (S i).Obj)
    (V : T.Obj) (d) :
    (empty p F H e).via U V d =
      (H.mapIso V T.baseObj (d.trans (splitEmpty p fun i => (U i).vb))).trans
        (e.trans (Bundle.tensorEmpty fun i => (F i).obj (U i)).symm) :=
  Bundle.Iso.ext (LexMod.XP.empty_via p (fun i => (F i).over) H.over e.obj U V d)

theorem empty_base (e : H.base ≅ᵦ C.unit) :
    (empty p F H e).base = e.trans (Bundle.tensorEmpty fun i => (F i).base).symm :=
  Bundle.Iso.ext (LexMod.XP.empty_base p (fun i => (F i).over) H.over e.obj)

end Empty

theorem congr_via (x : XP p F H)
    (e : ∀ i, (F i).Iso (F' i)) (h : H.Iso H') (U : ∀ i, (S i).Obj) (V : T.Obj) (d) :
    (x.congr e h).via U V d =
      (h.app V).symm.trans ((x.via U V d).trans (Bundle.Iso.tensor fun i => (e i).app (U i))) :=
  Bundle.Iso.ext (LexMod.XP.congr_via x.over (fun i => (e i).over) h.over U V d)

theorem congr_base (x : XP p F H)
    (e : ∀ i, (F i).Iso (F' i)) (h : H.Iso H') :
    (x.congr e h).base =
      h.base.symm.trans (x.base.trans (Bundle.Iso.tensor fun i => (e i).base)) :=
  Bundle.Iso.ext (LexMod.XP.congr_base x.over (fun i => (e i).over) h.over)

end XP
end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness Stage AG

variable {C D : AC} [C.Tensor] [D.Tensor] {T : LexChart}
variable {P : AC.Map C D} [P.Monoidal]

section bool
variable {S : Bool → LexChart} {p : ∀ i, AG.Hom T.X (S i).X}
  {F : ∀ i, BLex (S i) C} {G : ∀ i, BLex (S i) D}
  {H : BLex T C} {K : BLex T D}
  {l : ∀ i, Link P (F i) (G i)} {m : Link P H K}

theorem XP.Rel.bool {x : XP p F H} {y : XP p G K} (h : Rel l m x y) :
    XP₂.Rel (l false) (l true) m x.bool y.bool := h.over.bool

theorem XP₂.Rel.ofBool (p : ∀ i, AG.Hom T.X (S i).X)
    (l : ∀ i, Link P (F i) (G i))
    {x : XP₂ (p false) (p true) (F false) (F true) H}
    {y : XP₂ (p false) (p true) (G false) (G true) K}
    (h : Rel (l false) (l true) m x y) :
    XP.Rel l m (XP.ofBool p F H x) (XP.ofBool p G K y) :=
  h.over.ofBool p (fun i => (l i).over)

theorem XP.rel_bool {x : XP p F H} {y : XP p G K} :
    XP₂.Rel (l false) (l true) m x.bool y.bool ↔ Rel l m x y :=
  ⟨fun h => by
    simpa only [ofBool_bool] using h.ofBool p l,
   fun h => h.bool⟩

end bool

namespace XP₂
variable {S R : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
  {F : BLex S C} {G : BLex R C} {H : BLex T C}
  {F' : BLex S D} {G' : BLex R D} {H' : BLex T D}
  {l : Link P F F'} {r : Link P G G'} {m : Link P H H'}
  {x : XP₂ p q F G H} {y : XP₂ p q F' G' H'}

theorem rel_toBool :
    XP.Rel (Bool.rec l r) m x.toBool y.toBool ↔ Rel l r m x y := by
  rw [← XP.rel_bool, bool_toBool, bool_toBool]

theorem Rel.toBool (h : Rel l r m x y) :
    XP.Rel (Bool.rec l r) m x.toBool y.toBool :=
  rel_toBool.mpr h

end XP₂

namespace XP
variable {ι κ : Type} [Finite ι] [Finite κ]
  {S : ι → LexChart} {p : ∀ i, AG.Hom T.X (S i).X}
  {F : ∀ i, BLex (S i) C} {G : ∀ i, BLex (S i) D}
  {H : BLex T C} {K : BLex T D}
  {l : ∀ i, Link P (F i) (G i)} {m : Link P H K}

variable (e : κ ≃ ι)

theorem Rel.reindex {x : XP p F H} {y : XP p G K} (h : Rel l m x y) :
    Rel (fun j => l (e j)) m (x.reindex e) (y.reindex e) := h.over.reindex e

section
variable (p l)

theorem Rel.unreindex {x : XP (fun j => p (e j)) (fun j => F (e j)) H}
    {y : XP (fun j => p (e j)) (fun j => G (e j)) K}
    (h : Rel (fun j => l (e j)) m x y) :
    Rel l m (XP.unreindex p F e x) (XP.unreindex p G e y) :=
  h.over.unreindex p (fun i => (l i).over) e

theorem rel_unreindex {x y} :
    Rel l m (unreindex p F e x) (unreindex p G e y) ↔ Rel (fun j => l (e j)) m x y :=
  ⟨fun h => by simpa only [reindex_unreindex] using h.reindex e, .unreindex p l e⟩
end

theorem rel_reindex {x : XP p F H} {y : XP p G K} :
    Rel (fun j => l (e j)) m (x.reindex e) (y.reindex e) ↔ Rel l m x y := by
  rw [← rel_unreindex p l e, unreindex_reindex, unreindex_reindex]

variable (p l)

theorem rel_empty [IsEmpty ι] {a : H.base ≅ᵦ C.unit} {b : K.base ≅ᵦ D.unit}
    (h : (m.link T.baseObj).relIso P.unitLink a b) :
    Rel l m (empty p F H a) (empty p G K b) :=
  LexMod.XP.rel_empty p (fun i => (l i).over) h.obj

variable [Unique ι]

theorem rel_one (q : ∀ i, AG.Hom (S default).X (S i).X) (h : q default = .id _) :
    Rel l (l default) (one F q h) (one G q h) :=
  LexMod.XP.rel_one (fun i => (l i).over) q h

end XP
end OAI.NumberTheory.BSD.BLex
