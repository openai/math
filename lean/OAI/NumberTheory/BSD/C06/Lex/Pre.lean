module

public import OAI.NumberTheory.BSD.C06.Lex.Basic
public import OAI.NumberTheory.BSD.AG.VB.More

/-!
# Precomposition of a section functor

A `LexChart.Pre S T` sends tagged bundles strictly to tagged bundles and preserves
short exact sequences. As in `LexMod`, `map` takes explicit objects.
`F.pre H` is strict on objects and maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open AG ShaFiniteness ShaFiniteness.Stage

structure LexChart.Pre (S T : LexChart) where
  obj : S.Obj → T.Obj
  map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) : (obj U).vb ⟶ᵥ (obj V).vb
  map_id (U : S.Obj) : map U U U.vb.id = (obj U).vb.id
  map_comp (U V W : S.Obj) (g : V.vb ⟶ᵥ W.vb) (f : U.vb ⟶ᵥ V.vb) :
    map U W (g.comp f) = (map V W g).comp (map U V f)
  map_add (U V : S.Obj) (f g : U.vb ⟶ᵥ V.vb) :
    map U V (f + g) = map U V f + map U V g
  map_ses (U V W : S.Obj) {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} :
    VB.SES f g → VB.SES (map U V f) (map V W g)

variable {R S T : LexChart} {C D : Stage}

namespace LexChart.Pre

attribute [simp] map_id map_add

@[implicit_reducible] def id (S : LexChart) : LexChart.Pre S S where
  obj U := U
  map _ _ f := f
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl
  map_add _ _ _ _ := rfl
  map_ses _ _ _ _ _ h := h

variable (q : LexChart.Pre S T)

@[implicit_reducible] def comp (p : LexChart.Pre R S) : LexChart.Pre R T where
  obj U := q.obj (p.obj U)
  map U V f := q.map (p.obj U) (p.obj V) (p.map U V f)
  map_id _ := by rw [p.map_id, q.map_id]
  map_comp U V W g f := by rw [p.map_comp U V W, q.map_comp _ (p.obj V)]
  map_add _ _ _ _ := by rw [p.map_add, q.map_add]
  map_ses U V W _ _ h := q.map_ses _ _ _ (p.map_ses U V W h)

/-- Linearity over K. -/
structure IsLinear (K : Type) [CommRing K] [Over K S.X] [Over K T.X] : Prop where
  map_smul (U V : S.Obj) (a : K) (f : U.vb ⟶ᵥ V.vb) :
    q.map U V (a • f) = a • q.map U V f

structure Hom (q' : LexChart.Pre S T) where
  app (U : S.Obj) : (q.obj U).vb ⟶ᵥ (q'.obj U).vb
  naturality (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (app V).comp (q.map U V f) = (q'.map U V f).comp (app U)

structure Iso (q' : LexChart.Pre S T) where
  app (U : S.Obj) : (q.obj U).vb ≃ᵥ (q'.obj U).vb
  naturality (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (app V).hom.comp (q.map U V f) = (q'.map U V f).comp (app U).hom

def Iso.hom {q q' : LexChart.Pre S T} (e : q.Iso q') : q.Hom q' where
  app U := (e.app U).hom
  naturality := e.naturality

end LexChart.Pre

namespace LexMod

variable (F : LexMod T C) (q : LexChart.Pre S T)

/-- Strict precomposition. -/
@[implicit_reducible] def pre : LexMod S C where
  obj U := F.obj (q.obj U)
  map U V f := F.map (q.obj U) (q.obj V) (q.map U V f)
  map_id _ := by rw [q.map_id, F.map_id]
  map_comp U V W g f := by rw [q.map_comp U V W, F.map_comp _ (q.obj V)]
  map_add _ _ _ _ := by rw [q.map_add, F.map_add]
  map_ses U V W _ _ h := F.map_ses _ _ _ (q.map_ses U V W h)

lemma pre_obj (U : S.Obj) : (F.pre q).obj U = F.obj (q.obj U) := rfl
lemma pre_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.pre q).map U V f = F.map (q.obj U) (q.obj V) (q.map U V f) := rfl

lemma pre_id : F.pre (.id T) = F := rfl
lemma pre_comp (p : LexChart.Pre R S) :
    F.pre (q.comp p) = (F.pre q).pre p := rfl

lemma push_pre (P : AddFun C D) [P.LExact] :
    (F.pre q).push P = (F.push P).pre q := rfl

variable {F} {G : LexMod T C}

def Hom.pre (e : F.Hom G) (q : LexChart.Pre S T) : (F.pre q).Hom (G.pre q) :=
  ⟨fun U => e.app (q.obj U), fun _ _ _ => e.naturality _ _ _⟩

def Iso.pre (e : F.Iso G) (q : LexChart.Pre S T) : (F.pre q).Iso (G.pre q) :=
  ⟨fun U => e.app (q.obj U), fun _ _ _ => e.naturality _ _ _⟩

/-- Precomposition of a link. -/
def Link.pre {P : AddFun C D} [P.LExact] {H : LexMod T D}
    (l : Link P F H) (q : LexChart.Pre S T) : Link P (F.pre q) (H.pre q) :=
  Iso.pre l q

lemma IsLinear.pre {K : Type} [CommRing K] [Over K S.X] [Over K T.X] {s : C.Scalars K}
    {q : LexChart.Pre S T} (h : F.IsLinear s) (hq : q.IsLinear K) :
    (F.pre q).IsLinear s where
  map_smul _ _ _ _ := by rw [pre_map, pre_map, hq.map_smul, h.map_smul]

end LexMod

namespace LexChart.Pre

@[implicit_reducible] def pull (S T : LexChart) (f : AG.Hom T.X S.X) : Pre S T where
  obj U := .ofVB (U.vb.pull f)
  map _ _ g := g.pull f
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl
  map_add _ _ _ _ := rfl
  map_ses _ _ _ _ _ h := h.pull f

@[implicit_reducible] def twist (S : LexChart) (L : Line S.X) : Pre S S where
  obj U := .ofVB (U.vb.twist L)
  map _ _ g := g.twist L
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl
  map_add _ _ _ _ := rfl
  map_ses _ _ _ _ _ h := h.twist L

variable (q : Pre S T) (obj' : S.Obj → T.Obj) (e : ∀ U, (q.obj U).vb ≃ᵥ (obj' U).vb)

-- SES is invariant under isomorphism.
theorem modifySES {X : Space} {A B C D E F : VB X}
    {f : A ⟶ᵥ B} {g : B ⟶ᵥ C} (h : VB.SES f g)
    (a : A ≃ᵥ D) (b : B ≃ᵥ E) (c : C ≃ᵥ F) :
    VB.SES (b.hom.comp (f.comp a.inv)) (c.hom.comp (g.comp b.inv)) where
  inj p := (b.bij p).1.comp ((h.inj p).comp (a.symm.bij p).1)
  surj p := (c.bij p).2.comp ((h.surj p).comp (b.symm.bij p).2)
  exact := by
    intro p y
    change (c.fiber p) (g.fiber p ((b.fiber p).symm y)) = 0 ↔
      ∃ x, (b.fiber p) (f.fiber p ((a.fiber p).symm x)) = y
    rw [map_eq_zero_iff _ (c.fiber p).injective, h.exact p]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(a.fiber p) x, by simp [hx]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(a.fiber p).symm x, by simp⟩

include e

/-- Change object representatives, conjugating maps accordingly. -/
@[implicit_reducible] def modify : Pre S T where
  obj := obj'
  map U V f := (e V).hom.comp ((q.map U V f).comp (e U).inv)
  map_id _ := by simp
  map_comp U V W g f := by
    rw [q.map_comp U V W]
    simp only [VB.Hom.assoc]
    rw [← VB.Hom.assoc (e V).inv, (e V).inv_hom, VB.Hom.id_comp]
  map_add _ _ _ _ := by simp
  map_ses U V W _ _ h := modifySES (q.map_ses U V W h) (e U) (e V) (e W)

lemma modify_obj (U) : (q.modify obj' e).obj U = obj' U := rfl

lemma modify_map (U V : S.Obj) (f) :
    (q.modify obj' e).map U V f = (e V).hom.comp ((q.map U V f).comp (e U).inv) := rfl

def modifyIso : q.Iso (q.modify obj' e) where
  app := e
  naturality U V f := by rw [modify_map]; simp [VB.Hom.assoc]

end LexChart.Pre

namespace LexMod

/-- Precomposition via a pullback of vector bundles, discarding tags. -/
@[implicit_reducible] def pull (F : LexMod T C) (S : LexChart) (f : AG.Hom T.X S.X) :
    LexMod S C := F.pre (.pull S T f)

/-- Precomposition via twist, discarding tags. -/
@[implicit_reducible] def twist (F : LexMod S C) (L : Line S.X) :
    LexMod S C := F.pre (.twist S L)

end LexMod

namespace LexChart.Pre

variable {q r s : Pre S T}

def Hom.comp (g : r.Hom s) (f : q.Hom r) : q.Hom s where
  app U := (g.app U).comp (f.app U)
  naturality U V m := by
    rw [VB.Hom.assoc, f.naturality, ← VB.Hom.assoc, g.naturality, VB.Hom.assoc]

def Iso.trans (f : q.Iso r) (g : r.Iso s) : q.Iso s where
  app U := (f.app U).trans (g.app U)
  naturality := (g.hom.comp f.hom).naturality

def Iso.refl (q : Pre S T) : q.Iso q where
  app _ := .refl _
  naturality _ _ _ := rfl

def Iso.symm (f : q.Iso r) : r.Iso q where
  app U := (f.app U).symm
  naturality U V m := by
    change (f.app V).inv.comp _ = (q.map U V m).comp (f.app U).inv
    calc
      _ = (f.app V).inv.comp (((r.map U V m).comp (f.app U).hom).comp (f.app U).inv) := by
        rw [VB.Hom.assoc, VB.Iso.hom_inv, VB.Hom.comp_id]
      _ = _ := by rw [← f.naturality, VB.Hom.assoc, ←VB.Hom.assoc, VB.Iso.inv_hom,
        VB.Hom.id_comp]

def Hom.pre (f : q.Hom r) (p : Pre R S) : (q.comp p).Hom (r.comp p) where
  app U := f.app (p.obj U)
  naturality _ _ _ := f.naturality _ _ _

def Iso.pre (f : q.Iso r) (p : Pre R S) : (q.comp p).Iso (r.comp p) where
  app U := f.app (p.obj U)
  naturality _ _ _ := f.naturality _ _ _

variable {K : Type} [CommRing K] [Over K S.X] [Over K T.X]

theorem isLinear_id : (id S).IsLinear K := ⟨fun _ _ _ _ => rfl⟩

theorem isLinear_twist (L : Line S.X) : (twist S L).IsLinear K := ⟨fun _ _ _ _ => rfl⟩

theorem isLinear_pull {m : AG.Hom T.X S.X} (h : m.IsOver K) : (pull S T m).IsLinear K where
  map_smul U V a f := by
    change (m.reg (algebraMap K (O S.X) a)) • f.pull m =
      (algebraMap K (O T.X) a) • f.pull m
    rw [h]

theorem IsLinear.comp [Over K R.X] {p : Pre R S} (hq : q.IsLinear K) (hp : p.IsLinear K) :
    (q.comp p).IsLinear K where
  map_smul U V a f := by
    change q.map _ _ (p.map _ _ _) = _
    rw [hp.map_smul, hq.map_smul]; rfl

theorem IsLinear.modify (hq : q.IsLinear K) (obj' : S.Obj → T.Obj)
    (e : ∀ U, (q.obj U).vb ≃ᵥ (obj' U).vb) : (q.modify obj' e).IsLinear K where
  map_smul U V a f := by
    rw [modify_map, modify_map, hq.map_smul]
    apply VB.Hom.ext
    intro p
    apply LinearMap.ext
    intro x
    exact ((e V).hom.fiber p).map_smul ((algebraMap K (O T.X) a).val p.x) _

end LexChart.Pre

namespace LexMod

variable (F : LexMod T C) {q r : LexChart.Pre S T}

def preMap (e : q.Hom r) : (F.pre q).Hom (F.pre r) where
  app U := F.map _ _ (e.app U)
  naturality U V f := by rw [pre_map, pre_map, ← map_comp, ← map_comp, e.naturality]

def preIso (e : q.Iso r) : (F.pre q).Iso (F.pre r) where
  app U := F.mapIso _ _ (e.app U)
  naturality := (F.preMap e.hom).naturality

theorem preMap_app (e : q.Hom r) (U) :
    (F.preMap e).app U = F.map (q.obj U) (r.obj U) (e.app U) := rfl

theorem preIso_app (e : q.Iso r) (U) :
    (F.preIso e).app U = F.mapIso (q.obj U) (r.obj U) (e.app U) := rfl

variable {F}

theorem Acyclic.pre (U : S.Obj) (h : F.Acyclic (q.obj U).vb) :
    (F.pre q).Acyclic U.vb :=
  acyclic_of_surj fun {B D} _ _ s =>
    (h.map_ses _ _ _ (q.map_ses U (.ofVB B) (.ofVB D) s)).2.2

theorem Exact.pre (h : F.Exact) (q : LexChart.Pre S T) : (F.pre q).Exact :=
  fun A => (h _).pre (.ofVB A)

end LexMod
end OAI.NumberTheory.BSD
