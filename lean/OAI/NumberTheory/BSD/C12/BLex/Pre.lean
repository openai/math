module

public import OAI.NumberTheory.BSD.C12.BLex.Basic
public import OAI.NumberTheory.BSD.C12.BLex.Linear
public import OAI.NumberTheory.BSD.C06.Lex.Pre

/-!
# Strict precomposition on bundle-valued section functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AG

variable {R S T : LexChart} {A : AC}
variable (F : BLex T A) {G : BLex T A}

section pre

variable (q : LexChart.Pre S T)

/-- Strict precomposition. -/
@[implicit_reducible] def pre : BLex S A where
  over := F.over.pre q
  gen := F.gen.pre q
  link := ⟨fun U => (F.obj (q.obj U)).link.iso, (F.link.pre q).naturality⟩
  free U := (F.obj (q.obj U)).free

@[acproj] theorem pre_over : (F.pre q).over = F.over.pre q := rfl
@[acproj] theorem pre_gen : (F.pre q).gen = F.gen.pre q := rfl
theorem pre_link : (F.pre q).link = F.link.pre q := rfl
theorem pre_obj (U : S.Obj) : (F.pre q).obj U = F.obj (q.obj U) := rfl

theorem pre_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.pre q).map U V f = F.map (q.obj U) (q.obj V) (q.map U V f) := rfl

theorem pre_id : F.pre (.id T) = F := rfl

theorem pre_comp (p : LexChart.Pre R S) :
    F.pre (q.comp p) = (F.pre q).pre p := rfl

variable {q} {r : LexChart.Pre S T}

def preMap (e : q.Hom r) : (F.pre q).Hom (F.pre r) where
  over := F.over.preMap e
  gen := F.gen.preMap e
  comm U := (F.map (q.obj U) (r.obj U) (e.app U)).comm

@[simp] theorem preMap_over (e : q.Hom r) : (F.preMap e).over = F.over.preMap e := rfl
@[simp] theorem preMap_gen (e : q.Hom r) : (F.preMap e).gen = F.gen.preMap e := rfl
@[simp] theorem preMap_app (e : q.Hom r) (U : S.Obj) :
    (F.preMap e).app U = F.map (q.obj U) (r.obj U) (e.app U) := rfl

def preIso (e : q.Iso r) : (F.pre q).Iso (F.pre r) where
  over := F.over.preIso e
  gen := F.gen.preIso e
  comm U := (F.mapIso (q.obj U) (r.obj U) (e.app U)).comm

@[simp] theorem preIso_over (e : q.Iso r) : (F.preIso e).over = F.over.preIso e := rfl
@[simp] theorem preIso_gen (e : q.Iso r) : (F.preIso e).gen = F.gen.preIso e := rfl
@[simp] theorem preIso_app (e : q.Iso r) (U : S.Obj) :
    (F.preIso e).app U = F.mapIso (q.obj U) (r.obj U) (e.app U) := rfl

theorem preIso_hom (e : q.Iso r) :
    (F.preIso e).hom = F.preMap e.hom := rfl

variable {F}

def Hom.pre (t : F.Hom G) (q : LexChart.Pre S T) : (F.pre q).Hom (G.pre q) where
  over := t.over.pre q
  gen := t.gen.pre q
  comm U := (t.app (q.obj U)).comm

@[simp] theorem Hom.pre_over (t : F.Hom G) (q : LexChart.Pre S T) : (t.pre q).over = t.over.pre q := rfl
@[simp] theorem Hom.pre_gen (t : F.Hom G) (q : LexChart.Pre S T) : (t.pre q).gen = t.gen.pre q := rfl
@[simp] theorem Hom.pre_app (t : F.Hom G) (q : LexChart.Pre S T) (U : S.Obj) :
    (t.pre q).app U = t.app (q.obj U) := rfl

def Iso.pre (t : F.Iso G) (q : LexChart.Pre S T) : (F.pre q).Iso (G.pre q) where
  over := t.over.pre q
  gen := t.gen.pre q
  comm U := (t.app (q.obj U)).comm

@[simp] theorem Iso.pre_over (t : F.Iso G) (q : LexChart.Pre S T) : (t.pre q).over = t.over.pre q := rfl
@[simp] theorem Iso.pre_gen (t : F.Iso G) (q : LexChart.Pre S T) : (t.pre q).gen = t.gen.pre q := rfl
@[simp] theorem Iso.pre_app (t : F.Iso G) (q : LexChart.Pre S T) (U : S.Obj) :
    (t.pre q).app U = t.app (q.obj U) := rfl

theorem Hom.pre_naturality (t : F.Hom G) (e : q.Hom r) :
    (t.pre r).comp (F.preMap e) = (G.preMap e).comp (t.pre q) :=
  Hom.ext_app fun U => t.naturality _ _ (e.app U)

theorem Acyclic.pre (U : S.Obj) (h : F.Acyclic (q.obj U).vb) :
    (F.pre q).Acyclic U.vb :=
  h.over.pre U

theorem Exact.pre (h : F.Exact) (q : LexChart.Pre S T) :
    (F.pre q).Exact :=
  h.over.pre q

variable [A.Tensor] {K : Type} [CommRing K] [Over K S.X] [Over K T.X] {k : A.KLin K}

theorem IsLinear.pre (h : F.IsLinear k) (hq : q.IsLinear K) :
    (F.pre q).IsLinear k :=
  h.over.pre hq

end pre

section pull

/-- Precomposition by pullback, ignoring tags. On morphisms, use
`Hom.pre` or `Iso.pre`. -/
@[implicit_reducible] def pull (S : LexChart) (f : AG.Hom T.X S.X) : BLex S A :=
  F.pre (.pull S T f)

@[acproj] theorem pull_over (S : LexChart) (f : AG.Hom T.X S.X) :
    (F.pull S f).over = F.over.pull S f := rfl
@[acproj] theorem pull_gen (S : LexChart) (f : AG.Hom T.X S.X) :
    (F.pull S f).gen = F.gen.pull S f := rfl
theorem pull_obj (S : LexChart) (f : AG.Hom T.X S.X) (U : S.Obj) :
    (F.pull S f).obj U = F.on (U.vb.pull f) := rfl

theorem pull_map (f : AG.Hom T.X S.X) (U V : S.Obj) (g : U.vb ⟶ᵥ V.vb) :
    (F.pull S f).map U V g = F.hom (g.pull f) := rfl

variable {F}

theorem Acyclic.pull {f : AG.Hom T.X S.X} {U : VB S.X} (h : F.Acyclic (U.pull f)) :
    (F.pull S f).Acyclic U :=
  h.pre (.ofVB U)

theorem Exact.pull (h : F.Exact) (S : LexChart) (f : AG.Hom T.X S.X) :
    (F.pull S f).Exact :=
  h.pre _

variable [A.Tensor] {K : Type} [CommRing K] [Over K S.X] [Over K T.X] {k : A.KLin K}

theorem IsLinear.pull {f : AG.Hom T.X S.X} (h : F.IsLinear k) (hf : f.IsOver K) :
    (F.pull S f).IsLinear k :=
  h.pre (LexChart.Pre.isLinear_pull hf)

end pull

section twist

/-- Precomposition by twist, ignoring tags. On morphisms, use
`Hom.pre` or `Iso.pre`. -/
@[implicit_reducible] def twist (L : Line T.X) : BLex T A :=
  F.pre (.twist T L)

@[acproj] theorem twist_over (L : Line T.X) : (F.twist L).over = F.over.twist L := rfl
@[acproj] theorem twist_gen (L : Line T.X) : (F.twist L).gen = F.gen.twist L := rfl
theorem twist_obj (L : Line T.X) (U : T.Obj) : (F.twist L).obj U = F.on (U.vb.twist L) := rfl

theorem twist_map (L : Line T.X) (U V : T.Obj) (g : U.vb ⟶ᵥ V.vb) :
    (F.twist L).map U V g = F.hom (g.twist L) := rfl

variable {F}

theorem Acyclic.twist {L : Line T.X} {U : VB T.X} (h : F.Acyclic (U.twist L)) :
    (F.twist L).Acyclic U :=
  h.pre (.ofVB U)

theorem Exact.twist (h : F.Exact) (L : Line T.X) : (F.twist L).Exact :=
  h.pre _

variable [A.Tensor] {K : Type} [CommRing K] [Over K T.X] {k : A.KLin K}

theorem IsLinear.twist (h : F.IsLinear k) (L : Line T.X) :
    (F.twist L).IsLinear k :=
  h.pre (LexChart.Pre.isLinear_twist L)

end twist

end OAI.NumberTheory.BSD.BLex
