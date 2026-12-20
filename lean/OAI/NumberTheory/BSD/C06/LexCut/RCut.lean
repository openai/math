module
public import OAI.NumberTheory.BSD.C06.LexCut.Basic
public import OAI.NumberTheory.BSD.C12.BLex.Defs
public import OAI.NumberTheory.BSD.C03.Sat

/-!
# Rational cuts

A rational cut of a BLex is a cut of the generic functor with rational
values. Such cuts provide integral subfunctors by pointwise saturation.
Acyclicity of a cut refers to the **generic**, not saturated, functor.

* `X : F.RCut`, `X.toCut : F.gen.Cut`; `X.obj U`, `X.on`, `X.base`, ... inherited.
  Generic cut lemmas: use `X.toCut` explicitly; no coercion.
  To compare with unbundled rationality, `F.Rational`.
* `X.satCut : F.over.Cut`, `X.sat` as BLex; strict pointwise.
* `F.generic` and `RCut.satCut` form a Galois connection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open AG

variable {S : LexChart} {A : AC} {F G H : BLex S A}

/-- A rational compatible cut. -/
structure RCut (F : BLex S A) extends LexMod.Cut F.gen where
  rational (U : S.Obj) : (F.obj U).Good (toCut.obj U)

/-- Rationality of a generic cut. -/
def Rational (F : BLex S A) (X : F.gen.Cut) : Prop := ∀ U, (F.obj U).Good (X.obj U)

namespace RCut

theorem isRational (X : F.RCut) : F.Rational X.toCut := X.rational

theorem toCut_injective : Function.Injective (toCut : F.RCut → F.gen.Cut) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

@[ext] theorem ext {X Y : F.RCut} (h : ∀ U, X.obj U = Y.obj U) : X = Y :=
  toCut_injective (LexMod.Cut.ext h)

instance : PartialOrder F.RCut := PartialOrder.lift toCut toCut_injective

theorem le_def {X Y : F.RCut} : X ≤ Y ↔ ∀ U, X.obj U ≤ Y.obj U := Iff.rfl

@[simp] theorem toCut_le {X Y : F.RCut} : X.toCut ≤ Y.toCut ↔ X ≤ Y := Iff.rfl

instance : BoundedOrder F.RCut where
  top := ⟨⊤, fun U => (F.obj U).good_top⟩
  bot := ⟨⊥, fun U => (F.obj U).good_bot⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

instance : Inhabited F.RCut := ⟨⊥⟩

instance : SemilatticeInf F.RCut where
  inf X Y := ⟨X.toCut ⊓ Y.toCut, fun U => (X.rational U).inf (Y.rational U)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k U := le_inf (h U) (k U)

@[simp] theorem toCut_top : (⊤ : F.RCut).toCut = ⊤ := rfl
@[simp] theorem toCut_bot : (⊥ : F.RCut).toCut = ⊥ := rfl
@[simp] theorem toCut_inf (X Y : F.RCut) : (X ⊓ Y).toCut = X.toCut ⊓ Y.toCut := rfl

variable (X : F.RCut)

/-- Integral compatible cut obtained by pointwise saturation. -/
@[implicit_reducible] def satCut : F.over.Cut where
  obj U := (F.obj U).sat (X.obj U)
  le_comap U V f := (Obj.Hom.gc _ _ _).mp <|
    ((F.map U V f).map_le_sat_iff (X.rational U) (X.rational V)).mpr
      (X.toCut.map_le U V f)
  comap_eq_ses U V _ f _ h :=
    ((F.map U V f).sat_comap (X.rational V)).symm.trans
      (congrArg (F.obj U).sat (X.toCut.comap_eq_ses U V h))

theorem satCut_obj (U : S.Obj) : X.satCut.obj U = (F.obj U).sat (X.obj U) := rfl

theorem rel_satCut : F.link.relCut X.satCut X.toCut :=
  F.link.relCut_iff.mpr (fun U => (X.rational U).generic_sat)

/-- Saturated subfunctor, with generic functor given by this cut. -/
@[implicit_reducible] def sat : BLex S A where
  over := X.satCut.sub
  gen := X.sub
  link := {
    app U := ((F.obj U).link.sub (X.rational U).generic_sat).iso
    naturality := (F.link.linkSub X.rel_satCut).naturality
  }
  free U := (F.obj U).free.sub _

@[acproj] theorem sat_over : X.sat.over = X.satCut.sub := rfl
@[acproj] theorem sat_gen : X.sat.gen = X.sub := rfl
theorem sat_link : X.sat.link = F.link.linkSub X.rel_satCut := rfl

theorem sat_obj (U : S.Obj) :
    X.sat.obj U = (F.obj U).sub (X.obj U) (X.rational U) := rfl

def satIncl : X.sat.Hom F where
  over := X.satCut.incl
  gen := X.incl
  comm U := (F.obj U).link.rel_incl (X.rational U).generic_sat

@[simp] theorem satIncl_over : X.satIncl.over = X.satCut.incl := rfl
@[simp] theorem satIncl_gen : X.satIncl.gen = X.incl := rfl
theorem satIncl_app (U : S.Obj) :
    X.satIncl.app U = (F.obj U).incl (X.obj U) (X.rational U) := rfl

end RCut

/-- Rational cut from any integral compatible cut. -/
def generic (F : BLex S A) (X : F.over.Cut) : F.RCut :=
  ⟨F.link.sendCut X, fun U => (F.obj U).good_generic (X.obj U)⟩

@[simp] theorem generic_toCut (X : F.over.Cut) :
    (F.generic X).toCut = F.link.sendCut X := rfl

theorem generic_obj (X : F.over.Cut) (U : S.Obj) :
    (F.generic X).obj U = (F.obj U).generic (X.obj U) := rfl

@[simp] theorem generic_satCut (X : F.RCut) :
    F.generic X.satCut = X := RCut.toCut_injective X.rel_satCut.eq

theorem generic_gc (F : BLex S A) : GaloisConnection F.generic RCut.satCut :=
  fun _ X => forall_congr' fun U => ((F.obj U).le_sat_iff (X.rational U)).symm

@[gcongr] theorem generic_mono : Monotone F.generic := F.generic_gc.monotone_l

@[simp] theorem generic_bot : F.generic ⊥ = ⊥ := F.generic_gc.l_bot

@[simp] theorem generic_top : F.generic ⊤ = ⊤ :=
  RCut.ext fun U => (F.obj U).generic_top

theorem generic_inf (X Y : F.over.Cut) :
    F.generic (X ⊓ Y) = F.generic X ⊓ F.generic Y :=
  RCut.ext fun U => (F.obj U).generic_inf _ _

namespace RCut

@[gcongr] theorem satCut_mono : Monotone (satCut (F := F)) := F.generic_gc.monotone_u

@[simp] theorem satCut_le_satCut {X Y : F.RCut} :
    X.satCut ≤ Y.satCut ↔ X ≤ Y := by rw [← F.generic_gc, generic_satCut]

@[simp] theorem satCut_bot : (⊥ : F.RCut).satCut = ⊥ :=
  LexMod.Cut.ext fun U => (F.obj U).sat_bot

@[simp] theorem satCut_top : (⊤ : F.RCut).satCut = ⊤ := F.generic_gc.u_top

theorem satCut_inf (X Y : F.RCut) :
    (X ⊓ Y).satCut = X.satCut ⊓ Y.satCut := F.generic_gc.u_inf

end RCut

namespace Hom

/-- Pullback of a rational cut. -/
def comap (p : F.Hom G) (Y : G.RCut) : F.RCut :=
  ⟨p.gen.comap Y.toCut, fun U => (Y.rational U).comap (p.app U)⟩

@[simp] theorem comap_toCut (p : F.Hom G) (Y : G.RCut) :
    (p.comap Y).toCut = p.gen.comap Y.toCut := rfl

@[simp] theorem comap_satCut (p : F.Hom G) (Y : G.RCut) :
    (p.comap Y).satCut = p.over.comap Y.satCut :=
  LexMod.Cut.ext fun U => (p.app U).sat_comap (Y.rational U)

@[gcongr] theorem comap_mono (p : F.Hom G) : Monotone p.comap :=
  fun _ _ h => p.gen.comap_mono h

theorem generic_comap (p : F.Hom G) (Y : G.over.Cut) :
    F.generic (p.over.comap Y) = p.comap (G.generic Y) :=
  RCut.ext fun U => (p.app U).generic_comap (Y.obj U)

def ker (p : F.Hom G) : F.RCut := p.comap ⊥

@[simp] theorem ker_toCut (p : F.Hom G) : p.ker.toCut = p.gen.ker := rfl

@[simp] theorem ker_satCut (p : F.Hom G) : p.ker.satCut = p.over.ker := by
  rw [ker, comap_satCut, RCut.satCut_bot]; rfl

variable (p : F.Hom G) (hp : ∀ U, Function.Injective (p.gen.app U))

/-- Pointwise image, for generic injections. -/
def mapInj (hp : ∀ U, Function.Injective (p.gen.app U)) (X : F.RCut) : G.RCut :=
  ⟨p.gen.mapInj hp X.toCut, fun U => (X.rational U).map (p.app U)⟩

@[simp] theorem mapInj_toCut (X : F.RCut) :
    (p.mapInj hp X).toCut = p.gen.mapInj hp X.toCut := rfl

theorem gc_mapInj : GaloisConnection (p.mapInj hp) p.comap :=
  fun X Y => p.gen.gc_mapInj hp X.toCut Y.toCut

@[gcongr] theorem mapInj_mono : Monotone (p.mapInj hp) := (p.gc_mapInj hp).monotone_l

@[simp] theorem comap_mapInj (X : F.RCut) : p.comap (p.mapInj hp X) = X :=
  RCut.toCut_injective (p.gen.comap_mapInj hp _)

end Hom

namespace Iso

variable (e : F.Iso G)

/-- Rational cut transport. -/
def rcut : F.RCut ≃o G.RCut where
  toFun := e.hom.mapInj (fun U => (e.gen.app U).injective)
  invFun := e.symm.hom.mapInj (fun U => (e.symm.gen.app U).injective)
  left_inv X := RCut.toCut_injective (e.gen.symm_cut_cut X.toCut)
  right_inv Y := RCut.toCut_injective (e.gen.cut_symm_cut Y.toCut)
  map_rel_iff' {X Y} := e.gen.cut.le_iff_le (x := X.toCut) (y := Y.toCut)

@[simp] theorem rcut_toCut (X : F.RCut) : (e.rcut X).toCut = e.gen.cut X.toCut := rfl

theorem rcut_apply (X : F.RCut) :
    e.rcut X = e.hom.mapInj (fun U => (e.gen.app U).injective) X := rfl

-- Use intentionally; direct defeq comparisons with the inverse can be costly.
theorem rcut_symm : e.rcut.symm = e.symm.rcut := OrderIso.ext <|
  funext fun Y => (e.symm.rcut_apply Y).symm

theorem comap_eq_rcut (Y : G.RCut) : e.hom.comap Y = e.symm.rcut Y :=
  RCut.toCut_injective (e.gen.comap_eq_cut Y.toCut)

@[simp] theorem rcut_satCut (X : F.RCut) :
    (e.rcut X).satCut = e.over.cut X.satCut := by
  have h := e.comap_eq_rcut (e.rcut X)
  rw [← e.rcut_symm, e.rcut.symm_apply_apply] at h
  apply e.over.cut.symm.injective
  rw [e.over.cut.symm_apply_apply, LexMod.Iso.cut_symm, ← LexMod.Iso.comap_eq_cut]
  exact (e.hom.comap_satCut _).symm.trans (congrArg RCut.satCut h)

end Iso

section unbundled

@[simp] theorem rational_top (F : BLex S A) : F.Rational ⊤ := (⊤ : F.RCut).isRational
@[simp] theorem rational_bot (F : BLex S A) : F.Rational ⊥ := (⊥ : F.RCut).isRational

theorem Rational.inf {X Y : F.gen.Cut} (hx : F.Rational X) (hy : F.Rational Y) :
    F.Rational (X ⊓ Y) := fun U => (hx U).inf (hy U)

theorem rational_sInf {s : Set F.gen.Cut} (hs : s.Finite) (h : ∀ X ∈ s, F.Rational X) :
    F.Rational (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert X s _ _ ih =>
    rw [sInf_insert]
    exact (h X (Set.mem_insert ..)).inf (ih fun Y hy => h Y (Set.mem_insert_of_mem _ hy))

theorem rational_iInf {ι : Sort*} [Finite ι] {X : ι → F.gen.Cut}
    (h : ∀ i, F.Rational (X i)) : F.Rational (⨅ i, X i) :=
  rational_sInf (Set.finite_range X) (by rintro _ ⟨i,rfl⟩; exact h i)

theorem Rational.comap {X : G.gen.Cut} (h : G.Rational X) (p : F.Hom G) :
    F.Rational (p.gen.comap X) := (p.comap ⟨X,h⟩).isRational

theorem Rational.mapInj {X : F.gen.Cut} (h : F.Rational X) (p : F.Hom G)
    (hp : ∀ U, Function.Injective (p.gen.app U)) :
    G.Rational (p.gen.mapInj hp X) := (p.mapInj hp ⟨X,h⟩).isRational

theorem Rational.iso {X : F.gen.Cut} (h : F.Rational X) (e : F.Iso G) :
    G.Rational (e.gen.cut X) := (e.rcut ⟨X,h⟩).isRational

end unbundled

namespace RCut

variable {ι : Sort*} [Finite ι]

/-- Finite meet, computed pointwise. -/
def meet (X : ι → F.RCut) : F.RCut :=
  ⟨⨅ i, (X i).toCut, rational_iInf (fun i => (X i).isRational)⟩

@[simp] theorem meet_toCut (X : ι → F.RCut) :
    (meet X).toCut = ⨅ i, (X i).toCut := rfl

theorem le_meet_iff {Y : F.RCut} {X : ι → F.RCut} :
    Y ≤ meet X ↔ ∀ i, Y ≤ X i := by rw [← toCut_le, meet_toCut, le_iInf_iff]; rfl

theorem meet_le (X : ι → F.RCut) (i : ι) : meet X ≤ X i :=
  le_meet_iff.mp le_rfl i

theorem le_meet {Y : F.RCut} {X : ι → F.RCut} (h : ∀ i, Y ≤ X i) :
    Y ≤ meet X := le_meet_iff.mpr h

@[gcongr] theorem meet_mono {X Y : ι → F.RCut} (h : ∀ i, X i ≤ Y i) :
    meet X ≤ meet Y := le_meet (fun i => le_trans (meet_le X i) (h i))

end RCut
end OAI.NumberTheory.BSD.BLex
