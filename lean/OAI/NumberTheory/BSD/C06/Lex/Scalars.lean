module

public import OAI.NumberTheory.BSD.C06.Lex.Push
public import OAI.NumberTheory.BSD.Cat.Mat.KLin

/-!
# Scalar actions

For a section functor `F` on a geometry over `K` with values in
a stage with `K` scalars, there are two canonical actions of `K`:
`scalarInt` (via the geometry) and `scalarExt` (via the stage).
Each acts by natural endomorphisms, functorially in `F`; `IsLinear`
is equivalent to their agreement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open AG ShaFiniteness ShaFiniteness.Stage

variable {S T : LexChart} {C D : Stage}

section scalarExtAction
variable (F : LexMod S C)
variable {K : Type*} [Semiring K] (s : C.Scalars K)

def scalarExt : K →+* F.End where
  toFun r := ⟨fun U => s.map (F.obj U) r, fun _ _ _ => (s.comm _ _).symm⟩
  map_one' := Hom.ext fun U => (s.map (F.obj U)).map_one
  map_mul' _ _ := Hom.ext fun U => (s.map (F.obj U)).map_mul _ _
  map_zero' := Hom.ext fun U => (s.map (F.obj U)).map_zero
  map_add' _ _ := Hom.ext fun U => (s.map (F.obj U)).map_add _ _

@[simp] theorem scalarExt_app (r : K) (U) :
    (F.scalarExt s r).app U = s.map (F.obj U) r := rfl

theorem scalarExt_pre (r : K) (q : LexChart.Pre T S) :
    (F.pre q).scalarExt s r = (F.scalarExt s r).pre q := rfl

variable {F} {G : LexMod S C}

theorem Hom.scalarExt_comm (e : F.Hom G) (r : K) :
    e.comp (F.scalarExt s r) = (G.scalarExt s r).comp e :=
  Hom.ext fun _ => s.comm _ _

variable {s} {t : D.Scalars K} {P : AddFun C D} [P.LExact]

theorem scalarExt_push (F : LexMod S C) (h : P.Linear s t) (r : K) :
    (F.push P).scalarExt t r = (F.scalarExt s r).push P :=
  Hom.ext fun _ => (h _ _).symm

theorem Link.rel_scalarExt {H : LexMod S D} (l : Link P F H) (h : P.Linear s t) (r : K) :
    l.relHom l (F.scalarExt s r) (H.scalarExt t r) :=
  fun _ => h.rel_scalar _ _

end scalarExtAction

variable (F : LexMod S C)
variable (K : Type) [CommRing K] [Over K S.X]

theorem scalar_comp {X : Space} [Over K X] {A B : VB X} (a : K) (f : A ⟶ᵥ B) :
    (a • B.id).comp f = a • f := rfl

theorem comp_scalar {X : Space} [Over K X] {A B : VB X} (a : K) (f : A ⟶ᵥ B) :
    f.comp (a • A.id) = a • f := by
  apply VB.Hom.ext
  intro p
  apply LinearMap.ext
  intro x
  exact (f.fiber p).map_smul ((algebraMap K (O X) a).val p.x) x

def scalarInt : K →+* F.End where
  toFun a := {
    app U := F.map U U (a • U.vb.id)
    naturality _ _ _ := by rw [← map_comp, ← map_comp, scalar_comp, comp_scalar]
  }
  map_one' := Hom.ext fun U => by
    change F.map U U ((1 : K) • _) = _
    rw [one_smul, F.map_id]; rfl
  map_mul' a b := Hom.ext fun U => by
    change F.map U U ((a*b) • _) =
      (F.map U U (a • U.vb.id)).comp (F.map U U (b • U.vb.id))
    rw [← map_comp, scalar_comp, mul_smul]
  map_zero' := Hom.ext fun U => by
    change F.map U U ((0 : K) • _) = _
    rw [zero_smul, F.map_zero]; rfl
  map_add' a b := Hom.ext fun U => by
    change F.map U U ((a+b) • _) = _
    rw [add_smul, F.map_add]; rfl

@[simp] theorem scalarInt_app (a : K) (U) :
    (F.scalarInt K a).app U = F.map U U (a • U.vb.id) := rfl

variable {K}

theorem map_smul_scalarInt (U V : S.Obj) (a : K) (f : U.vb ⟶ᵥ V.vb) :
    F.map U V (a • f) = ((F.scalarInt K a).app V).comp (F.map U V f) := by
  rw [scalarInt_app, ← map_comp, scalar_comp]

theorem scalarInt_pre [Over K T.X] {q : LexChart.Pre T S} (h : q.IsLinear K) (a : K) :
    (F.pre q).scalarInt K a = (F.scalarInt K a).pre q :=
  Hom.ext fun U => by rw [scalarInt_app, pre_map, h.map_smul, q.map_id]; rfl

theorem scalarInt_push (P : AddFun C D) [P.LExact] (a : K) :
    (F.push P).scalarInt K a = (F.scalarInt K a).push P := rfl

variable {F} {G : LexMod S C}

theorem Hom.scalarInt_comm (e : F.Hom G) (a : K) :
    e.comp (F.scalarInt K a) = (G.scalarInt K a).comp e :=
  Hom.ext fun _ => e.naturality _ _ _

variable {P : AddFun C D} [P.LExact] {H : LexMod S D}

theorem Link.rel_scalarInt (l : Link P F H) (a : K) :
    l.relHom l (F.scalarInt K a) (H.scalarInt K a) :=
  fun U => l.rel_mapObj U U _

variable {s : C.Scalars K} {t : D.Scalars K}

theorem IsLinear.map_scalar (h : F.IsLinear s) (U : S.Obj) (a : K) :
    F.map U U (a • U.vb.id) = s.map (F.obj U) a := by
  rw [h.map_smul, F.map_id]; rfl

theorem IsLinear.scalarInt_eq (h : F.IsLinear s) : F.scalarInt K = F.scalarExt s :=
  RingHom.ext fun _ => Hom.ext fun U => h.map_scalar U _

theorem isLinear_iff : F.IsLinear s ↔ F.scalarInt K = F.scalarExt s :=
  ⟨fun h => h.scalarInt_eq, fun h => ⟨fun _ _ _ _ => by rw [map_smul_scalarInt, h]; rfl⟩⟩

theorem Link.isLinear_of (l : Link P F H) (hp : P.Linear s t) (h : F.IsLinear s) :
    H.IsLinear t :=
  isLinear_iff.mpr (RingHom.ext fun a =>
    (l.rel_scalarInt a).congr_eq (l.rel_scalarExt hp a)
      (DFunLike.congr_fun h.scalarInt_eq a))

theorem IsLinear.push (h : F.IsLinear s) (hp : P.Linear s t) :
    (F.push P).IsLinear t :=
  (F.rootLink P).isLinear_of hp h

theorem Iso.isLinear (e : F.Iso G) (h : F.IsLinear s) : G.IsLinear s :=
  Link.isLinear_of (P := .id C) e .id h

theorem Iso.isLinear_iff (e : F.Iso G) : F.IsLinear s ↔ G.IsLinear s :=
  ⟨e.isLinear, e.symm.isLinear⟩

theorem IsLinear.of_mono (h : G.IsLinear s) (e : F.Hom G)
    (he : Function.Injective (fun a : F.End => e.comp a)) :
    F.IsLinear s :=
  isLinear_iff.mpr (RingHom.ext fun a => he (by
    change e.comp _ = e.comp _
    rw [e.scalarInt_comm, e.scalarExt_comm, h.scalarInt_eq]))

theorem IsLinear.of_epi (h : G.IsLinear s) (e : G.Hom F)
    (he : Function.Injective (fun a : F.End => a.comp e)) :
    F.IsLinear s :=
  isLinear_iff.mpr (RingHom.ext fun a => he (by
    change (F.scalarInt K a).comp e = (F.scalarExt s a).comp e
    rw [← e.scalarInt_comm, ← e.scalarExt_comm, h.scalarInt_eq]))

theorem IsLinear.of_injective (h : G.IsLinear s) (e : F.Hom G)
    (he : ∀ U, Function.Injective (e.app U)) :
    F.IsLinear s :=
  h.of_mono e fun _ _ k => Hom.ext fun U => Obj.Hom.ext fun x =>
    he U (DFunLike.congr_fun (congrArg (fun a => a.app U) k) x)

theorem IsLinear.of_surjective (h : G.IsLinear s) (e : G.Hom F)
    (he : ∀ U, Function.Surjective (e.app U)) :
    F.IsLinear s :=
  h.of_epi e fun _ _ k => Hom.ext fun U => Obj.Hom.ext fun x => by
    obtain ⟨y, rfl⟩ := he U x
    exact DFunLike.congr_fun (congrArg (fun a => a.app U) k) y

theorem isLinear_zero : (0 : LexMod S C).IsLinear s :=
  ⟨fun _ _ _ _ => Obj.Hom.ext fun _ => Subsingleton.elim _ _⟩

theorem isLinear_rat (F : LexMod S C) [Over ℚ S.X] (s : C.Scalars ℚ) :
    F.IsLinear s :=
  isLinear_iff.mpr (Subsingleton.elim _ _)

end OAI.NumberTheory.BSD.LexMod
