module

public import OAI.NumberTheory.BSD.C12.BLex.Push
public import OAI.NumberTheory.BSD.Central.Arith.MapLinear
public import OAI.NumberTheory.BSD.C06.Lex.Scalars

/-!
# Scalar actions for BLex

Mirrors the LexMod API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AG ShaFiniteness ShaFiniteness.Stage

variable {S T : LexChart} {C D : AC}

/-- Lift compatible actions of a ring. -/
def ringAction (F : BLex S C) {R : Type*} [Semiring R]
    (f : R →+* F.over.End) (g : R →+* F.gen.End)
    (h : ∀ r, F.link.relHom F.link (f r) (g r)) : R →+* F.End where
  toFun r := ⟨f r, g r, h r⟩
  map_zero' := Hom.ext f.map_zero
  map_one' := Hom.ext f.map_one
  map_add' a b := Hom.ext (f.map_add a b)
  map_mul' a b := Hom.ext (f.map_mul a b)

section scalarExtAction
variable [C.Tensor] [D.Tensor]
variable (F : BLex S C)
variable {K : Type*} [Semiring K] (s : C.KLin K)

def scalarExt : K →+* F.End :=
  F.ringAction (F.over.scalarExt s.C.toScalars) (F.gen.scalarExt s.G.toScalars)
    (F.link.rel_scalarExt s.linear)

@[simp] theorem scalarExt_over (r : K) :
    (F.scalarExt s r).over = F.over.scalarExt s.C.toScalars r := rfl
@[simp] theorem scalarExt_gen (r : K) :
    (F.scalarExt s r).gen = F.gen.scalarExt s.G.toScalars r := rfl

@[simp] theorem scalarExt_app (r : K) (U) :
    (F.scalarExt s r).app U = s.map (F.obj U) r := rfl

theorem scalarExt_pre (r : K) (q : LexChart.Pre T S) :
    (F.pre q).scalarExt s r = (F.scalarExt s r).pre q := rfl

variable {F} {G : BLex S C}

theorem Hom.scalarExt_comm (e : F.Hom G) (r : K) :
    e.comp (F.scalarExt s r) = (G.scalarExt s r).comp e :=
  Hom.ext_app fun U => s.comm (e.app U) r

variable {s} {t : D.KLin K} {P : AC.Map C D}

theorem scalarExt_push (F : BLex S C) (h : P.Linear s t) (r : K) :
    (F.push P).scalarExt t r = (F.scalarExt s r).push P :=
  Hom.ext (F.over.scalarExt_push h.C r)

theorem Link.rel_scalarExt {H : BLex S D} (l : Link P F H) (h : P.Linear s t) (r : K) :
    l.relHom l (F.scalarExt s r) (H.scalarExt t r) :=
  l.over.rel_scalarExt h.C r

end scalarExtAction

variable (F : BLex S C)
variable (K : Type) [CommRing K] [Over K S.X]

def scalarInt : K →+* F.End :=
  F.ringAction (F.over.scalarInt K) (F.gen.scalarInt K)
    (F.link.rel_scalarInt)

@[simp] theorem scalarInt_over (r : K) :
    (F.scalarInt K r).over = F.over.scalarInt K r := rfl
@[simp] theorem scalarInt_gen (r : K) :
    (F.scalarInt K r).gen = F.gen.scalarInt K r := rfl

@[simp] theorem scalarInt_app (a : K) (U) :
    (F.scalarInt K a).app U = F.map U U (a • U.vb.id) := rfl

variable {K}

theorem map_smul_scalarInt (U V : S.Obj) (a : K) (f : U.vb ⟶ᵥ V.vb) :
    F.map U V (a • f) = ((F.scalarInt K a).app V).comp (F.map U V f) := by
  rw [scalarInt_app, ← map_comp, LexMod.scalar_comp]

theorem scalarInt_pre [Over K T.X] {q : LexChart.Pre T S} (h : q.IsLinear K) (a : K) :
    (F.pre q).scalarInt K a = (F.scalarInt K a).pre q :=
  Hom.ext_app fun U => by rw [scalarInt_app, pre_map, h.map_smul, q.map_id]; rfl

theorem scalarInt_push (P : AC.Map C D) (a : K) :
    (F.push P).scalarInt K a = (F.scalarInt K a).push P := rfl

variable {F} {G : BLex S C}

theorem Hom.scalarInt_comm (e : F.Hom G) (a : K) :
    e.comp (F.scalarInt K a) = (G.scalarInt K a).comp e :=
  Hom.ext_app fun _ => e.naturality _ _ _

variable {P : AC.Map C D} {H : BLex S D}

theorem Link.rel_scalarInt (l : Link P F H) (a : K) :
    l.relHom l (F.scalarInt K a) (H.scalarInt K a) :=
  l.over.rel_scalarInt a

variable [C.Tensor] [D.Tensor]
variable {s : C.KLin K} {t : D.KLin K}

theorem IsLinear.map_scalar (h : F.IsLinear s) (U : S.Obj) (a : K) :
    F.map U U (a • U.vb.id) = s.map (F.obj U) a :=
  AC.Bundle.Hom.ext (h.over.map_scalar U a)

theorem IsLinear.scalarInt_eq (h : F.IsLinear s) : F.scalarInt K = F.scalarExt s :=
  RingHom.ext fun _ => Hom.ext_app fun U => h.map_scalar U _

theorem isLinear_iff : F.IsLinear s ↔ F.scalarInt K = F.scalarExt s :=
  ⟨fun h => h.scalarInt_eq,
    fun h => LexMod.isLinear_iff.mpr (RingHom.ext fun a =>
      congrArg Hom.over (DFunLike.congr_fun h a))⟩

theorem Link.isLinear_of (l : Link P F H) (hp : P.Linear s t) (h : F.IsLinear s) :
    H.IsLinear t :=
  l.over.isLinear_of hp.C h.over

theorem IsLinear.push (h : F.IsLinear s) (hp : P.Linear s t) :
    (F.push P).IsLinear t :=
  (F.rootLink P).isLinear_of hp h

theorem Iso.isLinear (e : F.Iso G) (h : F.IsLinear s) : G.IsLinear s :=
  e.over.isLinear h.over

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
    (he : ∀ U, Function.Injective (e.app U).obj) :
    F.IsLinear s :=
  h.over.of_injective e.over he

theorem IsLinear.of_surjective (h : G.IsLinear s) (e : G.Hom F)
    (he : ∀ U, Function.Surjective (e.app U).obj) :
    F.IsLinear s :=
  h.over.of_surjective e.over he

theorem isLinear_zero : (0 : BLex S C).IsLinear s :=
  LexMod.isLinear_zero

theorem isLinear_rat (F : BLex S C) [Over ℚ S.X] (s : C.KLin ℚ) :
    F.IsLinear s :=
  isLinear_iff.mpr (Subsingleton.elim _ _)

end OAI.NumberTheory.BSD.BLex
