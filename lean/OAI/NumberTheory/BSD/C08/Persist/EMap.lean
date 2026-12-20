module

public import OAI.NumberTheory.BSD.C08.Rot
public import OAI.NumberTheory.BSD.C03.Strong.Map
import OAI.NumberTheory.BSD.Cat.LinkCut

@[expose] public section
noncomputable section
open MeasureTheory
open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD

variable {A A' A'' : AC} [A.Tensor] [A'.Tensor] [A''.Tensor] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {V'' : PlaceEnv A'' pr}
variable {F : AC.Map A A'} {F' : AC.Map A' A''}

namespace PlaceEnv

@[ext] structure EMap (V : PlaceEnv A pr) (V' : PlaceEnv A' pr) where
  pull (p : pr) : (V'.place p).Eval → (V.place p).Eval
  meas (p : pr) : Measurable (pull p)

namespace EMap

attribute [fun_prop] meas

def id (V : PlaceEnv A pr) : V.EMap V :=
  ⟨fun _ => _root_.id, fun _ => measurable_id⟩

def comp (e' : V'.EMap V'') (e : V.EMap V') : V.EMap V'' :=
  ⟨fun p => e.pull p ∘ e'.pull p, fun p => (e.meas p).comp (e'.meas p)⟩

@[simp] theorem id_pull (p) : (id V).pull p = _root_.id := rfl

@[simp] theorem comp_pull (e' : V'.EMap V'') (e : V.EMap V') (p) :
    (e'.comp e).pull p = e.pull p ∘ e'.pull p := rfl

@[simp] theorem id_comp (e : V.EMap V') : (id V').comp e = e := rfl

@[simp] theorem comp_id (e : V.EMap V') : e.comp (id V) = e := rfl

def Pres (e : V.EMap V') : Prop :=
  ∀ p, MeasurePreserving (e.pull p) (V'.place p).prob (V.place p).prob

theorem pres_id (V : PlaceEnv A pr) : (id V).Pres :=
  fun _ => MeasurePreserving.id _

theorem Pres.comp {e' : V'.EMap V''} {e : V.EMap V'} (h' : e'.Pres) (h : e.Pres) :
    (e'.comp e).Pres :=
  fun p => (h p).comp (h' p)

structure Compat (e : V.EMap V') (F : AC.Map A A') (c : ℝ) : Prop where
  pres : e.Pres
  local_obj (p : pr) {X} (hx : (V.place p).IsLocal X) :
    (V'.place p).IsLocal (F.C.obj X)
  wt_obj (p : pr) (ω : (V'.place p).Eval) {X} (hx : (V.place p).IsLocal X) :
    ω.slice.wt (F.C.obj X) = c * (e.pull p ω).slice.wt X

theorem compat_id (V : PlaceEnv A pr) : (id V).Compat (.id A) 1 :=
  ⟨pres_id _, fun _ _ hx => hx, fun _ _ _ _ => (one_mul _).symm⟩

namespace Compat

variable {e : V.EMap V'} {c : ℝ}

theorem comp {e' : V'.EMap V''} {c' : ℝ} (h' : e'.Compat F' c') (h : e.Compat F c) :
    (e'.comp e).Compat (F'.comp F) (c' * c) where
  pres := h'.pres.comp h.pres
  local_obj p _ hx := h'.local_obj p (h.local_obj p hx)
  wt_obj p ω X hx := by
    change ω.slice.wt (F'.C.obj (F.C.obj X)) = _
    rw [h'.wt_obj p ω (h.local_obj p hx), h.wt_obj p _ hx, ← mul_assoc]
    rfl

variable (h : e.Compat F c) (p : pr) {X : A.C.Obj} {x : A'.C.Obj}
include h

theorem isLocal (hx : (V.place p).IsLocal X) (l : F.C.Link X x) :
    (V'.place p).IsLocal x :=
  (h.local_obj p hx).iso l.iso

variable (ω : (V'.place p).Eval)

theorem wt (hx : (V.place p).IsLocal X) (l : F.C.Link X x) :
    ω.slice.wt x = c * (e.pull p ω).slice.wt X :=
  (ω.slice.wt_iso (h.local_obj p hx) l.iso).symm.trans (h.wt_obj p ω hx)

theorem len (hx : (V.place p).IsLocal X) (l : F.C.Link X x) (U : X.Cut) :
    ω.slice.len (l.cut U) = c * (e.pull p ω).slice.len U :=
  h.wt p ω (hx.sub _) (l.sub (l.rel_cut U))

theorem gap (hx : (V.place p).IsLocal X) (l : F.C.Link X x) (U T : X.Cut) :
    ω.slice.gap (l.cut U) (l.cut T) = c * (e.pull p ω).slice.gap U T := by
  unfold Slice.gap
  rw [← l.cut_inf, h.len p ω hx, h.len p ω hx, mul_sub]

theorem d1 (hx : (V.place p).IsLocal X) (l : F.C.Link X x) (U T : X.Cut) :
    ω.slice.d1 (l.cut U) (l.cut T) = c * (e.pull p ω).slice.d1 U T := by
  unfold Slice.d1
  rw [h.gap p ω hx, h.gap p ω hx, mul_add]

end Compat

theorem Compat.unique {e e' : V.EMap V'} {c : ℝ}
    (h : e.Compat F c) (h' : e'.Compat F c) (hc : c ≠ 0) : e = e' := by
  apply EMap.ext
  funext p ω
  apply AC.BarePlace.Eval.ext
  intro X hx
  apply mul_left_cancel₀ hc
  rw [← h.wt_obj p ω hx, ← h'.wt_obj p ω hx]

theorem Pres.integral {e : V.EMap V'} (h : e.Pres) (p : pr)
    {f : (V.place p).Eval → ℝ} (hf : Measurable f) :
    ∫ ω, f (e.pull p ω) ∂(V'.place p).prob = ∫ ω, f ω ∂(V.place p).prob := by
  rw [← (h p).map_eq, integral_map (e.meas p).aemeasurable hf.aestronglyMeasurable]

end EMap

/-- Canonical pullback in rank-preserving situations. -/
def eMap (V : PlaceEnv A pr) (V' : PlaceEnv A' pr) (F : AC.Map A A') : V.EMap V' :=
  ⟨fun p => (V.place p).pullEval (V'.place p) F.C, fun _ => AC.BarePlace.measurable_pullEval ..⟩

theorem eMap_pull (p : pr) : (V.eMap V' F).pull p = (V.place p).pullEval (V'.place p) F.C :=
  rfl

end PlaceEnv

namespace Rot

variable {G : PhaseGroup}

/-- Transport rotations by pointwise pullback. -/
def map (R : Rot V G) (e : V.EMap V') : Rot V' G :=
  ⟨fun p => R.h p ∘ e.pull p, fun p => (R.meas p).comp (e.meas p)⟩

variable (R : Rot V G) (e : V.EMap V')

@[simp] theorem map_h (p : pr) (ω) : (R.map e).h p ω = R.h p (e.pull p ω) := rfl

@[simp] theorem map_θ (n : ℝ) (p : pr) (ω) :
    (R.map e).θ n p ω = R.θ n p (e.pull p ω) := rfl

@[simp] theorem map_id : R.map (.id V) = R := rfl

theorem map_comp (e' : V'.EMap V'') : R.map (e'.comp e) = (R.map e).map e' := rfl

@[simp] theorem trivial_map : (trivial V).map e = trivial V' := rfl

variable {e}

theorem map_mu (h : e.Pres) : (R.map e).mu = R.mu := by
  funext p
  exact ((R.measurePreserving_h p).comp (h p)).map_eq

theorem map_law (h : e.Pres) : (R.map e).law = R.law := by
  unfold law
  congr 1
  exact R.map_mu h

theorem EqDist.map {R : Rot V G} (hR : R.EqDist) (h : e.Pres) : (R.map e).EqDist := by
  constructor
  rw [R.map_law h]
  exact hR.proof

theorem eqDist_map [R.EqDist] (h : e.Pres) : (R.map e).EqDist :=
  EqDist.map inferInstance h

end Rot
end OAI.NumberTheory.BSD
