module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TopFam.MotionOneT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta

/-!
# Betti motion for single algebraic families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

open Sing TopologicalSpace
open scoped BSD.Common.Analytic

namespace QP

variable {K : Type} [CommRing K]
  {X Y : QP K}
  {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
  {σ : Param K A} {τ : Param K C}
  (h : X.Threaded σ) (k : Y.Threaded σ)
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {R : Type} [CommRing R]
  {a b c : A} {Z : Type} [TopologicalSpace Z] {r s : K →+* ℂ}

variable (X σ M)

abbrev toFiber (a : A) : (Betti (X.total σ) M).Hom (X.B (σ a) M) :=
  bPull ((ptIncl σ a).app X).hom.continuous M

abbrev toFiber' (a : A) (e : r = σ a) : (Betti (X.total σ) M).Hom (X.B r M) :=
  bPull ((ptIncl' σ a e).app X).hom.continuous M

lemma toFiber'_rfl (a : A) : X.toFiber' σ M a rfl = X.toFiber σ M a :=
  (Dia.of X).toFiber'_rfl σ M a

def motion (p : Path a b) : (X.B (σ a) M).Hom (X.B (σ b) M) :=
  (Dia.of X).motion σ M p

lemma motion_family (p : Path a b) :
    X.motion σ M p = ((family σ).obj X).motion M p :=
  (Dia.of X).motion_family σ M p

variable {X σ}
namespace Threaded
include h

lemma single : (Dia.of X).Threaded σ := .of h

lemma family : ((QP.family σ).obj X).Threaded := h

def motionQ (p : PathQ a b) : (X.B (σ a) M).Hom (X.B (σ b) M) :=
  h.single.motionQ M p

def transport : PathSys (fun a => X.B (σ a) M) :=
  h.single.transport M

lemma motionQ_family (p : PathQ a b) :
    h.motionQ M p = h.family.motionQ M p :=
  h.single.motionQ_family M p

lemma transport_family : h.transport M = h.family.transport M :=
  h.single.transport_family M

lemma toFiber_bijective [MetrizableSpace A] [ContractibleSpace A] (a : A) :
    Function.Bijective (X.toFiber σ M a) :=
  h.single.toFiber_bijective M a

lemma transport_linear (R : Type) [CommRing R] [Module R M] :
    (h.transport M).IsLinear R :=
  h.single.transport_linear M R

lemma transport_along (p : PathQ a b) :
    (h.transport M).along p = h.motionQ M p := rfl

lemma motionQ_mk (p : Path a b) :
    h.motionQ M (.mk p) = X.motion σ M p := rfl

lemma motionQ_refl (a : A) :
    h.motionQ M (.refl a) = (X.B (σ a) M).id :=
  h.single.motionQ_refl M a

lemma motionQ_trans (p : PathQ a b) (q : PathQ b c) :
    h.motionQ M (p.trans q) = (h.motionQ M q).comp (h.motionQ M p) :=
  h.single.motionQ_trans M p q

lemma motionQ_bijective (p : PathQ a b) : Function.Bijective (h.motionQ M p) :=
  (h.transport M).along_bijective p

lemma motionQ_linear (R : Type) [CommRing R] [Module R M] (p : PathQ a b) :
    (h.motionQ M p).Linear R :=
  (h.transport_linear M R).map_smul p

lemma flat_toFiber (x) : (h.transport M).Flat (fun a => X.toFiber σ M a x) :=
  h.single.flat_toFiber M x

lemma motionQ_toFiber (p : PathQ a b) (x) :
    h.motionQ M p (X.toFiber σ M a x) = X.toFiber σ M b x :=
  h.flat_toFiber M x p

lemma motionQ_push {g : C → A} (hg : Continuous g) {x y : C} (p : PathQ x y) :
    h.motionQ M (p.push hg) = (h.pull g hg).motionQ M p :=
  h.single.motionQ_push M hg p

lemma transport_comap {g : C → A} (hg : Continuous g) :
    (h.transport M).comap hg = (h.pull g hg).transport M :=
  h.single.transport_comap M hg

lemma motionQ_restrict {g : C → A} (hg : Continuous g) {x y : C} (p : PathQ x y) (z) :
    h.motionQ M (p.push hg) (X.toFiber (σ.pull g hg) M x z) =
      X.toFiber (σ.pull g hg) M y z := by
  rw [motionQ_push]
  exact (h.pull g hg).motionQ_toFiber M p z

@[elab_as_elim] lemma motionQ_induction
    {motive : ∀ {a b : A}, PathQ a b → X.B (σ a) M → Prop}
    (step : ∀ (p : unitInterval → A) (hp : Continuous p) (x),
      motive (PathSys.unitPath.push hp) (X.toFiber (σ.pull p hp) M 0 x))
    {a b : A} (q : PathQ a b) (y) : motive q y :=
  h.single.motionQ_induction M step q y

include k in
lemma motionQ_natural (u : X ⟶ Y) (p : PathQ a b) (x) :
    h.motionQ M p (u.B (σ a) M x) =
      u.B (σ b) M (k.motionQ M p x) :=
  h.single.motionQ_natural k.single M (Dia.ofHom u) p x

lemma motion_track (p : Path a b)
    {f : Z → X.pt (σ a)} {g : Z → X.pt (σ b)}
    (hf : Continuous f) (hg : Continuous g)
    (F : unitInterval × Z → X.total σ) (hc : Continuous F)
    (hw : ∀ t z, (F (t,z)).1 = p t)
    (h0 : ∀ z, F (0,z) = ⟨a, f z⟩) (h1 : ∀ z, F (1,z) = ⟨b, g z⟩)
    (x) :
    bPull hg M (X.motion σ M p x) = bPull hf M x := by
  rw [motion_family]
  exact h.family.motion_track M p hf hg F hc hw h0 h1 x

lemma motion_vary (p : Path a b) (f : ∀ a, Z → X.pt (σ a))
    (ha : Continuous (f a)) (hb : Continuous (f b))
    (hf : Continuous (Y := X.total σ)
      (fun z : unitInterval × Z => ⟨p z.1, f (p z.1) z.2⟩))
    (x) : bPull hb M (X.motion σ M p x) = bPull ha M x :=
  h.motion_track M p ha hb _ hf (fun _ _ => rfl)
    (fun z => congrArg (fun t => (⟨t, f t z⟩ : X.total σ)) p.source)
    (fun z => congrArg (fun t => (⟨t, f t z⟩ : X.total σ)) p.target) x

lemma motionQ_vary (p : PathQ a b) (f : ∀ a, Z → X.pt (σ a))
    (ha : Continuous (f a)) (hb : Continuous (f b))
    (hf : Continuous (Y := X.total σ) (fun z : A × Z => ⟨z.1, f z.1 z.2⟩))
    (x) : bPull hb M (h.motionQ M p x) = bPull ha M x := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact h.motion_vary M p f ha hb (hf.comp (p.continuous.prodMap continuous_id)) x

lemma motionQ_project {g : X.total σ → Z} (hg : Continuous g) (p : PathQ a b) (z) :
    h.motionQ M p (bPull (hg.comp (X.space.continuous_incl σ a)) M z) =
      bPull (hg.comp (X.space.continuous_incl σ b)) M z := by
  rw [motionQ_family]
  exact h.family.motionQ_project M hg p z

lemma motion_left (p : Path a b) (x) :
    X.motion σ M p (X.toFiber' (σ.pull p p.continuous) M 0
      (congrArg σ p.source.symm) x) =
      X.toFiber' (σ.pull p p.continuous) M 1 (congrArg σ p.target.symm) x :=
  h.single.motion_left M p x

variable {M}

lemma motionQ_homeo (p : PathQ a b) :
    ∃ e : X.pt (σ b) ≃ₜ X.pt (σ a),
      ∀ (M : Type) [AddCommGroup M], h.motionQ M p = bPull e.continuous M := by
  obtain ⟨e, he⟩ := h.family.motionQ_homeo p
  refine ⟨e, fun M _ => ?_⟩
  rw [motionQ_family]
  exact he M

lemma motionQ_bCoeff (p : PathQ a b) (u : M →+ N) (x) :
    h.motionQ N p (bCoeff _ u x) = bCoeff _ u (h.motionQ M p x) := by
  obtain ⟨e, he⟩ := h.motionQ_homeo p
  rw [he, he, bPull_bCoeff]

lemma motionQ_bCupWith {L : Type} [AddCommGroup L]
    (p : PathQ a b) (u : M →+ N →+ L) (x y) :
    h.motionQ L p (bCupWith _ u x y) =
      bCupWith _ u (h.motionQ M p x) (h.motionQ N p y) := by
  obtain ⟨e, he⟩ := h.motionQ_homeo p
  rw [he, he, he, bPull_bCupWith]

lemma motionQ_bCup (p : PathQ a b) (x y) :
    h.motionQ R p (bCup _ R x y) =
      bCup _ R (h.motionQ R p x) (h.motionQ R p y) :=
  h.motionQ_bCupWith ..

lemma motionQ_bCnst (p : PathQ a b) (m : M) :
    h.motionQ M p (bCnst _ M m) = bCnst _ M m := by
  obtain ⟨e, he⟩ := h.motionQ_homeo p
  rw [he, bPull_bCnst]

lemma motionQ_bOne (R : Type) [CommRing R] (p : PathQ a b) :
    h.motionQ R p (bOne _ R) = bOne _ R :=
  h.motionQ_bCnst ..

variable (M)

/-- Compatibility with change of parameter and postcomposition, including
complex conjugation. -/
lemma motionQ_map (hτ : X.Threaded τ)
    (g : A → C) (i : ℂ →+* ℂ) (w : ∀ a, i.comp (σ a) = τ (g a))
    (hg : Continuous g) (hi : Continuous i)
    (p : PathQ a b) (x) :
    h.motionQ M p (bPull (X.space.continuous_map i (w a) hi) M x) =
      bPull (X.space.continuous_map i (w b) hi) M (hτ.motionQ M (p.push hg) x) :=
  h.single.motionQ_ptMap M hτ.single g i w hg hi p x

end Threaded

lemma Threaded.motionQ_const (h : X.Threaded (.const A r))
    (M : Type) [AddCommGroup M] (p : PathQ a b) :
    h.motionQ M p = (X.B r M).id :=
  h.single.motionQ_const M p

lemma Fibered.maps_inclHomeo (h : X.Fibered σ) (M : Type) [AddCommGroup M] :
    (IsBundle.hSys h M).Maps (h.threaded.transport M)
      (fun a => bPull (X.space.inclHomeo σ a).continuous M) := by
  rw [Threaded.transport_family]
  exact TopFam.Fibered.maps_inclHomeo (X := (family σ).obj X) h M

namespace Woven

variable {M}

lemma universal (w : X.Woven) : X.Threaded (.universal K) :=
  w.threaded _

abbrev motionQ (w : X.Woven) (M : Type) [AddCommGroup M] (p : PathQ r s) :
    (X.B r M).Hom (X.B s M) :=
  w.universal.motionQ M p

abbrev transport (w : X.Woven) (M : Type) [AddCommGroup M] :
    PathSys (fun r => X.B r M) :=
  w.universal.transport M

lemma motionQ_push (w : X.Woven) (σ : Param K A)
    (M : Type) [AddCommGroup M] (p : PathQ a b) :
    w.motionQ M (p.push σ.continuous_val) = (w.threaded σ).motionQ M p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

lemma transport_comap (w : X.Woven) (σ : Param K A)
    (M : Type) [AddCommGroup M] :
    (w.transport M).comap σ.continuous_val = (w.threaded σ).transport M := by
  refine PathSys.ext fun p x => ?_
  change w.motionQ M (p.push σ.continuous_val) x = _
  rw [motionQ_push]
  rfl

end Woven
end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
