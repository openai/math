module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.FamDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ImplToFiber.ImplToFiber

/-!
# Betti cohomology motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

open TopologicalSpace
open scoped unitInterval

namespace Dia

variable {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
  {S T : Dia (TopFam A)} {k : ℤ} {a b c : A}
  (h : S.ThreadedT) (k' : T.ThreadedT)
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {R R' : Type} [CommRing R] [CommRing R']

variable (S M)

/-- Restriction of Betti cohomology to a fiber. -/
abbrev toFiberT (a : A) : (S.totalT.B M).Hom ((S.fiber a).B M) :=
  (S.inclT a).B M

variable {S} in
include h in
lemma ThreadedT.toFiberT_bijective [MetrizableSpace A] [ContractibleSpace A]
    (a : A) : Function.Bijective (S.toFiberT M a) := by
  exact ImplToFiber.diagram M h a

lemma toFiberT_linear (R : Type) [CommRing R] [Module R M] (a : A) :
    (S.toFiberT M a).Linear R :=
  (S.inclT a).B_linear M R

lemma toFiberT_back (g : C → A) (hg : Continuous g) (c : C) (x) :
    (S.pullT g hg).toFiberT M c ((S.backT g hg).B M x) = S.toFiberT M (g c) x := by
  unfold toFiberT Hom.B
  rw [← DG.Hom.composeRight_apply, ← Hom.ev_post]
  rfl

section Square

variable {X Y Z W : Dia TopCat.{0}}

/-- Cohomological naturality given commutative square, horizontal maps of degree k. -/
lemma B_square (u : X ⟶ᵈ Z) (v : Y ⟶ᵈ W) (f : X.Hom Y k) (g : Z.Hom W k)
    (e : f ≫ᵈ v = g.pre u) (x) : f.B M (v.B M x) = u.B M (g.B M x) := by
  unfold Hom.B
  rw [← DG.Hom.composeRight_apply, ← Hom.ev_post, e, Hom.ev_pre]
  rfl

end Square

variable {S} in
lemma toFiberT_natural (f : S.Hom T k) (a : A) (x) :
    (f.fiber a).B M (T.toFiberT M a x) = S.toFiberT M a (f.totalT.B M x) :=
  B_square M _ _ _ _ (inclT_natural ..) _

variable {M} in
lemma coeff_toFiberT (u : M →+ N) (a : A) (x) :
    (S.fiber a).coeff u (S.toFiberT M a x) =
      S.toFiberT N a (S.totalT.coeff u x) :=
  coeff_B ..

variable {S} in
include h in
lemma ThreadedT.enterT_bijective [MetrizableSpace C] [ContractibleSpace C]
    (g : C → A) (hg : Continuous g)
    (c : C) (e : a = g c) : Function.Bijective ((S.enterT g hg c e).B M) := by
  subst a
  rw [enterT_rfl]
  exact (h.pull g hg).toFiberT_bijective M c

section Bridge

variable {X Y Z : Dia TopCat.{0}} (l : X ⟶ᵈ Z) (r : Y ⟶ᵈ Z)

open Classical in
def motionBridge : (X.B M).Hom (Y.B M) :=
  if h : Function.Bijective (l.B M) then
    (r.B M).comp ((l.B M).inverse₀ h)
  else 0

lemma motionBridge_apply (h : Function.Bijective (l.B M)) (x) :
    motionBridge M l r (l.B M x) = r.B M x := by
  rw [motionBridge, _root_.dite_eq_left h, DG.Hom.comp_apply, DG.Hom.inverse₀_apply]

lemma motionBridge_linear (R : Type) [CommRing R] [Module R M] :
    (motionBridge M l r).Linear R := by
  by_cases h : Function.Bijective (l.B M)
  · intro s y
    obtain ⟨x, rfl⟩ := h.2 y
    change motionBridge M l r (s • _) = s • _
    rw [← (l.B_linear M R).map_smul, motionBridge_apply M l r h, motionBridge_apply M l r h]
    exact r.B_linear M R ..
  · rw [motionBridge, _root_.dite_eq_right h]
    intro s y
    simp

end Bridge

abbrev leftT (p : Path a b) : S.fiber a ⟶ᵈ (S.pullT p p.continuous).totalT :=
  S.enterT p p.continuous 0 p.source.symm

abbrev rightT (p : Path a b) : S.fiber b ⟶ᵈ (S.pullT p p.continuous).totalT :=
  S.enterT p p.continuous 1 p.target.symm

/-- Motion of Betti cohomology along a path. Defined when not threaded too
(but then no path laws unless the requisite restrictions are isos). -/
@[instance_reducible] def motionT (p : Path a b) :
    ((S.fiber a).B M).Hom ((S.fiber b).B M) :=
  motionBridge M (S.leftT p) (S.rightT p)

lemma motionT_linear (R : Type) [CommRing R] [Module R M] (p : Path a b) :
    (S.motionT M p).Linear R :=
  motionBridge_linear M _ _ R

lemma motionT_pull (g : C → A) (hg : Continuous g) {x y : C} (p : Path x y) :
    (S.pullT g hg).motionT M p = S.motionT M (p.map hg) :=
  rfl

namespace ThreadedT

variable {S}
include h

lemma leftT_bijective (p : Path a b) : Function.Bijective ((S.leftT p).B M) :=
  h.enterT_bijective ..

lemma rightT_bijective (p : Path a b) : Function.Bijective ((S.rightT p).B M) :=
  h.enterT_bijective ..

lemma motionT_left (p : Path a b) (x) :
    S.motionT M p ((S.leftT p).B M x) = (S.rightT p).B M x :=
  motionBridge_apply M _ _ (h.leftT_bijective M p) x

/-! ### Path laws via plots

For every test space over the base, declare good sections to be restrictions
of total classes. This has the unique-extension property on metrizable
contractible test spaces. Hence it has an associated path system.
-/

def plots : PathSys.Plots (fun a => (S.fiber a).B M) where
  good f hf s := ∃ x, ∀ b, (S.pullT f hf).toFiberT M b x = s b
  pull := by
    rintro _ _ _ _ f hf s g ⟨x, hx⟩ hg
    exact ⟨((S.pullT f hf).backT g hg).B M x,
      fun b => (toFiberT_back (S.pullT f hf) M g hg b x).trans (hx (g b))⟩
  through f hf a v := by
    have hbij := (h.pull f hf).toFiberT_bijective M a
    obtain ⟨x, hx⟩ := hbij.surjective v
    refine ⟨fun b => (S.pullT f hf).toFiberT M b x, ⟨⟨x, fun _ => rfl⟩, hx⟩, ?_⟩
    rintro s ⟨⟨y, hy⟩, hs⟩
    have : y = x := hbij.injective ((hy a).trans (hs.trans hx.symm))
    subst y
    exact (funext hy).symm

lemma via_plots (p : Path a b) (x) :
    S.motionT M p x = (h.plots M).pathSys.along (.mk p) x := by
  obtain ⟨x, rfl⟩ := (h.leftT_bijective M p).2 x
  rw [h.motionT_left]
  obtain ⟨p, ha, hb⟩ := p
  subst a
  subst b
  unfold leftT rightT
  rw [enterT_rfl, enterT_rfl]
  have good : (h.plots M).good p p.continuous
      (fun t => (S.pullT p p.continuous).toFiberT M t x) := ⟨x, fun _ => rfl⟩
  exact ((h.plots M).flat good PathSys.unitPath).symm

lemma motionT_homotopic (p q : Path a b) (e : p.Homotopic q) :
    S.motionT M p = S.motionT M q := by
  have : PathQ.mk p = PathQ.mk q := Quotient.sound e
  exact DG.Hom.ext fun x => by rw [h.via_plots, h.via_plots, this]

@[instance_reducible] def motionQ (p : PathQ a b) :
    ((S.fiber a).B M).Hom ((S.fiber b).B M) :=
  Quotient.lift (S.motionT M) (h.motionT_homotopic M) p

lemma motionQ_mk (p : Path a b) :
    h.motionQ M (.mk p) = S.motionT M p :=
  rfl

lemma motionQ_plots (p : PathQ a b) (x) :
    h.motionQ M p x = (h.plots M).pathSys.along p x := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact h.via_plots M p x

lemma motionQ_refl (a : A) :
    h.motionQ M (.refl a) = ((S.fiber a).B M).id := by
  exact DG.Hom.ext fun x => by rw [motionQ_plots, PathSys.along_refl]; rfl

lemma motionQ_trans (p : PathQ a b) (q : PathQ b c) :
    h.motionQ M (p.trans q) = (h.motionQ M q).comp (h.motionQ M p) := by
  exact DG.Hom.ext fun x => by
    rw [DG.Hom.comp_apply, motionQ_plots, motionQ_plots, motionQ_plots, PathSys.along_trans]

@[instance_reducible] def transport : PathSys (fun a => (S.fiber a).B M) where
  along p := h.motionQ M p
  along_refl _ := by rw [motionQ_refl]; rfl
  along_trans _ _ _ := by rw [motionQ_trans]; rfl

lemma transport_along (p : PathQ a b) :
    (h.transport M).along p = h.motionQ M p := rfl

lemma transport_plots : h.transport M = (h.plots M).pathSys :=
  PathSys.ext fun _ => h.motionQ_plots M _

lemma motionQ_symm_motionQ (p : PathQ a b) (x) :
    h.motionQ M p.symm (h.motionQ M p x) = x :=
  (h.transport M).along_symm_along ..

lemma motionQ_motionQ_symm (p : PathQ a b) (x) :
    h.motionQ M p (h.motionQ M p.symm x) = x :=
  (h.transport M).along_along_symm ..

lemma motionQ_bijective (p : PathQ a b) : Function.Bijective (h.motionQ M p) :=
  (h.transport M).along_bijective p

lemma motionQ_linear (R : Type) [CommRing R] [Module R M] (p : PathQ a b) :
    (h.motionQ M p).Linear R := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
    exact S.motionT_linear M R p

lemma transport_linear (R : Type) [CommRing R] [Module R M] :
    (h.transport M).IsLinear R where
  map_add p := map_add (h.motionQ M p)
  map_smul p := h.motionQ_linear M R p

lemma motionQ_push {g : C → A} (hg : Continuous g) {x y : C} (p : PathQ x y) :
    h.motionQ M (p.push hg) = (h.pull g hg).motionQ M p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

lemma transport_comap {g : C → A} (hg : Continuous g) :
    (h.transport M).comap hg = (h.pull g hg).transport M := by
  refine PathSys.ext fun p x => ?_
  rw [PathSys.comap_along, transport_along, motionQ_push]
  rfl

lemma flat_toFiberT (x) : (h.transport M).Flat (fun a => S.toFiberT M a x) := by
  rw [transport_plots, ← ((h.plots M).pathSys).comap_id]
  apply PathSys.Plots.flat
  exact ⟨(S.backT _ continuous_id).B M x, fun a => S.toFiberT_back M _ continuous_id a x⟩

lemma motionQ_toFiberT (p : PathQ a b) (x) :
    h.motionQ M p (S.toFiberT M a x) = S.toFiberT M b x :=
  h.flat_toFiberT M x p

lemma motionQ_restrict {g : C → A} (hg : Continuous g) {x y : C} (p : PathQ x y) (z) :
    h.motionQ M (p.push hg) ((S.pullT g hg).toFiberT M x z) =
      (S.pullT g hg).toFiberT M y z := by
  rw [motionQ_push]
  exact (h.pull g hg).motionQ_toFiberT M p z

/-- To prove something about a path class and a cohomology class at its source,
reduce to the pushforward of the unit path and restriction at zero of a class on
the pulled-back total family. After this induction, use `motionQ_restrict`. -/
@[elab_as_elim] lemma motionQ_induction
    {motive : ∀ {a b : A}, PathQ a b → (S.fiber a).B M → Prop}
    (step : ∀ (p : I → A) (hp : Continuous p) (x),
      motive (PathSys.unitPath.push hp) ((S.pullT p hp).toFiberT M 0 x)) {a b : A} (q : PathQ a b) (y) :
    motive q y := by
  induction q using PathSys.path_induction with
  | step p hp =>
    obtain ⟨x, rfl⟩ := ((h.pull p hp).toFiberT_bijective M 0).2 y
    exact step p hp x

include k' in
lemma motionQ_natural (f : S.Hom T k) (p : PathQ a b) (x) :
    h.motionQ M p ((f.fiber a).B M x) = (f.fiber b).B M (k'.motionQ M p x) := by
  induction p, x using k'.motionQ_induction M with
  | step p hp x =>
    rw [motionQ_restrict]
    erw [toFiberT_natural M (f.pullT p hp) 0, motionQ_restrict, toFiberT_natural M (f.pullT p hp) 1]

include k' in
lemma maps_natural (f : S.Hom T k) :
    (k'.transport M).Maps (h.transport M) (fun a => (f.fiber a).B M) :=
  fun _ _ p x => (h.motionQ_natural k' M f p x).symm

variable {M}

lemma motionQ_coeff (u : M →+ N) (p : PathQ a b) (x) :
    h.motionQ N p ((S.fiber a).coeff u x) = (S.fiber b).coeff u (h.motionQ M p x) := by
  induction p, x using h.motionQ_induction M with
  | step p hp x =>
    rw [motionQ_restrict]
    erw [(S.pullT p hp).coeff_toFiberT u 0, motionQ_restrict,
      (S.pullT p hp).coeff_toFiberT u 1]

lemma motionQ_extB (j : R →+* R') (p : PathQ a b) (x) :
    h.motionQ R' p ((S.fiber a).extB j x) = (S.fiber b).extB j (h.motionQ R p x) :=
  h.motionQ_coeff ..

lemma maps_coeff (u : M →+ N) :
    (h.transport M).Maps (h.transport N) (fun a => (S.fiber a).coeff u) :=
  fun _ _ p x => (h.motionQ_coeff u p x).symm

end ThreadedT

section Const

variable {D : Dia TopCat.{0}}

lemma toFiberT_forget (a : A) (x) :
    (D.constT A).toFiberT M a ((D.forgetT A).B M x) = x := by
  have e : (D.constT A).inclT a ≫ᵈ D.forgetT A = D.id := rfl
  unfold toFiberT Hom.B
  erw [← DG.Hom.composeRight_apply, ← Hom.ev_post, e, Hom.ev_id]
  rfl

variable {M}

lemma ThreadedT.motionQ_const (h : (D.constT A).ThreadedT)
    (M : Type) [AddCommGroup M] (p : PathQ a b) :
    h.motionQ M p = (D.B M).id := by
  refine DG.Hom.ext fun x => ?_
  have e := h.motionQ_toFiberT M p ((D.forgetT A).B M x)
  rw [toFiberT_forget, toFiberT_forget] at e
  exact e

lemma ThreadedT.transport_const (h : (D.constT A).ThreadedT)
    (M : Type) [AddCommGroup M] :
    h.transport M = PathSys.const (D.B M) := by
  refine PathSys.ext fun p x => ?_
  erw [transport_along, motionQ_const]
  rfl

lemma motionT_const (D : Dia TopCat.{0}) (M : Type) [AddCommGroup M] (p : Path a b) :
    (D.constT A).motionT M p = (D.B M).id :=
  (D.fiberedT_const A).threaded.motionQ_const M (.mk p)

end Const
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
