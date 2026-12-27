module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.MotionT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TransportFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Betti motion for single families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

open Sing TopologicalSpace

namespace TopFam

variable {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
  {X Y : TopFam A} (h : X.Threaded) (k : Y.Threaded)
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {R : Type} [CommRing R]
  {a b c : A} {Z : Type} [TopologicalSpace Z]

variable (X M)

abbrev toFiber (a : A) : (Betti X.Total M).Hom (Betti (X.eval a) M) :=
  bPull (X.incl a).hom.continuous M

def motion (p : Path a b) :
    (Betti (X.eval a) M).Hom (Betti (X.eval b) M) :=
  (Dia.of X).motionT M p

variable {X}

namespace Threaded
include h

lemma single : (Dia.of X).ThreadedT := .of h

def motionQ (p : PathQ a b) :
    (Betti (X.eval a) M).Hom (Betti (X.eval b) M) :=
  h.single.motionQ M p

def transport : PathSys (fun a => Betti (X.eval a) M) :=
  h.single.transport M

lemma toFiber_bijective [MetrizableSpace A] [ContractibleSpace A] (a : A) :
    Function.Bijective (X.toFiber M a) :=
  h.single.toFiberT_bijective M a

lemma transport_linear (R : Type) [CommRing R] [Module R M] :
    (h.transport M).IsLinear R :=
  h.single.transport_linear M R

lemma transport_along (p : PathQ a b) :
    (h.transport M).along p = h.motionQ M p := rfl

lemma motionQ_mk (p : Path a b) :
    h.motionQ M (.mk p) = X.motion M p := rfl

lemma motionQ_refl (a : A) :
    h.motionQ M (.refl a) = (Betti (X.eval a) M).id :=
  h.single.motionQ_refl M a

lemma motionQ_trans (p : PathQ a b) (q : PathQ b c) :
    h.motionQ M (p.trans q) = (h.motionQ M q).comp (h.motionQ M p) :=
  h.single.motionQ_trans M p q

lemma motionQ_bijective (p : PathQ a b) : Function.Bijective (h.motionQ M p) :=
  (h.transport M).along_bijective p

lemma motionQ_linear (R : Type) [CommRing R] [Module R M] (p : PathQ a b) :
    (h.motionQ M p).Linear R :=
  (h.transport_linear M R).map_smul p

lemma flat_toFiber (x) : (h.transport M).Flat (fun a => X.toFiber M a x) :=
  h.single.flat_toFiberT M x

lemma motionQ_toFiber (p : PathQ a b) (x) :
    h.motionQ M p (X.toFiber M a x) = X.toFiber M b x :=
  h.flat_toFiber M x p

lemma motionQ_push {g : C → A} (hg : Continuous g) {x y : C} (p : PathQ x y) :
    h.motionQ M (p.push hg) = (h.pull g hg).motionQ M p :=
  h.single.motionQ_push M hg p

lemma transport_comap {g : C → A} (hg : Continuous g) :
    (h.transport M).comap hg = (h.pull g hg).transport M :=
  h.single.transport_comap M hg

lemma motionQ_restrict {g : C → A} (hg : Continuous g) {x y : C} (p : PathQ x y) (z) :
    h.motionQ M (p.push hg) ((X.pull g hg).toFiber M x z) =
      (X.pull g hg).toFiber M y z := by
  rw [motionQ_push]
  exact (h.pull g hg).motionQ_toFiber M p z

@[elab_as_elim] lemma motionQ_induction
    {motive : ∀ {a b : A}, PathQ a b → Betti (X.eval a) M → Prop}
    (step : ∀ (p : unitInterval → A) (hp : Continuous p) (x),
      motive (PathSys.unitPath.push hp) ((X.pull p hp).toFiber M 0 x))
    {a b : A} (q : PathQ a b) (y) : motive q y :=
  h.single.motionQ_induction M step q y

include k in
lemma motionQ_natural (u : X ⟶ Y) (p : PathQ a b) (x) :
    h.motionQ M p (bPull (u.eval a).hom.continuous M x) =
      bPull (u.eval b).hom.continuous M (k.motionQ M p x) :=
  h.single.motionQ_natural k.single M (Dia.ofHom u) p x

/-- Pulling back by a family of maps along a path. -/
lemma motion_track (p : Path a b)
    {f : Z → X.eval a} {g : Z → X.eval b}
    (hf : Continuous f) (hg : Continuous g)
    (F : unitInterval × Z → X.Total) (hc : Continuous F)
    (hw : ∀ t z, X.proj (F (t,z)) = p t)
    (h0 : ∀ z, F (0,z) = ⟨a, f z⟩) (h1 : ∀ z, F (1,z) = ⟨b, g z⟩)
    (x) :
    bPull hg M (X.motion M p x) = bPull hf M x := by
  obtain ⟨p, ha, hb⟩ := p
  subst a b
  let P := X.pull p p.continuous
  have pb := X.topPB_back p p.continuous
  let G (z : unitInterval × Z) : P.Total := pb.lift (F z) z.1 (hw ..)
  obtain ⟨x, rfl⟩ := ((h.pull p p.continuous).toFiber_bijective M 0).2 x
  change bPull hg M (h.motionQ M (PathSys.unitPath.push p.continuous)
    ((X.pull p p.continuous).toFiber M 0 x)) = _
  rw [motionQ_restrict]
  unfold toFiber
  erw [bPull_bPull, bPull_bPull]
  refine DFunLike.congr_fun (bPull_homotopy _ _ G ?_ ?_ ?_ M).symm x
  · exact pb.continuous_lift hc continuous_fst (fun z => hw ..)
  · exact fun z => pb.ext ((pb.lift_fst ..).trans (h0 z)) (pb.lift_snd ..)
  · exact fun z => pb.ext ((pb.lift_fst ..).trans (h1 z)) (pb.lift_snd ..)

lemma motion_vary (p : Path a b) (f : ∀ a, Z → X.eval a)
    (ha : Continuous (f a)) (hb : Continuous (f b))
    (hf : Continuous (Y := X.Total)
      (fun z : unitInterval × Z => ⟨p z.1, f (p z.1) z.2⟩))
    (x) : bPull hb M (X.motion M p x) = bPull ha M x :=
  h.motion_track M p ha hb _ hf (fun _ _ => rfl)
    (fun z => congrArg (fun t => (⟨t, f t z⟩ : X.Total)) p.source)
    (fun z => congrArg (fun t => (⟨t, f t z⟩ : X.Total)) p.target) x

lemma motionQ_vary (p : PathQ a b) (f : ∀ a, Z → X.eval a)
    (ha : Continuous (f a)) (hb : Continuous (f b))
    (hf : Continuous (Y := X.Total) (fun z : A × Z => ⟨z.1, f z.1 z.2⟩))
    (x) : bPull hb M (h.motionQ M p x) = bPull ha M x := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact h.motion_vary M p f ha hb (hf.comp (p.continuous.prodMap continuous_id)) x

lemma motionQ_project {g : X.Total → Z} (hg : Continuous g) (p : PathQ a b) (z) :
    h.motionQ M p (bPull (hg.comp (X.incl a).hom.continuous) M z) =
      bPull (hg.comp (X.incl b).hom.continuous) M z := by
  erw [bPull_comp hg (X.incl a).hom.continuous,
    bPull_comp hg (X.incl b).hom.continuous]
  exact h.motionQ_toFiber M p _

variable {M}

lemma motionQ_homeo (p : PathQ a b) :
    ∃ e : X.eval b ≃ₜ X.eval a,
      ∀ (M : Type) [AddCommGroup M], h.motionQ M p = bPull e.continuous M := by
  induction p using PathSys.path_induction with
  | step p hp =>
    obtain ⟨e, he⟩ := (h.pull p hp).iso_const 0
    refine ⟨TopCat.homeoOfIso ((evalFunctor 1).mapIso e), fun M _ => ?_⟩
    rw [motionQ_push]
    refine DG.Hom.ext fun x => ?_
    let G := e.hom.total ≫ constForget _ _
    have t := (h.pull p hp).motionQ_project M G.hom.continuous PathSys.unitPath x
    erw [bPull_congr (G.hom.continuous.comp ((X.pull p hp).incl 0).hom.continuous)
      continuous_id M he, bPull_id] at t
    exact t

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

/-- Compatibility with the path system on fibers defined for a bundle. -/
lemma maps_fiber (M : Type) [AddCommGroup M] {q : Z → C}
    (hq : IsBundle q) {g : A → C} (hg : Continuous g)
    {f : X.Total → Z} (hf : Continuous f)
    {r : ∀ a, X.eval a → q ⁻¹' {g a}} (hr : ∀ a, Continuous (r a))
    (w : ∀ a x, f ⟨a, x⟩ = (r a x).val) :
    ((hq.hSys M).comap hg).Maps (h.transport M) (fun a => bPull (hr a) M) := by
  intro a b p
  induction p using PathSys.path_induction with
  | step p hp =>
    intro x
    obtain ⟨x, rfl⟩ := (hq.into_bijective (hg.comp hp) 0 M).2 x
    have hh := hq.flat_into (hg.comp hp) x PathSys.unitPath
    rw [PathSys.comap_along, PathQ.push_comp _ hp hg] at hh
    let P := X.pull p hp
    let G (x : P.Total) : TopPB.Obj q (g ∘ p) :=
      ⟨(f (X.back p hp x), x.1), (congrArg q (w _ x.2)).trans (r _ x.2).property⟩
    have hc : Continuous G :=
      ((hf.comp (X.back p hp).hom.continuous).prodMk P.continuous_proj).subtype_mk _
    have e t :
        bPull (hr (p t)) M (bPull (TopPB.continuous_into q (g ∘ p) t) M x) =
          P.toFiber M t (bPull hc M x) := by
      unfold toFiber
      erw [bPull_bPull, bPull_bPull]
      exact DFunLike.congr_fun (bPull_congr
        ((TopPB.continuous_into q (g ∘ p) t).comp (hr (p t)))
        (hc.comp (P.incl t).hom.continuous) M
        (fun y => Subtype.ext (Prod.ext (w _ y).symm rfl))) x
    dsimp only at hh ⊢
    erw [PathSys.comap_along, hh, e 1, e 0]
    exact (h.motionQ_restrict M hp PathSys.unitPath _).symm

end Threaded

lemma Fibered.maps_inclHomeo (h : X.Fibered) (M : Type) [AddCommGroup M] :
    (IsBundle.hSys h M).Maps (h.threaded.transport M)
      (fun a => bPull (X.inclHomeo a).continuous M) := by
  rw [← (IsBundle.hSys h M).comap_id]
  exact h.threaded.maps_fiber M h continuous_id continuous_id _ (fun _ _ => rfl)

lemma transport_ofMap {q : Z → A} (hq : IsBundle q) (M : Type) [AddCommGroup M] :
    (fibered_ofMap hq).threaded.transport M = hq.hSys M := by
  apply PathSys.ext
  intro a b p x
  have h := (fibered_ofMap hq).threaded.maps_fiber M hq continuous_id
    (ofMapHomeo q hq.continuous).continuous
    (r := fun _ => id) (fun _ => continuous_id) (fun _ _ => rfl)
  erw [(hq.hSys M).comap_id] at h
  have e := h p x
  dsimp only at e
  erw [bPull_id, bPull_id] at e
  exact e.symm

end TopFam
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
