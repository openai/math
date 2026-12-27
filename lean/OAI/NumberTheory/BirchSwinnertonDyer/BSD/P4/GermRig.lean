module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Network
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SeatPort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

/-!
# Rigging by washing

* `Step.lift` for station seats
* `Stripe.rig_split` (LSM/LSE) when first seat concentrated
* `OpenOn.washRig`: rigging when the word can be washed
  to a modeled word. Steps/lifts/stripes transfer.

No margin payment here except to get concentration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open P2 SharedCat Short Log

variable {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}

variable {P Q U : Panel b I} {x y z : OTb b I}
variable {w u v : α → Wrd I}
variable {S : Station R B (.ord b I)}
variable {V V' : Set I}

lemma Station.HotSeat.represented (h : S.HotSeat w x P) :
    (h.slot.seatRig P x).Represented :=
  h.slot.represented P h.conc

namespace Short

lemma Step.panel_rel (h : Step R B x P y Q)
    (hp : S.Slot P.cuts w) (hq : S.Slot Q.cuts w) (s : Sonde R b B) :
    ((hp.panel P).test s).Rel ((hq.panel Q).test s)
      (h.model hq).move.sat (h.on s (w s.i)).move.sat := by
  cases P; cases Q
  exact h.rel hp hq s

lemma Step.ap (h : Step R B x P y Q)
    (hp : S.Slot P.cuts w) (hq : S.Slot Q.cuts w) :
    (hp.seatRig P x).ap (hq.seatRig Q y) (h.model hq).arrow = h.arrow w :=
  ((hp.panel P).ap_eq_iff (hq.panel Q) ..).mpr fun s =>
    (h.panel_rel hp hq s).comm x y (by simp)

lemma Step.lift (h : Step R B x P y Q)
    (hp : S.Slot P.cuts w) (hq : S.Slot Q.cuts w) :
    (hp.seatRig P x).Lift (hq.seatRig Q y) (h.arrow w) :=
  ⟨_,h.ap hp hq⟩

lemma Stripe.rig_split (h : Stripe x y P Q U)
    (hp : S.HotSeat w x P) (hq : S.Slot Q.cuts w) (hu : S.Slot U.cuts w) :
    (hp.slot.seatRig P x).LSM (hq.seatRig Q y) ((h.fst R B).arrow w) ∧
    (hq.seatRig Q y).LSE (hu.seatRig U y) ((h.snd R B).arrow w) := by
  rw [← (h.fst R B).ap hp.slot hq, ← (h.snd R B).ap hq hu]
  obtain ⟨hm,he⟩ := h.model_split hp hq hu
  exact ⟨@Rig.lsm_ap _ _ _ _ _ _ _ _ _ _ hm, @Rig.lse_ap _ _ _ _ _ _ _ _ _ _ he⟩

variable {f : ∀ i, WOp (w i) (u i)} {d : OTb b I}

lemma Vote.ap (h : Vote R B P x y f) (hf : S.Has P.cuts d f) (hle : x + d ≤ y) :
    (hf.src.seatRig P x).ap (hf.tgt.seatRig P y)
      ((S.eval P.cuts d f).Γ.app x y hle) = h.arrow :=
  ((hf.src.panel P).ap_eq_iff (hf.tgt.panel P) ..).mpr fun s =>
    (hf.rel_panel P s).comm x y hle

lemma Vote.lift (h : Vote R B P x y f) (hf : S.Has P.cuts d f) (hle : x + d ≤ y) :
    (hf.src.seatRig P x).Lift (hf.tgt.seatRig P y) h.arrow :=
  ⟨_,h.ap hf hle⟩

end Short

namespace Rig

section
variable {C D : Type*} [Category* C] [Category* D] {F : D ⥤ C} {A A' B B' : C}
variable {X : Rig F A} {Y : Rig F B} {X' : Rig F A'} {Y' : Rig F B'}
variable {f : A ⟶ B} {f' : A' ⟶ B'} {e : A ≅ A'} {d : B ≅ B'}
variable (he : X.LIso X' e) (hd : Y.LIso Y' d)
include he hd

lemma Lift.of_conjugate (hf : X'.Lift Y' f')
    (sq : f ≫ d.hom = e.hom ≫ f') : X.Lift Y f := by
  have h := (he.hom.comp hf).comp hd.inv
  rwa [← sq, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h

lemma LSM.of_conjugate (hf : X'.LSM Y' f')
    (sq : f ≫ d.hom = e.hom ≫ f') : X.LSM Y f := by
  have h := (he.lsm.comp hf).comp hd.symm.lsm
  rwa [← sq, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at h

lemma LSE.of_conjugate (hf : X'.LSE Y' f')
    (sq : f ≫ d.hom = e.hom ≫ f') : X.LSE Y f := by
  have h := (he.lse.comp hf).comp hd.symm.lse
  rwa [← sq, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at h

omit he hd

lemma LIso.of_conjugate {f : A ≅ B} {f' : A' ≅ B'} (hf : X'.LIso Y' f')
    (he : X.LIso X' e) (hd : Y.LIso Y' d)
    (sq : f.hom ≫ d.hom = e.hom ≫ f'.hom) : X.LIso Y f := by
  have eq : (e ≪≫ f') ≪≫ d.symm = f :=
    Iso.ext (by rw [Iso.trans_hom, Iso.trans_hom, ← sq]; simp)
  exact eq ▸ ((he.trans hf).trans hd.symm)

lemma ap_trans_sq (e : A ≅ A') (d : B ≅ B') {g : X'.rep ⟶ Y'.rep}
    (h : X'.ap Y' g = f') (sq : f ≫ d.hom = e.hom ≫ f') :
    (X'.trans e.symm).ap (Y'.trans d.symm) g = f := by
  rw [← cancel_mono d.hom, sq, ← h]
  simp [ap, trans]

end

end Rig

namespace Short

namespace OpenOn

variable (h : OpenOn R B P V) (e : WashAll V w u) (hu : S.Slot P.cuts u)

def washRig (x : OTb b I) : Rig (saw R b B) (seat R B w x P) :=
  (hu.seatRig P x).trans (h.iso e x).symm

lemma lIso_washRig (x : OTb b I) :
    (h.washRig e hu x).LIso (hu.seatRig P x) (h.iso e x) :=
  ((hu.seatRig P x).lIso_trans (h.iso e x).symm).symm

lemma represented (hu : S.HotSeat u x P) :
    (h.washRig e hu.slot x).Represented := hu.represented

lemma lIso_washRig_refl (x : OTb b I) :
    (h.washRig (fun i => .refl V (u i)) hu x).LIso (hu.seatRig P x) (.refl _) := by
  simpa using h.lIso_washRig (fun i => .refl V (u i)) hu x

lemma washRig_mono (le : V' ⊆ V) (e : WashAll V' w u) (x : OTb b I) :
    h.washRig (fun i => (e i).mono le) hu x = (h.mono le).washRig e hu x := rfl

lemma washRig_eq (h' : OpenOn R B P V') (d : WashAll V' w u)
    (he : ∀ i p g, (e i).hom.op.mat p g = (d i).hom.op.mat p g) (x : OTb b I) :
    h.washRig e hu x = h'.washRig d hu x := by
  rw [washRig, washRig, h.iso_eq h' e d x he]

end OpenOn

lemma Step.wash_ap (h : Step R B x P y Q) (a : OpenOn R B P V) (b : OpenOn R B Q V)
    (e : WashAll V w u) (hp : S.Slot P.cuts u) (hq : S.Slot Q.cuts u) :
    (a.washRig e hp x).ap (b.washRig e hq y) (h.model hq).arrow = h.arrow w :=
  Rig.ap_trans_sq _ _ (h.ap hp hq) (a.step_hom b e h)

lemma Step.wash_lift (h : Step R B x P y Q) (a : OpenOn R B P V) (b : OpenOn R B Q V)
    (e : WashAll V w u) (hp : S.Slot P.cuts u) (hq : S.Slot Q.cuts u) :
    (a.washRig e hp x).Lift (b.washRig e hq y) (h.arrow w) :=
  ⟨_,h.wash_ap a b e hp hq⟩

lemma Stripe.wash_split (h : Stripe x y P Q U)
    (a : OpenOn R B P V) (b : OpenOn R B Q V) (c : OpenOn R B U V)
    (e : WashAll V w u)
    (hp : S.HotSeat u x P) (hq : S.Slot Q.cuts u) (hu : S.Slot U.cuts u) :
    (a.washRig e hp.slot x).LSM (b.washRig e hq y) ((h.fst R B).arrow w) ∧
    (b.washRig e hq y).LSE (c.washRig e hu y) ((h.snd R B).arrow w) :=
  let ⟨m,p⟩ := h.rig_split hp hq hu
  ⟨m.of_conjugate (a.lIso_washRig ..) (b.lIso_washRig ..) (a.step_hom ..),
    p.of_conjugate (b.lIso_washRig ..) (c.lIso_washRig ..) (b.step_hom ..)⟩

section

variable {w' u' : α → Wrd I} {K : Sonde R b B → WKey I → Prop}
variable {L : Sonde R b B → (I → GQ) → Prop}

lemma Evidence.wash_lift
    {f : seat R B w x P ⟶ seat R B u y P} {M : Ballot w u}
    {f' : seat R B w' x P ⟶ seat R B u' y P} {M' : Ballot w' u'}
    (hf : Evidence K f M) (hf' : Evidence K f' M') (ha : Accurate P K L)
    (hw : S.Slot P.cuts w') (hu : S.Slot P.cuts u')
    (hl : (hw.seatRig P x).Lift (hu.seatRig P y) f')
    (a : OpenOn R B P V) (e : WashAll V w w') (d : WashAll V u u')
    (hk : ∀ s k, ArchKeys V s k → K s k)
    (he : ∀ s g, L s g → (d s.i).hom.op.mat s.p g * M s.i s.p g =
      M' s.i s.p g * (e s.i).hom.op.mat s.p g) :
    (a.washRig e hw x).Lift (a.washRig d hu y) f :=
  hl.of_conjugate (a.lIso_washRig ..) (a.lIso_washRig ..)
    ((hf.comp ((a.evidence_hom d y).mono hk)).eq
      (((a.evidence_hom e x).mono hk).comp hf') ha he)

lemma Vote.wash_lift {f : ∀ i, WOp (w i) (u i)} {f' : ∀ i, WOp (w' i) (u' i)}
    (hf : Vote R B P x y f) {c} (hf' : S.Has P.cuts c f') (hle : x + c ≤ y)
    (ha : Accurate P K L)
    (kf : ∀ s k, k ∈ (f s.i).keys → K s k)
    (kf' : ∀ s k, k ∈ (f' s.i).keys → K s k)
    (a : OpenOn R B P V) (e : WashAll V w w') (d : WashAll V u u')
    (hk : ∀ s k, ArchKeys V s k → K s k)
    (he : ∀ s g, L s g → (d s.i).hom.op.mat s.p g * (f s.i).mat s.p g =
      (f' s.i).mat s.p g * (e s.i).hom.op.mat s.p g) :
    (a.washRig e hf'.src x).Lift (a.washRig d hf'.tgt y) hf.arrow :=
  (hf.evidence kf).wash_lift ((hf'.vote P hle).evidence kf') ha hf'.src hf'.tgt
    ((hf'.vote P hle).lift hf' hle) a e d hk he

namespace OpenOn

variable (a : OpenOn R B P V)
variable (e : WashAll V w w') (d : WashAll V u u')

lemma wash_lift (hw : S.Slot P.cuts w') (hu : S.Slot P.cuts u')
    (f : BrushAll V w u) (f' : BrushAll V w' u') (x : OTb b I)
    (hf' : (hw.seatRig P x).Lift (hu.seatRig P x) (a.arrow f' x))
    (he : ∀ i p g, (d i).hom.op.mat p g * (f i).op.mat p g =
      (f' i).op.mat p g * (e i).hom.op.mat p g) :
    (a.washRig e hw x).Lift (a.washRig d hu x) (a.arrow f x) :=
  (a.evidence f x).wash_lift (a.evidence f' x) a.accurate hw hu hf'
    a e d (fun _ _ => id) (fun _ _ _ => he ..)

lemma wash_lIso (hw : S.Slot P.cuts w') (hu : S.Slot P.cuts u')
    (f : WashAll V w u) (f' : WashAll V w' u') (x : OTb b I)
    (hf' : (hw.seatRig P x).LIso (hu.seatRig P x) (a.iso f' x))
    (he : ∀ i p g, (d i).hom.op.mat p g * (f i).hom.op.mat p g =
      (f' i).hom.op.mat p g * (e i).hom.op.mat p g) :
    (a.washRig e hw x).LIso (a.washRig d hu x) (a.iso f x) :=
  hf'.of_conjugate (a.lIso_washRig ..) (a.lIso_washRig ..)
    (((a.evidence_hom f x).comp (a.evidence_hom d x)).arch_eq
      ((a.evidence_hom e x).comp (a.evidence_hom f' x)) a he)

end OpenOn
end

namespace Panel.Clears

variable {p : Cut (OTb b I)} (hc : P.Clears p)
variable {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n)

def iso (h : Step R B x P y P) (he : y = x + p.val) (w : α → Wrd I) :
    seat R B w x P ≅ seat R B w y P :=
  have : IsIso (h.arrow w) := hc.iso_arrow h he
  asIso (h.arrow w)

@[simp] lemma iso_hom (h : Step R B x P y P) (he : y = x + p.val) (w : α → Wrd I) :
    (hc.iso h he w).hom = h.arrow w := rfl

lemma lIso (h : Step R B x P y P) (he : y = x + p.val)
    (hp : (C.station b B).Slot P.cuts w) :
    (hp.seatRig P x).LIso (hp.seatRig P y) (hc.iso h he w) := by
  have : IsIso (h.model hp).hom := by
    rw [QSlot.Step.hom_eq_map]
    exact hc.model C hp.valid h.le he
  have : IsIso (h.model hp).arrow := inferInstanceAs (IsIso ((sections I _).map _))
  let q := asIso (h.model hp).arrow
  exact Rig.LIso.of_iso q (h.ap hp hp)

lemma wash_lIso (h : Step R B x P y P) (he : y = x + p.val)
    (a : OpenOn R B P V) (e : WashAll V w u)
    (hp : (C.station b B).Slot P.cuts u) :
    (a.washRig e hp x).LIso (a.washRig e hp y) (hc.iso h he w) :=
  (hc.lIso C h he hp).of_conjugate (a.lIso_washRig ..) (a.lIso_washRig ..) (a.step_hom a e h)

end Panel.Clears

end Short
namespace Catalog

variable {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n)

section Uniform

variable (a : OpenOn R B P V)
variable (hw : (C.station b B).Slot P.cuts w) (hu : (C.station b B).Slot P.cuts u)
variable (m : ∀ i, Matrix (u i).ι (w i).ι ℤ)

lemma lift_uniform (hm : ∀ i, WW.Uniform (w i) (u i) (m i)) (hb : BoxMat m) (x : OTb b I) :
    (hw.seatRig P x).Lift (hu.seatRig P x)
      (a.arrow (fun i => .uniform V (m i) (hm i)) x) :=
  let hf := (C.uniform hw.valid hu.valid hm hb).res hw hu (Station.restr_nil _)
  (a.vote _ _).lift hf (by simp)

lemma lIso_weave (t : ∀ i, WW.Weave (w i) (u i)) (x : OTb b I) :
    (hw.seatRig P x).LIso (hu.seatRig P x)
      (a.iso (fun i => .weave V (t i)) x) :=
  ⟨C.lift_uniform a hw hu _ (fun i => (t i).uniform) (.weave t) x,
   C.lift_uniform a hu hw _ (fun i => (t i).symm.uniform) (.weave _) x⟩

variable {w' u' : α → Wrd I} (e : WashAll V w' w) (d : WashAll V u' u)

lemma wash_uniform (hm : ∀ i, WW.Uniform (w i) (u i) (m i)) (hb : BoxMat m)
    (f : BrushAll V w' u') (x : OTb b I)
    (he : ∀ i p g, (d i).hom.op.mat p g * (f i).op.mat p g =
      (m i).castInt _ * (e i).hom.op.mat p g) :
    (a.washRig e hw x).Lift (a.washRig d hu x) (a.arrow f x) :=
  a.wash_lift e d hw hu f _ x (C.lift_uniform a hw hu m hm hb x) he

lemma wash_weave (t : ∀ i, WW.Weave (w i) (u i))
    (f : WashAll V w' u') (x : OTb b I)
    (he : ∀ i p g, (d i).hom.op.mat p g * (f i).hom.op.mat p g =
      (t i).mat.castInt _ * (e i).hom.op.mat p g) :
    (a.washRig e hw x).LIso (a.washRig d hu x) (a.iso f x) :=
  a.wash_lIso e d hw hu f _ x (C.lIso_weave a hw hu t x) he

lemma rewash_weave (e : WashAll V w' w) (d : WashAll V w' u)
    (t : ∀ i, WW.Weave (w i) (u i)) (x : OTb b I)
    (he : ∀ i p g, (d i).hom.op.mat p g =
      (t i).mat.castInt _ * (e i).hom.op.mat p g) :
    (a.washRig e hw x).LIso (a.washRig d hu x) (.refl _) := by
  rw [← a.iso_refl]
  apply C.wash_weave a hw hu e d t
  simpa

end Uniform

section Reindex

variable {β : Type} {c : Budget β} (r : β → α) (le : (b.comp r).LinLe c)
variable (hw : (C.station b B).Slot P.cuts w)
variable (hw' : (C.station c (B ∘ r)).Slot (P.pull r le).cuts (w ∘ r))
variable (x : OTb b I)

lemma lIso_seat_pull :
    ((hw.seatRig P x).pull r le.le).LIso
      (hw'.seatRig (P.pull r le) (x.reindex r le.lin)) (.refl _) :=
  ((C.pulls hw.valid r le).panel P hw.regScan hw'.regScan).lIso x

lemma lIso_wash_pull (a : OpenOn R B P V) (e : WashAll V v w) :
    ((a.washRig e hw x).pull r le.le).LIso
      ((a.pull r le).washRig (fun i => e (r i)) hw' (x.reindex r le.lin)) (.refl _) := by
  refine (C.lIso_seat_pull r le hw hw' x).of_conjugate
    ((a.lIso_washRig e hw x).pull r le.le)
    ((a.pull r le).lIso_washRig (fun i => e (r i)) hw' (x.reindex r le.lin)) ?_
  exact (Category.id_comp _).trans (Category.comp_id _).symm

include hw' in
lemma hot_pull (h : (C.station b B).HotSeat w x P) :
    (C.station c (B ∘ r)).HotSeat (w ∘ r) (x.reindex r le.lin) (P.pull r le) :=
  ⟨hw', ((C.pulls h.slot.valid r le).panel P h.slot.regScan hw'.regScan).conc h.conc⟩

end Reindex
end Catalog
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
