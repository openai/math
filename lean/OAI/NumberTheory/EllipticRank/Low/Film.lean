module
public import OAI.NumberTheory.EllipticRank.Low.Hall

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

@[ext] structure Film (h : Hall r) (a : r.sig.Wire) where
  still : ∀ j, (h.room a j).Sub
  legal_still : Legal still

def Hall.filmSpace (h : Hall r) : Space.{2} :=
  (internalSpace Dyn.{0}).hom h.B.zoneSpace

namespace Film

instance : Law (Film h a) h.filmSpace := Law.pull still

instance : AllLegal (Film h a) := ⟨fun U => U.legal_still⟩

@[legal] theorem legal_mk : Legal (@mk r h) := by
  legal_intro P a ha U hU e he
  exact hU

@[legal] theorem legal_still_fn : Legal (@still r h) := by
  legal_intro P a ha U hU
  exact hU

def montage (U : Film h a) : (h.box a).Sub :=
  Sub.pi U.still

@[legal] theorem legal_montage : Legal (@montage r h) := by unfold montage; legal

@[simp] theorem mem_montage {s : Obs r.G} [s.q.Small h.J] (U : Film h a)
    (x : (h.box a).El s) :
    x ∈ₕ U.montage ↔ ∀ j, x.eval j ∈ₕ U.still j := by
  unfold montage
  exact Sub.mem_pi (by legal) (by legal)

def frame (U : Film h a) (j : h.J) : h.B.Zone (core a) :=
  (U.still j).zone

@[legal] theorem legal_frame : Legal (@frame r h) := by unfold frame; legal

theorem lo (U : Film h a) (j) : h.d.get a j ≤ U.frame j := (U.still j).lo
theorem hi (U : Film h a) (j) : U.frame j ≤ h.n.get a j := (U.still j).hi

theorem montage_zone (U : Film h a) :
    U.montage.zone = Zone.pi U.frame :=
  Sub.zone_pi (by legal) (by legal)

theorem byFrame {U V : Film h a} (e : ∀ j, U.frame j = V.frame j) : U = V := by
  apply Film.ext; funext j
  exact Sub.zone_injective (e j)

instance : Bot (Film h a) := ⟨⟨fun _ => ⊥,by legal⟩⟩
instance : Top (Film h a) := ⟨⟨fun _ => ⊤,by legal⟩⟩
instance : Min (Film h a) :=
  ⟨fun U V => ⟨fun j => U.still j ⊓ V.still j,by legal⟩⟩

@[legal] theorem legal_bot : Legal (fun a => (⊥ : Film h a)) := by legal
@[legal] theorem legal_top : Legal (fun a => (⊤ : Film h a)) := by legal
@[legal] theorem legal_inf : Legal (fun a (U V : Film h a) => U ⊓ V) := by legal

@[simp] theorem still_bot (j) : (⊥ : Film h a).still j = ⊥ := rfl
@[simp] theorem still_top (j) : (⊤ : Film h a).still j = ⊤ := rfl

@[simp] theorem still_inf (U V : Film h a) (j) :
    (U ⊓ V).still j = U.still j ⊓ V.still j := rfl

@[simp] theorem frame_bot (j) : (⊥ : Film h a).frame j = h.d.get a j := rfl
@[simp] theorem frame_top (j) : (⊤ : Film h a).frame j = h.n.get a j := rfl
@[simp] theorem frame_inf (U V : Film h a) (j) :
    (U ⊓ V).frame j = U.frame j ⊓ V.frame j := rfl

@[simp] theorem montage_bot : (⊥ : Film h a).montage = ⊥ := Sub.pi_bot
@[simp] theorem montage_top : (⊤ : Film h a).montage = ⊤ := Sub.pi_top (by legal)
@[simp] theorem montage_inf (U V : Film h a) :
    (U ⊓ V).montage = U.montage ⊓ V.montage :=
  Sub.pi_inf (by legal) (by legal) (by legal)

def image (U : Film h a) (f : r.sig.Arr a b) : Film h b :=
  ⟨fun j => (h.step f j).image (U.still j),by legal⟩

def pre (V : Film h b) (f : r.sig.Arr a b) : Film h a :=
  ⟨fun j => (h.step f j).preimage (V.still j),by legal⟩

def ker (U : Film h a) (f : r.sig.Arr a b) : Film h a :=
  U ⊓ pre ⊥ f

def prod (U : Film h a) (V : Film h b) : Film h (Knobs.prod a b) :=
  U.pre (Knobs.fst _ _) ⊓ V.pre (Knobs.snd _ _)

@[legal] theorem legal_image : Legal (@image r h) := by unfold image; legal
@[legal] theorem legal_pre : Legal (@pre r h) := by unfold pre; legal
@[legal] theorem legal_ker : Legal (@ker r h) := by unfold ker; legal
@[legal] theorem legal_prod : Legal (@prod r h) := by unfold prod; legal

section
variable (U : Film h a) (V : Film h b) (f : r.sig.Arr a b) (j : h.J)

@[simp] theorem still_image : (U.image f).still j = (h.step f j).image (U.still j) := rfl
@[simp] theorem still_pre : (V.pre f).still j = (h.step f j).preimage (V.still j) := rfl
@[simp] theorem still_ker : (U.ker f).still j = U.still j ⊓ (h.step f j).ker := rfl

@[simp] theorem montage_image :
    (U.image f).montage = (h.shift f).image U.montage :=
  (Hom.image_block_pi (by legal) (by legal) (by legal) (by legal)).symm

@[simp] theorem montage_pre :
    (V.pre f).montage = (h.shift f).preimage V.montage :=
  (Hom.preimage_block_pi (by legal) (by legal) (by legal) (by legal)).symm

@[simp] theorem montage_ker :
    (U.ker f).montage = U.montage ⊓ (h.shift f).ker := by
  rw [ker,montage_inf,montage_pre,montage_bot]
  rfl

@[simp] theorem montage_prod :
    (U.prod V).montage =
      (h.shift (Knobs.fst a b)).preimage U.montage ⊓
      (h.shift (Knobs.snd a b)).preimage V.montage := by
  simp [prod]

@[simp] theorem frame_image :
    (U.image f).frame j = (U.frame j).image (up f) ⊔ h.d.get b j :=
  (h.desc f j).zone_image (U.still j)

@[simp] theorem frame_pre :
    (V.pre f).frame j = (h.n.get a j).whereIn (up f) (V.frame j) :=
  (h.desc f j).zone_preimage (V.still j)

@[simp] theorem frame_ker :
    (U.ker f).frame j = (U.frame j).whereIn (up f) (h.d.get b j) := by
  ext
  rw [ker, frame_inf, frame_pre, frame_bot]
  simp
  exact fun hx _ => U.hi j hx

@[simp] theorem frame_prod :
    (U.prod V).frame j = (U.frame j).prod (V.frame j) := by
  rw [prod, frame_inf, frame_pre, frame_pre, h.n.prod]
  change (((h.n.get a j).prod (h.n.get b j)).whereIn (Knobs.fst _ _) _ ⊓
          ((h.n.get a j).prod (h.n.get b j)).whereIn (Knobs.snd _ _) _) = _
  ext
  simp
  exact ⟨fun p => ⟨p.1.2,p.2.2⟩, fun ⟨hu,hv⟩ =>
    let hn := And.intro (U.hi j hu) (V.hi j hv)
    ⟨⟨hn,hu⟩,⟨hn,hv⟩⟩⟩

end

end Film
