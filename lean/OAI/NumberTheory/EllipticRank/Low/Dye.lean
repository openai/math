module
public import OAI.NumberTheory.EllipticRank.Low.Emit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.reel.sig.Wire}

def paint (p) {X : b.Q.C.Obj} (U : X.Sub) : (b.oven p X).Sub :=
  ⟨b.Q.red p U.zone,b.Q.red_mono p U.lo,b.Q.red_mono p U.hi⟩

@[legal] theorem legal_paint : Legal (@paint b) := by unfold paint; legal

theorem paint_free {p} (hp : p ∈ b.labels) {X : b.Q.C.Obj} (U : X.Sub) :
    (b.paint p U).Free b.D U.dim :=
  Sub.free_obj.mp (b.oven_free hp U.obj)

def dye (p : b.P) (U : Film b.cold a) : Film b.hot a :=
  b.emit p (fun j => b.paint p (U.still j)) (by legal)

@[legal] theorem legal_dye : Legal (@dye b) := by unfold dye; legal

open Classical in
theorem frame_dye (p) (U : Film b.cold a) (k) :
    (b.dye p U).frame k =
      if p = b.label k then b.Q.red p (U.frame (isnd k)) else (b.hot.room a k).den :=
  b.frame_emit _ k

@[simp] theorem dye_bot (p) : b.dye p (⊥ : Film b.cold a) = ⊥ := by
  refine Film.byFrame fun k => ?_
  rw [frame_dye]; split
  · subst p; rfl
  · rfl

theorem dye_off {p} (hp : p ∉ b.labels) (U : Film b.cold a) : b.dye p U = ⊥ := by
  refine Film.byFrame fun k => ?_
  rw [frame_dye,ite_eq_right (fun (e : p = b.label k) => hp (e.symm ▸ b.active k))]; rfl

def draft (p) (U : Film b.cold a) : (b.tune.film (b.lane a p)).Sub :=
  Sub.pi fun j => b.paint p (U.still j)

theorem draft_zone (p) (U : Film b.cold a) :
    (b.draft p U).zone = b.Q.red p U.montage.zone := by
  rw [draft,Sub.zone_pi,Film.montage_zone,b.Q.red_pi p U.frame]; rfl

theorem montage_dye (p) (U : Film b.cold a) :
    (b.dye p U).montage = (b.pad a p).image (b.draft p U) :=
  b.montage_emit _

theorem dye_free {p} (hp : p ∈ b.labels) (U : Film b.cold a) :
    (b.dye p U).montage.Free b.D U.montage.dim := by
  rw [montage_dye, Sub.free_image_iff (b.mono_pad ..), Film.montage,Sub.dim_pi U.still]
  exact Sub.free_pi b.Q.depth_nonneg (fun j => b.paint_free hp (U.still j))

theorem stock_dye {I : NSA.Obj.{3}} {P : Probe} (g : I → P)
    (A : P → b.W) (p : P → b.P)
    {U : ∀ i, Film b.cold (A (g i))}
    (hg : IsInternal g) (hA : Legal A) (hp : Legal p)
    (hU : b.s.spool.Stock U) :
    (Hot.spool (h := b.hot) b.q).Stock (fun i => b.dye (p (g i)) (U i)) := by
  refine ⟨fun _ => trivial, ?_⟩
  intro K u hu k hk
  have push := b.pair.reduce (a := fun i => core (A i)) _ p (hg.comp hu) (by legal) hp
    (hU.rush _ hu (fun i => isnd (k i)) ((by is_internal : IsInternal isnd).comp hk))
  refine b.pair.hot.piece (fun i => p (g (u i)) = b.label (k i)) ?_ ?_ ?_
    push (((Hot.spool (h := b.hot) b.q).wall hA).1 _ (hg.comp hu) _ hk)
  · have w := hp.internal.comp (hg.comp hu)
    have y := b.legal_label.internal.comp hk
    obtain ⟨_,e⟩ := w
    obtain ⟨_,d⟩ := y
    simp only [congrFun e _,congrFun d _]; is_internal
  · intro i h; exact ⟨by rw [frame_dye,ite_eq_left h], le_rfl⟩
  · intro i h; exact ⟨by rw [frame_dye,ite_eq_right h]; rfl, le_rfl⟩

end Booth
