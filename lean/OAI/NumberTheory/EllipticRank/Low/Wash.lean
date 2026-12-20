module
public import OAI.NumberTheory.EllipticRank.Low.Dye

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

theorem leak_image_zone {G : Scale} {K : Sig G} {H : HX G K} {X Y : H.Obj}
    {f : K.Arr X.wire Y.wire} (d : Descends X Y f) (U : X.Sub) (V : Y.Sub) :
    (d.hom.image U).leak V = (U.zone.image f).leak V.zone := by
  rw [← Sub.leak_zone,d.zone_image,Zone.leak_eq,Zone.leak_eq,
    sup_assoc,sup_eq_right.mpr V.lo]

theorem cold_wash (U : Film b.cold a) (f : b.reel.sig.Arr a c) (V : Film b.cold c) :
    (U.image f).montage.leak V.montage =
      (U.montage.zone.image (b.cold.boost f)).leak V.montage.zone := by
  rw [Film.montage_image,← b.cold.packs_hom,leak_image_zone]

theorem hot_wash (p) (U : Film b.cold a) (f : b.reel.sig.Arr a c) (V : Film b.cold c) :
    ((b.dye p U).image f).montage.leak (b.dye p V).montage =
      ((b.Q.red p U.montage.zone).image (b.cold.boost f)).leak
        (b.Q.red p V.montage.zone) := by
  rw [Film.montage_image, montage_dye, montage_dye, ← Hom.image_comp, shift_pad,
    Hom.image_comp, (b.mono_pad ..).leak_image, Tune.shot]
  let desc := Descends.block (fun _ : b.J => b.descLane f p)
  have e : desc.hom = Hom.block (fun _ : b.J => b.wireLane f p) := Descends.hom_block _
  rw [← e,leak_image_zone,draft_zone,draft_zone]
  rfl

theorem dye_arrow (p) (U : Film b.cold a) (f : b.reel.sig.Arr a c) (V : Film b.cold c)
    (k : (U.image f).montage ⊆[b.t.zoom ⊤] V.montage) :
    ((b.dye p U).image f).montage ⊆[b.t.zoom ⊤] (b.dye p V).montage := by
  have g : b.t.Span ((U.image f).montage.leak V.montage) 0 := by
    simpa [Film.incl_top.mp k] using ((U.image f).span_leak (t := b.t) V)
  rw [cold_wash] at g
  have : ∃ d, b.t.Fix (b.Q.active p) d := by
    unfold QBar.active
    split
    · exact ⟨_,b.money⟩
    · exact ⟨_,b.t.fix0⟩
  obtain ⟨_,w⟩ := this
  have h := w.times g
  rw [mul_zero] at h
  rw [Sub.leAt_iff_vanish,hot_wash]
  exact ((h.pinch (Zone.leak_nonneg ..) (b.Q.leak_image_red_le ..)).vanish ⊤).mpr
    (vanish_top.mpr rfl)

theorem dye_incl (p) {U V : Film b.cold a} (k : U.montage ⊆[b.t.zoom ⊤] V.montage) :
    (b.dye p U).montage ⊆[b.t.zoom ⊤] (b.dye p V).montage := by
  have img {h : Hall b.reel} (Z : (h.box a).Sub) : (Hom.id _).image Z = Z := by
    ext; simp [hx_mem]
  simpa [img] using b.dye_arrow p U (Knobs.id a) V (by simpa [img])

end Booth
