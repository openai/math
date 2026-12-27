module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameTransfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.IsGuard.Incidence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CutCalc

/-! Basic checks in the pinned slot, in particular CRT with an auxiliary away-pin. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat
open scoped Cut RootOrder
attribute [local instance] Abelian.hasFiniteBiproducts


variable {I : Type} [Fintype I] [LinearOrder I]
variable {C A : Type*} [Category* C] [Preadditive C]
variable [Category* A] [Abelian A] [LengthInf A]

variable {p : Nat.Primes} {b : ℝ}
variable {X : Sh (Option I) (Root I) (Obj C)}
variable {r : Pole} {c : ℝ} {P : Obj C ⥤ A}
variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
variable {a : RayData (Option I) ℝ (Root I)}

namespace Stage
variable (h : Stage b X r c P a)
include h
variable (F : Reel p b X)

theorem incidence {x y g D} (hg : IsGuard (RΓ X) [x,y,seat p b] g)
    (hd : Fits (shapeZ D - shapeZ x.val - shapeZ y.val)) :
    (h.tray F).E.dec D g ≤ (h.tray F).E.dec D x ⊔ (h.tray F).E.dec D y := by
  let R := RΓ (QSlot X [seat p b])
  have hy : IsGuard R [x,y] g :=
    hg.of_slot_rel ((h.regular p).slot_rel_append [x,y])
  have hz : IsZero (((cpost P R).obj (D-x.val-y.val)).homology 1) :=
    (h.zero_one (p := p) (D := D-x.val-y.val) (by simpa using hd)).of_iso ((cohomPost P R 1).app _)
  let e : cohom (cpost P R) 0 ≅ (h.tray F).E.V ⋙ Tray.fold :=
    cohomPost P R 0 ≪≫ Functor.isoWhiskerRight (ΓzeroIso _) _
  have eq (u) : (incImage (cohom (cpost P R) 0) D u).push (e.hom.app D) =
      Subobject.fmap Tray.fold ((h.tray F).E.dec D u) := by
    rw [incImage_push_eq, incImage_eq, Screen.dec, Subobject.fmap_image]
    rfl
  have k := Subobject.push_mono (e.hom.app D) ((hy.post P).incidence D 0 hz)
  rw [Subobject.push_sup, eq, eq, eq] at k
  rw [← Subobject.fmap_le_fmap_iff Tray.fold, Subobject.fmap_sup]
  exact k

theorem cr (i) {q u : Cut Pole} (ha : apart q.val u.val) :
    SlotAcyclic (RΓ X) [unaryCut i q, unaryCut i u] :=
  h.priced.frame.cr _ ha

omit h in
theorem wet_cut (p) (w : Cut ℝ) :
    RefinesPole.pinCut Pole (.finite p) w = wet p w.val :=
  Subtype.ext (wet_val p w.property).symm

theorem away_edge (i) {s : Cut Seam} {q} (hs : s.val.Compact) (hq : Away p q) :
    SlotAcyclic (RΓ X) [stamp i (tab s), stamp i (pin q), seat p b] := by
  rw [stamp_tab, stamp_pin, ← seamCut_rev, seat_wet]
  obtain ⟨w,hw⟩ := RefinesPole.exists_costPin Pole (revCut s)
    (.of_edge ((Seam.Short.const (fun _ : Unit => 0) hs).rev.compact ())) (.finite p) ⟨b,h.pos.le⟩
  rw [wet_cut, wet_cut] at hw
  have hg := h.priced.frame.guardSlot
    (.costPin (i := none) (j := some i) (by simp) hw) [unaryCut (some i) q]
  apply (hg.perm (.cons _ (.swap ..))).acyclic
  apply (h.cr (some i) ((local_wet p w.val).apart hq)).subperm
  exact List.Sublist.subperm (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))

theorem away_active (i) {x : Stamp} {q} (hx : Active p x) (hq : Away p q) :
    SlotAcyclic (RΓ X) [stamp i x, stamp i (pin q), seat p b] := by
  rw [← pin_tab x, map_add]
  refine SlotAcyclic.add ?_ (h.away_edge i hx.compact hq)
  rw [stamp_pin,stamp_pin]
  exact (h.cr _ (hx.loc.apart hq)).subperm (List.sublist_append_left _ [_]).subperm

theorem size_stamp (D i x) (hx : Fits (shapeZ D - bar i (weight x))) :
    size ((h.tray F).E.dec D (stamp i x)) = vol (c*b) (shapeZ D - bar i (weight x)) := by
  unfold Screen.dec
  have := h.mono F D (h.stamp_expected p i x)
  rw [← Subobject.push_top, size_push_of_mono, size_top, h.volume F (by simpa using hx)]
  simp

theorem shuttle : (h.tray F).E.Shuttle where
  pos := h.pos
  natural k B := by
    apply Tray.fold.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact (P.map_comp ..).symm.trans <|
      (congrArg P.map (F.natural (homOfLE k) B)).trans (P.map_comp ..)
  absorb_left D k B := by
    apply Tray.fold.map_injective
    rw [Functor.map_comp]
    exact (P.map_comp ..).symm.trans (congrArg P.map (F.absorb_left D k B))
  absorb_right D k B := by
    apply Tray.fold.map_injective
    rw [Functor.map_comp]
    exact (P.map_comp ..).symm.trans (congrArg P.map (F.absorb_right D k B))
  mono_stamp D i x := h.mono F D (h.stamp_expected p i x)
  mono_plain D y := h.mono F D (h.plain_expected p y)
  compl_aux {D i t r x} hx hd e := by
    obtain ⟨hr,hf,h₁,h₂⟩ := Screen.fit_aux hx.nn hd e
    apply plus_compl
    · rw [eq_top_iff, ← Screen.dec_zero (h.tray F).E D]
      exact h.incidence F ((h.away_active i hx.active (away_dry p r)).guard 0)
        (by simpa [hx.eq, weight_aux hr] using h₂)
    · rw [size_top, h.volume F hf, h.size_stamp, h.size_stamp, hx.eq, weight_aux hr, vol_split _ e]
      · rwa [weight_aux hr]
      · rwa [hx.eq]

end Stage
end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
