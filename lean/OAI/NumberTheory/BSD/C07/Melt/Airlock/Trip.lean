module
public import OAI.NumberTheory.BSD.C07.Melt.Airlock.Spec
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C07.Melt.Airlock.Subband
import OAI.NumberTheory.BSD.C07.Melt.Airlock.Packet
import OAI.NumberTheory.BSD.C07.Melt.Airlock.Crossing
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C04.Slot.Point

/-!
# Round trip transport on a frozen trial

The outer bands agree, so the trip preserves specialized slot cuts at
matching subbands. It also preserves the two packet systems, using
cancellation of sector relabeling on the vertical side. Thus it
preserves the diagonal up to loss of the age threshold contribution.
Together with crossing naturality of the endpoint and the local hit
formula (armor), this gives the transport used in trial synchronization.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual
open OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07.Trial
open AC

/-- Purely local geometry step. -/
private theorem diag_shift {G : Type} {B D : Box} {l e e' : ℝ}
    (hb : D.band = B.band) (hl : 0 ≤ l) (he : e' = e + l * B.h)
    {C : Stage} [C.Full] {X Y : C.Obj} {f : X ⟶ₒ Y}
    {slotB : Box → X.DCut} {slotD : Box → Y.DCut}
    {rectB : G → ℝ → ℝ → X.DCut} {rectD : G → ℝ → ℝ → Y.DCut}
    (hm : ∀ a b, a ≤ b → b ≤ D → slotD a ≤ slotD b)
    (hs : ∀ I ≤ B.band, f.dmap (slotD {D with band := I}) ≤ slotB {B with band := I})
    (hr : ∀ g d k, f.dmap (rectD g d k) ≤ rectB g d k) :
    f.dmap (diagCut D slotD rectD l e) ≤ diagCut B slotB rectB l e' := by
  apply Hom.dmap_le_iff_le_dcomap.mpr
  refine diagCut_le fun g j => Hom.dmap_le_iff_le_dcomap.mp ?_
  have hI : j.b.band ≤ B.band := j.sub.1.trans hb.le
  have hs' := hm j.b {D with band := j.b.band} ⟨le_rfl, j.sub.2⟩ ⟨j.sub.1, le_rfl⟩
  have q := hs _ hI
  apply le_trans (le_inf ((f.dmap_mono (inf_le_left.trans hs')).trans q)
    ((f.dmap_mono inf_le_right).trans (hr g j.d j.k)))
  refine le_diagCut (b := {B with band := j.b.band}) (g := g) ⟨hI, le_rfl⟩ j.hd j.hk ?_
  rw [he, add_comm e]
  exact add_le_add_right ((le_add_of_nonneg_left (mul_nonneg hl j.b.pos.le)).trans j.bound) _

variable [SlotAPI] [RFClosed]
variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι] {d : Dial}
    {T : Thermos S E ι} {R : Recipe S E d}
    {X : RDiag S.A (goodPrimes E)}
    {n : Nook T R X} {m : PktMode} {c K : ℝ}

namespace Nook.Armor
variable (hn : n.Armor m c K)
include hn

/-- Horizontal preservation for a single crossing:
this cut comes from an arbitrary horizontal cut
(tensored with top in every other factor). -/
private theorem cross_hp (hT : (T.X n.a).Pre (S.goodEnv E)) (hR : R.fuel.Neutral)
    (p : goodPrimes E) {t : ℝ} {j : ℤ} {B C : Box}
    (h : CrossAt p j t B C) (w : ℝ) (g : Dyad) (s : ℝ) :
    let v := (S.goodEnv E).place p
    (X.cross v t B C w).dmap (Samples.sp v t _ (n.hp C w g s)) ≤
      Samples.sp v t _ (n.hp B w g s) := by
  intro v
  let z : R.fuel.Cut := ofDual (horizPkt S.coord E (fun _ : Unit => d.cq) () g s ⊗ᵈ ⊤)
  let Z := v.spec t R.fuel z
  have eq (I : Box) : v.spec t _ (ofDual (n.hp I w g s)) =
      ((n.iso.hom.slot I w).red v t).comap (v.cyl' t (T.Y n.a I w) _ Z) := by
    change v.spec t _ ((n.slot I w).fiber.hom.comap (Cut.cross ⊥ z)) = _
    rw [v.spec_comap_iso, Cut.bot_cross, ← tensLeft_cut, v.spec_cyl']
    rfl
  have hy := hT.rten hR
  have hx := hn.full.toPre
  change v.spec t _ (ofDual (n.hp B w g s)) ≤
    (X.cross v t B C w).comap (v.spec t _ (ofDual (n.hp C w g s)))
  rw [eq, eq, ← Hom.comp_comap, hx.natural_cross hy n.iso.hom
    (hx.hasCross p h.spec) (hy.hasCross p h.spec), Hom.comp_comap]
  apply Hom.comap_mono
  exact (Hom.gc ..).mp ((hT.cross_rten_map_cyl' (hT.hasCross p h.spec) hR w Z).le)

public theorem trip (hT : (T.X n.a).Pre (S.goodEnv E)) (hR : R.fuel.Neutral)
    {r : ℝ}
    (hpkt : PacketLawOne (S.goodEnv E) (S.relabel E) X r n.vp)
    (p : goodPrimes E) {t : ℝ} (ht : 0 < t) {j : ℤ} {B C D : Box}
    (hbc : CrossAt p j t B C) (hcd : CrossAt p (-j) t C D) (w : ℝ) :
    let v := (S.goodEnv E).place p
    ∀ (f : v.R t (X.slot C w) ⟶ₒ v.R t (X.slot C w)),
      (∀ b ≤ C, Guard v t _ f (X.slotCut C w b)) →
      (∀ k, Guard v t _ f (n.wing C w none k)) →
      (∀ g r, Guard v t _ f (n.vp C w g r)) →
      (∀ g r, Guard v t _ f (n.hp C w g r)) →
      n.Trip v t B C D w f := by
  intro v f hb hw hv hh
  let F := v.wrapRHom t _ t _ (X.roundTrip v t B C D w f)
  let sp (I : Box) := v.dspec t (X.slot I w)
  have via {x y z} (h : (X.cross v t B C w).dmap (Samples.sp v t _ y) ≤ Samples.sp v t _ x)
      (h' : (X.cross v t C D w).dmap (Samples.sp v t _ z) ≤ Samples.sp v t _ y)
      (g : Guard v t _ f y) : F.dmap (sp D z) ≤ sp B x :=
    ((X.cross v t B C w).dmap_mono ((f.dmap_mono h').trans g)).trans h
  have hx := hn.full.toPre
  have same := hbc.round_band hcd
  have band (I : Band) (h : I ≤ B.band) :
      F.dmap (sp D (X.slotCut D w {D with band := I})) ≤
        sp B (X.slotCut B w {B with band := I}) := by
    have h' := hbc.shift_subband h
    refine via (y := X.slotCut C w {C with band := I.shift (j * logp p)}) ?_ ?_ (hb _ ⟨h', le_rfl⟩)
    · exact hx.cross_subband hbc w h rfl
    · exact hx.cross_subband hcd w h' (by simp)
  refine ⟨fun I h _ => band I h, fun e e' shift hB hD k => ?_⟩
  change F.dmap (sp D (n.wing D w e k)) ≤ sp B (n.wing B w e' k)
  dsimp only [sp]
  rw [hn.shield p ht hB w k, hn.shield p ht hD w k]
  refine le_inf ((F.dmap_mono inf_le_left).trans ?_) ((F.dmap_mono inf_le_right).trans ?_)
  · exact via (hn.cross p ht hbc w k) (hn.cross p ht hcd w k) (hw k)
  refine diag_shift same (D.band.upper_pos.le.trans hD.slope) shift ?_ band ?_
  · intro a b hab hb'
    exact v.dspec_mono _ _ ((hx.boxLaw D w).mono hab hb')
  · intro g i s
    refine le_inf ((F.dmap_mono inf_le_left).trans ?_) ((F.dmap_mono inf_le_right).trans ?_)
    · have g' := hpkt.roundTrip ht hbc hcd (w := w) (f := f) (d := i)
        (fun g => (f.gc ..).mpr (hv g i)) g
      exact (Hom.gc ..).mp g'
    · exact via (hn.cross_hp hT hR p hbc w _ s) (hn.cross_hp hT hR p hcd w _ s) (hh _ _)

end Nook.Armor
end OAI.NumberTheory.BSD.C07.Trial
