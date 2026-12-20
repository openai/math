module
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.LimitService
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.ShadowPair
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI

/-!
# Passing shadowing through a limit

Two bundle links over a carrier and over its tensor cylinder.
Assume shadowing at stages. Then if distinguished cuts at
limit are recoverable by distinguished cuts for the first
bundle link, shadowing holds at limit.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Shadowing
open Sheet Filter

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {X : ι → Coh} {D : Coh} [∀ i, (X i).Metric] [D.Metric]
variable {L : Limit U X D}
variable {s : L.g.UPLink} {a b : L.toUltra.BLink} (hb : b.g = s * a.g)
variable {R : ∀ i, (X i).G.Cut → Prop}
variable (h : ∀ᶠ i in U, (X i).Shadowing (s.src i) (a.src i) (b.src i) (R i))
variable (hR : ∀ᶠ i in U, Realize.MeetCuts (R i) ((X i).η.ob (a.src i)).full)

variable {x y : ∀ i, (X i).G.Cut} {u v : D.G.Cut}

include hb h hR

theorem recover (hx : a.Recover x u) (hr : ∀ᶠ i in U, R i (x i)) :
    b.Recover (fun i => (s.src i).full * x i) (s.tgt.full * u) := by
  obtain ⟨-, -, hu, hu'⟩ := a.recover_iff_ui.mp hx
  refine b.recover_iff_ui.mpr ⟨?_, (h.and hr).mono (fun i hi => hi.1.right hi.2),
    hu.congr ?_, hu'.congr ?_⟩
  · rw [hb]
    exact (Map.UPLink.Cut.full s).mul hx.cut
  · filter_upwards [h, hR, hr] with i hi hm hr
    simpa using (hi.pair hm.bot hr bot_le).seg.symm
  · filter_upwards [h, hR, hr, a.eta_src, b.eta_src] with i hi hm hr ha hb'
    have e := (hi.pair hr hm.top (hi.left hr).le).seg
    rw [show ((X i).η.ob (b.src i)).full =
      (s.src i).full * ((X i).η.ob (a.src i)).full by rw [hb', hb, ha]; exact Ob.full_mul ..]
    exact e.symm

theorem shadow_pair (hx : a.Recover x u) (hy : a.Recover y v)
    (hrx : ∀ᶠ i in U, R i (x i)) (hry : ∀ᶠ i in U, R i (y i))
    (le : ∀ᶠ i in U, x i ≤ y i) :
    D.ShadowPair s.tgt a.tgt b.tgt u v := by
  have hx' := recover hb h hR hx hrx
  have hy' := recover hb h hR hy hry
  have ev : ∀ᶠ i in U, (X i).ShadowPair (s.src i) (a.src i) (b.src i) (x i) (y i) := by
    filter_upwards [h, hrx, hry, le] with i hi hx hy hle
    exact hi.pair hx hy hle
  constructor
  · exact tendsto_nhds_unique_of_eventuallyEq
      (hx'.tendsto_seg hy' (le.mono fun _ hi => mul_le_mul' le_rfl hi))
      (hx.tendsto_seg hy le) (ev.mono fun _ hi => hi.seg)
  · intro t
    choose! z hz using fun i
      (hi : (X i).ShadowPair (s.src i) (a.src i) (b.src i) (x i) (y i)) => hi.opt t
    obtain ⟨w,hw⟩ := a.valCone.exists_rep (xs := z)
      ((ev.and hy.ev).mono fun i hi => (hz i hi.1).1.1.2.2.trans hi.2.le)
    have hw' : b.g.Cut (fun i => (s.src i).full * z i) (s.tgt.full * w) := by
      rw [hb]
      exact (Map.UPLink.Cut.full s).mul hw
    exact ⟨w,
      (hx.opt_onSeg hy hw tendsto_const_nhds (ev.mono fun i hi => (hz i hi).1)).2,
      (hx'.opt_onSeg hy' hw' tendsto_const_nhds (ev.mono fun i hi => (hz i hi).2)).2⟩

public theorem limit {r : D.G.Cut → Prop}
    (hr : ∀ u, r u → ∃ x, a.Recover x u ∧ (∀ᶠ i in U, R i (x i))) :
    D.Shadowing s.tgt a.tgt b.tgt r := by
  apply build
  · intro u hu
    obtain ⟨x,hx,e⟩ := hr u hu
    have hx' := recover hb h hR hx e
    exact ⟨hx.reg, hx'.reg, tendsto_nhds_unique_of_eventuallyEq hx'.lim hx.lim
      ((h.and e).mono fun _ hi => hi.1.deg hi.2)⟩
  · intro u v hu hv le
    obtain ⟨x,hx,e⟩ := hr u hu
    obtain ⟨y,hy,f⟩ := hr v hv
    exact shadow_pair hb h hR (hx.inf_sup hy le).1 hy
      ((hR.and (e.and f)).mono fun _ hi => hi.1.inf hi.2.1 hi.2.2)
      f (.of_forall fun _ => inf_le_right)

end OAI.NumberTheory.BSD.RADCOM.Coh.Shadowing
