module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.FarErrRules
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Handoff
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Strata
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth

/-!
# Crossing the overlap
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

open scoped ContDiff
open Kerr.Far

variable {e : Err d} {N : ℕ} {ε : Hy ℝ} {θ : Bool} {t : d.Time} {l : Level}

theorem Far.apron (h : e.Far N ε θ t) (l : Level) : e.Apron N ε θ t l := by
  have ha := (h.a l).edge (fits_transport l)
  have hw := (h.w l).edge (fits_far l)
  have aux {z : ∀ [UIdx], d.zone.Loc} {r : Hy ℝ} (hx : 1 ≲ x z)
      (ha : Jet.ZCap z (l.order N) θ e.a r)
      (hw : Jet.ZCap z (l.order N) θ e.w r) :
      e.Tier z (l.order N) θ r :=
    ⟨⟨(ha.pcap hx).mono (Nat.sub_le _ _), (hw.pcap hx).mono (Nat.sub_le _ _)⟩,
      fun _ => ⟨ha.pcap hx, hw.pcap hx⟩⟩
  exact {
    slice := fun r hr => ((ha.slice r hr).and (hw.slice r hr)).mono fun _ hp hx =>
      aux hx.1 (hp.1 hx.2 hx.1) (hp.2 hx.2 hx.1)
    bulk := (ha.bulk.and hw.bulk).mono fun _ hp hx =>
      aux hx.1 (hp.1 hx.2 hx.1) (hp.2 hx.2 hx.1) }

private theorem gate {z : ∀ [UIdx], d.zone.Loc} (hx : Ev (x z ≤ 1/8)) :
    Ev (x z ≤ 0.27) :=
  hx.mono fun h => h.trans (by norm_num)

theorem edge_a (h : e.Apron N ε θ t l) :
    Edge e.a l (l.order N) ε θ t where
  slice r hr := (h.slice r hr).mono fun _ hp hx hu =>
    ((hp ⟨hu,hx⟩).full (gate hx)).a.zcap
  bulk := h.bulk.mono fun _ hp hx hu => ((hp ⟨hu,hx⟩).full (gate hx)).a.zcap

theorem edge_w (h : e.Apron N ε θ t l) :
    Edge e.w l (l.order N) ε θ t where
  slice r hr := (h.slice r hr).mono fun _ hp hx hu =>
    ((hp ⟨hu,hx⟩).full (gate hx)).w.zcap
  bulk := h.bulk.mono fun _ hp hx hu => ((hp ⟨hu,hx⟩).full (gate hx)).w.zcap

theorem edge_spin (h : e.Apron N ε θ t l) :
    Edge e.spin l (l.order N) ε θ t :=
  (edge_w h).map fun _ _ hf => hf.map Spin.ofTwoL

theorem cap_rest {z : ∀ [UIdx], d.zone.Loc} {s : Hy ℝ}
    (h : Jet.ZCap z N θ e.w s) : Jet.ZCap z N θ e.rest s := by
  have hQ : ContDiff ℝ ∞ weylShape.Q := by
    exact contDiff_const.sub weylShape.cdP
  have hc : Jet.ZCap z N false (weylShape.Qj d) 1 :=
    (d.jang_pcap z N).zcap.smooth hQ
  simpa only [Bool.false_or, one_mul] using! hc.ap (h.map Spin.ofTwoL)

theorem cap_deep {z : ∀ [UIdx], d.zone.Loc} {s : Hy ℝ}
    (h : Jet.ZCap z N θ e.a s) : Jet.ZCap z N θ e.deep s := by
  simpa only [Bool.false_or, one_mul] using!
    ((d.jang_pcap z N).zcap.smooth contDiff_deep).ap h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err
