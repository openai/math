module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Lift
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Align

/-!
# Boosted presentations and spools: basic API

In particular, the slide displaying a line supplies the input to renewal.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag Filter

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}
variable {Φ : CoreAction W G} {c : ι → ℝ} {A : Part L} {B : ZSeq G ι → D.C.Ob}
variable {s : Slide (Strong.id W) L G}

namespace Displays
variable (h : Displays s Φ c A B)
include h

theorem boost : Boost Φ c A B :=
  ⟨h.toShows.bare, _, h⟩

theorem coded (z) : ∀ᶠ i in U, Coded Φ (s.slice z i) := by
  filter_upwards [h.sat z, h.host z, h.lo.code z, h.hi.code z] with i sat e lo hi
  exact ⟨sat, by rw [e]; exact lo, by rw [e]; exact hi⟩

theorem plain : ∀ᶠ i in U, Plain (s.clear i) := by
  filter_upwards [h.clear_sat, h.clear_host, h.clear_lo, h.clear_hi] with i sat e lo hi
  exact ⟨sat, by rw [e]; exact lo, by rw [e]; exact hi⟩

theorem host_eq (z) : ∀ᶠ i in U, (s.slice z i).host = (s.clear i).host := by
  filter_upwards [h.host z, h.clear_host] with i e e'
  exact e.trans e'.symm

theorem aligned (z) :
    Endpt.Align (s.link z).g (s.interval z) s.shadow.g s.pale :=
  h.align z

theorem src_one : ∀ᶠ i in U,
    (s.link 1).src i = (W.place none).shift (c i) (s.slice 1 i).obj := by
  filter_upwards [h.src 1] with i e
  simpa only [Strong.id_c_ob, Slide.terms, rotated, ZSeq.one_apply, Z.R_one, one_mul] using e

theorem lineInput {t : ℝ} (hs : D.Semi (B 1) t) (hr : D.r (B 1) = 1) :
    LineInput Φ c (s.slice 1) s.clear s.shadow.b t where
  code := h.coded 1
  plain := h.plain
  host := h.host_eq 1
  src := by
    filter_upwards [h.clear_obj, h.shadow_nl.eq] with i e e'
    exact e'.trans e.symm
  near := (h.aligned 1).near
  boost := h.boosted
  semi := ⟨s.link 1, h.src_one, (h.tgt 1).symm ▸ hs, (h.tgt 1).symm ▸ hr⟩

end Displays

namespace Spool
variable {p : Spool L.toUltra} {t : ι → W.C.Slice} {x : L.BLink} {X : D.C.Ob}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}

theorem Runs.lifts (h : p.Runs s Φ c A B t x X) :
    p.Lifts Φ c A B X := ⟨_, _, _, h⟩

namespace Lifts
variable (h : p.Lifts Φ c A B X)
include h

theorem boost : Boost Φ c A B :=
  let ⟨_, _, _, w⟩ := h
  w.toDisplays.boost

theorem placed : Placed A B := h.boost.toPlaced

theorem bundle : D.Bundle X :=
  let ⟨_, _, x, w⟩ := h
  w.target ▸ x.bundle_tgt

theorem eta (hp : p.Valid Φ c S ρ P) :
    D.η.ob X = D.η.ob S * A.base := by
  obtain ⟨s,t,x,w⟩ := h
  rw [← w.target, x.eta_tgt, w.thread.align.eq, Sheet.Map.UPLink.tgt_mul,
    ← hp.eta_tgt, ← w.shadow_same.base]
  exact congrArg (_ * ·) s.shadow.b.eta_tgt.symm

end Lifts
end Spool
end OAI.NumberTheory.BSD.RADCOM.Renew
