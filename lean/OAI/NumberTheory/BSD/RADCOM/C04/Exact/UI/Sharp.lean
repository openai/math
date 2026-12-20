module

public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp

/-!
# Passing sharp isogenies
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.BLink.Arr
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W : ι → Coh} {V : Coh} {L : Ultra U W V}
  {a b c : L.BLink} {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}

theorem isogeny (h : a.Arr b f f')
    (e : ∀ᶠ i in U, (W i).Isogeny (a.src i) (b.src i) (f i)) :
    V.Isogeny a.tgt b.tgt f' :=
  ⟨a.bundle_tgt,b.bundle_tgt,h.on,h.eta.iso (e.mono fun _ k => k.generic)⟩

variable [L.BundleLaws]

theorem im_le (h : a.Arr b f f') (k : c.Arr b g g')
    (mono : ∀ᶠ i in U, (g i).Mono)
    (l : ∀ᶠ i in U, (f i).im ≤ (g i).im) :
    f'.im ≤ g'.im := by
  have r := a.arr_self c (f := fun i => (f i).into (g i)) (by
    filter_upwards [h.host,k.host] with i p q
    wt)
  rw [← (k.comp r).eq_of h (by
    filter_upwards [h.host,k.host,mono,l] with i p q m le
    exact Sheet.Arr.comp_into m (by wt) le)]
  exact Sheet.Arr.im_comp_le_im ..

variable [∀ i, (W i).Strict] [V.Strict]
  {v : ∀ i, (W i).Place} {w : V.Place}

theorem sharp (h : a.Arr b f f') (p : L.Lines v w) {lo hi : ℝ}
    (e : ∀ᶠ i in U, (v i).Sharp (a.src i) (b.src i) (f i) lo hi) :
    w.Sharp a.tgt b.tgt f' lo hi := by
  obtain ⟨_,s⟩ := e.exists
  exact {
    toIsogeny := h.isogeny (e.mono fun _ k => k.toIsogeny)
    nonneg := s.nonneg
    le := s.le
    lower := h.im_le (p.arr_incoming s.nonneg b)
      (e.mono fun _ k => Place.mono_incoming _ s.nonneg k.target)
      (e.mono fun _ k => k.lower)
    upper := (p.arr_incoming s.hi_nonneg b).im_le h
      (e.mono fun _ k => k.mono) (e.mono fun _ k => k.upper)
  }

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.BLink.Arr
