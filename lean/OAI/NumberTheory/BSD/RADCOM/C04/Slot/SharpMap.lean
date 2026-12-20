module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places

/-!
# Preservation and reflection of sharp properties
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Map.Places

open Sheet

variable {W V : Coh} [W.Strict] [V.Strict] {v : W.Place} {w : V.Place}
  {F : W.Map V} (p : F.Places v w)
  {A B : W.C.Ob} {f : W.C.Arr} {lo hi : ℝ}

include p

theorem localIso_iff (f) : w.LocalIso (F.c.arr f) ↔ v.LocalIso f := by
  simp only [Place.LocalIso, ← p.redArr, F.c.iso_arr_iffT]

theorem localEpi_iff (f) : w.LocalEpi (F.c.arr f) ↔ v.LocalEpi f := by
  simp only [Place.LocalEpi, ← p.redArr, F.c.epi_arr_iffT]

theorem sharp_iff (on : f :ₒ A ⟶ B) :
    w.Sharp (F.c.ob A) (F.c.ob B) (F.c.arr f) lo hi ↔ v.Sharp A B f lo hi := by
  have L : (F.c.arr f).im ≤ w.power lo (F.c.ob B) ↔ f.im ≤ v.power lo B := by
    rwₒ [← p.power, ← F.c.cut_imT, F.c.cut_le_cutT (X := B)]
  have U : w.power hi (F.c.ob B) ≤ (F.c.arr f).im ↔ v.power hi B ≤ f.im := by
    rwₒ [← p.power, ← F.c.cut_imT, F.c.cut_le_cutT (X := B)]
  constructor <;> intro h
  · refine ⟨⟨F.bundle_iff.mp h.source, F.bundle_iff.mp h.target, on, ?_⟩,
      h.nonneg, h.le, L.mp h.lower, U.mp h.upper⟩
    rw [← F.g.iso_arr_iffT, ← F.eta_arr]
    exact h.generic
  · exact ⟨h.toIsogeny.map F, h.nonneg, h.le, L.mpr h.lower, U.mpr h.upper⟩

theorem isSharp_iff (on : f :ₒ A ⟶ B) :
    w.IsSharp (F.c.ob A) (F.c.ob B) (F.c.arr f) ↔ v.IsSharp A B f := by
  simp only [Place.IsSharp, p.sharp_iff on]

theorem sharp (h : v.Sharp A B f lo hi) :
    w.Sharp (F.c.ob A) (F.c.ob B) (F.c.arr f) lo hi :=
  (p.sharp_iff h.on).mpr h

theorem isSharp (h : v.IsSharp A B f) :
    w.IsSharp (F.c.ob A) (F.c.ob B) (F.c.arr f) :=
  (p.isSharp_iff h.isogeny.on).mpr h

end OAI.NumberTheory.BSD.RADCOM.Coh.Map.Places
