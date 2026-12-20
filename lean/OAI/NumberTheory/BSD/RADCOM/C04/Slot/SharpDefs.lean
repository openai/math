module

public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defs

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place

open Sheet

variable {W : Coh} (v : W.Place)

def LocalIso (f : W.C.Arr) : Prop :=
  ∀ d, 0 ≤ d → (v.redArr d f).Iso

def LocalEpi (f : W.C.Arr) : Prop :=
  ∀ d, 0 ≤ d → (v.redArr d f).Epi

/-- Sharp isogeny with depths `[lo, hi]`. We use the shift-inclusion
characterization of the depth bounds. -/
structure Sharp (A B : W.C.Ob) (f : W.C.Arr) (lo hi : ℝ) : Prop extends
    W.Isogeny A B f where
  nonneg : 0 ≤ lo
  le : lo ≤ hi
  lower : f.im ≤ v.power lo B
  upper : v.power hi B ≤ f.im

theorem Sharp.hi_nonneg {v : W.Place} {A B f lo hi} (h : v.Sharp A B f lo hi) :
    0 ≤ hi :=
  h.nonneg.trans h.le

/-- Sharp with some finite depths. -/
def IsSharp (A B : W.C.Ob) (f : W.C.Arr) : Prop :=
  ∃ lo hi, v.Sharp A B f lo hi

theorem Sharp.isSharp {v : W.Place} {A B f lo hi} (h : v.Sharp A B f lo hi) :
    v.IsSharp A B f :=
  ⟨_,_,h⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
