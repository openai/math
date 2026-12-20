module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Interval

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : ShaFiniteness.Stage} {X Y : C.Obj}

/-- A pair of nested cuts in `X`, representing the interval `[lo,hi]`. -/
@[ext]
structure Span (X : C.Obj) where
  lo : X.Cut
  hi : X.Cut
  le : lo ≤ hi

namespace Span

abbrev obj (s : Span X) : C.Obj :=
  s.lo.interval s.hi

@[simps]
def map (s : Span X) (f : X ⟶ₒ Y) : Span Y where
  lo := f.map s.lo
  hi := f.map s.hi
  le := f.map_mono s.le

@[simps]
def all (X : C.Obj) : Span X where
  lo := ⊥
  hi := ⊤
  le := bot_le

/-- Box two intervals in-place, meaningful for cylinder inputs. -/
@[simps]
def pair (s t : Span X) : Span X where
  hi := s.hi ⊓ t.hi
  lo := s.hi ⊓ t.hi ⊓ (s.lo ⊔ t.lo)
  le := inf_le_left

variable [C.Full] {ι : Type*}

/-- Box intervals in-place, meaningful for independent cylinder inputs. -/
@[simps]
def box (s : ι → Span X) : Span X where
  hi := ⨅ i, (s i).hi
  lo := (⨅ i, (s i).hi) ⊓ (⨆ i, (s i).lo)
  le := inf_le_left

/-- Sum of intervals in-place. -/
@[simps]
def sum (s : ι → Span X) : Span X where
  hi := ⨆ i, (s i).hi
  lo := ⨆ i, (s i).lo
  le := iSup_mono fun i => (s i).le

end Span
end OAI.NumberTheory.BSD.C10
