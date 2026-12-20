module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

namespace Place
variable {W : Coh} (v : W.Place)

/-- A generic arrow specializes to an arrow on reductions. -/
structure Specializes (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) (g : W.C.Arr) : Prop where
  nonneg : 0 ≤ h
  left : W.Bundle A
  right : W.Bundle B
  on : f :ₒ W.η.ob A ⟶ W.η.ob B
  on' : g :ₒ v.red h A ⟶ v.red h B
  graph : v.spec h (A ⊞ B) f.graph = g.graph

def Specializable (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : Prop :=
  ∃ g, v.Specializes h A B f g

open Classical in
/-- Canonical specialization if specializable, zero otherwise. -/
def shadow (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : W.C.Arr :=
  if s : ∃ g, v.Specializes h A B f g then s.choose
  else (v.red h A).zero (v.red h B)

/-- Arrow on window. -/
def winShadow (l u : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : W.C.Arr :=
  v.shiftArr u (v.shadow (u-l) A B f)

theorem shadow_on (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) :
    v.shadow h A B f :ₒ v.red h A ⟶ v.red h B := by
  unfold shadow
  split
  · rename_i s
    exact s.choose_spec.on'
  · exact ⟨rfl, rfl⟩

variable {v} {h : ℝ} {A B : W.C.Ob} {f : W.G.Arr}

theorem Specializes.specializable {g} (s : v.Specializes h A B f g) :
    v.Specializable h A B f :=
  ⟨g, s⟩

theorem Specializable.specializes (s : v.Specializable h A B f) :
    v.Specializes h A B f (v.shadow h A B f) := by
  unfold Specializable at s
  rw [shadow, dite_eq_left s]
  exact s.choose_spec

end Place

/-- A generic iso which specializes to isos on all indicated places. -/
structure SpecIso (W : Coh) {ι : Sort*} (vs : ι → W.Place)
    (A B : W.C.Ob) (f : W.G.Arr) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  on : f :ₒ W.η.ob A ⟶ W.η.ob B
  iso : f.Iso
  specializable (i : ι) {h} : 0 ≤ h → (vs i).Specializable h A B f
  shadow_iso (i : ι) {h} : 0 ≤ h → ((vs i).shadow h A B f).Iso

theorem SpecIso.specializes {W : Coh} {ι : Sort*} {vs : ι → W.Place} {A B f}
    (s : W.SpecIso vs A B f) (i : ι) {h} (hn : 0 ≤ h) :
    (vs i).Specializes h A B f ((vs i).shadow h A B f) :=
  (s.specializable i hn).specializes

end OAI.NumberTheory.BSD.RADCOM.Coh
