module

public import OAI.NumberTheory.EllipticRank.Geo.Aperture

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

abbrev Axes (p : ★(Stage)) := HFin (bands p)
abbrev Tests (p : ★(Stage)) := HFin (tests p)
abbrev Notes (p : ★(Stage)) := Fuels p ⟶ᵢ fixed ℤ

variable {p : ★(Stage)}

@[internal] def poseX (f : Steps p) : Points p ⟶ᵢ Axes p ⟶ᵢ fixed ℝ := ★(f.posX)
@[internal] def poseZ (f : Steps p) : Points p ⟶ᵢ Axes p ⟶ᵢ fixed ℝ := ★(f.posZ)
@[internal] def poseY (p : ★(Stage)) : Fuels p ⟶ᵢ Axes p ⟶ᵢ fixed ℝ := ★(posY)

@[internal] def mouth (f : Steps p) : Window p := ★(Seat f.input)
@[internal] def endZ (f : Steps p) : Window p := ★(Seat f.output)

/-- Solo recipe with given phases on a subset of labels. -/
@[internal] def note (f : Steps p) (s : Notes p) (u : IPred (Fuels p)) : Stories p :=
  ★((f.solo s).filter u)

namespace Console
variable {V : C.Obj} (a : Console p V)
variable (f : Steps p)

/-- Input palette subobject. -/
abbrev X := a.view (mouth f)

/-- Output palette subobject. -/
abbrev Z := a.view (endZ f)

theorem note_sz (s u) :
    (a.run (note f s u) f).image (a.X f) ≤ a.Z f := by
  apply a.play_sends; standardize
  exact ⟨Recipe.gate .., fun _ _ _ e _ => (f.solo_edge _ _ e).1.2⟩

/-- Run this solo recipe as an X-to-Z map. -/
def shift (s : Notes p) (u : IPred (Fuels p)) : (a.X f).obj ⟶ₕ (a.Z f).obj :=
  Hom.subMap _ _ _ (a.note_sz f s u)

@[simp] theorem shift_inc (s u) (x : (a.X f).obj.El ⊤) :
    (a.Z f).inc (a.shift f s u x) = a.run (note f s u) f ((a.X f).inc x) :=
  Hom.inc_subMap _ _ _ (a.note_sz f s u) x

variable [track : Track p G]
open scoped Track SAM.Clock

/-- SAM rig support requirement via missing-gate law. -/
theorem momentum (s : Notes p) (u : IPred (Fuels p)) (l r : IPred (Points p))
    (h : ∀ x, x ∈ l → ∀ y, y ∈ u → ∀ z,
      (∀ i, |poseX f x i - (poseZ f z i + poseY p y i)| ≤ ((meter p G).M : ℝˢ)⁻¹) → z ∈ r) :
    (a.shift f s u).image (a.zoom (mouth f) l) ≤ a.zoom (endZ f) r := by
  have e : (a.run (note f s u) f).image (a.view (aperture (mouth f) l)) ≤
      a.view (aperture (endZ f) r) := by
    have t := Track.tolerance (p:=p) (G:=G)
    apply a.play_missing
    standardize with h t
    exact ⟨Recipe.gate .., f.solo_missing _ _ _ _
      (fun _ hx _ hy _ k => h _ hx _ hy _ (fun i => (k i).trans t))⟩
  rw [Hom.image_le_iff,zoom,zoom]
  intro x hx
  rw [Hom.mem_preimage] at hx ⊢
  rw [a.shift_inc]
  exact Hom.map_mem e hx

/-- Sampling rig; shift family doesn't depend on translation test. -/
def rig : SAM.Rig (Axes p) (Tests p) (meter p G) (a.X f).obj (a.Z f).obj where
  A := Points p
  B := Fuels p
  C' := Points p
  x := poseX f
  y := poseY p
  z := poseZ f
  sx := a.screen _
  sz := a.screen _
  u := a.subBeat (mouth f) (by standardize; exact f.rotates_input)
  v := a.subBeat (endZ f) (by standardize; exact f.rotates_output)
  stable_x l := a.subBeat_stable _ _ l
  stable_z r := a.subBeat_stable _ _ r
  shift _ := a.shift f
  legal_shift := by unfold shift; legal
  lock _ s u n := by
    ext x; apply (a.Z f).inc_injective
    simp only [Hom.comp_apply,shift_inc,subBeat_inc]
    simpa using Hom.congr (a.run_lock (note f s u) f n) ((a.X f).inc x)
  plus _ s {u v w} h disj := by
    have e : a.run (note f s w) f = a.run (note f s u) f + a.run (note f s v) f := by
      apply a.run_add; standardize with h disj
      exact Recipe.plus _ _ h disj
    ext x; apply (a.Z f).inc_injective
    simp [e]
  phase _ s t u j h := by
    have e : a.run (note f t u) f = (a.wave j).comp (a.run (note f s u) f) := by
      apply a.phase; standardize with h
      exact f.solo_phase _ _ h
    ext x; apply (a.Z f).inc_injective
    simp [e]
  momentum _ := a.momentum f

end Console
end OAI.NumberTheory.EllipticRank.Geo
