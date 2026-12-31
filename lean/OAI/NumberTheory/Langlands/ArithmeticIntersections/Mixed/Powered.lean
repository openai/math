module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Atlas
public import OAI.NumberTheory.Langlands.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Powered stage identification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

namespace Hub

variable {R : Arith} {K : Set GField} {x y : Hub R}

/-- Isomorphism at the slot level, *not* requiring index correspondence. -/
structure SlotIso (x y : Hub R) (K : Set GField) where
  iso : IsoA x.X.obj y.X.obj
  push {F} : F ∈ K → ∀ f, (x.X.map y.X iso.hom).push (x.slot F f) = y.slot F f

def SlotIso.zoom (e : x.SlotIso y K) (c) (Z : R.Bundle) :
    SlotIso (x.zoom c Z) (y.zoom c Z) K where
  iso := (tLeft Z.obj).iso e.iso
  push {F} hF f := by
    let g := (Glass.zoom c).read f
    change ((Z.tensor x.X).map (Z.tensor y.X) (aid _ ⊗ₐ e.iso.hom)).push
      ((tLeft Z.gen).sub (x.slot F g)) = (tLeft Z.gen).sub (y.slot F g)
    rw [Bundle.map_tensor, Bundle.map_aid, ← e.push hF]
    exact ((R.exact_leftG _).sub_push ..).symm

theorem SlotIso.atlas (e : x.SlotIso y K) (I : Ribbon R.B) (c) :
    Nonempty (SlotIso (x.atlas I c) (y.atlas I c) K) :=
  ⟨e.zoom _ _⟩

theorem dilate_zero (x : Hub R) : x.dilate 0 = x := by
  have h (F : GField) (f : Profile F.G) : (Glass.zoom 0).read f = f := by
    ext ⟨x,g⟩
    obtain ⟨x,rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [Glass.read_apply, Glass.shift_zoom]
    simp [Glass.zoom]
  have e : (fun i => x.L (zoomFactor 0 • i)) = x.L := by simp [zoomFactor]
  have f : (fun F f => x.slot F ((Glass.zoom 0).read f)) = x.slot := by simp [h]
  rw [dilate, e, f]

theorem amp_at (s : Spindle R) (Z : R.Bundle) (w : ℝ) :
    (s.zoom 0 Z).hub w = (s.hub w).amp Z := by
  change ((s.hub (zoomFactor 0 * w)).dilate 0).amp Z = _
  simp [zoomFactor, dilate_zero]

end Hub

/-- To realize an entire atlas built from one powered-stage hub, use this
identification and `SlotIso.atlas` at each width. Choosing stage tapes on
the spindle side will allow application of blade and literal results for
each atlas width, using `Hub.atlas_eq` and zooming the spindle twice.
-/
class PoweredAPI : Prop where
  identify {B : Base} [B.Valid] {K : GField} {x : Hub B.R} {s : Spindle B.R} {w : ℝ} :
    0 < w → x.Works B.pal (.Iic K) 1 w → s.Valid B.pal Set.univ 1 →
    ∃ Y Z : B.R.Bundle, Y.Neutral ∧ Y.rank = 1 ∧ Z.Neutral ∧ Z.rank = 1 ∧
      Nonempty (Hub.SlotIso (x.amp Y) ((s.zoom 0 Z).hub w) (.Iic K))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
