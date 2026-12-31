module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GridGlow

/-!
# Single-letter kernel interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Story Epoch Drawer

class ReadingGlow [VerticalSystem] : Prop where
  reading {rawFog : UFrame ℕ} [RawFree rawFog] (l : Listener) (x : Reading) (c : Crest) :
    l.r.Glow (fun _ => 1) (l.r.physical l.e x c.σ) (x.mass c) (x.long c) (vol x.lab)
  cube {rawFog : UFrame ℕ} [RawFree rawFog] (l : Listener) (x : Cube) {E} (h : x.Valid E) (hp : l.p ∈ E) :
    l.r.Glow (fun _ => 1) (l.r.cube l.e x)
      (x.q * x.width) (x.q * x.width) (vol x.lab)

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable [VerticalSystem] [TestAPI] [ReadingGlow]

theorem drawn_phys (l : Listener) (x : Reading) (c : Crest) (J) :
    l.r.Drawn J x.lab (fun d m t => l.r.physical l.e x c.σ (reds m d) (reds t d))
      (x.mass c) (x.long c) where
  zero d m := by
    rw [show reds 0 d = 0 by simp [reds]]
    exact Epoch.physical_zero ..
  glow d := (ReadingGlow.reading l x c).scaled (red_pos d).le

theorem drawn_cube (l : Listener) (x : Cube) {E} (h : x.Valid E) (hp : l.p ∈ E) (J) :
    l.r.Drawn J x.lab (fun d m t => l.r.tone l.e x m t d) (x.q*x.width) (x.q*x.width) where
  zero := fun d m => Epoch.tone_zero ..
  glow d := by
    have H := ReadingGlow.cube l _ (h.dil (positive d)) hp
    rw [show (x.dil (width d)).width = x.width by
      rw [Cube.width,Cube.dil]; simp only
      rw [mul_div_mul_left _ _ (positive d).ne']; rfl] at H
    exact H.scaled (red_pos d).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
