module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Etch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GridGlow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Beam.BeamCurve

/-!
# Glow
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Filter MeasureTheory Real Epoch Cuts
open scoped Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {X D : Type} [Finite X] [Finite D]

namespace Beam

private theorem ramp (k : Crest) :
    ∀ᶠ s in atTop, (k.σ s).val ≤ steep s := by
  cases k with
  | sharp => exact .of_forall fun _ => le_rfl
  | tent u => exact steep_top.eventually (eventually_ge_atTop u.val)

variable (b : Beam p X D)
variable {N : Type} [Nontrivial N] [VerticalSystem] (r : Epoch p N)

def sound (m h : ℝ) : r.Clip (fun _ => X) :=
  fun s => putRead (r.c s) r.ap (b.read s) (b.t.crest.σ s) b.t.a b.t.b 0 m h

variable [TestAPI]

omit [Finite D] in
lemma zero (m) : b.sound r m 0 = r.heat m :=
  funext fun _ => putRead_zero _ _ (b.ok _) ..

omit [TestAPI] in
lemma sound_eq (m h) : b.sound r m h = b.clip r (mode m h) :=
  funext fun _ => (b.clip_mode ..).symm

variable {m h m' h' : ℝ}

omit [Finite D] in
lemma mosaic (hm : 0 ≤ m) (hh : 0 ≤ h) :
    ∀ᶠ s in atTop, Patchwork.Mosaic (r.guard s) (b.sound r m h s) := by
  filter_upwards [ramp b.t.crest, steep_reach m h,reach_top.eventually (eventually_ge_atTop m)]
    with s hs k km
  refine (r.mosaic_heat s hm km).sup (r.mosaic_test s (b.ok _) (isDepth_peak _ _ _ _ _) ?_ ?_)
  · simp [peak,tent_of_nonpos _ _ _ le_rfl]
  intro q v
  have i := (abs_le.mp (tent_lip_of _ b.t.a b.t.b q.re v.re (steep_ge _) hs)).2

  have j : q.re⁺ - v.re⁺ ≤ |q.re-v.re| := by
    change max _ _ - max _ _ ≤ _
    grind [abs_nonneg, le_abs_self]
  unfold peak
  linarith only [mul_le_mul_of_nonneg_left i hh,mul_le_mul_of_nonneg_left j hm,
    mul_le_mul_of_nonneg_right k (abs_nonneg (q.re-v.re))]

variable [Pricing] [Nonempty X]

lemma law (hm : 0 ≤ m) (hh : 0 ≤ h) (hm' : 0 ≤ m') (hh' : 0 ≤ h') :
    r.Curve (fun _ => 1) (b.sound r m h) (b.sound r m' h')
      (warmth (b.weight * b.t.moment 2) (b.weight * b.t.moment 1) (log (Nat.card X))
        (m-m') (h-h')) := by
  rw [sound_eq,sound_eq]
  simpa [energy,mode] using b.curve r (ok_mode hm hh) (ok_mode hm' hh')

lemma glow : r.Glow (fun _ => 1) (b.sound r)
    (b.weight * b.t.moment 2) (b.weight * b.t.moment 1) (log (Nat.card X)) where
  law := b.law r
  tame hm hh :=
    { mosaic := (b.mosaic r hm hh).filter_mono haze_free
      self := by simpa [warmth] using b.law r hm hh hm hh
      origin := by
        rw [blank_eq,← b.zero r]
        exact ⟨_,b.law r le_rfl le_rfl hm hh,
          by convert b.law r hm hh le_rfl le_rfl using 1; unfold warmth; ring⟩ }

end Beam
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
