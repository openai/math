module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.WashTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Sash.BandanaFire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.Wave.AirCut

/-!
# Loom: clipped waves
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes}

namespace Sash

open Air PF.Charts

variable {X : Type} [Finite X] {r : Air.Range}

lemma snug (w : Wave r) : ∀ᶠ s in atTop, Snug s (fun q => w.cut q.re) := by
  obtain ⟨K,hK⟩ := w.cut_lip
  filter_upwards [reach_top.eventually (eventually_ge_atTop (K : ℝ))] with s hs
  refine ⟨w.cut_depth, (w.cut_low (by simp; linarith [r.pos])).le, fun q q' => ?_⟩
  rw [add_comm, ← sub_le_iff_le_add]
  refine (le_abs_self _).trans (?_ : |w.cut q.re - w.cut q'.re| ≤ _)
  simpa only [Real.dist_eq] using
    (hK.dist_le_mul q.re q'.re).trans (mul_le_mul_of_nonneg_right hs dist_nonneg)

variable (c p X) in
structure Dye where
  y (s) : c.space p s → Measurements.Reading p (Option X)
  ok (s : ℕ) (u : c.space p s) : (y s u).Valid
  lc (s : ℕ) (u : c.space p s) : ∀ᶠ v in 𝓝 u, y s v = y s u

namespace Dye
variable (d : Dye c p X)

abbrev read (s) (u : c.space p s) : Measurements.Reading p X := (d.y s u).pull some

lemma valid (s u) : (d.read s u).Valid := (d.ok ..).pull _

variable [VerticalSystem] (w : Wave r)

@[implicit_reducible] def strand : Sash c p (fun _ => X) :=
  fun s => eyelet (d.y s) (fun q => w.cut q.re)


lemma strand_raw (s u) : (strand d w s).raw u =
    ((cell c s u).c s).test c.ap 0 (d.read s u) (fun q => w.cut q.re) := rfl

lemma strand_tight [TestAPI] :
    ∀ᶠ s in atTop, (strand d w s).Tight (c.ceiling s) :=
  (snug w).mono fun _ h => eyelet_tight _ _ (d.ok _) h

lemma strand_wash [TestNet] (s) : (strand d w s).Wash :=
  wash_eyelet (d.ok _) (d.lc _) w.cut_depth

end Dye
end Sash
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
