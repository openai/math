module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.RampPrism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Ordinary specialization of a layer ramp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace LayerRamp.Good

open Arith Set
variable {R : Arith} [Full R] [HaveCanSpec] {X : R.Bundle}
  {u : LayerRamp X} (hu : u.Good) (v : R.Place) {t : ℝ}

include hu

private theorem both (ht : 0 ≤ t) :
    (v.canSpec.prism X).Sends (u.score.scale t) (u.lat v t) ∧
    IsLUB (u.strips v t) (u.lat v t) := by
  let z := (v.canSpec.prism X).send (u.score.scale t)
  have h : (v.canSpec.prism X).Sends (u.score.scale t) z :=
    (v.canSpec.prism X).sends_bounded (u.scale_range ht).bounded
  have hz : IsLUB (u.strips v t) z := by
    unfold strips
    convert hu.steps ht h using 1
    apply image_congr
    intro s hs
    exact (v.canSpec.strip_prism X (mul_nonneg hs.1.le ht) _).symm
  have hh : ∃ x, IsLUB (u.strips v t) (v.grow 0 t X x) := by
    have hz' : z ∈ Icc (v.scalarLat X (min 0 t)) (v.scalarLat X t) := by
      rw [Place.Lat.scalarLat_eq, Place.Lat.scalarLat_eq, min_eq_left ht]
      exact h.bounds (u.scale_range ht)
    obtain ⟨x,hx⟩ := (v.growEquiv 0 t X).surjective ⟨z,hz'⟩
    have ex : v.grow 0 t X x = z := congrArg Subtype.val hx
    exact ⟨x,ex.symm ▸ hz⟩
  have hh' : IsLUB (u.strips v t) (u.lat v t) := by
    rw [lat, win, dite_eq_left hh]
    exact hh.choose_spec
  exact ⟨(hz.unique hh') ▸ h,hh'⟩

theorem sends (ht : 0 ≤ t) : (v.canSpec.prism X).Sends (u.score.scale t) (u.lat v t) :=
  (hu.both v ht).1

theorem lub (ht : 0 ≤ t) : IsLUB (u.strips v t) (u.lat v t) :=
  (hu.both v ht).2

theorem lat_le_iff (ht : 0 ≤ t) {z : v.Lat X} :
    u.lat v t ≤ z ↔ ∀ s ∈ Ioc (0:ℝ) 1, v.canSpec.strip 0 (s*t) X (u.level s) ≤ z := by
  constructor
  · intro he s hs
    exact ((hu.lub v ht).1 ⟨s,hs,rfl⟩).trans he
  · intro h
    exact (hu.lub v ht).2 (by rintro _ ⟨s,hs,rfl⟩; exact h s hs)

end LayerRamp.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
