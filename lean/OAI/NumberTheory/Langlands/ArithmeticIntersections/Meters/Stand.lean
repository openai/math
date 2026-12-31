module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Fire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SceneFilm

/-!
# Projection stands at a raw epoch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Patchwork Filter
open scoped Ac Classical Topology

variable {p : ℕ} [Fact p.Prime] {N D : Type}
variable {C : Ac.{0}} [Tensor C] {r : Epoch p N}

namespace Epoch

def fence (r : Epoch p N) (s : ℕ) : Finset (Book N) :=
  ({0, (reach s : Plane), -(reach s : Plane)} : Finset Plane).image r.ap.site

lemma fence_center (r : Epoch p N) (s : ℕ) : (0,0) ∈ r.fence s :=
  Finset.mem_image.mpr ⟨0, by simp, Apt.site_zero _⟩

lemma fence_records (r : Epoch p N) (s : ℕ) :
    (r.c s).D.records (r.fence s) id = r.guard s := by
  simp [fence, Scene.records_insert, Scene.records_singleton,
    guard, Apt.atTime, Apt.site, sup_assoc]

lemma fence_width (r : Epoch p N) (s : ℕ) :
    (r.c s).D.width (r.fence s) = 2 * reach s := by
  rw [fence, (r.c s).bookLaw.width_apt, Tensor.meanWidth_triple]
  rw [dist_zero_left, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul]
  simp [Complex.norm_real, abs_of_pos (reach_pos s)]
  ring

end Epoch

/-- Ingredients for a seam film (a stand per drawer frame and sample epoch). -/
structure Stand (L : LabelCat C (Shelf D)) (r : Epoch p N) where
  F : ∀ s, TFun C (r.c s).C

namespace Stand

variable {L : LabelCat C (Shelf D)} (w : Stand L r)

@[instance_reducible] def mount (s : ℕ) : Projection L s where
  D := (r.c s).C
  F := w.F s


@[instance_reducible] def film : Film L :=
  Film.ofScene scale w.mount (good := fun s => (r.c s).good) (N := fun _ => N)
    (fun s => (r.c s).D) r.fence

variable [Rows C] [L.Law]

omit [Rows C] [L.Law] in
lemma film_guard (s) : (w.film.tariff s).K.guard = r.guard s := r.fence_records s

structure Valid : Prop where
  tariff (s) : (r.c s).D.ForTariff (r.fence s)
  fits (s) : Film.Fits (w.mount s) (w.film.tariff s).K
  pair (A : Row C) (H : ℝ) : 0 < H → ∀ s,
    (r.c s).D.through H (aid (w.F s A.obj)) = ↑(H * Real.log A.dim)

theorem Valid.lawful {w : Stand L r} (t : Scene.TariffWorks) (h : w.Valid) :
    w.film.Lawful :=
  Film.lawful_ofScene _ _ _ _ t scale_pos (.of_forall h.tariff) (.of_forall h.fits)
    (by
      simp_rw [Epoch.fence_width, mul_div_assoc]
      simpa only [mul_zero] using! (reach_scale.mono_left haze_free).const_mul 2)
    (fun A _ hJ => .of_forall fun s => h.pair A _ (mul_pos (scale_pos s) hJ) s)

end Stand

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
