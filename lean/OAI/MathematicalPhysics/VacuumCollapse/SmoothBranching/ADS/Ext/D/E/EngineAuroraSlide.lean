module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShowtime

/-!
# Comparing theme in pocket coordinates with tel at a window point

When carrying a seat with fixed pen offset and time, these phases
agree up to a constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false

public section

open ZoomCalc T.Glide Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book}

namespace Place.Atlas

theorem bell_axis (a : Atlas b) (c y q q') :
    a.bell c y q 0 = a.bell c y q' 0 ∧ a.bell c y q 1 = a.bell c y q' 1 := by
  simp only [bell, Finset.sum_apply]
  constructor
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [graver, Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [graver, Pi.smul_apply, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]

theorem Bells.tel_sub_slide {a : Atlas b} (hb : a.Bells) (c y t z q q') :
    a.tel c y (slide t z q) - a.tel c y q =
    a.tel c y (slide t z q') - a.tel c y q' := by
  have h := a.bell_axis c y q q'
  rw [hb.slide_tel, hb.slide_tel, h.1, h.2]
  exact (show ∀ a b c d : K, a+b+c-a = d+b+c-d from by intros; abel) _ _ _ _

end Place.Atlas

namespace Engine.Aurora.Jar

variable {j : Jar b}

theorem Seated.theme_sub {q q' d d' c job y}
    (h : j.Seated c d q)
    (hb : j.a.Bells) (ht : j.a.Ticket c job y)
    (hp : j.pen c job d' q' - q' = j.pen c job d q - q)
    (hw : j.time c job d' q' = j.time c job d q) :
    j.a.theme c y (j.beat d') (j.booth c d' q') - j.a.tel c y q' =
      j.a.theme c y (j.beat d) (j.booth c d q) - j.a.tel c y q := by
  obtain ⟨t, z, hq⟩ := h.pen_slide job
  have hq' : j.pen c job d' q' = slide t z q' := by
    rw [sub_eq_iff_eq_add.mp hp, hq, slide, slide]
    abel
  rw [ht.listen, ht.listen]
  change j.a.tel c y (j.pen c job d' q') + j.time c job d' q' * _ - _ =
    j.a.tel c y (j.pen c job d q) + j.time c job d q * _ - _
  rw [hq', hq, hw, sub_eq_iff_eq_add.mp (hb.tel_sub_slide c y t z q' q)]
  exact (show ∀ a b c d : K, a-b+c+d-c = a+d-b from by intros; abel) _ _ _ _

end Engine.Aurora.Jar

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
