module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fireworks

/-!
# Actions on tags

Additive actions used in slowness scans, acting compatibly on
E code and launch stem. For compatibility also on the G label,
see the extra speaking criterion in `Fanfare`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {a : Atlas b} {m : Menu}

/-! ## Probe shears -/

theorem Shear.slide_injective [Wire] (q : Shear m) (t : K) :
    Function.Injective (q.slide t) := by
  refine Function.LeftInverse.injective (g := q.slide (-t)) ?_
  intro l
  rw [← q.slide_add, neg_add_cancel, q.slide_zero]

namespace Engine.Aurora

namespace Stem

variable [Wire] (k : Stem a) (q : Shear b.page)

theorem shift_zero : k.shift q 0 = k := by
  rw [shift, q.bump_zero, Pi.zero_apply, Shear.knotShift.ray_zero]

theorem shift_add (t u : K) :
    k.shift q (t + u) = (k.shift q u).shift q t := by
  rw [shift, q.bump_add, Pi.add_apply, Shear.knotShift.ray_add]
  rfl

theorem shift_injective (t : K) :
    Function.Injective (fun k : Stem a => k.shift q t) := by
  refine Function.LeftInverse.injective (g := fun k => k.shift q (-t)) ?_
  intro k
  dsimp only
  rw [← shift_add, neg_add_cancel, shift_zero]

theorem shift_code (t : K) :
    (k.shift q t).code = Code.shift 0 .knot (q.bump t) k.code := by
  rw [code, code, Shear.knotShift.through, page, page, Shear.knotShift.put]
  rfl

end Stem

/-! ## Varying a wage tag -/

namespace Fuse

section
variable (f : Fuse m)

theorem bump_zero : f.bump 0 = 0 := by
  funext job tag
  simp [bump]

theorem bump_add (t u : K) : f.bump (t + u) = f.bump t + f.bump u := by
  funext job tag
  simp only [bump, Pi.add_apply]
  split
  · rfl
  · rw [zero_add]

theorem int_bump {t : K} (ht : IntK t) (job : Job m) (tag : Tag) :
    IntK (f.bump t job tag) := by
  rw [bump]
  split
  · exact ht
  · exact .zero

variable [Wire]

theorem wiring : Wiring.Shift f.date .head :=
  Wire.law.shift _ (.inl rfl)

theorem shift_zero (l) : f.shift 0 l = l := by
  rw [shift, f.bump_zero, f.wiring.code_zero]

theorem shift_add (t u : K) (l) :
    f.shift (t + u) l = f.shift t (f.shift u l) := by
  rw [shift, f.bump_add, f.wiring.code_add]
  rfl

theorem shift_injective (t : K) : Function.Injective (f.shift t) := by
  refine Function.LeftInverse.injective (g := f.shift (-t)) ?_
  intro l
  rw [← f.shift_add, neg_add_cancel, f.shift_zero]

theorem int_shift {t : K} (ht : IntK t) {l} (hl : CartInt l) :
    CartInt (f.shift t l) := by
  have he : CartInt l.1 := fun i => hl (.inl i)
  rintro (i|i)
  · exact Wire.law.int_shift _ _ (f.int_bump ht) he i
  · exact hl (.inr i)

end

variable [Wire] (f : Fuse b.page)

theorem stem_zero (k : Stem a) : f.stem 0 k = k := by
  rw [stem, f.bump_zero, Pi.zero_apply, f.wiring.ray_zero]

theorem stem_add (t u : K) (k : Stem a) :
    f.stem (t + u) k = f.stem t (f.stem u k) := by
  rw [stem, f.bump_add, Pi.add_apply, f.wiring.ray_add]
  rfl

theorem stem_injective (t : K) :
    Function.Injective (f.stem (a := a) t) := by
  refine Function.LeftInverse.injective (g := f.stem (-t)) ?_
  intro k
  rw [← stem_add, neg_add_cancel, stem_zero]

theorem stem_code (t : K) (k : Stem a) :
    (f.stem t k).code = Code.shift f.date .head (f.bump t) k.code := by
  rw [Stem.code, Stem.code, f.wiring.through, Stem.page, Stem.page, f.wiring.put]
  rfl

end Fuse

end Engine.Aurora

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
