module

public import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.Ramp.Ramp
public import OAI.NumberTheory.Langlands.CAT0Defs
import Mathlib.Tactic.Ring

/-!
# Two-point apartment API

The apartment from `x` to `y` is modeled by ramps with base law `displacement x y`.
It sends the zero and identity ramps to `x` and `y` respectively. It respects
lattice operations and shifts and transports rank differences and hence all
displacement laws. Interpolation in the apartment is coordinatewise.

For use assume either

* `[BT.AptAPI.{u}] [RankCC X]`,
* `[BT.Flat X]` (inferred from the above), or
* import `OAI.NumberTheory.Langlands.BT.CAT` (which installs `BT.AptAPI`) and assume `[RankCC X]`.

The assumptions can be discharged for complete BT metric spaces with
`haveI := BTMetric.rankCC X`. To use CAT lemmas set `haveI := BT.cat X`.
-/

@[expose] public section

open MeasureTheory
namespace OAI.NumberTheory.Langlands.BT

universe u
variable {X : Type*} [Lattice X] [Ranked X] [BT X]

/-- Point of the two-point apartment. -/
noncomputable def apt (x y : X) (f : Ramp) : X :=
  letI : Nonempty X := ⟨x⟩
  Classical.epsilon (IsLUB (Set.range fun s => shift x (f s) ⊓ shift y (f s - s)))

variable (X) in
class Charted : Prop where
  apt_zero (x y : X) : apt x y 0 = x
  apt_id (x y : X) : apt x y .id = y
  apt_add (x y : X) (f : Ramp) (t : ℝ) : apt x y (f.add t) = shift (apt x y f) t
  apt_sup (x y : X) (f g : Ramp) : apt x y (f ⊔ g) = apt x y f ⊔ apt x y g
  apt_inf (x y : X) (f g : Ramp) : apt x y (f ⊓ g) = apt x y f ⊓ apt x y g
  rk_apt (x y : X) (f : Ramp) : rk (apt x y f) = rk x + ∫ t, f t ∂(displacement x y)
  displacement_apt (x y : X) (f g : Ramp) :
    displacement (apt x y f) (apt x y g) = (displacement x y).map (fun t => g t - f t)
  isLUB_apt (x y : X) (f : Ramp) :
    IsLUB (Set.range fun s => shift x (f s) ⊓ shift y (f s - s)) (apt x y f)
  isGLB_apt (x y : X) (f : Ramp) :
    IsGLB (Set.range fun s => shift x (f s) ⊔ shift y (f s - s)) (apt x y f)

variable (X) in
class Flat : Prop extends Charted X where
  cat [MetricSpace X] [BTMetric X] : CAT0 X
  apt_mix [MetricSpace X] [BTMetric X] (x y : X) (f g : Ramp) (t : ℝ) :
    apt x y (f.mix g t) = interp (apt x y f) (apt x y g) t

export Charted (apt_zero apt_id apt_add apt_sup apt_inf rk_apt displacement_apt
  isLUB_apt isGLB_apt)
export Flat (apt_mix)
attribute [simp] apt_zero apt_id

class AptAPI : Prop where
  flat (X : Type u) [Lattice X] [Ranked X] [BT X] [RankCC X] : Flat X

attribute [instance] AptAPI.flat

section charted
variable [Charted X]

theorem monotone_apt (x y : X) : Monotone (apt x y) := fun _ _ h =>
  sup_eq_right.mp (by rw [← apt_sup, sup_eq_right.mpr h])

theorem apt_mono {x x' y y' : X} (hx : x ≤ x') (hy : y ≤ y') (f : Ramp) :
    apt x y f ≤ apt x' y' f := by
  apply (isLUB_apt ..).2
  rintro _ ⟨s, rfl⟩
  exact (inf_le_inf (shift_mono_left _ hx) (shift_mono_left _ hy)).trans
    ((isLUB_apt ..).1 (Set.mem_range_self s))

theorem apt_const (x y : X) (a : ℝ) : apt x y (.const a) = shift x a := by
  rw [show Ramp.const a = (0 : Ramp).add a by ext; simp, apt_add, apt_zero]

end charted

section flat
variable [Flat X] [MetricSpace X] [BTMetric X]

variable (X) in
theorem cat : CAT0 X := Flat.cat

theorem interp_eq_apt (x y : X) (t : ℝ) :
    interp x y t = apt x y ((0 : Ramp).mix .id t) := by
  rw [apt_mix, apt_zero, apt_id]

theorem interp_mono {x x' y y' : X} (hx : x ≤ x') (hy : y ≤ y') (t : ℝ) :
    interp x y t ≤ interp x' y' t := by
  rw [interp_eq_apt, interp_eq_apt]
  exact apt_mono hx hy _

variable (x y : X) {t : ℝ}

theorem rk_interp (ht : 0 ≤ t) (ht' : t ≤ 1) :
    rk (interp x y t) = (1 - t) * rk x + t * rk y := by
  have hr := rk_apt x y .id
  simp only [apt_id, Ramp.id_apply] at hr
  rw [interp_eq_apt, rk_apt, hr]
  simp only [Ramp.mix_apply _ _ ht ht', Ramp.zero_apply, Ramp.id_apply, mul_zero, zero_add]
  rw [integral_const_mul t (fun z => z)]
  ring

theorem interp_shift_shift (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : ℝ) :
    interp (shift x a) (shift y b) t = shift (interp x y t) ((1 - t) * a + t * b) := by
  conv_lhs =>
    rw [← apt_const x y, show shift y b = apt x y (.add .id b) by rw [apt_add, apt_id],
      ← apt_mix]
  rw [interp_eq_apt, ← apt_add]
  congr 1
  ext
  simp only [Ramp.mix_apply _ _ ht ht', Ramp.const_apply, Ramp.add_apply, Ramp.id_apply,
    Ramp.zero_apply]
  ring

theorem isLUB_interp (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsLUB (Set.range fun s => shift x (t * s) ⊓ shift y (t * s - s)) (interp x y t) := by
  rw [interp_eq_apt]
  simpa [Ramp.mix_apply _ _ ht ht'] using isLUB_apt x y (.mix 0 .id t)

theorem isGLB_interp (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsGLB (Set.range fun s => shift x (t * s) ⊔ shift y (t * s - s)) (interp x y t) := by
  rw [interp_eq_apt]
  simpa [Ramp.mix_apply _ _ ht ht'] using isGLB_apt x y (.mix 0 .id t)

end flat

end OAI.NumberTheory.Langlands.BT
