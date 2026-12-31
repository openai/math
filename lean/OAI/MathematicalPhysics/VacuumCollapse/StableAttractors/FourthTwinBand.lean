module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.FourthTameDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot

-- internal

/-!
# Wave operators on weighted Bands

Applying `Wave.Coeff.acc`, `Twin.single` or `Twin.act`:

* `View.Low` (through a fixed number of derivatives)
* `View.Band` (further derivatives at capped cost)
* thus `View.Cap`, `View.Null`
* `Scale.Tame` (all derivatives, signed cap; also actual smoothness).

In View estimates, the reference weight stays on the field; coefficients are
measured `bare`. For `Low`, just use two derivatives of the field; for `Band`,
either use two free derivatives (`acc'` etc.) or charge them. When combining
`acc` with a second time derivative we can no longer take advantage of small
coefficients: the coefficients' price `c` gets replaced by `max c 0`.

Each setting gets the corresponding tuple operations too
(`row`, `twinJoin`, `diag`, `off`).

`Low.acc`, `Band.acc'` and `Tame.acc` are parallel: expand in slots and
use the respective bilinear rules and pricing. (For instance, just using
`Low.acc` on successive truncations of the bands would pay the derivative loss
twice! We need `Band` multiplication.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fourth Fourth.Twin Wave

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Scale} {d : View K (X 4)} {n : ℕ} {x b c : ℝ}
    {A : ℋ (LinearEq ι)} {P : ℋ (Twin ι)} {f g : ℋ (X 4 → ι → E)} {u : ℋ (Twin.Field ι E)}

namespace View

namespace Low

theorem row (hu : d.Low n b u) (a : Bool) : d.Low n b (row a u) := /-impl-/ by
  unfold Twin.row
  exact Low.pi fun i => hu.eval (a, i)

theorem diag (hP : d.Low n b P) : d.Low n b P.diag := /-impl-/ hP.fst

theorem off (hP : d.Low n b P) : d.Low n b P.off := /-impl-/ hP.snd

theorem twinJoin (hf : d.Low n b f) (hg : d.Low n b g) :
    d.Low n b (join f g) := /-impl-/ by
  unfold join
  apply Low.pi
  rintro ⟨_ | _, i⟩
  · exact hf.eval i
  · exact hg.eval i

theorem acc (hf : d.Low (n + 2) b f) (hA : d.bare.Low n c A) :
    d.Low n (b + c) (fun y => (A y).acc f y) := /-impl-/ by
  rw [add_comm b]
  simp only [Coeff.acc_slots]
  refine Low.sum _ fun s _ => ?_
  exact hA.bilin (.pds s.part (hf.lower (Nat.add_le_add_left s.length_part _))) s.form .left

theorem single (hf : d.Low (n + 2) b f) (hA : d.bare.Low n c A) :
    d.Low n (b + max c 0) (single A f) := /-impl-/ by
  have ha := hf.acc (hA.grow (le_max_left c 0))
  exact ((Low.pds [0, 0] hf).grow (le_add_of_nonneg_right (le_max_right c 0))).sub ha

theorem act (hu : d.Low (n + 2) b u) (hP : d.bare.Low n c P) :
    d.Low n (b + max c 0) (P.act u) := /-impl-/ by
  have l := hu.row false
  exact (l.single hP.diag).twinJoin <|
    ((hu.row true).single hP.diag).sub (l.acc (hP.off.grow (le_max_left c 0)))

end Low

namespace Band

theorem row (hu : d.Band n x b u) (a : Bool) : d.Band n x b (row a u) := /-impl-/
  fun m => (hu m).row a

theorem diag (hP : d.Band n x b P) : d.Band n x b P.diag := /-impl-/
  fun m => (hP m).diag

theorem off (hP : d.Band n x b P) : d.Band n x b P.off := /-impl-/
  fun m => (hP m).off

theorem twinJoin (hf : d.Band n x b f) (hg : d.Band n x b g) :
    d.Band n x b (join f g) := /-impl-/
  fun m => (hf m).twinJoin (hg m)

theorem acc' (hf : d.Band (n + 2) x b f) (hA : d.bare.Band n x c A) :
    d.Band n x (b + c) (fun y => (A y).acc f y) := /-impl-/ by
  rw [add_comm b]
  simp only [Coeff.acc_slots]
  refine Band.sum _ fun s _ => ?_
  exact hA.bilin (.pds_free s.part (hf.lower (Nat.add_le_add_left s.length_part _))) s.form .left

theorem single' (hf : d.Band (n + 2) x b f) (hA : d.bare.Band n x c A) :
    d.Band n x (b + max c 0) (single A f) := /-impl-/ by
  have ha := hf.acc' (hA.grow (le_max_left c 0))
  exact ((Band.pds_free [0, 0] hf).grow (le_add_of_nonneg_right (le_max_right c 0))).sub ha

theorem act' (hu : d.Band (n + 2) x b u) (hP : d.bare.Band n x c P) :
    d.Band n x (b + max c 0) (P.act u) := /-impl-/ by
  have l := hu.row false
  exact (l.single' hP.diag).twinJoin <|
    ((hu.row true).single' hP.diag).sub (l.acc' (hP.off.grow (le_max_left c 0)))

theorem acc (hf : d.Band n x b f) (hA : d.bare.Band n x c A) :
    d.Band n x (b + c + 2 * max x 0) (fun y => (A y).acc f y) := /-impl-/ by
  rw [add_right_comm b]
  simpa only [Nat.add_sub_cancel_left, Nat.cast_ofNat] using (hf.trade (n+2)).acc' hA

theorem single (hf : d.Band n x b f) (hA : d.bare.Band n x c A) :
    d.Band n x (b + max c 0 + 2 * max x 0) (single A f) := /-impl-/ by
  rw [add_right_comm b]
  simpa only [Nat.add_sub_cancel_left, Nat.cast_ofNat] using (hf.trade (n+2)).single' hA

theorem act (hu : d.Band n x b u) (hP : d.bare.Band n x c P) :
    d.Band n x (b + max c 0 + 2 * max x 0) (P.act u) := /-impl-/ by
  rw [add_right_comm b]
  simpa only [Nat.add_sub_cancel_left, Nat.cast_ofNat] using (hu.trade (n+2)).act' hP

end Band

namespace Cap

theorem row (hu : d.Cap x u) (a : Bool) : d.Cap x (row a u) := /-impl-/
  hu.elim fun _ h => ⟨_, h.row a⟩

theorem diag (hP : d.Cap x P) : d.Cap x P.diag := /-impl-/ hP.fst

theorem off (hP : d.Cap x P) : d.Cap x P.off := /-impl-/ hP.snd

theorem twinJoin (hf : d.Cap x f) (hg : d.Cap x g) :
    d.Cap x (join f g) := /-impl-/ by
  obtain ⟨b, h⟩ := hf
  obtain ⟨c, k⟩ := hg
  exact ⟨_, (h.grow (le_max_left b c)).twinJoin (k.grow (le_max_right b c))⟩

theorem acc (hf : d.Cap x f) (hA : d.bare.Cap x A) :
    d.Cap x (fun y => (A y).acc f y) := /-impl-/
  hf.elim fun _ h => hA.elim fun _ k => ⟨_, h.acc k⟩

theorem single (hf : d.Cap x f) (hA : d.bare.Cap x A) :
    d.Cap x (single A f) := /-impl-/
  hf.elim fun _ h => hA.elim fun _ k => ⟨_, h.single k⟩

theorem act (hu : d.Cap x u) (hP : d.bare.Cap x P) :
    d.Cap x (P.act u) := /-impl-/
  hu.elim fun _ h => hP.elim fun _ k => ⟨_, h.act k⟩

theorem acc_null (hf : d.Cap x f) (hA : d.bare.Null A) :
    d.Null (fun y => (A y).acc f y) := /-impl-/ by
  intro n b
  obtain ⟨_, h⟩ := hf
  obtain ⟨c, hc⟩ : ∃ c, d.Low (n+2) c f := ⟨_, h _⟩
  exact (hc.acc (hA n (b - c))).grow (add_sub_cancel ..).le

end Cap

namespace Null

theorem row (hu : d.Null u) (a : Bool) : d.Null (row a u) := /-impl-/
  fun n b => (hu n b).row a

theorem diag (hP : d.Null P) : d.Null P.diag := /-impl-/
  fun n b => (hP n b).diag

theorem off (hP : d.Null P) : d.Null P.off := /-impl-/
  fun n b => (hP n b).off

theorem twinJoin (hf : d.Null f) (hg : d.Null g) :
    d.Null (join f g) := /-impl-/
  fun n b => (hf n b).twinJoin (hg n b)

theorem acc (hf : d.Null f) (hA : d.bare.Cap x A) :
    d.Null (fun y => (A y).acc f y) := /-impl-/ by
  intro n b
  obtain ⟨_, h⟩ := hA
  obtain ⟨c, hc⟩ : ∃ c, d.bare.Low n c A := ⟨_, h n⟩
  exact ((hf (n+2) (b - c)).acc hc).grow (sub_add_cancel ..).le

theorem single (hf : d.Null f) (hA : d.bare.Cap x A) :
    d.Null (single A f) := /-impl-/
  (hf.pds [0, 0]).sub (hf.acc hA)

theorem act (hu : d.Null u) (hP : d.bare.Cap x P) :
    d.Null (P.act u) := /-impl-/ by
  have l := hu.row false
  exact (l.single hP.diag).twinJoin <|
    ((hu.row true).single hP.diag).sub (l.acc hP.off)

end Null

end View

namespace Scale.Tame
open scoped Price

variable {p : ℋ (X 4)}

theorem row (hu : K.Tame p x b u) (a : Bool) : K.Tame p x b (row a u) := /-impl-/ by
  unfold Twin.row
  exact pi fun i => hu.apply (a, i)

theorem diag (hP : K.Tame p x b P) : K.Tame p x b P.diag := /-impl-/ hP.fst

theorem off (hP : K.Tame p x b P) : K.Tame p x b P.off := /-impl-/ hP.snd

theorem twinJoin (hf : K.Tame p x b f) (hg : K.Tame p x b g) :
    K.Tame p x b (join f g) := /-impl-/ by
  unfold join
  apply pi
  rintro ⟨_ | _, i⟩
  · exact hf.apply i
  · exact hg.apply i

theorem acc (hf : K.Tame p x b f) (hA : K.Tame p x c A) :
    K.Tame p x (b + c + 2 * max x 0) (fun y => (A y).acc f y) := /-impl-/ by
  rw [add_comm b c, add_assoc]
  simp only [Coeff.acc_slots]
  refine sum _ fun s _ => hA.bilinear ((hf.pds s.part).mono ?_) s.form
  apply add_le_add le_rfl
  rw [mul_comm 2]
  exact mul_le_mul (le_max_left ..) (by exact_mod_cast s.length_part)
    (Nat.cast_nonneg _) (le_max_right ..)

theorem single (hf : K.Tame p x b f) (hA : K.Tame p x c A) :
    K.Tame p x (b + max c 0 + 2 * max x 0) (single A f) := /-impl-/ by
  have ha := hf.acc (hA.mono (le_max_left c 0))
  exact (((hf.pd 0).pd 0).mono (by price! only)).sub ha

theorem act (hu : K.Tame p x b u) (hP : K.Tame p x c P) :
    K.Tame p x (b + max c 0 + 2 * max x 0) (P.act u) := /-impl-/ by
  have l := hu.row false
  exact (l.single hP.diag).twinJoin <|
    ((hu.row true).single hP.diag).sub (l.acc (hP.off.mono (le_max_left c 0)))

end Scale.Tame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
