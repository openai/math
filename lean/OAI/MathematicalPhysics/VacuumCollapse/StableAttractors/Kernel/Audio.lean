module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Port algebra

Echo translation, sky direction normalization, and arithmetic of
convergent readings (`Heard`). See `Port` for conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel

set_option autoImplicit false

public section
noncomputable section

open Veil ER Set MeasureTheory
variable (G : Pt → Mat 4)

namespace Port

theorem shift_zero (p : Port) : p.shift 0 = p := by simp [shift]
theorem shift_time (p : Port) (r : ℝ) : (p.shift r).time = p.time+r := rfl

theorem shift_add (p : Port) (a b : ℝ) : p.shift (a+b) = (p.shift a).shift b := by
  simp [shift, add_assoc, ← X.cons_add]

theorem hit_unit (p : Port) : p.unit.hit G = p.hit G := by
  funext t
  simp [hit, unit]

theorem q_unit (p : Port) : p.unit.q G = p.q G := by
  funext t
  simp [q, unit]

theorem l_unit (p : Port) : p.unit.l G = p.l G := by
  ext t
  simp [l, hit_unit, q_unit]

variable {G} {L : ℝ} (h : Cyl.Periodic G L)
include h

theorem phase_shift (p : Port) :
    Sky.phase G (p.shift L).1 (ang (p.shift L).2) = Sky.phase G p.1 (ang p.2) := by
  simp [Sky.phase, shift, h p.1, X.tail_add]

theorem ride_shift (p : Port) (t : ℝ) :
    Sky.ride G (p.shift L).1 (ang (p.shift L).2) (t+L) = Sky.ride G p.1 (ang p.2) t := by
  rw [Sky.ride, phase_shift h, show (p.shift L).1 0 = p.1 0 + L from rfl, h.flow]
  rfl

theorem hit_shift (p : Port) (t : ℝ) :
    (p.shift L).hit G (t+L) = p.hit G t + X.cons L 0 := by
  rw [hit, hit, Sky.hit, ride_shift h, Sky.hit]
  simp [Ray.event, ← X.cons_add]

theorem q_shift (p : Port) (t : ℝ) :
    (p.shift L).q G (t+L) = p.q G t := by
  rw [q, q, Sky.q, ride_shift h, ← hit, hit_shift h, h _]
  rfl

theorem l_shift (p : Port) (t : ℝ) :
    (p.shift L).l G (t+L) = p.l G t := by
  rw [l, q_shift h, hit_shift h, h _]; rfl

end Port

theorem emission_unit (p : Port) : emission G p.unit = emission G p := by
  funext t
  simp only [emission, Port.hit_unit, Port.q_unit, Port.l_unit]
  rfl

theorem emission_shift {L} (h : Cyl.Periodic G L) (p : Port) (t : ℝ) :
    emission G (p.shift L) (t+L) = emission G p t := by
  simp only [emission, Port.hit_shift h, Port.q_shift h, Port.l_shift h, Port.shift_time]
  rw [h _, show G (p.shift L).1 = G p.1 from h _, add_sub_add_right_eq_sub]

theorem rate_unit (w) (p : Port) : rate G w p.unit = rate G w p := by
  funext t
  simp only [rate, Port.hit_unit, Port.l_unit]

theorem rate_shift {L} (h : Cyl.Periodic G L) (w) (p : Port) (t : ℝ) :
    rate G w (p.shift L) (t+L) = rate G (shift L w) p t := by
  rw [rate, Port.hit_shift h, Port.l_shift h]; rfl

theorem rate_add (w z) (p : Port) :
    rate G (w+z) p = rate G w p + rate G z p := by
  funext t
  simp only [rate, Pi.add_apply, show tensor (w+z) = tensor w + tensor z from rfl,
    Mat.add_bil]
  ring

theorem rate_smul (r : ℝ) (w) (p : Port) :
    rate G (r • w) p = r • rate G w p := by
  funext t
  simp only [rate, Pi.smul_apply, show tensor (r • w) = r • tensor w from rfl,
    Mat.smul_bil, smul_eq_mul]
  ring

theorem rate_zero (p : Port) : rate G 0 p = 0 := by
  simpa using rate_smul G 0 0 p

theorem reading_unit (w) (p : Port) : reading G w p.unit = reading G w p := by
  rw [reading, reading, rate_unit]
  rfl

private theorem preimage (p : Port) (L : ℝ) :
    (· + L) ⁻¹' Iic (p.shift L).time = Iic p.time := by
  ext t; rw [mem_preimage, Port.shift_time, mem_Iic, mem_Iic, add_le_add_iff_right]

theorem reading_shift {L} (h : Cyl.Periodic G L) (w) (p : Port) :
    reading G w (p.shift L) = reading G (shift L w) p := by
  have e := (measurePreserving_add_right volume L).setIntegral_preimage_emb
    (MeasurableEquiv.addRight L).measurableEmbedding (rate G w (p.shift L))
    (Iic (p.shift L).time)
  simp only [preimage, rate_shift G h] at e
  exact e.symm

/-- An actual, absolutely converging reading. -/
structure Heard (w : TenF) (p : Port) (y : ℝ) : Prop where
  integrable : IntegrableOn (rate G w p) (Iic p.time)
  eq : reading G w p = y

variable {G} {w z : TenF} {p : Port} {x y : ℝ}

theorem Heard.congr (hw : Heard G w p x)
    (he : ∀ t ≤ p.time, w (p.hit G t) = z (p.hit G t)) : Heard G z p x := by
  have e : EqOn (rate G w p) (rate G z p) (Iic p.time) := by
    intro t ht
    unfold rate tensor
    rw [he t ht]
  refine ⟨hw.integrable.congr_fun e measurableSet_Iic, ?_⟩
  exact (setIntegral_congr_fun measurableSet_Iic e.symm).trans hw.eq

theorem Heard.zero : Heard G 0 p 0 := by
  constructor <;> simp [reading, rate_zero, IntegrableOn]

theorem Heard.add (hw : Heard G w p x) (hz : Heard G z p y) :
    Heard G (w+z) p (x+y) := by
  rw [← hw.eq, ← hz.eq]
  constructor
  · rw [rate_add]
    exact hw.integrable.add hz.integrable
  rw [reading, rate_add]
  exact integral_add hw.integrable hz.integrable

theorem Heard.smul (hw : Heard G w p x) (r : ℝ) : Heard G (r • w) p (r*x) := by
  rw [← hw.eq]
  constructor
  · rw [rate_smul]
    exact hw.integrable.smul r
  rw [reading, rate_smul]
  exact integral_smul r _

theorem Heard.sub (hw : Heard G w p x) (hz : Heard G z p y) :
    Heard G (w-z) p (x-y) := by
  simpa only [neg_one_smul, neg_one_mul, sub_eq_add_neg] using hw.add (hz.smul (-1))

theorem heard_shift {L} (h : Cyl.Periodic G L) :
    Heard G w (p.shift L) x ↔ Heard G (shift L w) p x := by
  have he := ((measurePreserving_add_right volume L).restrict_preimage
    (s := Iic (p.shift L).time) measurableSet_Iic).integrable_comp_emb
      (MeasurableEquiv.addRight L).measurableEmbedding (g := rate G w (p.shift L))
  rw [preimage, show rate G w (p.shift L) ∘ (· + L) = _ from funext (rate_shift G h w p)] at he
  exact ⟨fun hw => ⟨he.mpr hw.integrable, (reading_shift G h w p).symm.trans hw.eq⟩,
    fun hw => ⟨he.mp hw.integrable, (reading_shift G h w p).trans hw.eq⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel
