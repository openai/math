module

public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple

open scoped FastNormed FastBox FastBoxCLM FastCoord

open NC

variable {d d' : ℕ} {u : Scale}

namespace Scale

lemma isOpen_pos : IsOpen {u : Scale | u.Pos} :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)

namespace Pos

variable (hu : u.Pos)
include hu

lemma mass : 0 < u.mass := hu.1

lemma speed : 0 < u.speed := hu.2

lemma length : 0 < u.length := div_pos hu.mass (pow_pos hu.speed 2)

lemma time : 0 < u.time := div_pos hu.mass (pow_pos hu.speed 3)

lemma energy : 0 < u.energy := mul_pos hu.mass (pow_pos hu.speed 2)

lemma action : 0 < u.action := div_pos (pow_pos hu.mass 2) hu.speed

lemma pos : 0 < u.pos := mul_pos (Real.sqrt_pos_of_pos hu.mass) hu.length

lemma vel : 0 < u.vel := mul_pos (Real.sqrt_pos_of_pos hu.mass) hu.speed

lemma inverse : u.inverse.Pos := ⟨inv_pos.mpr hu.mass, inv_pos.mpr hu.speed⟩

-- Keep Pos as in related formulas (not needed here).
set_option linter.unusedSectionVars false in
lemma vel_mul_time : u.vel * u.time = u.pos := by
  unfold Scale.vel Scale.time Scale.pos Scale.length
  vector

lemma vel_sq : u.vel ^ 2 = u.energy := by
  rw [Scale.vel, Scale.energy, mul_pow, Real.sq_sqrt hu.mass.le]

lemma pos_mul_vel : u.pos * u.vel = u.action := by
  unfold Scale.pos Scale.vel Scale.length Scale.action
  vector [Real.sq_sqrt hu.mass.le]

lemma energy_mul_time : u.energy * u.time = u.action := by
  rw [← hu.vel_sq, pow_two, mul_assoc, hu.vel_mul_time, mul_comm, hu.pos_mul_vel]

lemma mass_smul {ι : Type} {m : Mass ι} (hm : m.Pos) :
    Mass.Pos (u.mass • m) := fun i => mul_pos hu.mass (hm i)

end Pos

variable (u)

lemma mass_inverse : u.inverse.mass = u.mass⁻¹ := rfl

lemma speed_inverse : u.inverse.speed = u.speed⁻¹ := rfl

lemma length_inverse : u.inverse.length = u.length⁻¹ := by
  simp [length, mass_inverse, speed_inverse, div_eq_mul_inv, mul_comm]

lemma time_inverse : u.inverse.time = u.time⁻¹ := by
  simp [time, mass_inverse, speed_inverse, div_eq_mul_inv, mul_comm]

lemma action_inverse : u.inverse.action = u.action⁻¹ := by
  simp [action, mass_inverse, speed_inverse, div_eq_mul_inv, mul_comm]

lemma energy_inverse : u.inverse.energy = u.energy⁻¹ := by
  simp [energy, mass_inverse, speed_inverse, mul_comm]

lemma pos_inverse : u.inverse.pos = u.pos⁻¹ := by
  rw [pos, mass_inverse, Real.sqrt_inv, length_inverse, pos, mul_inv]

lemma vel_inverse : u.inverse.vel = u.vel⁻¹ := by
  rw [vel, mass_inverse, Real.sqrt_inv, speed_inverse, vel, mul_inv]

lemma inverse_inverse : u.inverse.inverse = u := by simp [inverse, mass, speed]

lemma pt_apply (z : Pt d) : u.pt z = (u.pos • z.1, u.vel • z.2) := rfl

lemma pt_mapPt (R : V d →L[ℝ] V d') (z : Pt d) :
    u.pt (mapPt R z) = mapPt R (u.pt z) := by
  simp only [pt_apply, mapPt, ContinuousLinearMap.coe_prodMap', Prod.map, map_smul]

lemma pt_rev (z : Pt d) : u.pt (rev d z) = rev d (u.pt z) := by
  simp only [pt_apply, rev, ContinuousLinearMap.coe_prodMap', Prod.map, map_smul]

lemma ncAt_mass : NCAt mass u := NCAt.id.fst

lemma ncAt_speed : NCAt speed u := NCAt.id.snd

variable {u} (hu : u.Pos)
include hu

lemma ncAt_length : NCAt length u :=
  (ncAt_mass u).div ((ncAt_speed u).pow _) (pow_pos hu.speed _).ne'

lemma ncAt_time : NCAt time u :=
  (ncAt_mass u).div ((ncAt_speed u).pow _) (pow_pos hu.speed _).ne'

lemma ncAt_action : NCAt action u :=
  ((ncAt_mass u).pow _).div (ncAt_speed u) hu.speed.ne'

-- Keep Pos as in related formulas (not needed here).
set_option linter.unusedSectionVars false in
lemma ncAt_energy : NCAt energy u :=
  (ncAt_mass u).mul ((ncAt_speed u).pow _)

lemma ncAt_pos : NCAt pos u :=
  ((ncAt_mass u).sqrt hu.mass.ne').mul (ncAt_length hu)

lemma ncAt_vel : NCAt vel u :=
  ((ncAt_mass u).sqrt hu.mass.ne').mul (ncAt_speed u)

lemma ncAt_inverse : NCAt inverse u :=
  ((ncAt_mass u).inv hu.mass.ne').pair ((ncAt_speed u).inv hu.speed.ne')

lemma ncAt_pt (d : ℕ) : NCAt (pt (d := d)) u := by
  unfold pt scale
  nc [ncAt_pos hu, ncAt_vel hu]

lemma inverse_mass_smul {ι : Type} (m : Mass ι) :
    u.inverse.mass • (u.mass • m) = m := by rw [mass_inverse, inv_smul_smul₀ hu.mass.ne']

lemma inverse_pt_pt (z : Pt d) : u.inverse.pt (u.pt z) = z := by
  simp only [pt_apply, pos_inverse, vel_inverse, inv_smul_smul₀ hu.pos.ne',
    inv_smul_smul₀ hu.vel.ne']

lemma pt_inverse_pt (z : Pt d) : u.pt (u.inverse.pt z) = z := by
  simpa only [inverse_inverse] using (inverse_pt_pt hu.inverse z)

lemma J_pt (z : Pt d) : J (u.pt z) = u.action • J z := by
  simp only [J, pt_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply]
  vector [hu.pos_mul_vel]

lemma form_pt (z w : Pt d) :
    form d (u.pt z) (u.pt w) = u.action * form d z w := by
  simp only [form, Symp.ofPairing_apply, pt_apply]
  vector [hu.pos_mul_vel]

end Scale

variable (σ : ℝ)

lemma pos_dilation {σ : ℝ} (hσ : 0 < σ) : (dilation σ).Pos := ⟨zero_lt_one, inv_pos.mpr hσ⟩

lemma ncAt_dilation {σ : ℝ} (hσ : 0 < σ) : NCAt dilation σ := by unfold dilation; nc [hσ.ne']

lemma dilation_mass : (dilation σ).mass = 1 := rfl

lemma dilation_speed : (dilation σ).speed = σ⁻¹ := rfl

lemma dilation_length : (dilation σ).length = σ ^ 2 := by
  simp [Scale.length, dilation_mass, dilation_speed]

lemma dilation_time : (dilation σ).time = σ ^ 3 := by
  simp [Scale.time, dilation_mass, dilation_speed]

lemma dilation_action : (dilation σ).action = σ := by
  simp [Scale.action, dilation_mass, dilation_speed]

lemma dilation_energy : (dilation σ).energy = (σ ^ 2)⁻¹ := by
  simp [Scale.energy, dilation_mass, dilation_speed]

lemma dilation_pos : (dilation σ).pos = σ ^ 2 := by simp [Scale.pos, dilation_length, dilation_mass]

lemma dilation_vel : (dilation σ).vel = σ⁻¹ := by simp [Scale.vel, dilation_speed, dilation_mass]

lemma dilation_inverse : (dilation σ).inverse = dilation σ⁻¹ := by
  simp [Scale.inverse, dilation, Scale.mass, Scale.speed]

end OAI.MathematicalPhysics.NewtonianGravity.Triple
