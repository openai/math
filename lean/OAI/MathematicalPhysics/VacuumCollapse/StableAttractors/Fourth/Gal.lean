module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadGal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.GalImpl

-- internal

/-!
# Longitudinal solver on the strip

Properties of `Gal.sol`. In particular this operator is linear everywhere
and two-sided inverse to the generator system modulo negligible errors on
the strip.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Gal

set_option autoImplicit false

open Torus
open Rad Rad.Q Rad.Galerkin -- internal

variable {S : Strip} {g : ℋ Gal} {b : ℝ} {β : ℋ (Fin 2 → X 4 → ℝ)}

lemma Fits.q (h : Fits S g b) : S.q - b < S.m := /-impl-/ by
  obtain ⟨_, hy, h, _⟩ := h.y
  exact (sub_lt_sub_right hy _).trans h

lemma Drift.transport_band (hb : Drift S b β)
    {f : ℋ (X 4 → ℂ)} (hf : S.Band f) :
    S.Band (transport β f) := /-impl-/
  (hf.pd _).add (.sum fun i => (hb.mult i).mul (hf.pd _))

section

variable {n : ℕ} {A : ℋ (Fin n → Fin n → X 4 → ℝ)} {f : ℋ (Fin n → X 4 → ℂ)}

lemma Drift.op_band (hb : Drift S b β) (ha : Potential S A)
    (hf : ∀ i, S.Band (f i)) (i : Fin n) :
    S.Band (op β A f i) := /-impl-/
  (hb.transport_band (hf i)).sub (.sum fun j => (ha.mult i j).mul (hf j))

namespace Fits

variable (hg : Fits S g b) (hb : Drift S b β) (ha : Potential S A)
  (hf : ∀ i, S.Band (f i))

include hg hb ha hf

-- begin internal

private lemma transfer :
    Long.Ctx S g b β A ∧ ∃ z : Vec S.K n, Reps f z ∧ ∀ i, Q.Band S (z i) :=
  ⟨⟨hg, hb, ha⟩, _, fun i => rep_mk (hf i).reg, fun i => (rep_mk (hf i).reg).rect.mpr (hf i)⟩

-- end internal

theorem sol_band (i : Fin n) : S.Band (g.sol β A f i) := /-impl-/ by
  obtain ⟨C, z, hr, hz⟩ := transfer hg hb ha hf
  exact (C.rep_solution hr i).rect.mp (C.band hz i)

theorem op_sol (i : Fin n) :
    S.K.VanishT (op β A (g.sol β A f) i - f i) := /-impl-/ by
  obtain ⟨C, z, hr, hz⟩ := transfer hg hb ha hf
  exact ((C.rep_D (C.rep_solution hr) i).eq_iff (hr i)).mp (by rw [C.right_inv hz])

theorem sol_op (i : Fin n) :
    S.K.VanishT (g.sol β A (op β A f) i - f i) := /-impl-/ by
  obtain ⟨C, z, hr, hz⟩ := transfer hg hb ha hf
  exact ((C.rep_solution (C.rep_D hr) i).eq_iff (hr i)).mp (by rw [C.left_inv hz])

theorem sol_l2 {a : ℝ} (h : ∀ i, S.K.L2T a (f i)) (i : Fin n) :
    S.K.L2T (a-S.m) (g.sol β A f i) := /-impl-/ by
  obtain ⟨C, z, hr, hz⟩ := transfer hg hb ha hf
  exact (C.rep_solution hr i).l.mp (C.cost (fun i => (hr i).l.mpr (h i)) i)

/-- A principle for approximating solutions by fields in a subclass.
It suffices to do the `step` zero or more times. -/
theorem sol_closure (P : ℋ (X 4 → ℂ) → Prop) (zero : P 0)
    (step : ∀ y : ℋ (Fin n → X 4 → ℂ), (∀ i, S.Band (y i)) → (∀ i, P (y i)) →
      ∀ i, P (y i + (Complex.I * S.τ)⁻¹ • (f i - op β A y i))) (a : ℝ) (i : Fin n) :
    ∃ z : ℋ (X 4 → ℂ), S.Band z ∧ P z ∧ S.K.SupT a (g.sol β A f i - z) := /-impl-/ by
  obtain ⟨C, z, hr, hz⟩ := transfer hg hb ha hf
  obtain ⟨r, rpos, hcap⟩ := (Long.box hg).cap
  let Good (y : Vec S.K n) :=
    (∀ i, Q.Band S (y i)) ∧ ∃ v : ℋ (Arr n), Reps v y ∧ ∀ i, P (v i)
  have h₀ : Good 0 := ⟨fun _ => Fq.zero, 0, fun _ => Rep.zero, fun _ => zero⟩
  have hs : ∀ y, Good y → Good (C.feedback y + C.input z) := by
    rintro y ⟨hy, v, hv, hp⟩
    rw [C.unproject hy hz]
    refine ⟨fun j => ?_, _, fun j => ?_, step v (fun j => (hv j).rect.mp (hy j)) hp⟩
    · exact (hy j).add (((hz j).sub (C.band_D hy j)).smul _)
    · exact (hv j).add (Long.Ctx.rep_omega ((hr j).sub (C.rep_D hv j)))
  obtain ⟨y, ⟨hy, v, hv, hp⟩, herr⟩ := C.approx (C.fixed z) Good h₀ hs (a-2*r)
  refine ⟨v i, (hv i).rect.mp (hy i), hp i, ?_⟩
  apply ((C.rep_solution hr i).sub (hv i)).u.mp
  have hdiff := Long.boxed hg ((C.band hz i).sub (hy i))
  exact ((herr i).toU rpos (fun k hk => hcap _ (hdiff k hk))).mono (sub_add_cancel ..).le

end Fits
end

namespace Fits

variable {f : ℋ (X 4 → ℂ)} (hg : Fits S g b) (hb : Drift S b β) (hf : S.Band f)

include hg hb hf

theorem inv_band : S.Band (g.inv β f) := /-impl-/
  hg.sol_band hb (Long.potential_zero S) (f := fun _ => f) (fun _ => hf) 0

theorem transport_inv : S.K.VanishT (transport β (g.inv β f) - f) := /-impl-/ by
  have h := hg.op_sol hb (Long.potential_zero S) (f := fun _ => f) (fun _ => hf) 0
  simp only [Long.op_zero] at h
  exact h

theorem inv_transport : S.K.VanishT (g.inv β (transport β f) - f) := /-impl-/ by
  have h := hg.sol_op hb (Long.potential_zero S) (f := fun _ => f) (fun _ => hf) 0
  simp only [Long.op_zero] at h
  exact h

theorem inv_l2 {a : ℝ} (h : S.K.L2T a f) : S.K.L2T (a-S.m) (g.inv β f) := /-impl-/
  hg.sol_l2 hb (Long.potential_zero S) (f := fun _ => f) (fun _ => hf) (fun _ => h) 0

theorem inv_closure (P : ℋ (X 4 → ℂ) → Prop) (zero : P 0)
    (step : ∀ y : ℋ (X 4 → ℂ), S.Band y → P y →
      P (y + (Complex.I * S.τ)⁻¹ • (f - transport β y))) (a : ℝ) :
    ∃ z : ℋ (X 4 → ℂ), S.Band z ∧ P z ∧ S.K.SupT a (g.inv β f - z) := /-impl-/ by
  refine hg.sol_closure hb (Long.potential_zero S) (f := fun _ => f) (fun _ => hf) P zero ?_ a 0
  intro y hy hp i
  simp only [Long.op_zero]
  exact step _ (hy i) (hp i)

end Fits

/-- Every output is a smooth periodic field, even for invalid input. -/
lemma test_sol {n : ℕ} (g : Gal) (β : Fin 2 → X 4 → ℝ)
    (A : Fin n → Fin n → X 4 → ℝ) (f : Fin n → X 4 → ℂ) (i : Fin n) :
    Test (g.sol β A f i) := /-impl-/
  Long.test_sol ..

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Gal
