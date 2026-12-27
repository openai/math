module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Honest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Tate

/-! # Twists and Tate objects on geometric meshes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Mesh

namespace Hodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {H : Hodge V}

theorem Good.pulse_twist (h : H.Good) (t p x) :
    (H.twist t).pulse p x = ((p.wave : ℂ)^t) • H.pulse p x := by
  cases p with
  | F =>
    simp [pulse, Pulse.wave, h.op_signal_twist]
  | G =>
    change (H.swap.twist t).op signal x = _
    simp [pulse, Pulse.wave, h.swap.op_signal_twist]
  | parity =>
    have e : (fun n p => parity (n + (-t + -t)) (p + -t)) = parity := by
      funext n p
      simp [parity, zpow_add₀, ← mul_zpow, -zpow_neg]
    rw [pulse, twist_eq, h.op_shift, e]
    simp [pulse, Pulse.wave]

private theorem tate_basic :
    (tate V 0).Good ∧ ∀ p x, (tate V 0).pulse p x = x := by
  refine ⟨good_tate .., fun p x => ?_⟩
  cases p <;> simp [pulse, tate, swap_spot, op_spot, parity, signal]

end Hodge

theorem Mesh.cycl_conj (ℓ) : Mesh.cycl ℓ qbarConj = -1 := by
  simp [Mesh.cycl_apply]

namespace Cord

section
variable {R V : Type} [CommRing R] {b : V → R →+* Qbar}
  {X : Cord (geo b)} {v : V}

theorem MH.twist {H} (hx : X.MH v H) (t : ℤ) :
    (X.twist t).MH v (H.twist t) where
  good := hx.good.twist t
  loop p := by
    refine LinearMap.ext fun x => ?_
    rw [LinearEquiv.coe_coe, twist_fly, hx.loop_apply, geo_wave_loop]
    exact (hx.good.pulse_twist t p x).symm

variable (b)

theorem mh_const (A : Type) [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A] (v) :
    (Cord.const (geo b) A).MH v (Hodge.tate _ 0) where
  good := Hodge.tate_basic.1
  loop p := LinearMap.ext fun x => (Hodge.tate_basic.2 p x).symm

theorem mh_unit (v) :
    (unit (geo b)).MH v (Hodge.tate _ 0) :=
  mh_const b ℚ v

theorem mh_tate (t : ℤ) (v) :
    (Cord.tate (geo b) t).MH v (Hodge.tate _ t) := by
  convert (mh_unit b v).twist t using 1
  apply Hodge.ext <;> funext i <;>
    dsimp only [Hodge.tate, Hodge.spot, Hodge.twist] <;>
    split_ifs <;> first | rfl | omega

theorem flight_unit {v w} (ℓ g) (h : Joins b v w g) :
    (unit (geo b)).Flight v w ℓ g LinearMap.id :=
  flight_const b ℓ g ℚ h

theorem flight_tate (t : ℤ) {v w} (ℓ g) (h : Joins b v w g) :
    (Cord.tate (geo b) t).Flight v w ℓ g ((Mesh.cycl ℓ g)^t • LinearMap.id) :=
  (flight_unit b ℓ g h).twist t

end

variable {X : Cord meshQ}

private theorem bc_sign (k : Type) [Field k] [CharZero k] (t : ℤ) :
    (((-1 : ℚ)^t) • X.real).baseChange k =
      ((-1 : k)^t) • X.real.baseChange k := by
  rw [LinearMap.baseChange_smul, ← Rat.cast_smul_eq_qsmul k]
  rw [Rat.cast_zpow, Rat.cast_neg, Rat.cast_one]

theorem Honest.twist (hx : X.Honest) (t : ℤ) : (X.twist t).Honest := by
  refine honest_mk (hx.mh.twist t) (fun ℓ g => (hx.flight ℓ g).twist t)
    (((-1 : ℚ)^t) • X.real) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun i => hx.bar.w _, fun i => hx.bar.f _, fun i => hx.bar.g _⟩
  · intro ℓ
    rw [map_one, one_zpow, one_smul, hx.one]
  · intro ℓ g h
    rw [map_mul, mul_zpow, hx.mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  · intro ℓ x e
    have c := (Mesh.continuous_cycl ℓ).zpow₀ t (fun g => .inl (Mesh.cycl_ne_zero ℓ g))
    exact (c.smul (hx.cont ℓ x e)).congr fun g => by
      erw [LinearMap.smul_apply, map_smul]
      rfl
  · intro ℓ
    rw [bc_sign, hx.real.gal, Mesh.cycl_conj]
  · intro i x h
    erw [bc_sign, LinearMap.smul_apply]
    exact (X.hodge.F _).smul_mem _ (hx.real.filtration _ h)

theorem Honest.real_twist (hx : X.Honest) (t : ℤ) :
    (X.twist t).real = ((-1 : ℚ)^t) • X.real := by
  let ℓ : Nat.Primes := default
  apply inj_bc ℚ_[ℓ.val]
  dsimp only
  rw [(hx.twist t).real.gal, ((hx.flight ℓ _).twist t).eq,
    bc_sign, hx.real.gal, Mesh.cycl_conj]

theorem honest_const (A : Type) [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A] :
    (Cord.const meshQ A).Honest := by
  have h : (Hodge.tate (ℂ ⊗[ℚ] A) 0).Into (Hodge.tate _ 0).swap
      (changeV (starRingEnd ℂ)) := by
    constructor <;> intro i x <;>
      dsimp only [Hodge.swap, Hodge.tate, Hodge.spot] <;>
      split <;> simp +contextual
  refine honest_mk (mh_const placeQ A ())
    (fun ℓ g => flight_const placeQ ℓ g A (joinsQ g))
    LinearMap.id h (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => continuous_const)
    (fun _ => LinearMap.baseChange_id) ?_
  rw [LinearMap.baseChange_id]
  exact h.f

theorem honest_unit : (unit meshQ).Honest := honest_const _

theorem honest_tate (t : ℤ) : (Cord.tate meshQ t).Honest := honest_unit.twist t

end Cord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
