module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator

/-!
# Jump and time translation

Specialization of the oscillator calculus over K to the wall oscillator.
To work with `kJump`, rewrite with `kJump_eq` and use all of the
`kRotate` API; likewise for the ground state and coherent states.

Here `wEnergy` is N/2 + 1, and we verify that `wtime` indeed
exponentiates it, including the differentiation formula needed for
Ward identities. The lemmas here do not assume chirality; the time
rotation by 2π therefore includes the parity operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open scoped FastAdd

section
namespace Pack
open ZoomCalc

variable [Zoom]

theorem ground_eq : ground = kVac := by
  have e : K.sqrt (K.sqrt K.pi) ^ 4 = K.pi := by
    rw [show 4 = 2*2 from rfl, pow_mul, K.sq_sqrt (K.sqrt_nonneg _), K.sq_sqrt K.pi_pos.le]
  funext q
  rw [ground, kVac, pairZ_eq_dot, card_index_pi_k, Nat.card_fin, inv_pow, e]

theorem coherent_eq (v : Zond) : coherent v = weylShift v kVac := by
  funext q
  rw [coherent, ground_eq, weylShift, pairZ_eq_dot, smul_eq_mul]

theorem kJump_eq : kJump = kRotate := by
  funext M a q
  simp only [kJump, coherent_eq, kRotate, kwin, fourierScale_sq,
    card_index_pi_k, Nat.card_fin, inv_pow]

theorem twRot_eq_phaseRot (t : K) : twRot t = phaseRot (t/2) := rfl

theorem kUnitary_twRot (t : K) : KUnitary (twRot t) := kUnitary_phaseRot _

theorem wtime_eq (t : K) (a : WallOsc) :
    wtime t a = KC.phase t • kRotate (phaseRot (t/2)) a := by
  rw [wtime, kJump_eq, twRot_eq_phaseRot]

theorem wEnergy_eq (a : WallOsc) :
    wEnergy a = (1/2 : K) • kNumber a + a := by
  funext z
  rw [wEnergy, erg, Pi.add_apply, Pi.smul_apply, kNumber_pi, Fintype.card_fin]
  norm_num
  module

theorem wtime_smul (t : K) (c : KC) (a : WallOsc) :
    wtime t (c • a) = c • wtime t a := by
  rw [wtime_eq, kRotate_smul, smul_comm, wtime_eq]

theorem wtime_add_right (t : K) (a b : WallOsc) :
    wtime t (a + b) = wtime t a + wtime t b := by
  rw [wtime_eq, kRotate_add, smul_add, wtime_eq, wtime_eq]

end Pack
end

section
namespace ZoomCalc
open Pack

variable [Zoom] [RotateTheory]
variable {a b : WallOsc} {p r : ℝ}

theorem PhaseBand.wtime (ha : Band p a) (hp : 0 ≤ p) (t : K) :
    Band p (wtime t a) := by
  rw [wtime_eq]
  exact (ha.kRotate hp (kUnitary_twRot t)).const_smul (KC.phase t)

theorem PhaseBand.wEnergy (ha : PhaseBand p r a) :
    PhaseBand p r (wEnergy a) := by
  rw [wEnergy_eq]
  exact (ha.kNumber.const_smul (1/2 : K)).add ha

theorem SoftZ.wtime (ha : SoftZ a) (t : K) : SoftZ (wtime t a) := by
  rw [wtime_eq]
  exact (ha.kRotate (kUnitary_twRot t)).const_smul (KC.phase t)

theorem SoftZ.wEnergy (ha : SoftZ a) : SoftZ (wEnergy a) :=
  let ⟨_, h⟩ := ha
  h.wEnergy.softZ

namespace SoftZ

theorem wtime_zero (ha : SoftZ a) : Pack.wtime 0 a = a := by
  rw [wtime_eq, KC.phase_zero, one_smul, zero_div, show phaseRot 0 = (id : Zond → Zond)
    from funext phaseRot_zero, ha.kRotate_id]

theorem wtime_add (ha : SoftZ a) (s t : K) :
    Pack.wtime (s+t) a = Pack.wtime s (Pack.wtime t a) := by
  rw [wtime_eq, wtime_eq, wtime_eq, kRotate_smul, KC.phase_add, add_div,
    ha.kRotate_phaseRot_add, mul_smul]

theorem kip2_wtime (ha : SoftZ a) (hb : SoftZ b) (t : K) :
    kip2 (Pack.wtime t a) (Pack.wtime t b) = kip2 a b := by
  rw [wtime_eq, wtime_eq, kip2_smul_left, kip2_smul_right, ← mul_assoc, KC.conj_phase,
    ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul]
  exact ha.kip2_kRotate hb (kUnitary_phaseRot _)

theorem knorm2_wtime (ha : SoftZ a) (t : K) :
    knorm2 (Pack.wtime t a) = knorm2 a := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re, ha.kip2_wtime ha]

theorem wtime_two_pi (ha : SoftZ a) :
    Pack.wtime (2*K.pi) a = fun z ↦ a (-z) := by
  rw [wtime_eq, two_mul, KC.phase_add, KC.phase_pi, neg_mul_neg, one_mul, one_smul,
    add_self_div_two, ha.kRotate_phaseRot_pi]

theorem kRotate_wtime (ha : SoftZ a) {M : Zond → Zond} (hm : KUnitary M) (t : K) :
    Pack.kRotate M (Pack.wtime t a) = Pack.wtime t (Pack.kRotate M a) := by
  let hr := kUnitary_phaseRot (A:=Sp) (t/2)
  have e : phaseRot (t/2) ∘ M = M ∘ phaseRot (t/2) :=
    funext (hm.phaseRot _)
  rw [wtime_eq, wtime_eq, kRotate_smul, ← ha.kRotate_comp hm hr,
    ← ha.kRotate_comp hr hm, e]

theorem kip2_wEnergy (ha : SoftZ a) (hb : SoftZ b) :
    kip2 (Pack.wEnergy a) b = kip2 a (Pack.wEnergy b) := by
  rw [wEnergy_eq, wEnergy_eq, kip2_add_left, kip2_add_right, kip2_real_left,
    kip2_real_right, ha.kip2_kNumber hb]

theorem kRotate_wEnergy (ha : SoftZ a) {M : Zond → Zond} (hm : KUnitary M) :
    Pack.kRotate M (Pack.wEnergy a) = Pack.wEnergy (Pack.kRotate M a) := by
  rw [wEnergy_eq, wEnergy_eq, kRotate_add, kRotate_real, ha.kRotate_kNumber hm]

end SoftZ
end ZoomCalc
end

section
namespace Pack
open ZoomCalc

variable [Zoom] [RotateTheory]

theorem packetOp_wEnergy : PacketOp wEnergy :=
  ⟨fun ha => ha.wEnergy, fun ha => ⟨_, ha.wEnergy, fun hb => (ha.kip2_wEnergy hb).symm⟩⟩

theorem packetOp_wtime (t : K) : PacketOp (wtime t) := by
  refine ⟨fun ha => ha.wtime t, fun ha => ⟨_, ha.wtime (-t), fun hb => ?_⟩⟩
  rw [← (ha.wtime (-t)).kip2_wtime hb t, ← ha.wtime_add, add_neg_cancel, ha.wtime_zero]

variable {α R : Type} [Reps α R] {s : Set α} {x : α → WallOsc} {p : ℝ}

theorem liftsOn_wEnergy (hl : LiftsOn (Function.uncurry x) (s ×ˢ Set.univ))
    (hx : ∀ t ∈ s, Band p (x t)) :
    LiftsOn (Function.uncurry (fun t ↦ wEnergy (x t))) (s ×ˢ Set.univ) := by
  simp only [wEnergy_eq]
  exact (((LiftsOn.const (1/2 : K)).smul (liftsOn_kNumber hl hx)).add hl)

theorem liftsOn_wtime {σ : α → K} (hσ : LiftsOn σ s)
    (hl : LiftsOn (Function.uncurry x) (s ×ˢ Set.univ))
    (hx : ∀ t ∈ s, Band p (x t)) :
    LiftsOn (Function.uncurry (fun t ↦ wtime (σ t) (x t))) (s ×ˢ Set.univ) := by
  have hu : LiftsOn (fun z : α × Zond ↦ σ z.1 / 2) (s ×ˢ Set.univ) :=
    (hσ.div (.const _) (fun _ _ => two_ne_zero)).comp (.fst .id) (fun _ h => h.1)
  have hm : LiftsOn (Function.uncurry (fun t ↦ twRot (σ t))) (s ×ˢ Set.univ) :=
    ((hu.cos.smul (.fst (.snd .id))).sub (hu.sin.smul (.snd (.snd .id)))).pair
      ((hu.sin.smul (.fst (.snd .id))).add (hu.cos.smul (.snd (.snd .id))))
  simp only [wtime, kJump_eq]
  have hk : LiftsOn (fun z : α × Sp ↦ KC.phase (σ z.1)) (s ×ˢ Set.univ) :=
    hσ.phase.comp (.fst .id) (fun _ h => h.1)
  exact (hk.smul (liftsOn_kRotate hm hl hx) :)

theorem arc_wtime [ElemTheory] {σ : K → K} {x : K → WallOsc}
    (hσ : Arc σ) (ha : Arc x) (hp : 0 ≤ p) (hx : ∀ t ∈ delta, Band p (x t))
    (hv : ∀ t ∈ delta, Price (2*p) (σ t - σ 0)) :
    Arc (fun t ↦ wtime (σ t) (x t)) := by
  have hu : Arc (fun t ↦ σ t / 2) := by
    simp only [div_eq_mul_inv]
    exact hσ.mul (.const _)
  have h := arc_kRotate_phaseRot hu ha hp hx (fun t ht =>
    (hv t ht).of_abs_le (by rw [← sub_div, abs_div, abs_two]; exact half_le_self (abs_nonneg _)))
  have k := hσ.phase (fun t ht => (hv t ht).mono (mul_nonneg zero_le_two hp))
  intro z
  simp only [wtime_eq, Pi.smul_apply, smul_eq_mul]
  exact k.mul (h.apply z)

end Pack
end

namespace ZoomCalc
open Pack

variable [Zoom] [RotateTheory]

namespace SoftZ
variable {a : WallOsc} [ElemTheory] [ArcTheory]

theorem holAt_wtime (ha : SoftZ a) (z : Sp) (t : K) :
    HolAt (fun s ↦ Pack.wtime s a z) t := by
  have h : HolAt (fun s ↦ s/2) t := by
    simp only [div_eq_mul_inv]
    exact .mul .id (.const _)
  simp only [wtime_eq, Pi.smul_apply, smul_eq_mul]
  exact (show HolAt KC.phase t from ⟨0, hol_phase t⟩).mul
    ((ha.holAt_kRotate_phaseRot z _).comp h)

theorem hasDifZ_wtime [KIPTheory] (ha : SoftZ a) (z : Sp) (t v : K) :
    HasDifZ (fun s ↦ Pack.wtime s a z) t v
      (v • (KC.I * Pack.wEnergy (Pack.wtime t a) z)) := by
  have hu : HasDifZ (fun s ↦ s/2) t v (v/2) := by
    simpa only [mul_zero, add_zero, div_eq_mul_inv] using
      (HasDifZ.id (x:=t) (v:=v)).mul (.const 2⁻¹)
  have h := HasDifZ.id.phase.mul (hu.comp (ha.holAt_kRotate_phaseRot z _))
  rw [(ha.hasDifZ_kRotate_phaseRot z _ _).difZ] at h
  simp only [wtime_eq, Pi.smul_apply, smul_eq_mul]
  rw [packetOp_wEnergy.map_smul (ha.kRotate (kUnitary_phaseRot _)), wEnergy_eq]
  convert! h using 1
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, KC.smul_def]
  push_cast
  ring

end SoftZ

theorem SoftZ.wtime_wEnergy [KIPTheory] {a : WallOsc} (ha : SoftZ a) (t : K) :
    Pack.wtime t (Pack.wEnergy a) = Pack.wEnergy (Pack.wtime t a) := by
  rw [wtime_eq, wtime_eq, ha.kRotate_wEnergy (kUnitary_phaseRot _),
    packetOp_wEnergy.map_smul (ha.kRotate (kUnitary_phaseRot _))]

theorem PhaseBand.price_knorm2_wEnergy [KIPTheory] [IntegrationTheory]
    {p r : ℝ} {a : WallOsc} (ha : Band p a) (hp : 0 ≤ p)
    (h : Price r (knorm2 a)) :
    Price (r-2*p) (knorm2 (Pack.wEnergy a)) := by
  have hb : Band p ((1/2 : K) • Pack.kNumber a) := ha.kNumber.const_smul (1/2 : K)
  rw [wEnergy_eq]
  apply hb.integrableZ.price_knorm2_add ha.integrableZ _
    (h.mono (sub_le_self _ (mul_nonneg zero_le_two hp)))
  rw [knorm2_smulK, abs_of_nonneg (by norm_num : (0 : K) ≤ 1/2), one_div, inv_mul_eq_div]
  exact (ha.price_knorm2_kNumber hp h).of_abs_le (by
    rw [abs_div, abs_two]; exact half_le_self (abs_nonneg _))

end ZoomCalc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
