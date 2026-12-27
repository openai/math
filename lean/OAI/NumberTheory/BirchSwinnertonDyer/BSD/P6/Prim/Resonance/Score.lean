module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance.Choir
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.API

/-!
# Finite index balance on the selected components
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance

open Common Orbit.Sieve Duplex Filter
open Nat (Primes)

open scoped West

variable {p : Primes} {n : ℕ}
local notation "L" => rayField p
local notation "q" => (p.val ^ n : ℕ)
local notation "Δ" => GLabel p
local notation "X" => Skin p n
local notation "Z" => ℤ_[p]

section

/-! ## Tracking the interpolation constant -/

/-- Character factor taking ray theta to ray origin. -/
def comb (u : Gauss ℤ) (χ : Ch p) : Z :=
  2 * (gNorm u : Z) + 2 + gTrace (song χ gIU)

variable {u : Gauss ℤ}

lemma theta_real (hu : Quarter p u) :
    flip (cl q (rayTheta hu)) = cl q (rayTheta hu) := by
  rw [wake_cl]
  apply congrArg _
  apply value_injective
  rw [rotate_value]
  exact rayTheta_real hu

lemma origin_real (hu : Quarter p u) (hp : p.val ≠ 2) :
    flip (cl q (rayOrigin hu hp)) = cl q (rayOrigin hu hp) := by
  rw [wake_cl]
  apply congrArg _
  exact Units.ext (rayOrigin_real hu hp)

lemma voice_origin (hu : Quarter p u) (hp : p.val ≠ 2) (χ : Ch p) :
    voice hp χ (cl q (rayOrigin hu hp)) =
      comb u χ • voice hp χ (cl q (rayTheta hu)) := by
  have t : ∀ d, cl q (un ((spin hp).symm d).toRingHom (rayTheta hu)) =
      sweep hp d (cl q (rayTheta hu)) := fun _ => rfl
  rw [rayOrigin, cl_mul, cl_mul, cl_pow, t, t, map_add, map_add, map_nsmul,
    voice_shift_real hp χ (theta_real hu), voice_shift_real hp χ (theta_real hu),
    inv_inv, song_inv χ gN_gIU,
    ← Nat.cast_smul_eq_nsmul Z, comb, gTrace_apply]
  push_cast
  simp
  module

variable (hp : p.val ≠ 2) {χ : Ch p} {r : ℤ_[p]}

/-- `Aria.pitch` scalar: gauge factor times theta smoothing factor,
evaluated on the component. -/
def Steps (u : Gauss ℤ) (χ : Ch p) (r : Z) : Prop :=
  algebraMap Z (O p) r =
    (2 - song χ gIU - song χ gIU⁻¹) *
    (2 * gNorm u - song χ gIU - song χ gIU⁻¹)

include hp in
lemma comb_mul (hχ : χ.1 gIU ≠ 1) (hr : Steps u χ r) :
    comb u χ * r = trem χ gIU * knot u := by
  have hfour : (χ.1 gIU) ^ 4 = 1 := by rw [← map_pow, gIU_fourth, map_one]
  have hk := knot_mul u (χ.1 gIU) hfour (ch_apart hp χ gN_gIU hχ)
  rw [← map_inv] at hk
  have ht : trem χ gIU = 2 - gTrace (song χ gIU) := by
    rw [trem_eq χ gN_gIU]
    simp [gTrace_apply]
    ring
  rw [ht]
  apply (QuadraticAlgebra.algebraMap_inj (a := _) (b := _)).mp
  unfold Steps at hr
  rw [map_mul, hr, map_mul, comb, map_add, map_add, map_mul, map_sub,
    gTrace_in, ← song_inv χ gN_gIU, map_ofNat, map_natCast, map_natCast]
  rw [← hk, sub_add_eq_sub_sub, ← add_assoc, mul_left_comm]
  rfl

/-- Peel off gauge differences and undo smoothing. -/
lemma peel (hχ : χ.1 gIU ≠ 1) (hu : Quarter p u)
    (hr : Steps u χ r) (x : X)
    (hx : r • x = notch hp gIU ((Duplex.order p : Z) • voice hp χ (cl q (rayTheta hu)))) :
    (knot u : Z) • x = (Duplex.order p : Z) • voice hp χ (cl q (rayOrigin hu hp)) := by
  apply (trem_unit hp gN_gIU hχ).smul_left_cancel.mp
  rw [smul_smul, ← comb_mul hp hχ hr, ← smul_smul, hx, volume_end,
    part_notch (part_voice hp χ _) gN_gIU, voice_origin]
  module

include hp in
lemma knot_unit (hu : Quarter p u) : IsUnit (knot u : Z) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff]
  exact p.property.coprime_iff_not_dvd.mp (knot_coprime hu hp)

end

section

/-! ## The three isotypic groups and the finite balance -/

variable (hp : p.val ≠ 2) {u : Gauss ℤ}

/-- Orbit span of the ray origin. -/
abbrev ringY (hu : Quarter p u) : AddSubgroup X :=
  orbitY q (spin hp).symm (rayOrigin hu hp)

lemma shell_ringY (hu : Quarter p u) : Shell hp (ringY (n := n) hp hu) :=
  shell_orbitY hp (origin_real hu hp)

lemma ringY_le (hu : Quarter p u) : ringY hp hu ≤ U L q :=
  orbitY_le _ _ _ fun _ => (shell_U hp).stable _ _ (cl_mem_U q (rayOrigin_unit hu hp))

/-- Submodule given by character projection. -/
def partGroup (χ : Ch p) (H : AddSubgroup X) : Submodule Z X where
  __ := H.map (voice hp χ)
  smul_mem' z _ hx := volume_mem z hx

variable (n) in
/-- Projected singular classes. -/
abbrev upper (χ : Ch p) := partGroup hp χ (V L q)

variable (n) in
/-- Projected unit classes. -/
abbrev lowerUnit (χ : Ch p) := partGroup hp χ (U L q)

variable (n) in
/-- Projected orbit span. -/
abbrev ringUnit (hu : Quarter p u) (χ : Ch p) := partGroup (n := n) hp χ (ringY hp hu)

lemma upper_iff (χ : Ch p) {x : X} :
    x ∈ upper n hp χ ↔ x ∈ V L q ∧ Part hp χ x := by
  constructor
  · intro hx
    refine ⟨(shell_V hp).contains χ hx, ?_⟩
    obtain ⟨y, _, rfl⟩ := hx
    exact part_voice hp χ y
  · rintro ⟨hx, h⟩
    exact ⟨x, hx, voice_fix hp χ h⟩

lemma ringUnit_le (hu : Quarter p u) (χ : Ch p) (H : Submodule Z X) :
    ringUnit n hp hu χ ≤ H ↔ voice hp χ (cl q (rayOrigin hu hp)) ∈ H := by
  refine ⟨fun h => h ⟨_, orbitY_self _ _ _, rfl⟩, fun hy => ?_⟩
  change (ringY hp hu).map (voice hp χ) ≤ H.toAddSubgroup
  rw [AddSubgroup.map_le_iff_le_comap]
  apply orbitY_le
  intro d
  change voice hp χ (sweep hp d _) ∈ H
  rw [voice_shift_real hp χ (origin_real hu hp)]
  exact H.smul_mem _ hy

lemma ringUnit_test (hu : Quarter p u) (χ : Ch p)
    (x : X)
    (hx : (knot u : Z) • x = (Duplex.order p : Z) • voice hp χ (cl q (rayOrigin hu hp)))
    (H : Submodule Z X) :
    ringUnit n hp hu χ ≤ H ↔ x ∈ H := by
  rw [ringUnit_le]
  constructor
  · intro hy
    apply volume_unit (H := H.toAddSubgroup) (knot_unit hp hu)
    rw [hx]
    exact H.smul_mem _ hy
  · intro hy
    have hg : IsUnit (Duplex.order p : Z) := isUnit_card_label p hp
    apply volume_unit (H := H.toAddSubgroup) hg
    rw [← hx]
    exact H.smul_mem _ hy

/-- Index in the unit classes on this component. -/
def logIndex (hu : Quarter p u) (χ : Ch p) (m : ℕ) :=
  (ringUnit m hp hu χ).toAddSubgroup.relIndex (lowerUnit m hp χ).toAddSubgroup

/-- Index measuring the class group on this component. -/
def classIndex (χ : Ch p) (m : ℕ) :=
  (lowerUnit m hp χ).toAddSubgroup.relIndex (upper m hp χ).toAddSubgroup

private lemma positive (H K : AddSubgroup X) [Finite K] (f : AddMonoid.End X) :
    0 < (H.map f).relIndex (K.map f) := by
  have := finite_map K f
  unfold AddSubgroup.relIndex AddSubgroup.index
  exact Nat.card_pos

/-- The two simultaneous counts stabilize and agree. -/
theorem score (hu : Quarter p u) {b : Δ} (hb : Anchors p b) [Fintype (Choir b)] :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∏ i : Choir b, logIndex hp hu i.1 m = c ∧
      ∏ i : Choir b, classIndex hp i.1 m = c := by
  obtain ⟨c, h⟩ := ray_balances hu hp hb
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := h.exists
    rw [← hm.1]
    exact positive _ _ _
  · filter_upwards [h] with m hm
    have oct := (shell_U (n := m) hp).octave hb.norm
    constructor
    · exact (((shell_ringY hp hu).octave hb.norm).prod_index oct (ringY_le hp hu)).trans hm.1
    · exact (oct.prod_index ((shell_V hp).octave hb.norm) (U_le _)).trans hm.2

end

/-! ## Isotypic stable image -/

variable {m : ℕ}

/-- Class reduction map. -/
def decay (h : n ≤ m) : Skin p m →ₗ[Z] X where
  __ := lower (pow_dvd_pow p.val h)
  map_smul' := volume_lower h

lemma decay_cl (h : n ≤ m) (x : Lˣ) :
    decay h (cl (p.val ^ m) x) = cl q x := rfl

lemma decay_flip (h : n ≤ m) (x : Skin p m) :
    decay h (flip x) = flip (decay h x) := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  rw [wake_cl, decay_cl, decay_cl, wake_cl]

variable (hp : p.val ≠ 2)

lemma decay_sweep (h : n ≤ m) (d : Δ) (x : Skin p m) :
    decay h (sweep hp d x) = sweep hp d (decay h x) := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  rw [sweep_cl, decay_cl, decay_cl, sweep_cl]

lemma decay_voice (h : n ≤ m) (χ : Ch p) (x : Skin p m) :
    decay h (voice hp χ x) = voice hp χ (decay h x) := by
  simp only [voice_apply, map_smul, map_sum, map_sub, decay_sweep, decay_flip]

/-- Reducing from high precision cuts out exactly the units. -/
theorem decay_upper (χ : Ch p) (t : ℕ) :
    ∀ᶠ s in atTop, ∀ h : t ≤ s,
      (upper s hp χ).map (decay h) = lowerUnit t hp χ := by
  filter_upwards [low_water L p t] with s e
  intro h
  have he : (V L _).map (decay (p := p) h).toAddMonoidHom = U L _ := e.choose_spec
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hm : decay h x ∈ U L _ := he ▸ (V L _).mem_map_of_mem _ hx
    exact ⟨_, hm, (decay_voice hp h χ x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := he.symm.le hx
    exact ⟨_, ⟨_, hy, rfl⟩, decay_voice hp h χ y⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance
