module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.FundamentalImpl

/-!
# Fundamental exact sequence of period rings

    0 → ℚ_p → B_cris^{φ=1} → B_dR / B_dR^+ → 0

The surjectivity follows easily from the logarithms.
The kernel statement is proved separately.

We also include some continuity lemmas for period families.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {p : Nat.Primes}

lemma ACris.phi_isLift (p : Nat.Primes) :
    ACris.LiftPhi (ACris.phi (p := p)).toRingHom := ACris.phi_ainf

lemma ACris.phi_logTeich {x : TiltInt p} (hx : Principal x) :
    phi (logTeich x) = p * logTeich x :=
  (phi_isLift p).map_logTeich hx

namespace BDR

lemma fundamental_inj {x : BDR p} (h : x ∈ cris p) (hf : phi x = x) (hx : x ∈ plus p) :
    ∃ c : ℚ_[p], algebraMap _ _ c = x := by
  exact fundamental_inj_aux h hf hx

lemma exists_phi_p (x : Cp p) :
    ∃ y ∈ cris p, phi y = p * y ∧ y ∈ plus p ∧ residue y = x := by
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm ℚ_[p] ‖x‖
  have hc' : 0 < ‖c‖ := lt_of_le_of_lt (norm_nonneg x) hc
  let z : CpInt p := ⟨c⁻¹ • x, by
    change ‖_‖ ≤ 1
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ hc', mul_one]
    exact hc.le⟩
  let b := c / (p : ℚ_[p])^2
  obtain ⟨a,ha,h⟩ := ACris.exists_logTeich (dvd_mul_right _ z)
  refine ⟨b • algebraMap _ _ (ACris.logTeich a), (cris p).smul_mem
    (acris_cris p (ACris.mem p _)) _, ?_, ?_, ?_⟩
  · rw [map_smul, ← ACris.algebraMap_phi, ACris.phi_logTeich ha, map_mul, map_natCast,
        mul_smul_comm]
  · rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), ← algebraMap.smul]
    exact ⟨_,rfl⟩
  · rw [LinearMap.map_smul_of_tower, IsScalarTower.algebraMap_apply _ (BDRPlus p),
        residue_plus, ← ACris.θ_val, h]
    change b • ((p : Cp p)^2 * (c⁻¹ • x)) = x
    have hp : (p : Cp p) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
    have hc'' : algebraMap _ (Cp p) c ≠ 0 := (map_ne_zero _).mpr (norm_pos_iff.mp hc')
    simp only [b, Algebra.smul_def, map_div₀, map_pow, map_natCast, map_inv₀]
    field_simp

lemma fundamental_simple (x : Cp p) :
    ∃ y ∈ cris p, phi y = y ∧ y * t p ∈ plus p ∧ residue (y * t p) = x := by
  obtain ⟨z,hz,hf,hp,h⟩ := exists_phi_p x
  let y := z * (t p)⁻¹
  have hy := (cris p).mul_mem hz (t_inv_mem_cris p)
  have he : y * t p = z := inv_mul_cancel_right₀ (t_ne_zero p) _
  refine ⟨y,hy,?_,he.symm ▸ hp, by rw [he, h]⟩
  apply mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero) (t_ne_zero p))
  rw [mul_left_comm y, he, ← phi_t, ← phi_mul (cris_le_st p hy) (t_mem_st p), he, hf]

lemma fundamental_pole (x : Cp p) {i : ℤ} (hi : i ≤ -1) :
    ∃ y ∈ cris p, phi y = y ∧ y ∈ fil p i ∧ residue (y / t p ^ i) = x := by
  induction i, hi using Int.leInductionDown with
  | base =>
    simpa only [mem_fil, zpow_neg, zpow_one, div_inv_eq_mul] using fundamental_simple x
  | pred i _ ih =>
    obtain ⟨y,hy,hfy,hpy,h⟩ := ih
    obtain ⟨z,hz,hfz,hpz,h'⟩ := fundamental_simple (1 : Cp p)
    rw [mem_fil] at hpy
    refine ⟨y*z,(cris p).mul_mem hy hz, ?_, ?_⟩
    · rw [phi_mul (cris_le_st p hy) (cris_le_st p hz), hfy, hfz]
    · rw [mem_fil, zpow_sub₀ (t_ne_zero p), zpow_one, div_div_eq_mul_div, mul_assoc,
          ← div_mul_eq_mul_div]
      exact ⟨(plus p).mul_mem hpy hpz, by rw [residue_mul hpy hpz, h, h', mul_one]⟩

lemma fundamental_surj (x : BDR p) :
    ∃ y ∈ cris p, phi y = y ∧ y - x ∈ plus p := by
  obtain ⟨i,hi,hx⟩ : ∃ i ≤ 0, x ∈ fil p i := by
    obtain ⟨i,h⟩ := exists_fil x
    exact ⟨_,min_le_right i 0,fil_anti p (min_le_left ..) h⟩
  induction i, hi using Int.leInductionDown generalizing x with
  | base =>
    exact ⟨0,(cris p).zero_mem,map_zero _, (plus p).sub_mem (plus p).zero_mem
      ((mem_fil_zero _).mp hx)⟩
  | pred i hi ih =>
    obtain ⟨y,hy,hf,hpy,h⟩ :=
      fundamental_pole (residue (x / t p ^ (i-1))) (show i-1 ≤ -1 by omega)
    have hm : x-y ∈ fil p i := by
      have := residue_div_t_eq_zero_iff ((fil p _).sub_mem hx hpy)
      rw [sub_add_cancel, sub_div, map_sub, h, sub_self] at this
      exact this.mp rfl
    obtain ⟨z,hz,hfz,h⟩ := ih _ hm
    exact ⟨z+y,(cris p).add_mem hz hy,by rw [map_add, hfz, hf],by rwa [← sub_sub_eq_add_sub]⟩

/-! ### Continuous families -/

variable {X : Type*} [TopologicalSpace X]

/-- Continuous family of B_dR elements, in the sense
of bounded pole and continuous in all finite jets.
Useful e.g. to prove continuity in the kernel of the fundamental sequence. -/
@[expose] def Family (f : X → BDR p) : Prop :=
  ∃ (n : ℕ) (a : X → BDRPlus p),
    (∀ x, algebraMap _ _ (a x) = t p ^ n * f x) ∧
    ∀ m, Continuous fun x => algebraMap _ (Jet p m) (a x)

namespace Family

variable {f g : X → BDR p}

lemma congr (hf : Family f) (h : ∀ x, f x = g x) : Family g := funext h ▸ hf

lemma of_plus {a : X → BDRPlus p}
    (ha : ∀ m, Continuous fun x => algebraMap _ (Jet p m) (a x)) :
    Family (fun x => algebraMap _ (BDR p) (a x)) :=
  ⟨0,a,by simp,ha⟩

lemma const (c : BDR p) : Family (fun _ : X => c) := by
  obtain ⟨i,hi⟩ := exists_fil c
  let n := (-i).toNat
  have h := fil_anti p (show -(n : ℤ) ≤ i by unfold n; omega) hi
  rw [mem_fil, zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm, mem_plus] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨n,fun _ => a,fun _ => ha,fun _ => continuous_const⟩

lemma mul (hf : Family f) (hg : Family g) : Family (fun x => f x * g x) := by
  obtain ⟨n,a,ha,ca⟩ := hf
  obtain ⟨m,b,hb,cb⟩ := hg
  refine ⟨n+m,fun x => a x * b x,fun x => ?_,fun k => ?_⟩
  · rw [map_mul, ha, hb, mul_mul_mul_comm, ← pow_add]
  · simp only [map_mul]
    exact (ca k).mul (cb k)

lemma neg (hf : Family f) : Family (fun x => -f x) :=
  ((const (-1 : BDR p)).mul hf).congr fun _ => neg_one_mul _

lemma add (hf : Family f) (hg : Family g) : Family (fun x => f x + g x) := by
  obtain ⟨n,a,ha,ca⟩ := hf
  obtain ⟨m,b,hb,cb⟩ := hg
  refine ⟨n+m,fun x => BDRPlus.t p ^ m * a x + BDRPlus.t p ^ n * b x,fun x => ?_,fun k => ?_⟩
  · simp only [map_add, map_mul, map_pow, ha, hb, pow_add]
    rw [← t, mul_left_comm _ (_ ^ n), ← mul_assoc, ← mul_assoc, ← mul_add]
  · simp only [map_add, map_mul]
    exact (continuous_const.mul (ca k)).add (continuous_const.mul (cb k))

lemma sub (hf : Family f) (hg : Family g) : Family (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} {s : Finset ι} {u : ι → X → BDR p}
    (h : ∀ i ∈ s, Family (u i)) :
    Family (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma gal (hf : Family f) {σ : X → Gp p} (hc : Continuous σ) :
    Family (fun x => σ x • f x) := by
  obtain ⟨n,a,ha,ca⟩ := hf
  refine ⟨n,fun x => (chiQp p (σ x) ^ n)⁻¹ • (σ x • a x),fun x => ?_,fun m => ?_⟩
  · rw [algebraMap.smul, algebraMap.smul', ha, smul_mul', ← zpow_natCast, ← zpow_natCast,
        smul_t_zpow, smul_mul_assoc, inv_smul_smul₀ (chiQp_zpow_ne_zero _ _)]
  · simp only [algebraMap.smul, Jet.algebraMap_smul]
    exact ((((continuous_chiQp p).comp hc).pow n).inv₀ (fun x =>
      pow_ne_zero _ (chiQp_ne_zero _))).smul (hc.smul (ca m))

lemma continuous_residue (hf : Family f) (h : ∀ x, f x ∈ plus p) :
    Continuous (fun x => residue (f x)) := by
  obtain ⟨n,a,ha,ca⟩ := hf
  rw [(Jet.isClosedEmbedding_last p n).isInducing.continuous_iff, Function.comp_def]
  refine (ca (n+1)).congr fun x => ?_
  obtain ⟨b,hb⟩ := (mem_plus p _).mp (h x)
  rw [← hb, residue_plus, Jet.last_of_θ]
  refine congrArg _ (BDRPlus.inj p ?_)
  rw [ha, map_mul, map_pow, hb]; rfl

lemma embedded (K : Embedded p) (c : X → K) :
    Family (fun x => algebraMap _ (BDR p) (c x)) ↔ Continuous c := by
  constructor
  · intro hf
    have h := hf.continuous_residue (fun x => by
      rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p)]
      exact (plus p).algebraMap_mem _)
    simp only [Embedded.residue_algebraMap] at h
    have hi : Isometry (algebraMap K (Cp p)) := isometry_iff_dist_eq.mpr fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_algebraMap']
    exact hi.isEmbedding.isInducing.continuous_iff.mpr h
  · intro hc
    simp only [IsScalarTower.algebraMap_apply K (BDRPlus p) (BDR p)]
    refine of_plus fun m => ?_
    simp only [← IsScalarTower.algebraMap_apply]
    exact (Jet.continuous_algebraMap p m K).comp hc

lemma padic (c : X → ℚ_[p]) :
    Family (fun x => algebraMap _ (BDR p) (c x)) ↔ Continuous c :=
  embedded (Hodge.embedded p) c

lemma smul (hf : Family f) {c : X → ℚ_[p]} (hc : Continuous c) :
    Family (fun x => c x • f x) :=
  (((padic c).mpr hc).mul hf).congr fun _ => (Algebra.smul_def ..).symm

end Family
end BDR
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
