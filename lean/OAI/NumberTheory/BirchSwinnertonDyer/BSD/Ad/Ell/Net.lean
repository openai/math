module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Exit.Exit

/-!
## Quantitative elliptic geometry for exit

Comparison of coordinate sizes and distance to the lattice;
auxiliary arithmetic with integral vectors.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open Metric Set
open scoped UpperHalfPlane

structure Bounded (τ : ℍ) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  bound (v : V) : ‖ell τ v‖ ≤ L * ‖v‖
  symm_bound (z : ℂ) : ‖(ell τ).symm z‖ ≤ L * ‖z‖

lemma Bounded.rev {τ : ℍ} {L : ℝ} (h : Bounded τ L) (v : V) :
    ‖v‖ ≤ L * ‖ell τ v‖ := by simpa using h.symm_bound (ell τ v)

lemma Bounded.pos {τ : ℍ} {L : ℝ} (h : Bounded τ L) : 0 < L :=
  lt_of_lt_of_le zero_lt_one h.one_le

lemma Bounded.mono {τ : ℍ} {L L' : ℝ} (h : Bounded τ L) (le : L ≤ L') :
    Bounded τ L' where
  one_le := h.one_le.trans le
  bound v := (h.bound v).trans (by gcongr)
  symm_bound z := (h.symm_bound z).trans (by gcongr)



lemma exists_bounded {K : Set ℍ} (hK : IsCompact K) :
    ∃ L ≥ 1, ∀ τ ∈ K, Bounded τ L := by
  obtain ⟨A,hA⟩ := (hK.prod (isCompact_sphere (0:V) 1)).exists_bound_of_continuousOn
    (f := fun p => ell p.1 p.2) (by fun_prop)
  obtain ⟨B,hB⟩ := (hK.prod (isCompact_sphere (0:ℂ) 1)).exists_bound_of_continuousOn
    (f := fun p => (ell p.1).symm p.2)
    (continuous_ell_symm continuous_fst continuous_snd).continuousOn
  let L := max 1 (max A B)
  have hL : 1 ≤ L := le_max_left ..
  have h0 : 0 ≤ L := by linarith
  refine ⟨L,hL,fun τ hτ => ⟨hL,?_,?_⟩⟩
  · have h : ‖(ell τ).toContinuousLinearMap‖ ≤ L := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm h0
      intro v hv
      exact (hA (τ,v) ⟨hτ, mem_sphere_zero_iff_norm.mpr hv⟩).trans (by simp [L])
    exact fun v => ((ell τ).toContinuousLinearMap.le_opNorm v).trans (by gcongr)
  · have h : ‖(ell τ).symm.toContinuousLinearMap‖ ≤ L := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm h0
      intro z hz
      exact (hB (τ,z) ⟨hτ, mem_sphere_zero_iff_norm.mpr hz⟩).trans (by simp [L])
    exact fun z => ((ell τ).symm.toContinuousLinearMap.le_opNorm z).trans (by gcongr)

def lattice (τ : ℍ) : Set ℂ := range (fun n => ell τ (zcast n))

lemma lattice_nonempty (τ : ℍ) : (lattice τ).Nonempty := range_nonempty _

variable {τ : ℍ} {L : ℝ}

lemma lattice_eq (τ : ℍ) :
    lattice τ = {z | dlat ((ell τ).symm z) = 0} := by
  ext z
  rw [_root_.Set.mem_ofPred, dlat_eq_zero]
  exact exists_congr fun n => by rw [ContinuousLinearEquiv.symm_apply_eq, eq_comm]

lemma lattice_closed (τ : ℍ) : IsClosed (lattice τ) := by
  rw [lattice_eq]
  exact isClosed_eq (continuous_dlat.comp (ell τ).symm.continuous) continuous_const

lemma lattice_attain (τ : ℍ) (z : ℂ) :
    ∃ n, ‖z - ell τ (zcast n)‖ = infDist z (lattice τ) := by
  obtain ⟨_,⟨n,rfl⟩,he⟩ :=
    (lattice_closed τ).exists_infDist_eq_dist (lattice_nonempty τ) z
  exact ⟨n,by rw [he, dist_eq_norm]⟩

lemma Bounded.lattice_le (h : Bounded τ L) (v : V) :
    infDist (ell τ v) (lattice τ) ≤ L * dlat v := by
  obtain ⟨n,hn⟩ := dlat_attain v
  have hn' : ell τ (zcast n) ∈ lattice τ := ⟨n,rfl⟩
  apply (infDist_le_dist_of_mem hn').trans
  rw [hn, dist_eq_norm, ← map_sub]
  apply h.bound

lemma Bounded.dlat_le (h : Bounded τ L) (v : V) :
    dlat v ≤ L * infDist (ell τ v) (lattice τ) := by
  obtain ⟨n,hn⟩ := lattice_attain τ (ell τ v)
  rw [← hn, ← map_sub]
  exact (Ell.dlat_le v n).trans (h.rev _)

lemma Bounded.net (h : Bounded τ L) : Exit.Net (lattice τ) L where
  one_le := h.one_le
  nonempty := lattice_nonempty τ
  closed := lattice_closed τ
  bound z := by
    obtain ⟨v,rfl⟩ := (ell τ).surjective z
    exact (h.lattice_le v).trans (mul_le_of_le_one_right h.pos.le
      ((dlat_le_half v).trans (by norm_num)))


/-! ### Integral and fractional parts -/

@[simp] lemma zcast_inj {n m : Z} : zcast n = zcast m ↔ n = m := by
  simp [funext_iff]

lemma zcast_zsmul (k : ℤ) (n : Z) :
    zcast (k • n) = (k:ℝ) • zcast n := by rw [Int.cast_smul_eq_zsmul, map_zsmul]
lemma zcast_nsmul (k : ℕ) (n : Z) :
    zcast (k • n) = (k:ℝ) • zcast n := by rw [Nat.cast_smul_eq_nsmul, map_nsmul]

def floors (v : V) : Z := fun i => ⌊v i⌋

@[simp] lemma floors_apply (v : V) (i) : floors v i = ⌊v i⌋ := by rfl

@[simp] lemma floors_zero : floors 0 = 0 := by ext; simp
@[simp] lemma floors_zcast (n : Z) : floors (zcast n) = n := by ext; simp
@[simp] lemma floors_add_zcast (v : V) (n : Z) :
    floors (v + zcast n) = floors v + n := by ext; simp
@[simp] lemma floors_sub_zcast (v : V) (n : Z) :
    floors (v - zcast n) = floors v - n := by ext; simp

def frac (v : V) : V := fun i => Int.fract (v i)

lemma frac_apply (v : V) (i) : frac v i = Int.fract (v i) := by rfl
lemma frac_def (v : V) : frac v = v - zcast (floors v) := by ext; simp [frac_apply]
lemma zcast_add_frac (v : V) : zcast (floors v) + frac v = v := by simp [frac_def]
lemma frac_add_cast (v : V) : frac v + zcast (floors v) = v := by simp [frac_def]

@[simp] lemma frac_zero : frac 0 = 0 := by simp [frac_def]
@[simp] lemma frac_zcast (n : Z) : frac (zcast n) = 0 := by simp [frac_def]
@[simp] lemma frac_add_zcast (v : V) (n : Z) :
    frac (v + zcast n) = frac v := by simp [frac_def]
@[simp] lemma frac_sub_zcast (v : V) (n : Z) :
    frac (v - zcast n) = frac v := by simp [frac_def]
@[simp] lemma floors_frac (v : V) : floors (frac v) = 0 := by simp [frac_def]
@[simp] lemma frac_frac (v : V) : frac (frac v) = frac v := by simp [frac_def]

lemma frac_eq {v w : V} : frac v = frac w ↔ ∃ n, v = w + zcast n := by
  constructor
  · intro h
    refine ⟨floors v - floors w, ?_⟩
    rw [map_sub]
    simp only [frac_def] at h
    linear_combination (norm := abel) h
  · rintro ⟨_,rfl⟩
    simp

lemma eq_of_frac_of_floors {v w : V} (hf : frac v = frac w) (hn : floors v = floors w) :
    v = w := by rw [← zcast_add_frac v, hf, hn, zcast_add_frac]

lemma norm_frac_le (v : V) : ‖frac v‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by
    rw [frac_apply, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le)
lemma norm_floors_le (v : V) : ‖zcast (floors v)‖ ≤ ‖v‖ + 1 := by
  have h := norm_sub_le v (frac v)
  rw [frac_def, sub_sub_cancel, ← frac_def] at h
  exact h.trans (by gcongr; apply norm_frac_le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
