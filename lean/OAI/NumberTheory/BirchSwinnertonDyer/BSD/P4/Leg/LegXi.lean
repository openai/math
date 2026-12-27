module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Freq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Mer.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase

/-! # Leg equations

A signed leg divisor gives a phase-dependent meromorphic unit, by
products of the cyclotomic leg equations at the indicated multiplicities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg

open Common.Hodge P3 Disk _root_.MeasureTheory MeasureTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.MeasureTheory.SimpleFunc (mapRingHom)

variable {p : Nat.Primes}

lemma profile_exists (p) (x : Leg) :
    ∃ f : SimpleFunc (Phase p) (ℤ →₀ ℤ), ∀ q j, f q j = x (freqVal q j) := by
  have pos {a b} (h : a ≤ b) :
      ∃ f : SimpleFunc (Phase p) (ℤ →₀ ℤ), ∀ q j, f q j = band a b (freqVal q j) := by
    refine ⟨(freqs p a b).map (fun s => Finsupp.onFinset s
      (fun j => if j ∈ s then 1 else 0) (by simp)), ?_⟩
    intro q j
    simp [mem_freqs, Set.mem_Ico, band_apply_of_le h]
  induction x using Leg.induction with
  | zero => exact ⟨0, by simp⟩
  | add a b x h =>
    obtain ⟨f, hf⟩ := h
    rcases le_total a b with hab | hab
    · obtain ⟨g, hg⟩ := pos hab
      exact ⟨g + f, by simp [hg, hf]⟩
    · obtain ⟨g, hg⟩ := pos hab
      rw [← neg_band]
      exact ⟨-g + f, fun q j => by rw [add_apply, neg_apply]; simp [hg, hf]⟩

/-- Multiplicities along each phase. -/
def profile (p) (x : Leg) : SimpleFunc (Phase p) (ℤ →₀ ℤ) :=
  (profile_exists p x).choose

variable (n : ℕ) (x y : Leg) (q : Phase p)

lemma profile_apply (j : ℤ) : x.profile p q j = x (freqVal q j) :=
  (profile_exists p x).choose_spec q j

lemma profile_band {a b} (h : a ≤ b) (j) :
    profile p (band a b) q j = if j ∈ freqs p a b q then 1 else 0 := by
  simp [profile_apply, mem_freqs, band_apply_of_le h, Set.mem_Ico]

lemma support_profile_band {a b} (h : a ≤ b) :
    (profile p (band a b) q).support = freqs p a b q := by
  ext; simp [profile_band q h]

lemma profile_nonneg {x : Leg} (hx : 0 ≤ x) (j) : 0 ≤ x.profile p q j := by
  rw [profile_apply]; exact nonneg_def.mp hx _

variable (p)

@[simp] lemma profile_zero : profile p 0 = 0 := by ext; simp [profile_apply]
@[simp] lemma profile_add : profile p (x+y) = x.profile p + y.profile p := by
  ext; simp [profile_apply]
@[simp] lemma profile_neg : profile p (-x) = -x.profile p := by ext; simp [profile_apply]

/-- Cyclotomic product for positive part. -/
def xi (p) (x : Leg) : SimpleFunc (Phase p) (AInf p) :=
  (x.profile p).map fun f => f.prod fun j e => AInf.xi p j ^ e.toNat

@[simp] lemma xi_zero : xi p 0 = 1 := by ext; simp [xi]

variable {p}

lemma xi_prod {s : Finset ℤ} (hs : (x.profile p q).support ⊆ s) :
    x.xi p q = ∏ j ∈ s, AInf.xi p j ^ (x.profile p q j).toNat :=
  Finsupp.prod_of_support_subset _ hs (fun j e => AInf.xi p j ^ e.toNat) (by simp)

lemma xi_band {a b} (h : a ≤ b) :
    (band a b).xi p q = AInf.xiProd p (freq p a q) (freq p b q) := by
  rw [xi_prod _ q (support_profile_band q h).subset]
  exact Finset.prod_congr rfl fun j hj => by simp [profile_band q h, freqs_apply, hj]

@[simp] lemma xi_of_nonpos {x : Leg} (hx : x ≤ 0) : x.xi p = 1 := by
  ext q
  refine Finset.prod_eq_one ?_
  intro j _
  have hj : x.profile p q j ≤ 0 := by
    rw [profile_apply]; simpa using le_def.mp hx (freqVal q j)
  simp only [Int.toNat_of_nonpos hj, pow_zero]

lemma xi_add (p) {x y : Leg} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y).xi p = x.xi p * y.xi p := by
  ext q
  have hu : ((x+y).profile p q).support ⊆
      (x.profile p q).support ∪ (y.profile p q).support := by
    rw [profile_add]
    exact Finsupp.support_add
  rw [SimpleFunc.mul_apply, xi_prod _ _ hu,
    xi_prod x _ (s := (x.profile p q).support ∪ (y.profile p q).support)
      Finset.subset_union_left,
    xi_prod y _ (s := (x.profile p q).support ∪ (y.profile p q).support)
      Finset.subset_union_right,
    ← Finset.prod_mul_distrib]
  simp only [profile_add, SimpleFunc.add_apply, Finsupp.add_apply,
    Int.toNat_add (profile_nonneg q hx _) (profile_nonneg q hy _), pow_add]

lemma xi_nsmul (p) {x : Leg} (hx : 0 ≤ x) (n : ℕ) :
    (n • x).xi p = x.xi p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, xi_add p (nsmul_nonneg hx _) hx, ih, pow_succ]

variable (p)

/-- Cyclotomic d at each cutoff. -/
def d (p) (a : ℝ) : (SimpleFunc (Phase p) (Mer p))ˣ where
  val := (freq p a).map fun j => (Mer.dUnit p j).val
  inv := (freq p a).map fun j => ((Mer.dUnit p j)⁻¹).val
  val_inv := by ext; exact Units.mul_inv _
  inv_val := by ext; exact Units.inv_mul _

def xiMer (p) (x : Leg) : (SimpleFunc (Phase p) (Mer p))ˣ :=
  (mass (fun a => Additive.ofMul (d p a)) x).toMul

@[simp] lemma xiMer_zero : xiMer p 0 = 1 := by simp [xiMer]
@[simp] lemma xiMer_add : xiMer p (x+y) = xiMer p x * xiMer p y := by simp [xiMer]
@[simp] lemma xiMer_neg : xiMer p (-x) = (xiMer p x)⁻¹ := by simp [xiMer]
lemma xiMer_band (a b) : xiMer p (band a b) = d p b / d p a := by simp [xiMer]

lemma of_xi {x : Leg} (hx : 0 ≤ x) :
    mapRingHom (Mer.of p) (x.xi p) = (xiMer p x).val := by
  refine induction_nonneg hx ?_ ?_
  · rw [xi_zero, map_one, xiMer_zero, Units.val_one]
  · intro a b x hab hx ih
    rw [xi_add p (band_nonneg.mpr hab.le) hx, map_mul, ih, xiMer_add, Units.val_mul]
    congr 1
    apply (d p a).mul_left_inj.mp
    rw [xiMer_band, ← Units.val_mul, div_mul_cancel]
    ext q
    change Mer.of p ((band a b).xi p q) * Mer.of p (AInf.d p _) = _
    rw [xi_band q hab.le, mul_comm, ← map_mul, AInf.d_mul_xiProd p (freq_mono q hab.le)]
    rfl

def xiA (p) (n) (x : Leg) : SimpleFunc (Phase p) (WInt p n) :=
  mapRingHom (WInt.map p n) (x.xi p)

def xiL (p) (n) (x : Leg) : (SimpleFunc (Phase p) (WLoc p n))ˣ :=
  Units.map (mapRingHom (Mer.toWLoc p n)).toMonoidHom (xiMer p x)

lemma incl_xiA {x : Leg} (hx : 0 ≤ x) :
    (phasePeriod p n).incl (xiA p n x) = (xiL p n x).val := by
  change _ = mapRingHom (Mer.toWLoc p n) (xiMer p x).val
  rw [← of_xi p hx]
  ext q
  exact (WLoc.ι_map _).trans (Mer.toWLoc_of ..).symm

@[simp] lemma xiA_zero : xiA p n 0 = 1 := by rw [xiA, xi_zero, map_one]
lemma xiA_add {x y : Leg} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    xiA p n (x+y) = xiA p n x * xiA p n y := by
  unfold xiA
  rw [xi_add p hx hy, map_mul]

lemma xiA_nsmul {x : Leg} (hx : 0 ≤ x) (m : ℕ) : xiA p n (m • x) = xiA p n x ^ m := by
  unfold xiA
  rw [xi_nsmul p hx, map_pow]

@[simp] lemma xiL_zero : xiL p n 0 = 1 := by rw [xiL, xiMer_zero, map_one]
@[simp] lemma xiL_add : xiL p n (x+y) = xiL p n x * xiL p n y := by simp [xiL]
@[simp] lemma xiL_neg : xiL p n (-x) = (xiL p n x)⁻¹ := by simp [xiL]

@[simp] lemma xiL_sub : xiL p n (x-y) = xiL p n x / xiL p n y := by
  rw [sub_eq_add_neg, xiL_add, xiL_neg, div_eq_mul_inv]

lemma xiA_dvd {x y : Leg} (hx : 0 ≤ x) (hy : x ≤ y) :
    xiA p n x ∣ xiA p n y :=
  ⟨_, by simpa using xiA_add p n hx (sub_nonneg.mpr hy)⟩

lemma xiA_cofinal {x : Leg} (hx : 0 ≤ x) :
    ∃ k : ℕ, xiA p n x ∣ (phasePeriod p n).z ^ k := by
  obtain ⟨k, a, ha⟩ := (phasePeriod p n).clear ((xiL p n x)⁻¹).val
  refine ⟨k, a, phasePeriod_injective ?_⟩
  rw [map_pow, map_mul, incl_xiA p n hx, ← ha, mul_left_comm, Units.mul_inv, mul_one]

variable {n}

lemma reduce_xiA {m} (h : m ≤ n) :
    mapRingHom (WInt.reduce h) (xiA p n x) = xiA p m x := by
  ext; exact WInt.reduce_map ..

lemma reduce_xiL {m} (h : m ≤ n) :
    mapRingHom (WLoc.reduce h) (xiL p n x).val = (xiL p m x).val := by
  ext; exact Mer.reduce_toWLoc p _ h _

lemma reduce_xiL_inv {m} (h : m ≤ n) :
    mapRingHom (WLoc.reduce h) ((xiL p n x)⁻¹).val = ((xiL p m x)⁻¹).val := by
  ext; exact Mer.reduce_toWLoc p _ h _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
