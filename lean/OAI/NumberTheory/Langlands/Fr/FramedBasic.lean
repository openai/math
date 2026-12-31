module

public import OAI.NumberTheory.Langlands.FramedDefs

/-! Elementary frame algebra -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p

local notation "L" => Witt.Laurent p (unitBall (Tilt p (Cp p)))

variable {d e : ℝ} {x y : FrameC p}

lemma ideal_anti (h : d ≤ e) : ideal p e ≤ ideal p d :=
  Witt.Frame.ideal_anti (div_le_div_of_nonneg_right h (logP_pos p).le)

def intRing (p : ℕ) [Fact p.Prime] (d : ℝ) : Subring (FrameC p) :=
  let f := Ideal.Quotient.mk (ideal p d)
  ((f.comp (algebraMap (AinfC p) (FrameC p))).range).comap f

lemma mem_intRing : x ∈ intRing p d ↔ IsInt d x := by
  refine exists_congr fun a => ?_
  rw [RingHom.comp_apply, eq_comm, Ideal.Quotient.eq]

lemma IsInt.add (hx : IsInt d x) (hy : IsInt d y) : IsInt d (x + y) :=
  mem_intRing.mp (add_mem (mem_intRing.mpr hx) (mem_intRing.mpr hy))

lemma IsInt.sub (hx : IsInt d x) (hy : IsInt d y) : IsInt d (x - y) :=
  mem_intRing.mp (sub_mem (mem_intRing.mpr hx) (mem_intRing.mpr hy))

lemma IsInt.mul (hx : IsInt d x) (hy : IsInt d y) : IsInt d (x * y) :=
  mem_intRing.mp (mul_mem (mem_intRing.mpr hx) (mem_intRing.mpr hy))

lemma IsInt.pow (hx : IsInt d x) (n : ℕ) : IsInt d (x ^ n) :=
  mem_intRing.mp (pow_mem (mem_intRing.mpr hx) n)

@[simp] lemma isInt_zero : IsInt d (0 : R) := mem_intRing.mp (zero_mem _)
@[simp] lemma isInt_one : IsInt d (1 : R) := mem_intRing.mp (one_mem _)
@[simp] lemma isInt_natCast (n : ℕ) : IsInt d (n : R) := mem_intRing.mp (natCast_mem _ _)

@[simp] lemma isInt_algebraMap (a : A) : IsInt d (algebraMap A R a) :=
  ⟨a, by simp⟩

lemma isInt_of_mem (h : x ∈ ideal p d) : IsInt d x :=
  ⟨0, by simpa⟩

lemma IsInt.mono (hx : IsInt d x) (h : e ≤ d) : IsInt e x :=
  hx.imp fun _ h' => ideal_anti h h'

@[simp] lemma algebraMap_padic (a : ℤ_[p]) :
    algebraMap A R (algebraMap _ A a) = algebraMap ℚ_[p] R a := by
  rw [IsScalarTower.algebraMap_apply A L, IsScalarTower.algebraMap_apply ℚ_[p] L,
    ← IsScalarTower.algebraMap_apply]
  exact congrArg _ (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L a)

set_option backward.isDefEq.respectTransparency.types false in
lemma isInt_padic {a : ℚ_[p]} (h : ‖a‖ ≤ 1) : IsInt d (algebraMap _ R a) := by
  simpa using isInt_algebraMap (d := d) (algebraMap ℤ_[p] A (⟨a,h⟩ : ℤ_[p]))

open Filter

lemma eventually_isInt (x : R) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, IsInt d ((p : R)^n * x) := by
  obtain ⟨y, hy⟩ := Witt.Frame.approx x (d / logP p)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : A) y
  have he := congrArg (algebraMap L R) ha
  rw [map_mul, map_natCast, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply,
    mul_comm] at he
  have hn : IsInt d ((p : R)^n * x) := by
    refine ⟨a, ?_⟩
    rw [← he, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hy
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc]
  exact ((isInt_natCast _).pow _).mul hn

lemma isInt_sum (s : Finset ι) {f : ι → R} (h : ∀ i ∈ s, IsInt d (f i)) :
    IsInt d (∑ i ∈ s, f i) := by
  apply mem_intRing.mp
  exact sum_mem (fun i hi => mem_intRing.mpr (h i hi))

section

variable {τ : Type} {m : Matrix ι κ (FrameC p)}

lemma IntM.mono (hm : IntM d m) (h : e ≤ d) : IntM e m :=
  fun i j => (hm i j).mono h

lemma IntM.mul [Fintype κ] {n : Matrix κ τ R} (hm : IntM d m) (hn : IntM d n) :
    IntM d (m * n) :=
  fun i j => isInt_sum _ fun k _ => (hm i k).mul (hn k j)

@[simp] lemma intM_one [DecidableEq ι] : IntM d (1 : Matrix ι ι R) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma IntM.det [Fintype ι] [DecidableEq ι] {m : Matrix ι ι R} (hm : IntM d m) :
    IsInt d m.det := by
  let n : Matrix ι ι (intRing p d) := of fun i j => ⟨_, mem_intRing.mpr (hm i j)⟩
  change IsInt d (((intRing p d).subtype.mapMatrix n).det)
  rw [← RingHom.map_det]
  exact mem_intRing.mp n.det.prop

lemma intM_padic {v : Matrix ι κ ℚ_[p]} (h : ∀ i j, ‖v i j‖ ≤ 1) :
    IntM d (v.map (algebraMap _ R)) :=
  fun i j => isInt_padic (h i j)

end

variable [Fintype ι] [DecidableEq ι] {m n k : Fr p ι}

@[refl] lemma SubAt.refl (m : Fr p ι) : SubAt d m m := by simp [SubAt]

lemma SubAt.trans (hmn : SubAt d m n) (hnk : SubAt d n k) : SubAt d m k := by
  unfold SubAt at *
  rw [show k⁻¹ * m = (k⁻¹ * n) * (n⁻¹ * m) by simp [mul_assoc], Units.val_mul]
  exact hnk.mul hmn

lemma SubAt.mono (hmn : SubAt d m n) (h : e ≤ d) : SubAt e m n := IntM.mono hmn h

lemma SubAt.left (hmn : SubAt d m n) (k : Fr p ι) : SubAt d (k * m) (k * n) := by
  simpa [SubAt, mul_assoc] using hmn

variable {g b : GL ι ℚ_[p]}

/-- Integral transition matrix. -/
lemma entries_of_lat_le (h : lat b ≤ lat g) (i j : ι) :
    ‖(g⁻¹ * b).val i j‖ ≤ 1 := by
  have hb : lin b (Pi.single j 1) ∈ lat b := by
    rw [mem_lat, LinearEquiv.symm_apply_apply, Pi.norm_single, norm_one]
  have hv := mem_lat.mp (h hb)
  rw [lin_symm, lin_apply, lin_apply, mulVec_mulVec, ← Units.val_mul] at hv
  simpa using (norm_le_pi_norm _ i).trans hv

lemma subAt_rat (h : lat b ≤ lat g) : SubAt d (rat b) (rat g) := by
  unfold SubAt
  rw [← map_inv, ← map_mul]
  exact intM_padic (entries_of_lat_le h)

variable {M N V : ℝ → Fr p ι}

@[refl] lemma SubTo.refl (M : ℝ → Fr p ι) : SubTo d M M := fun _ _ => .refl _

lemma SubTo.trans (h : SubTo d M N) (h' : SubTo d N V) : SubTo d M V :=
  fun u hu => (h u hu).trans (h' u hu)

lemma SubTo.mono (h : SubTo d M N) (h' : e ≤ d) : SubTo e M N :=
  fun u hu => (h u hu).mono (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le)

lemma subTo_rat (h : lat b ≤ lat g) : SubTo d (fun _ => rat b) (fun _ => rat g) :=
  fun _ _ => subAt_rat h

lemma Bounds.mono (h : Bounds g b M d) (h' : e ≤ d) : Bounds g b M e :=
  ⟨h.step, h.le, h.lower.mono h', h.upper.mono h'⟩

lemma Bounds.widen {g' b'} (h : Bounds g b M d)
    (hg : lat g ≤ lat g') (hb : lat b' ≤ lat b) : Bounds g' b' M d :=
  ⟨h.step, hb.trans (h.le.trans hg), (subTo_rat hb).trans h.lower, h.upper.trans (subTo_rat hg)⟩

open Topology

lemma eventually_subTo (hM : StepOn M (slit p)) (hN : StepOn N (slit p))
    (h : ∀ u ∈ slit p, ∃ d : ℝ, 0 < d ∧ SubAt d (M u) (N u)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), SubTo t M N := by
  have hu (u : ℝ) (hu : u ∈ slit p) :
      ∀ᶠ t in 𝓝 (0 : ℝ), SubAt (max t 0 * p) (M u) (N u) := by
    obtain ⟨d, hd, hx⟩ := h u hu
    have hf : ContinuousAt (fun t : ℝ => max t 0 * (p : ℝ)) 0 := by fun_prop
    filter_upwards [hf (gt_mem_nhds (by simpa using hd))] with _ ht
    exact hx.mono (le_of_lt ht)
  have hs := (hM.pair hN).finite_image
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ (fun u => (M u,N u)) '' slit p,
      SubAt (max t 0 * p) z.1 z.2 :=
    (eventually_all_finite hs).mpr (by rintro _ ⟨u, h', rfl⟩; exact hu u h')
  filter_upwards [hall] with t ht u hu'
  exact (ht _ ⟨u, hu', rfl⟩).mono
    (mul_le_mul (le_max_left ..) (exp_neg_bounds p hu').2.le
      (Real.exp_pos _).le (le_max_right ..))

end OAI.NumberTheory.Langlands.Fr

