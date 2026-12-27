module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Group
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local matrix and level lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Modular.Auto

/-! ## Additional GL₂ lemmas -/

namespace GL2

variable {R S : Type*} [CommRing R] [CommRing S]

lemma map_surjective (f : R →+* S) (hf : Function.Surjective f)
    (hu : ∀ {x}, IsUnit (f x) → IsUnit x) :
    Function.Surjective (map f) := by
  intro g
  choose a ha using fun i j => hf (g i j)
  let m := Matrix.of a
  have hm : f.mapMatrix m = g.mat := Matrix.ext ha
  have hd : IsUnit m.det := hu (by rw [f.map_det, hm, det_mat]; simp)
  exact ⟨mk m hd, mat_injective hm⟩

lemma center_eq_range_scalar :
    Subgroup.center (GL2 R) = scalar.range :=
  Matrix.GeneralLinearGroup.center_eq_range_scalar

lemma diag_pow (a d : Rˣ) (n : ℕ) :
    diag a d ^ n = diag (a^n) (d^n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, diag_mul]

lemma diag_zpow (a d : Rˣ) (n : ℤ) :
    diag a d ^ n = diag (a^n) (d^n) := by
  cases n <;> simp [diag_pow]

lemma diag_upper (a d : Rˣ) (x : R) :
    diag a d * upper x =
      upper (a * x * (↑(d⁻¹) : R)) * diag a d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply]

lemma diag_lower (a d : Rˣ) (x : R) :
    diag a d * lower x =
      lower (d * x * (↑(a⁻¹) : R)) * diag a d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply]

lemma swap_lower (x : R) : swap * lower x = upper x * swap := by
  apply mul_left_cancel (a := swap (R := R))
  rw [← mul_assoc, swap_mul_swap, one_mul, ← mul_assoc, swap_upper, mul_assoc,
    swap_mul_swap, mul_one]

lemma unit00_or_unit10 [IsLocalRing R] (g : GL2 R) :
    IsUnit (g 0 0) ∨ IsUnit (g 1 0) := by
  have h := g.det.isUnit
  rw [det_eq, sub_eq_add_neg] at h
  have hor := IsLocalRing.isUnit_or_isUnit_of_isUnit_add h
  simp at hor
  exact hor.imp And.left And.right

lemma mem_of_unipotents [IsLocalRing R] {U : Subgroup (GL2 R)}
    (hu : ∀ x, upper x ∈ U) (hl : ∀ x, lower x ∈ U)
    (g : GL2 R) (hd : g.det = 1) : g ∈ U := by
  have h₀ (g : GL2 R) (hd : g.det = 1) (ha : g 0 0 = 1) (hc : g 1 0 = 0) : g ∈ U := by
    have hd' : g 1 1 = 1 := by simpa [ha, hc, hd] using g.det_eq.symm
    have e : g = upper (g 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc, hd']
    rw [e]
    exact hu _
  have h₁ (g : GL2 R) (hd : g.det = 1) (ha : g 0 0 = 1) : g ∈ U := by
    rw [← U.mul_mem_cancel_left (hl (-g 1 0))]
    apply h₀ <;> simp [hd, mul_apply, ha]
  have h₂ (g : GL2 R) (hd : g.det = 1) (hc : IsUnit (g 1 0)) : g ∈ U := by
    obtain ⟨c, hc⟩ := hc
    rw [← U.mul_mem_cancel_left (hu ((1 - g 0 0) * (↑(c⁻¹) : R)))]
    apply h₁ <;> simp [hd, mul_apply, ← hc]
  rcases g.unit00_or_unit10 with ⟨a, ha⟩ | hc
  · rw [← U.mul_mem_cancel_left (hl ((1 - g 1 0) * (↑(a⁻¹) : R)))]
    apply h₂ <;> simp [hd, mul_apply, ← ha]
  · exact h₂ _ hd hc

end GL2

variable {q : Nat.Primes}

/-! ## Inclusions and reductions -/

def includeUnit (q : Nat.Primes) : ℤ_[q]ˣ →* ℚ_[q]ˣ :=
  Units.map (algebraMap ℤ_[q] ℚ_[q]).toMonoidHom

@[simp] lemma coe_includeUnit (a : ℤ_[q]ˣ) :
    (includeUnit q a : ℚ_[q]) = (a : ℤ_[q]) := rfl

lemma mem_range_includeUnit (x : ℚ_[q]ˣ) :
    x ∈ (includeUnit q).range ↔ ‖(x : ℚ_[q])‖ = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact PadicInt.isUnit_iff.mp a.isUnit
  · intro hx
    let a : ℤ_[q] := ⟨x, hx.le⟩
    have ha : IsUnit a := PadicInt.isUnit_iff.mpr hx
    exact ⟨ha.unit, Units.ext rfl⟩

def reduceUnit (q : Nat.Primes) : ℤ_[q]ˣ →* (ZMod q)ˣ :=
  Units.map PadicInt.toZMod.toMonoidHom

def reduceUnitN (q : Nat.Primes) (n : ℕ) : ℤ_[q]ˣ →* (ZMod ((q : ℕ)^n))ˣ :=
  Units.map (PadicInt.toZModPow n).toMonoidHom

@[simp] lemma coe_reduceUnit (a : ℤ_[q]ˣ) :
    (reduceUnit q a : ZMod q) = PadicInt.toZMod (a : ℤ_[q]) := rfl

@[simp] lemma coe_reduceUnitN (n) (a : ℤ_[q]ˣ) :
    (reduceUnitN q n a : ZMod _) = PadicInt.toZModPow n (a : ℤ_[q]) := rfl

@[simp] lemma det_includeK (g : GL2 ℤ_[q]) :
    (includeK q g).det = includeUnit q g.det :=
  GL2.det_map (algebraMap ℤ_[q] ℚ_[q]) _

@[simp] lemma includeK_upper (x : ℤ_[q]) :
    includeK q (GL2.upper x) = GL2.upper (x : ℚ_[q]) :=
  GL2.map_upper (algebraMap ℤ_[q] ℚ_[q]) x

@[simp] lemma includeK_lower (x : ℤ_[q]) :
    includeK q (GL2.lower x) = GL2.lower (x : ℚ_[q]) :=
  GL2.map_lower (algebraMap ℤ_[q] ℚ_[q]) x

@[simp] lemma includeK_swap :
    includeK q GL2.swap = GL2.swap :=
  GL2.map_swap (algebraMap ℤ_[q] ℚ_[q])

@[simp] lemma includeK_diag (a d : ℤ_[q]ˣ) :
    includeK q (GL2.diag a d) = GL2.diag (includeUnit q a) (includeUnit q d) :=
  GL2.map_diag (algebraMap ℤ_[q] ℚ_[q]) a d

@[simp] lemma includeK_scalar (a : ℤ_[q]ˣ) :
    includeK q (GL2.scalar a) = GL2.scalar (includeUnit q a) :=
  GL2.map_scalar (algebraMap ℤ_[q] ℚ_[q]) a

@[simp] lemma det_reduceK (g : GL2 ℤ_[q]) :
    (reduceK q g).det = reduceUnit q g.det :=
  GL2.det_map PadicInt.toZMod _

@[simp] lemma reduceK_upper (x : ℤ_[q]) :
    reduceK q (GL2.upper x) = GL2.upper (PadicInt.toZMod x) :=
  GL2.map_upper PadicInt.toZMod x

@[simp] lemma reduceK_lower (x : ℤ_[q]) :
    reduceK q (GL2.lower x) = GL2.lower (PadicInt.toZMod x) :=
  GL2.map_lower PadicInt.toZMod x

@[simp] lemma reduceK_swap :
    reduceK q GL2.swap = GL2.swap :=
  GL2.map_swap PadicInt.toZMod

@[simp] lemma reduceK_diag (a d : ℤ_[q]ˣ) :
    reduceK q (GL2.diag a d) = GL2.diag (reduceUnit q a) (reduceUnit q d) :=
  GL2.map_diag PadicInt.toZMod a d

@[simp] lemma reduceK_scalar (a : ℤ_[q]ˣ) :
    reduceK q (GL2.scalar a) = GL2.scalar (reduceUnit q a) :=
  GL2.map_scalar PadicInt.toZMod a

@[simp] lemma det_reduceKn (n) (g : GL2 ℤ_[q]) :
    (reduceKn q n g).det = reduceUnitN q n g.det :=
  GL2.det_map (PadicInt.toZModPow n) _

@[simp] lemma reduceKn_upper (n) (x : ℤ_[q]) :
    reduceKn q n (GL2.upper x) = GL2.upper (PadicInt.toZModPow n x) :=
  GL2.map_upper (PadicInt.toZModPow n) x

@[simp] lemma reduceKn_lower (n) (x : ℤ_[q]) :
    reduceKn q n (GL2.lower x) = GL2.lower (PadicInt.toZModPow n x) :=
  GL2.map_lower (PadicInt.toZModPow n) x

@[simp] lemma reduceKn_swap (n) :
    reduceKn q n GL2.swap = GL2.swap :=
  GL2.map_swap (PadicInt.toZModPow n)

@[simp] lemma reduceKn_diag (n) (a d : ℤ_[q]ˣ) :
    reduceKn q n (GL2.diag a d) = GL2.diag (reduceUnitN q n a) (reduceUnitN q n d) :=
  GL2.map_diag (PadicInt.toZModPow n) a d

@[simp] lemma reduceKn_scalar (n) (a : ℤ_[q]ˣ) :
    reduceKn q n (GL2.scalar a) = GL2.scalar (reduceUnitN q n a) :=
  GL2.map_scalar (PadicInt.toZModPow n) a

lemma GL2.map_surjective_of_local {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  cases subsingleton_or_nontrivial S
  · exact fun _ => ⟨1, ext (by intros; exact Subsingleton.elim _ _)⟩
  · have := IsLocalHom.of_surjective f hf
    exact map_surjective f hf (isUnit_of_map_unit f _)

lemma reduceK_surjective : Function.Surjective (reduceK q) :=
  GL2.map_surjective_of_local (ZMod.ringHom_surjective _)

lemma reduceKn_surjective (n : ℕ) : Function.Surjective (reduceKn q n) :=
  GL2.map_surjective_of_local (ZMod.ringHom_surjective _)

lemma reduceUnit_surjective : Function.Surjective (reduceUnit q) := by
  intro a
  obtain ⟨g, h⟩ := reduceK_surjective (GL2.diag a 1)
  exact ⟨g.det, by rw [← det_reduceK, h, GL2.det_diag, mul_one]⟩

lemma reduceUnitN_surjective (n : ℕ) : Function.Surjective (reduceUnitN q n) := by
  intro a
  obtain ⟨g, h⟩ := reduceKn_surjective n (GL2.diag a 1)
  exact ⟨g.det, by rw [← det_reduceKn, h, GL2.det_diag, mul_one]⟩

/-- Alternative integrality criterion to `mem_range_includeK`. -/
lemma mem_range_includeK' (g : GL2 ℚ_[q]) :
    g ∈ (includeK q).range ↔ (∀ i j, ‖g i j‖ ≤ 1) ∧ ‖(g.det : ℚ_[q])‖ = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [det_includeK]
    exact ⟨fun i j => (k i j).2, (mem_range_includeUnit _).mp ⟨_, rfl⟩⟩
  · rintro ⟨hg, hd⟩
    rw [mem_range_includeK]
    refine ⟨hg, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [GL2.inv_eq, hd, hg]

lemma mod_nonzero_iff_unit (x : ℤ_[q]) :
    PadicInt.toZMod x ≠ 0 ↔ IsUnit x := by
  rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact not_not

lemma mod_pow_eq_zero (n : ℕ) (x : ℤ_[q]) :
    PadicInt.toZModPow n x = 0 ↔ ((q : ℕ) : ℤ_[q]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma mod_pow_eq_zero_norm (n : ℕ) (x : ℤ_[q]) :
    PadicInt.toZModPow n x = 0 ↔ ‖(x : ℚ_[q])‖ ≤ (((q : ℕ) : ℝ)⁻¹)^n := by
  change _ ↔ ‖x‖ ≤ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, inv_pow]

lemma mod_eq_zero (x : ℤ_[q]) :
    PadicInt.toZMod x = 0 ↔ ((q : ℕ) : ℤ_[q]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

lemma mod_eq_zero_norm (x : ℤ_[q]) :
    PadicInt.toZMod x = 0 ↔ ‖(x : ℚ_[q])‖ ≤ ((q : ℕ) : ℝ)⁻¹ := by
  simpa [mod_eq_zero, mod_pow_eq_zero] using mod_pow_eq_zero_norm 1 x

lemma reduceKn_eq_norm (n : ℕ) (g h : GL2 ℤ_[q]) :
    reduceKn q n g = reduceKn q n h ↔
    ∀ i j, ‖includeK q g i j - includeK q h i j‖ ≤ (((q : ℕ) : ℝ)⁻¹)^n := by
  rw [GL2.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [reduceKn_apply, reduceKn_apply, ← sub_eq_zero, ← map_sub, mod_pow_eq_zero_norm]
  rfl

/-! ## LocalLevel -/

namespace LocalLevel

variable {K L : LocalLevel q}

lemma image_mono : Monotone (image (q := q)) :=
  fun _ _ h => Subgroup.map_mono h

@[simp] lemma image_inf (K L : LocalLevel q) :
    (K ⊓ L).image = K.image ⊓ L.image :=
  Subgroup.map_inf _ _ _ includeK_injective

instance (K : LocalLevel q) : K.sub.FiniteIndex := by
  obtain ⟨n, h⟩ := K.contains
  change (reduceKn q n).ker ≤ _ at h
  exact Subgroup.finiteIndex_of_le h

lemma borel_anti : Antitone (borel q) := by
  intro m n h
  rw [le_def]
  intro g hg
  rw [mem_borel, mod_pow_eq_zero] at hg ⊢
  exact (pow_dvd_pow _ h).trans hg

lemma Centered.inf (hK : K.Centered) (hL : L.Centered) : (K ⊓ L).Centered :=
  fun a => ⟨hK a, hL a⟩

lemma Centered.mono (hK : K.Centered) (h : K ≤ L) : L.Centered :=
  fun a => (le_def.mp h) (hK a)

lemma center_le (hL : L.Centered) : K.center ≤ L ↔ K ≤ L := by
  constructor
  · exact le_trans K.le_center
  · intro h
    rw [le_def]
    intro g hg
    obtain ⟨k, hk, a, rfl⟩ := (K.mem_center _).mp hg
    exact L.sub.mul_mem ((le_def.mp h) hk) (hL a)

lemma Centered.center_eq (hK : K.Centered) : K.center = K :=
  le_antisymm ((center_le hK).mpr le_rfl) K.le_center

@[simp] lemma center_top : (⊤ : LocalLevel q).center = ⊤ :=
  top_centered.center_eq

lemma center_mono : Monotone (center (q := q)) :=
  fun _ L h => (center_le L.centered_center).mpr (h.trans L.le_center)

instance (K : LocalLevel q) [K.sub.Normal] : K.center.sub.Normal := by
  change (K.sub ⊔ GL2.scalar.range).Normal
  rw [← GL2.center_eq_range_scalar]
  infer_instance

lemma mem_ball_center (n) (g : GL2 ℤ_[q]) :
    g ∈ (ball q n).center.sub ↔ ∃ a, reduceKn q n g = GL2.scalar a := by
  rw [mem_center]
  constructor
  · rintro ⟨h, hh, b, rfl⟩
    rw [mem_ball] at hh
    rw [map_mul, hh, one_mul, reduceKn_scalar]
    exact ⟨_, rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := reduceUnitN_surjective n a
    refine ⟨g * (GL2.scalar b)⁻¹, ?_, b, inv_mul_cancel_right ..⟩
    rw [mem_ball, map_mul, map_inv, reduceKn_scalar, ha, mul_inv_cancel]

lemma mem_ball_one_center (g : GL2 ℤ_[q]) :
    g ∈ (ball q 1).center.sub ↔ ∃ a, reduceK q g = GL2.scalar a := by
  rw [mem_center]
  constructor
  · rintro ⟨h, hh, b, rfl⟩
    rw [mem_ball_one] at hh
    rw [map_mul, hh, one_mul, reduceK_scalar]
    exact ⟨_, rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := reduceUnit_surjective a
    refine ⟨g * (GL2.scalar b)⁻¹, ?_, b, inv_mul_cancel_right ..⟩
    rw [mem_ball_one, map_mul, map_inv, reduceK_scalar, ha, mul_inv_cancel]

/-! ## Entrywise topology -/

lemma mem_ball_image (n : ℕ) (g : GL2 ℚ_[q]) :
    g ∈ (ball q n).image ↔
      ‖(g.det : ℚ_[q])‖ = 1 ∧
      ∀ i j, ‖g i j - (1 : GL2 ℚ_[q]) i j‖ ≤ (((q : ℕ) : ℝ)⁻¹)^n := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨((mem_range_includeK' _).mp ⟨_, rfl⟩).2, ?_⟩
    rw [← map_one (includeK q), ← reduceKn_eq_norm, map_one]
    exact hk
  · rintro ⟨hd, h⟩
    have hg : g ∈ (includeK q).range := by
      refine (mem_range_includeK' _).mpr ⟨fun i j => ?_, hd⟩
      have hq : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.property.one_lt.le
      rw [← sub_add_cancel (g i j) ((1 : GL2 ℚ_[q]) i j)]
      refine (Padic.nonarchimedean _ _).trans (max_le ((h i j).trans ?_) ?_)
      · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq)
      · by_cases hi : i = j <;> simp [hi]
    obtain ⟨k, rfl⟩ := hg
    rw [include_mem_image, mem_ball, ← map_one (reduceKn q n), reduceKn_eq_norm, map_one]
    exact h

lemma eventually_mem_image (K : LocalLevel q) {ι : Type*} {l : Filter ι}
    (g : ι → GL2 ℚ_[q])
    (h : ∀ i j, Tendsto (fun x => g x i j) l (𝓝 ((1 : GL2 ℚ_[q]) i j))) :
    ∀ᶠ x in l, g x ∈ K.image := by
  obtain ⟨n, hn⟩ := K.exists_ball_le
  suffices ∀ᶠ x in l, g x ∈ (ball q n).image from
    this.mono fun x hx => image_mono hn hx
  simp only [mem_ball_image, eventually_and, eventually_all]
  constructor
  · have hd : Tendsto (fun x => ((g x).det : ℚ_[q])) l (𝓝 1) := by
      simp only [GL2.det_eq]
      simpa using ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
    filter_upwards [Metric.tendsto_nhds.mp hd 1 zero_lt_one] with x hx
    rw [dist_eq_norm] at hx
    set a := ((g x).det : ℚ_[q])
    apply le_antisymm
    · rw [← sub_add_cancel a 1]
      exact (Padic.nonarchimedean _ _).trans (max_le hx.le norm_one.le)
    · have hna := Padic.nonarchimedean (1-a) a
      rw [sub_add_cancel, norm_one, norm_sub_rev] at hna
      exact (le_max_iff.mp hna).resolve_left hx.not_ge
  · intro i j
    have hq := q.property.pos
    filter_upwards [Metric.tendsto_nhds.mp (h i j) ((((q : ℕ) : ℝ)⁻¹)^n)
      (by positivity)] with x hx
    rw [← dist_eq_norm]
    exact hx.le

lemma shrink (K : LocalLevel q) (g : GL2 ℚ_[q]) :
    ∃ L : LocalLevel q, ∀ h ∈ L.image, g⁻¹ * h * g ∈ K.image := by
  by_contra! h
  choose f hf hbad using fun n => h (ball q n)
  have flim (i j) :
      Tendsto (fun n => f n i j) atTop (𝓝 ((1 : GL2 ℚ_[q]) i j)) := by
    have hq : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.property.one_lt
    exact tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm (fun n => ((mem_ball_image _ _).mp (hf n)).2 i j)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)))
  have : ∀ᶠ n in atTop, g⁻¹ * f n * g ∈ K.image := by
    apply eventually_mem_image
    intro i j
    rw [show (1 : GL2 ℚ_[q]) = g⁻¹ * 1 * g by simp]
    simp only [GL2.mul_apply]
    refine Tendsto.add (Tendsto.mul_const _ ?_) (Tendsto.mul_const _ ?_) <;>
      exact ((flim _ _).const_mul _).add ((flim _ _).const_mul _)
  obtain ⟨n, hn⟩ := this.exists
  exact hbad n hn

end LocalLevel

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
