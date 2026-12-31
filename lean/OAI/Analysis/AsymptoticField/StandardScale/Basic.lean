module

public import OAI.Analysis.AsymptoticField.StandardScale.Definition
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.StandardScale.Cmag
import Mathlib.Analysis.Calculus.Deriv.Comp
import OAI.Analysis.AsymptoticField.MVT

/-!
# Neighborhoods on standard scales

Standard parts; countable descent; local bounds for `AvRegAt`.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [Model X (fun _ => X₀)] [ModelNorm X (fun _ => X₀)]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [Model Y (fun _ => Y₀)] [ModelNorm Y (fun _ => Y₀)]

open scoped Topology FastNormed FastCol FastAv
variable {x y z : X} {u : Y} {r : ℝ} {a : 𝓡}

-- Uniform model hypotheses

/-! ## Elementary estimates -/

namespace VScale

variable {v : VScale} {A B : 𝓡}

theorem scalar : v.le (cmag a) A ↔ v.le a A := by rw [cmag_real, abs_left]

theorem czero (v : VScale) (A : 𝓡) : v.le (cmag (0 : X)) A := by rw [cmag_zero]; exact v.zero _

theorem le.cadd (h : v.le (cmag x) A) (h' : v.le (cmag y) A) : v.le (cmag (x + y)) A :=
  (v.of_le (cmag_nonneg _) (cmag_add_le ..)).trans (h.add h')

theorem le.smul (h : v.le a A) (h' : v.le (cmag x) B) : v.le (cmag (a • x)) (A * B) := by
  rw [cmag_smul]
  exact (abs_left.mpr h).mul h'

theorem pair {p : X × Y} :
    v.le (cmag p) A ↔ v.le (cmag p.1) A ∧ v.le (cmag p.2) A := by
  rw [cmag_prod]
  exact ⟨fun h => ⟨(v.of_le (cmag_nonneg _) (le_max_left ..)).trans h,
    (v.of_le (cmag_nonneg _) (le_max_right ..)).trans h⟩,
    fun h => h.1.max h.2⟩

variable {ι : Type} [Fintype ι] {E E₀ : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝓡 (E i)]
  [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
  [∀ i, Model (E i) (fun _ => E₀ i)] [∀ i, ModelNorm (E i) (fun _ => E₀ i)]

theorem pi {p : ∀ i, E i} :
    v.le (cmag p) A ↔ ∀ i, v.le (cmag (p i)) A := by
  refine ⟨fun h i => (v.of_le (cmag_nonneg _) (cmag_apply_le ..)).trans h, fun h => ?_⟩
  rcases cmag_pi_cases p with rfl | ⟨i, e⟩
  · exact v.czero _
  · rw [e]; exact h i

/-- Steps of size at most `A`. -/
def ball (v : VScale) (A : 𝓡) : Set X := {x | v.le (cmag x) A}

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
@[simp] theorem mem_ball : x ∈ v.ball A ↔ v.le (cmag x) A := Iff.rfl

end VScale

/-! ## Limited and infinitesimal -/

private theorem dyad (n : ℕ) : fixed ((2 : ℝ) ^ n) = 2 ^ n := by
  rw [show fixed ((2 : ℝ) ^ n) = fixedHom ((2 : ℝ) ^ n) from rfl, map_pow, map_ofNat]

theorem arch_iff_le_fixed_mul {b : 𝓡} :
    a ≼ₐ b ↔ ∃ r : ℝ, |a| ≤ fixed r * |b| := by
  constructor
  · rintro ⟨n, h⟩; exact ⟨2 ^ n, by rwa [dyad]⟩
  · rintro ⟨r, h⟩
    have h' := Arch.mul (Arch.fixed_left r) (Arch.abs (Arch.refl b))
    rw [one_mul] at h'
    exact Arch.trans (Arch.of_abs_le (h.trans (le_abs_self _))) h'

theorem arch_iff_fixed_mul_le {b : 𝓡} :
    a ≼ₐ b ↔ ∃ r : ℝ, 0 < r ∧ fixed r * |a| ≤ |b| := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨(2 ^ n)⁻¹, by positivity, ?_⟩
    rwa [fixed_inv, dyad, inv_mul_le_iff₀ (pow_pos zero_lt_two n)]
  · rintro ⟨r, hr, h⟩
    exact arch_iff_le_fixed_mul.mpr
      ⟨r⁻¹, by rwa [fixed_inv, le_inv_mul_iff₀ (fixed_pos_iff.mpr hr)]⟩

theorem limited_iff : Limited x ↔ ∃ r : ℝ, cmag x ≤ fixed r := by
  simp only [Limited, arch_iff_le_fixed_mul, abs_of_nonneg (cmag_nonneg _), abs_one, mul_one]

/-- Staying away from zero on the ordinary scale. No upper bound required. -/
theorem arch_unit_iff :
    1 ≼ₐ a ↔ ∃ r : ℝ, 0 < r ∧ fixed r ≤ |a| := by
  simp only [arch_iff_fixed_mul_le, abs_one, mul_one]

theorem anear_iff : x ≈ₛ y ↔ ∀ r : ℝ, 0 < r → cmag (x - y) < fixed r := by
  simp only [ANear, ArchLT, arch_unit_iff, abs_of_nonneg (cmag_nonneg _),
    not_exists, not_and, not_le]

theorem limited_real : Limited a ↔ a ≼ₐ 1 :=
  VScale.scalar (v := .arch)

theorem Limited.mono (hx : Limited x) (h : cmag u ≤ cmag x) : Limited u :=
  limited_iff.mpr <| (limited_iff.mp hx).imp fun _ hr => h.trans hr

theorem Limited.bound (hx : Limited x) : ∃ r : ℝ, 0 < r ∧ cmag x < fixed r := by
  obtain ⟨r, hr⟩ := limited_iff.mp hx
  obtain ⟨s, hs⟩ := exists_gt (max 0 r)
  exact ⟨s, (max_lt_iff.mp hs).1, hr.trans_lt (fixed_lt.mpr (max_lt_iff.mp hs).2)⟩

@[simp] theorem limited_zero : Limited (0 : X) :=
  limited_iff.mpr ⟨0, by rw [cmag_zero, fixed_zero]⟩

@[simp] theorem limited_neg : Limited (-x) ↔ Limited x := by
  simp only [Limited, cmag_neg]

theorem Limited.neg (hx : Limited x) : Limited (-x) := limited_neg.mpr hx

theorem Limited.add (hx : Limited x) (hy : Limited y) : Limited (x + y) :=
  VScale.le.cadd (v := .arch) hx hy

theorem Limited.sub (hx : Limited x) (hy : Limited y) : Limited (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Limited.smul (ha : Limited a) (hx : Limited x) : Limited (a • x) := by
  change VScale.arch.le (cmag _) 1
  simpa only [mul_one] using VScale.le.smul (v := .arch) (limited_real.mp ha) hx

theorem Limited.mul {b : 𝓡} (ha : Limited a) (hb : Limited b) : Limited (a * b) :=
  ha.smul hb

@[simp] theorem limited_prod {p : X × Y} : Limited p ↔ Limited p.1 ∧ Limited p.2 :=
  VScale.pair (v := .arch)

theorem Limited.fst {p : X × Y} (h : Limited p) : Limited p.1 := (limited_prod.mp h).1

theorem Limited.snd {p : X × Y} (h : Limited p) : Limited p.2 := (limited_prod.mp h).2

theorem Limited.prod (hx : Limited x) (hu : Limited u) : Limited (x, u) :=
  limited_prod.mpr ⟨hx, hu⟩

section
variable {ι : Type} [Fintype ι] {E E₀ : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝓡 (E i)]
  [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
  [∀ i, Model (E i) (fun _ => E₀ i)] [∀ i, ModelNorm (E i) (fun _ => E₀ i)]

@[simp] theorem limited_pi {p : ∀ i, E i} : Limited p ↔ ∀ i, Limited (p i) :=
  VScale.pi (v := .arch)

theorem Limited.apply {p : ∀ i, E i} (h : Limited p) (i) : Limited (p i) :=
  limited_pi.mp h i

end

variable (X) in
theorem represents_sfixed (u : X₀) :
    Represents (fun _ => u) (sfixed X u) :=
  represents_realiz (PolyGrowth.const u)

@[simp] theorem cmag_sfixed (u : X₀) : cmag (sfixed X u) = fixed ‖u‖ :=
  (represents_sfixed X _).cmag.eq (represents_fixed _)

@[simp] theorem limited_sfixed (u : X₀) : Limited (sfixed X u) :=
  limited_iff.mpr ⟨_, (cmag_sfixed u).le⟩

@[simp] theorem sfixed_real (r : ℝ) : sfixed 𝓡 r = fixed r :=
  (represents_sfixed 𝓡 r).eq (represents_fixed _)

@[simp] theorem limited_fixed (r : ℝ) : Limited (fixed r) :=
  sfixed_real r ▸ limited_sfixed _

@[simp] theorem limited_one : Limited (1 : 𝓡) := by
  simpa only [fixed_one] using limited_fixed 1

theorem Limited.norm (hx : Limited x) : ‖x‖ ≤ 1 := by
  obtain ⟨_, hr⟩ := limited_iff.mp hx
  exact (norm_mono_cmag hr).trans (norm_fixed_le _)

theorem Limited.uIcc {b c : 𝓡} (ha : Limited a) (hb : Limited b)
    (hc : c ∈ uIcc a b) : Limited c := by
  have h : |c| ≤ max |a| |b| := by
    rcases mem_uIcc.mp hc with h | h
    · exact abs_le_max_abs_abs h.1 h.2
    · rw [max_comm]; exact abs_le_max_abs_abs h.1 h.2
  rw [← cmag_real, ← cmag_real, ← cmag_real] at h
  exact (le_max_iff.mp h).elim (ha.mono ·) (hb.mono ·)

@[simp] theorem limited_natCast (n : ℕ) : Limited (n : 𝓡) := by
  simpa only [fixed_natCast] using limited_fixed n

@[simp] theorem limited_ofNat (n : ℕ) [n.AtLeastTwo] : Limited (ofNat(n) : 𝓡) :=
  limited_natCast _

theorem Limited.pow (ha : Limited a) (n : ℕ) : Limited (a ^ n) :=
  limited_real.mpr (Arch.pow_unit (limited_real.mp ha) n)

section
variable {p q : RepresentativeSequence X₀}

theorem Rep.anear_iff (hp : Represents p x) (hq : Represents q y) :
    x ≈ₛ y ↔ Tendsto (p - q) ultra (𝓝 0) := by
  rw [StandardScale.anear_iff, Metric.tendsto_nhds]
  simp only [dist_zero_right]
  constructor
  · intro h r hr
    exact (hp.sub hq).cmag.lt (represents_fixed r) (h r hr)
  · intro h r hr
    obtain ⟨s, hs, h'⟩ := exists_between hr
    exact ((hp.sub hq).cmag.le (represents_fixed s) ((h s hs).mono fun _ hi => hi.le)).trans_lt
      (fixed_lt.mpr h')

@[refl, simp] theorem ANear.refl (x : X) : x ≈ₛ x :=
  anear_iff.mpr fun _ hr => by rw [sub_self, cmag_zero]; exact fixed_pos_iff.mpr hr

@[symm] theorem ANear.symm (h : x ≈ₛ y) : y ≈ₛ x := by
  rw [ANear, cmag_sub_rev]; exact h

private theorem split (r : ℝ) : fixed (r / 2) + fixed (r / 2) = fixed r := by
  rw [← fixed_add, add_halves]

theorem ANear.trans (h : x ≈ₛ y) (k : y ≈ₛ z) : x ≈ₛ z := by
  refine anear_iff.mpr fun r hr => ?_
  rw [← sub_add_sub_cancel x y z, ← split]
  exact (cmag_add_le ..).trans_lt
    (add_lt_add (anear_iff.mp h _ (half_pos hr)) (anear_iff.mp k _ (half_pos hr)))

instance : Trans (α := X) ANear ANear ANear := ⟨ANear.trans⟩

theorem ANear.limited (h : x ≈ₛ y) (hy : Limited y) : Limited x :=
  sub_add_cancel x y ▸ (limited_iff.mpr ⟨_, (anear_iff.mp h _ zero_lt_one).le⟩).add hy

/-! ## Standard part -/

theorem Rep.anear_sfixed (hp : Represents p x) {c : X₀} :
    x ≈ₛ sfixed X c ↔ Tendsto p ultra (𝓝 c) := by
  rw [Rep.anear_iff hp (represents_sfixed _ _)]
  simp only [Metric.tendsto_nhds, sub_zero, Pi.sub_apply, dist_eq_norm]

theorem ANear.residue {c : X₀} (h : x ≈ₛ sfixed X c) : StandardScale.residue x = c :=
  ((Rep.anear_sfixed (represents_reprSeq x)).mp h).limUnder_eq

@[simp] theorem residue_sfixed (c : X₀) : residue (sfixed X c) = c :=
  (ANear.refl _).residue

section

variable [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀]

theorem Limited.residue (hx : Limited x) : x ≈ₛ sfixed X (StandardScale.residue x) := by
  obtain ⟨r, -, hr⟩ := hx.bound
  have he : Ev i, reprSeq x i ∈ Metric.closedBall 0 r :=
    ((represents_reprSeq x).cmag.lt (represents_fixed r) hr).mono fun _ hi =>
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hi.le)
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall 0 r).ultrafilter_le_nhds
    (ultra.map (reprSeq x)) (le_principal_iff.mpr he)
  have h : x ≈ₛ sfixed X c := (Rep.anear_sfixed (represents_reprSeq x)).mpr hc
  exact h.residue.symm ▸ h

theorem Rep.residue (hp : Represents p x) (hx : Limited x) :
    Tendsto p ultra (𝓝 (StandardScale.residue x)) :=
  (Rep.anear_sfixed hp).mp hx.residue

omit [FiniteDimensional ℝ X₀] in
theorem Rep.residue_of_tendsto (hp : Represents p x) {c : X₀} (hc : Tendsto p ultra (𝓝 c)) :
    StandardScale.residue x = c :=
  ((Rep.anear_sfixed hp).mpr hc).residue

theorem anear_iff_residue (hx : Limited x) (hy : Limited y) :
    x ≈ₛ y ↔ residue x = residue y :=
  ⟨fun h => (h.trans hy.residue).residue, fun h =>
    hx.residue.trans (h.symm ▸ hy.residue.symm)⟩

theorem residue_add (hx : Limited x) (hy : Limited y) :
    residue (x + y) = residue x + residue y :=
  Rep.residue_of_tendsto ((represents_reprSeq x).add (represents_reprSeq y))
    ((Rep.residue (represents_reprSeq x) hx).add (Rep.residue (represents_reprSeq y) hy))

theorem residue_sub (hx : Limited x) (hy : Limited y) :
    residue (x - y) = residue x - residue y :=
  Rep.residue_of_tendsto ((represents_reprSeq x).sub (represents_reprSeq y))
    ((Rep.residue (represents_reprSeq x) hx).sub (Rep.residue (represents_reprSeq y) hy))

theorem residue_smul (ha : Limited a) (hx : Limited x) :
    residue (a • x) = residue a • residue x :=
  Rep.residue_of_tendsto ((represents_reprSeq a).smul (represents_reprSeq x))
    ((Rep.residue (represents_reprSeq a) ha).smul (Rep.residue (represents_reprSeq x) hx))

theorem residue_prod (hx : Limited x) (hu : Limited u) :
    residue (x, u) = (residue x, residue u) :=
  Rep.residue_of_tendsto ((represents_reprSeq x).prod (represents_reprSeq u))
    ((Rep.residue (represents_reprSeq x) hx).prodMk_nhds (Rep.residue (represents_reprSeq u) hu))

theorem residue_cmag (hx : Limited x) : residue (cmag x) = ‖residue x‖ :=
  Rep.residue_of_tendsto (represents_reprSeq x).cmag (Rep.residue (represents_reprSeq x) hx).norm

end

end

@[simp] theorem residue_zero : residue (0 : X) = 0 :=
  ((Rep.anear_sfixed Represents.zero).mpr tendsto_const_nhds).residue

@[simp] theorem residue_fixed (r : ℝ) : residue (fixed r) = r := by
  rw [← sfixed_real, residue_sfixed]

@[simp] theorem residue_one : residue (1 : 𝓡) = 1 := by
  simpa only [fixed_one] using residue_fixed 1

theorem residue_mono {b : 𝓡} (ha : Limited a) (hb : Limited b) (hab : a ≤ b) :
    residue a ≤ residue b := by
  obtain rfl | h := hab.eq_or_lt
  · exact le_rfl
  exact le_of_tendsto_of_tendsto (Rep.residue (represents_reprSeq a) ha)
    (Rep.residue (represents_reprSeq b) hb)
    (((represents_reprSeq a).lt (represents_reprSeq b) h).mono fun _ hi => hi.le)

theorem lt_of_residue_lt {b : 𝓡} (ha : Limited a) (hb : Limited b)
    (hab : residue a < residue b) : a < b :=
  lt_of_not_ge fun h => hab.not_ge (residue_mono hb ha h)

@[simp] theorem limited_cmag : Limited (cmag x) ↔ Limited x := by
  simp only [Limited, cmag_real, abs_of_nonneg (cmag_nonneg _)]

/-! ## Neighborhood filters -/

omit [NormedSpace 𝓡 X] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem aNhd_basis (x : X) : (aNhd x).HasBasis (fun r : ℝ => 0 < r)
    (fun r => {y | cmag (y - x) < fixed r}) := by
  refine hasBasis_biInf_principal' ?_ ⟨1, zero_lt_one⟩
  intro r hr s hs
  exact ⟨min r s, lt_min hr hs,
    fun _ hy => lt_of_lt_of_le hy (fixed_le.mpr (min_le_left ..)),
    fun _ hy => lt_of_lt_of_le hy (fixed_le.mpr (min_le_right ..))⟩

omit [NormedSpace 𝓡 X] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem cmag_mem_aNhd (x : X) (hr : 0 < r) :
    {y | cmag (y - x) < fixed r} ∈ aNhd x :=
  (aNhd_basis x).mem_of_mem hr

theorem nhds_le_aNhd (x : X) : 𝓝 x ≤ aNhd x := by
  intro U h
  obtain ⟨r, hr, h'⟩ := (aNhd_basis x).mem_iff.mp h
  refine mem_of_superset ?_ h'
  filter_upwards [Metric.ball_mem_nhds x (norm_pos_iff.mpr (fixed_pos_iff.mpr hr).ne')] with y hy
  change cmag (y - x) < _
  refine lt_of_not_ge fun hf => ?_
  apply (Metric.mem_ball.mp hy).not_ge
  rw [dist_eq_norm, ← norm_cmag (y - x)]
  exact norm_mono (fixed_pos_iff.mpr hr).le hf

theorem AOpen.isOpen {U : Set X} (h : AOpen U) : IsOpen U :=
  isOpen_iff_mem_nhds.mpr fun x hx => nhds_le_aNhd x (h hx)

theorem ANear.mem (h : y ≈ₛ x) {U : Set X} (hx : U ∈ aNhd x) : y ∈ U := by
  obtain ⟨r, hr, h'⟩ := (aNhd_basis x).mem_iff.mp hx
  exact h' (anear_iff.mp h r hr)

theorem aNhd_eventually {U : Set X} (h : U ∈ aNhd x) : ∀ᶠ y in aNhd x, U ∈ aNhd y := by
  obtain ⟨r, hr, h'⟩ := (aNhd_basis x).mem_iff.mp h
  filter_upwards [cmag_mem_aNhd x (half_pos hr)] with y hy
  filter_upwards [cmag_mem_aNhd y (half_pos hr)] with z hz
  apply h'
  rw [mem_ofPred, ← split, ← sub_add_sub_cancel z y x]
  exact (cmag_add_le ..).trans_lt (add_lt_add hz hy)

theorem aopen_aInterior (U : Set X) : AOpen {x | U ∈ aNhd x} :=
  fun _ h => aNhd_eventually h

theorem ANear.aNhd_eq (h : x ≈ₛ y) : aNhd x = aNhd y :=
  le_antisymm (fun _ hx => h.mem (aNhd_eventually hx))
    (fun _ hy => h.symm.mem (aNhd_eventually hy))

theorem aopen_limited : AOpen {x : X | Limited x} := by
  intro x hx
  filter_upwards [cmag_mem_aNhd x zero_lt_one] with y hy
  have h : Limited (y - x) := limited_iff.mpr ⟨1, le_of_lt hy⟩
  exact sub_add_cancel y x ▸ h.add hx

theorem Limited.eventually (hx : Limited x) : ∀ᶠ y in aNhd x, Limited y := aopen_limited hx

theorem tendsto_anear {f : X → Y}
    (hf : Tendsto f (aNhd x) (aNhd (f x))) (h : y ≈ₛ x) :
    f y ≈ₛ f x :=
  anear_iff.mpr fun _ hr => h.mem (hf (cmag_mem_aNhd _ hr))

theorem aNhd_prod (p : X × Y) : aNhd p = aNhd p.1 ×ˢ aNhd p.2 := by
  ext U
  rw [(aNhd_basis p).mem_iff,
    ((aNhd_basis p.1).prod (aNhd_basis p.2)).mem_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨(r, r), ⟨hr, hr⟩, fun q hq => h ?_⟩
    rw [mem_ofPred, cmag_prod, max_lt_iff]
    exact hq
  · rintro ⟨⟨r, s⟩, ⟨hr, hs⟩, h⟩
    refine ⟨min r s, lt_min hr hs, fun q hq => h ?_⟩
    rw [mem_ofPred, cmag_prod, max_lt_iff] at hq
    exact ⟨hq.1.trans_le (fixed_le.mpr (min_le_left ..)),
      hq.2.trans_le (fixed_le.mpr (min_le_right ..))⟩

@[simp] theorem anear_prod {p q : X × Y} :
    p ≈ₛ q ↔ p.1 ≈ₛ q.1 ∧ p.2 ≈ₛ q.2 := by
  simp only [anear_iff, cmag_prod, max_lt_iff, forall_and]
  rfl

section

variable [FiniteDimensional ℝ X₀]

theorem aNhd_residue_basis (hx : Limited x) : (aNhd x).HasBasis (fun r : ℝ => 0 < r)
    (fun r => {y | Limited y ∧ dist (residue y) (residue x) < r}) := by
  refine ⟨fun U => ?_⟩
  constructor
  · intro h
    obtain ⟨r, hr, h'⟩ := (aNhd_basis x).mem_iff.mp h
    refine ⟨r, hr, ?_⟩
    rintro y ⟨hy, hxy⟩
    apply h'
    apply lt_of_residue_lt (limited_cmag.mpr (hy.sub hx)) (limited_fixed _)
    rw [residue_cmag (hy.sub hx), residue_sub hy hx, residue_fixed, ← dist_eq_norm]
    exact hxy
  · rintro ⟨r, hr, h⟩
    obtain ⟨s, hs, h'⟩ := exists_between hr
    filter_upwards [cmag_mem_aNhd x hs, hx.eventually] with y hy hyl
    apply h
    have hy' := residue_mono (limited_cmag.mpr (hyl.sub hx)) (limited_fixed _) (le_of_lt hy)
    rw [residue_cmag (hyl.sub hx), residue_sub hyl hx, residue_fixed, ← dist_eq_norm] at hy'
    exact ⟨hyl, hy'.trans_lt h'⟩

theorem tendsto_residue (hx : Limited x) : Tendsto residue (aNhd x) (𝓝 (residue x)) :=
  Metric.tendsto_nhds.mpr fun r hr => (aNhd_residue_basis hx).eventually_iff.mpr
    ⟨r, hr, fun _ h => h.2⟩

theorem tendsto_aNhd_iff {α : Type*} {l : Filter α} {f : α → X} (hx : Limited x) :
    Tendsto f l (aNhd x) ↔
      (∀ᶠ y in l, Limited (f y)) ∧ Tendsto (residue ∘ f) l (𝓝 (residue x)) := by
  constructor
  · intro h
    exact ⟨h.eventually hx.eventually, (tendsto_residue hx).comp h⟩
  · rintro ⟨h, h'⟩
    exact (aNhd_residue_basis hx).tendsto_right_iff.mpr fun _ hr =>
      h.and (Metric.tendsto_nhds.mp h' _ hr)

variable (X) in
theorem tendsto_sfixed (c : X₀) : Tendsto (sfixed X) (𝓝 c) (aNhd (sfixed X c)) := by
  rw [tendsto_aNhd_iff (limited_sfixed c)]
  refine ⟨Eventually.of_forall limited_sfixed, ?_⟩
  simp only [Function.comp_def, residue_sfixed]
  exact tendsto_id

end

theorem openRep_cball (x : X) (r : 𝓡) : OpenRep {y | cmag (y - x) < r} := by
  exact ((OpenRep.Iio r).preimage ni_cmag).preimage (f := fun y => y - x)
    ⟨fun i y => y - reprSeq x i, fun _ _ _ h => h.sub (represents_reprSeq x)⟩

/-- Countable topological test for germs on limited sets. -/
theorem aNhd_countable_base [FiniteDimensional ℝ X₀] :
    ∃ g : ℕ × ℚ → Set X, (∀ i, OpenRep (g i)) ∧
      ∀ x, Limited x → ∀ U ∈ aNhd x, ∃ i, x ∈ g i ∧ g i ⊆ U := by
  let c n := sfixed X (TopologicalSpace.denseSeq X₀ n)
  refine ⟨fun i => {y | cmag (y - c i.1) < fixed (i.2 : ℝ)}, fun _ => openRep_cball .., ?_⟩
  intro x hx U h
  obtain ⟨r, hr, h⟩ := (aNhd_basis x).mem_iff.mp h
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (half_pos hr)
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq X₀).exists_dist_lt (residue x) hq
  have hx' : cmag (x - c n) < fixed (q : ℝ) := by
    have hc : Limited (c n) := limited_sfixed _
    apply lt_of_residue_lt (limited_cmag.mpr (hx.sub hc)) (limited_fixed _)
    rw [residue_fixed, residue_cmag (hx.sub hc), residue_sub hx hc, ← dist_eq_norm,
      residue_sfixed]
    exact hn
  refine ⟨(n, q), hx', fun y hy => h ?_⟩
  rw [mem_ofPred, ← split, ← sub_add_sub_cancel y (c n) x]
  apply lt_of_le_of_lt (cmag_add_le ..)
  rw [cmag_sub_rev (c n)]
  exact add_lt_add (lt_trans hy (fixed_lt.mpr hq')) (hx'.trans (fixed_lt.mpr hq'))

theorem AOpen.openRep [FiniteDimensional ℝ X₀] {U : Set X} (h : AOpen U)
    (hu : ∀ x ∈ U, Limited x) : OpenRep U := by
  obtain ⟨g, hg, he⟩ := aNhd_countable_base (X := X)
  have h' : U = ⋃ i : {i | g i ⊆ U}, g i := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨i, hi, k⟩ := he x (hu x hx) U (h hx)
      exact ⟨⟨i, k⟩, hi⟩
    · rintro ⟨⟨i, k⟩, hi⟩; exact k hi
  exact h'.symm ▸ (OpenRep.iUnion fun i : {i | g i ⊆ U} => hg i)

/-! ## Units -/

theorem ne_zero_arch_unit (h : 1 ≼ₐ a) : a ≠ 0 :=
  Arch.ne_zero h

theorem limited_inv_of_unit (h : 1 ≼ₐ a) : Limited a⁻¹ :=
  limited_real.mpr (Arch.inv_unit h)

theorem anear_zero : a ≈ₛ 0 ↔ a ≺ₐ 1 := by
  simp only [ANear, sub_zero, cmag_real, ArchLT, Arch, abs_abs]

theorem unit_iff_residue (ha : Limited a) : 1 ≼ₐ a ↔ residue a ≠ 0 := by
  rw [← not_iff_not, ← ArchLT, ← anear_zero, anear_iff_residue ha limited_zero,
    residue_zero, not_ne_iff]

theorem unit_eventually (h : 1 ≼ₐ a) : ∀ᶠ b in aNhd a, 1 ≼ₐ b := by
  obtain ⟨r, hr, h'⟩ := arch_unit_iff.mp h
  filter_upwards [cmag_mem_aNhd a (half_pos hr)] with b hb
  rw [cmag_real, abs_sub_comm] at hb
  refine arch_unit_iff.mpr ⟨_, half_pos hr, ?_⟩
  exact le_of_not_gt fun hf =>
    (add_lt_add hb hf).not_ge ((split r).le.trans (h'.trans (by
      simpa only [sub_add_cancel] using abs_add_le (a - b) b)))

theorem residue_mul {b : 𝓡} (ha : Limited a) (hb : Limited b) :
    residue (a * b) = residue a * residue b :=
  residue_smul ha hb

theorem residue_inv (ha : Limited a) (h : 1 ≼ₐ a) :
    residue a⁻¹ = (residue a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← residue_mul (limited_inv_of_unit h) ha, inv_mul_cancel₀ (ne_zero_arch_unit h),
    residue_one]

/-! ## Germs -/

variable {f : X → Y} {U : Set X}

theorem mem_of_aNhd (h : U ∈ aNhd x) : x ∈ U := (ANear.refl _).mem h

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.limited (hf : AJet f x) : Limited (f x) :=
  hf.bound [] (by simp)

section

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀]

theorem AvRegAt.open (hf : AvRegAt f x) :
    ∃ U ∈ aNhd x, AOpen U ∧ RegularOn f U ∧ ∀ y ∈ U, AJet f y := by
  obtain ⟨U, hu, hf, h⟩ := hf
  exact ⟨_, aNhd_eventually hu, aopen_aInterior U, hf.mono (fun _ => mem_of_aNhd),
    fun _ hy => h _ (mem_of_aNhd hy)⟩

theorem AvRegAt.vjet (hf : AvRegAt f x) : AJet f x := by
  obtain ⟨_, hu, _, h⟩ := hf
  exact h _ (mem_of_aNhd hu)

theorem AvRegAt.reg (hf : AvRegAt f x) : RegularAt f x := hf.vjet.reg

theorem AvRegAt.limited (hf : AvRegAt f x) : Limited (f x) := hf.vjet.limited

theorem AvRegAt.eventually (hf : AvRegAt f x) : ∀ᶠ y in aNhd x, AvRegAt f y := by
  obtain ⟨_, hu, h⟩ := hf
  exact (aNhd_eventually hu).mono fun _ hy => ⟨_, hy, h⟩

end

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem av_of_jets (hu : U ∈ aNhd x) (hr : RegularOn f U)
    (hj : ∀ᶠ y in aNhd x, AJet f y) : AvRegAt f x :=
  ⟨_, inter_mem hu hj, hr.mono inter_subset_left, fun _ hy => hy.2⟩

/-- Countable gluing on limited sets. -/
theorem regularOn_of_av [FiniteDimensional ℝ X₀] (hu : ∀ x ∈ U, Limited x)
    (hf : ∀ x ∈ U, AvRegAt f x) : RegularOn f U := by
  obtain ⟨g, hg, h⟩ := aNhd_countable_base (X := X)
  refine (regularOn_iUnion (fun i : {i | RegularOn f (g i)} => hg i) (fun i => i.property)).mono ?_
  intro x hx
  obtain ⟨V, hv, hr, _⟩ := hf x hx
  obtain ⟨i, hi, h'⟩ := h x (hu x hx) V hv
  exact mem_iUnion.mpr ⟨⟨i, hr.mono h'⟩, hi⟩

theorem AvReg.regOn [FiniteDimensional ℝ X₀] (hf : AvReg f) :
    RegularOn f {x | Limited x} :=
  regularOn_of_av (fun _ h => h) fun _ hx => hf hx

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem VJet.fderiv (hf : AJet f x) {v : X} (hv : Limited v) :
    Limited (fderiv 𝓡 f x v) := by
  rw [← fderivWithin_univ]
  exact hf.bound [v] (by simpa using hv)

theorem limited_unit (h : cmag x ≤ 1) : Limited x :=
  limited_iff.mpr ⟨1, h.trans_eq fixed_one.symm⟩

/-! ## Local Lipschitz bounds -/

theorem convex_cmag_ball (x : X) (r : 𝓡) :
    Convex 𝓡 {y | cmag (y - x) ≤ r} := by
  intro y hy z hz a b ha hb hab
  have h : a • y + b • z - x = a • (y - x) + b • (z - x) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [mem_ofPred, h]
  apply (cmag_add_le ..).trans
  rw [cmag_smul, cmag_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hy ha)
    (mul_le_mul_of_nonneg_left hz hb)).trans_eq (by rw [← add_mul, hab, one_mul])

theorem exists_cmag_line [FiniteDimensional ℝ Y₀]
    (hf : NearlyInternalOn f U) (hd : ∀ z ∈ U, DifferentiableAt 𝓡 f z)
    (hu : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • (y - x) ∈ U) :
    ∃ t ∈ Icc (0 : 𝓡) 1,
      cmag (f y - f x) ≤ cmag (fderiv 𝓡 f (x + t • (y - x)) (y - x)) := by
  rw [← uIcc_of_le zero_le_one] at hu ⊢
  let l (t : 𝓡) := x + t • (y - x)
  have hl (t) : HasDerivAt l (y - x) t := dc_affine ..
  have hi : NearlyInternalOn (f ∘ l) (uIcc 0 1) :=
    hf.comp ((NearlyInternalOn.const _).add (NearlyInternalOn.id.smul (NearlyInternalOn.const _))) hu
  simpa only [Function.comp_apply, l, one_smul, zero_smul, add_sub_cancel, add_zero,
    sub_zero, abs_one, one_mul] using
    NearlyInternalOn.exists_cmag_sub_le hi (f' := fun t => fderiv 𝓡 f (l t) (y - x))
      (fun t ht => ((hd _ (hu t ht)).hasFDerivAt.comp_hasDerivAt _ (hl t)).hasDerivWithinAt)

theorem cmag_line_le [FiniteDimensional ℝ Y₀]
    (hf : NearlyInternalOn f U) (hd : ∀ z ∈ U, DifferentiableAt 𝓡 f z)
    {C : 𝓡} (hb : ∀ z ∈ U, ∀ v, cmag (fderiv 𝓡 f z v) ≤ C * cmag v)
    (hu : Convex 𝓡 U) (hy : y ∈ U) (hx : x ∈ U) :
    cmag (f y - f x) ≤ C * cmag (y - x) := by
  obtain ⟨_, ht, h⟩ := exists_cmag_line hf hd fun _ => hu.add_smul_sub_mem hx hy
  exact h.trans (hb _ (hu.add_smul_sub_mem hx hy ht) _)

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup X₀]
  [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem KSet.fixed_bound (hu : KSet U) (hf : NearlyInternalOn f U) (hb : ∀ x ∈ U, Limited (f x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, cmag (f x) ≤ fixed C := by
  by_cases he : U.Nonempty
  · obtain ⟨x, hx, h⟩ := hu.exists_isMaxOn he (ni_cmag.after hf)
    obtain ⟨C, hC, h'⟩ := (hb x hx).bound
    exact ⟨C, hC, fun _ hy => (h hy).trans h'.le⟩
  · exact ⟨1, zero_lt_one, fun _ hx => (he ⟨_, hx⟩).elim⟩

/-- Test a linear bound on unit vectors. -/
lemma cmag_linear_unit {C : 𝓡} (L : X →L[𝓡] Y)
    (h : ∀ y, cmag y ≤ 1 → cmag (L y) ≤ C) (v : X) :
    cmag (L v) ≤ C * cmag v := by
  obtain ⟨y, hy, e⟩ := cmag_scale_unit v
  conv_lhs => rw [← e]
  rw [map_smul, cmag_smul, abs_of_nonneg (cmag_nonneg v), mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ hy) (cmag_nonneg _)

section
variable {Z Z₀ : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [Model Z (fun _ => Z₀)] [ModelNorm Z (fun _ => Z₀)]

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup X₀]
  [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem KSet.fixed_bound_linear {L : X → Y →L[𝓡] Z} (hu : KSet U)
    (hi : NearlyInternalOn (fun p : X × Y => L p.1 p.2) (U ×ˢ univ))
    (hb : ∀ x ∈ U, ∀ v, Limited v → Limited (L x v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ v, cmag (L x v) ≤ fixed C * cmag v := by
  obtain ⟨C, hC, h⟩ := KSet.fixed_bound (hu.prod kSet_cmag_unit)
    (hi.mono (prod_mono Subset.rfl (subset_univ _)))
    (fun _ hp => hb _ hp.1 _ (limited_unit hp.2))
  exact ⟨C, hC, fun x hx => cmag_linear_unit (L x) (fun y hy => h (x, y) ⟨hx, hy⟩)⟩

end

omit [NormedSpace 𝓡 X] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
theorem aNhd_basis_closed (x : X) :
    (aNhd x).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | cmag (y - x) ≤ fixed r}) :=
  (aNhd_basis x).to_hasBasis
    (fun _ hr => ⟨_, half_pos hr, fun _ hy =>
      lt_of_le_of_lt hy (fixed_lt.mpr (half_lt_self hr))⟩)
    (fun _ hr => ⟨_, hr, fun _ hy => le_of_lt hy⟩)

theorem a_lipschitz [FiniteDimensional ℝ Y₀] (hu : U ∈ aNhd x)
    (hf : RegularOn f U)
    (hd : ∀ᶠ y in aNhd x, ∀ v, Limited v → Limited (fderiv 𝓡 f y v)) :
    ∃ V ∈ aNhd x, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ V, ∀ z ∈ V,
      cmag (f y - f z) ≤ fixed C * cmag (y - z) := by
  have ho := (aopen_aInterior U).isOpen
  have hr := hf.mono (s := {y | U ∈ aNhd y}) fun _ => mem_of_aNhd
  obtain ⟨r, hp, h⟩ := (aNhd_basis_closed x).mem_iff.mp (inter_mem (aNhd_eventually hu) hd)
  have hs : {y | cmag (y - x) ≤ fixed r} ⊆ {y | U ∈ aNhd y} := fun _ hy => (h hy).1
  obtain ⟨C, hC, hb⟩ := KSet.fixed_bound_linear (kSet_cmag_ball x _)
    ((hr.tangent_open ho).ni.mono (prod_mono hs Subset.rfl)) (fun _ hy => (h hy).2)
  exact ⟨_, (aNhd_basis_closed x).mem_of_mem hp, C, hC,
    fun _ hy _ hz => cmag_line_le (hr.ni.mono hs)
      (fun _ hw => (hr.regAt (ho.mem_nhds (hs hw))).diff)
      hb (convex_cmag_ball ..) hy hz⟩

theorem tendsto_aNhd_of_deriv [FiniteDimensional ℝ Y₀] (hu : U ∈ aNhd x)
    (hf : RegularOn f U)
    (hd : ∀ᶠ y in aNhd x, ∀ v, Limited v → Limited (fderiv 𝓡 f y v)) :
    Tendsto f (aNhd x) (aNhd (f x)) := by
  obtain ⟨V, hV, C, hC, h⟩ := a_lipschitz hu hf hd
  refine (aNhd_basis _).tendsto_right_iff.mpr fun _ hr => ?_
  filter_upwards [hV, cmag_mem_aNhd x (div_pos hr hC)] with y hy hy'
  refine lt_of_le_of_lt (h y hy x (mem_of_aNhd hV)) ?_
  rw [mul_comm, ← lt_div_iff₀ (fixed_pos_iff.mpr hC), ← fixed_div]
  exact hy'

theorem AvRegAt.tendsto [FiniteDimensional ℝ Y₀] (hf : AvRegAt f x) :
    Tendsto f (aNhd x) (aNhd (f x)) := by
  obtain ⟨_, hu, hr, h⟩ := hf
  apply tendsto_aNhd_of_deriv hu hr
  filter_upwards [hu] with y hy v hv
  exact (h y hy).fderiv hv

theorem AvRegAt.anear [FiniteDimensional ℝ Y₀] (hf : AvRegAt f x) (h : y ≈ₛ x) :
    f y ≈ₛ f x := tendsto_anear hf.tendsto h

end StandardScale

end

end OAI.Analysis.AsymptoticField
