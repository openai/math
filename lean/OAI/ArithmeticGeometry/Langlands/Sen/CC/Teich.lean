module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCFrame
public import OAI.ArithmeticGeometry.Langlands.Sen.TiltTrace
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates

/-!
# Estimates and almost trace on FF annuli
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open Analysis.Langlands NumberTheory.Langlands

open FF

/-- Regions with a minimum and maximum and no extension-to-infinity condition. -/
class Good (I : Region) : Prop extends Region.IsBounded I where
  no : ¬ I.plus

instance {a b : ℝ} {ha hab} : Good (.Icc a b ha hab) where
  no := id

variable (p : ℕ) [hp : Fact p.Prime]

/-- Cyclotomic kernel. -/
abbrev H := Tate.ker (⊤ : Subgroup (Gp p))

instance : CompactSpace (H p) := ker_compact isClosed_univ

def incl : H p →* Gp p := (⊤ : Subgroup (Gp p)).subtype.comp (H p).subtype

lemma continuous_incl : Continuous (incl p) := continuous_subtype_val.comp continuous_subtype_val

lemma range_incl (g : Gp p) :
    (∃ h, incl p h = g) ↔ cycloQ ℚ_[p] p g = 1 :=
  ⟨by rintro ⟨h, rfl⟩; exact (Tate.mem_ker _).mp h.property,
    fun e ↦ ⟨⟨⟨g, trivial⟩, (Tate.mem_ker _).mpr e⟩, rfl⟩⟩

variable [Theory] (I : Region)

/-- Annulus ring with fixed coefficient field. -/
abbrev A := Bt p (Cp p) I

variable [Good I]

omit [Theory] in
lemma bounds : ∃ a ∈ I, ∃ b ∈ I, ∀ s ∈ I, a ≤ s ∧ s ≤ b := by
  obtain ⟨a, ha, b, hb, -, h⟩ := Region.IsBounded.bounds (I := I)
  exact ⟨a, ha, b, hb, fun s hs ↦ ⟨(h s hs).1, (h s hs).2 Good.no⟩⟩

omit [Theory] in
lemma vac {P : Prop} (h : I.plus) : P := (Good.no h).elim

/-- Teichmüller lift. -/
def te : Flat p →*₀ A p I where
  toFun := B.teich p I
  map_zero' := B.teich_zero
  map_one' := B.teich_one
  map_mul' x y := B.teich_mul x y (vac I) (vac I)

lemma continuous_te : Continuous (te p I) := B.continuous_teich

variable {p}

lemma te_smul (g : Gp p) (x : Flat p) :
    te p I (g • x) = g • te p I x :=
  (B.smul_teich g x (vac I)).symm

lemma te_h (g : H p) (x : Flat p) :
    te p I (g • x) = g • te p I x :=
  te_smul I (incl p g) x

lemma gauss_te {s : ℝ} (hs : s ∈ I) (x : Flat p) :
    B.gauss s (te p I x) = ‖x‖ ^ s :=
  B.gauss_teich hs x (vac I)

lemma te_mono {x y : Flat p} (h : ‖x‖ ≤ ‖y‖) :
    ‖te p I x‖ ≤ ‖te p I y‖ := by
  refine (B.norm_le_iff ..).mpr fun s hs ↦ le_trans ?_ (B.gauss_le_norm _ hs)
  rw [gauss_te I hs, gauss_te I hs]
  exact Real.rpow_le_rpow (norm_nonneg _) h (I.pos hs).le

lemma te_one {x : Flat p} (h : ‖x‖ ≤ 1) : ‖te p I x‖ ≤ 1 := by
  simpa using te_mono I (x := x) (y := 1) (by simpa using h)

open Topology Filter

lemma te_bound (p : ℕ) [Fact p.Prime] {r : ℝ} (hr : 1 < r) :
    ∃ b : ℝ, 1 < b ∧ ∀ x : Flat p, ‖x‖ ≤ b → ‖te p I x‖ ≤ r := by
  obtain ⟨a, -, s, hs, h⟩ := bounds I
  have e : ∀ᶠ b : ℝ in 𝓝[>] 1, b ^ s < r :=
    (continuousAt_id.rpow_const (Or.inl one_ne_zero)).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨b, (hb : 1 < b), e⟩ :=
    (Eventually.and (show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin) e).exists
  refine ⟨b, hb, fun x hx ↦ (B.norm_le_iff ..).mpr fun t ht ↦ ?_⟩
  rw [gauss_te I ht]
  exact (Real.rpow_le_rpow (norm_nonneg _) hx (I.pos ht).le).trans
    ((Real.rpow_le_rpow_of_exponent_le hb.le (h t ht).2).trans e.le)

variable [Estimates]

lemma carry {x y : Flat p} {r : ℝ} (hx : ‖te p I x‖ ≤ r) (hy : ‖te p I y‖ ≤ r) :
    ‖te p I (x+y) - (te p I x + te p I y)‖ ≤ (p : ℝ)⁻¹ * r :=
  (norm_sub_teich_add_le x y (vac I) (vac I)).trans
    (mul_le_mul_of_nonneg_left (max_le hx hy) (by positivity))

lemma carries {r : ℝ} (hr : 0 ≤ r) {ι : Type*} (s : Finset ι) (x : ι → Flat p)
    (hx : ∀ i ∈ s, ‖te p I (x i)‖ ≤ r) :
    ‖te p I (∑ i ∈ s, x i) - ∑ i ∈ s, te p I (x i)‖ ≤ (p : ℝ)⁻¹ * r := by
  have hnn : 0 ≤ (p : ℝ)⁻¹ * r := by positivity
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa using hnn
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun j ↦ ‖x j‖) hs
  exact carry_sum _ (map_zero _) (norm_nonneg _) hnn
    (fun _ _ ha hb ↦ carry I ((te_mono I ha).trans (hx i hi)) ((te_mono I hb).trans (hx i hi)))
    s x h

lemma te_natCast (n : ℕ) :
    ‖te p I n - n‖ ≤ (p : ℝ)⁻¹ := by
  simpa using carries I (p := p) zero_le_one (Finset.range n) (fun _ ↦ 1) (by simp)

lemma trace [TiltDense] {r : ℝ} (hr : 1 < r) (hlt : r < p) :
    AlmostTrace (H p) (A p I) r := by
  obtain ⟨b, hb, h⟩ := te_bound I p hr
  have ppos : 0 < (p : ℝ) := by linarith
  have h0 : 0 ≤ (p : ℝ)⁻¹ * r := mul_nonneg (by positivity) (by linarith)
  exact AlmostTrace.liftTilt _ (map_zero _) (map_one _) (te_h I)
    hb h0 (by rwa [inv_mul_lt_iff₀ ppos, mul_one]) h
    (fun _ _ hx hy ↦ carry I (h _ hx) (h _ hy))
open IsUltrametricDist

variable (p) in
/-- Residue to the prime field. -/
def reduce : ℤ_[p] →+* Flat p :=
  (ZMod.castHom (dvd_refl p) (Flat p)).comp PadicInt.toZMod

omit [Theory] [Estimates] in
lemma reduce_zero {x : ℤ_[p]} (h : ‖x‖ < 1) : reduce p x = 0 := by
  have hz : PadicInt.toZMod x = 0 := by
    rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
  simp [reduce, hz]

set_option backward.isDefEq.respectTransparency.types false in
omit [Theory] [Estimates] in
lemma reduce_nat (x : ℤ_[p]) :
    ∃ n : ℕ, reduce p x = n ∧ ‖(x : ℚ_[p]) - n‖ ≤ (p : ℝ)⁻¹ := by
  let n := (PadicInt.toZMod x).val
  have hn : PadicInt.toZMod x = n := (ZMod.natCast_zmod_val _).symm
  refine ⟨n, by rw [reduce, RingHom.comp_apply, hn, map_natCast], ?_⟩
  have h : ‖x - n‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, pow_one,
      ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_sub, map_natCast, hn, sub_self]
  change ‖PadicInt.Coe.ringHom (x - (n : ℤ_[p]))‖ ≤ _ at h
  rw [map_sub, map_natCast] at h
  simpa using h

omit [Estimates] in
lemma te_reduce (x : ℤ_[p]) : ‖te p I (reduce p x)‖ ≤ 1 := by
  obtain ⟨n, h, -⟩ := reduce_nat x
  rw [h]
  exact te_one I (norm_natCast_le_one ..)

lemma te_reduce_sub (x : ℤ_[p]) :
    ‖te p I (reduce p x) - algebraMap ℚ_[p] _ (x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨n, h, hlt⟩ := reduce_nat x
  rw [h, ← sub_add_sub_cancel _ (n : A p I)]
  refine (norm_add_le_max _ _).trans (max_le (te_natCast I n) ?_)
  rwa [norm_sub_rev, ← map_natCast (algebraMap ℚ_[p] (A p I)), ← map_sub, norm_algebraMap']

open scoped MNA

variable {d : Type*} [Fintype d]

lemma te_mul (x y : Matrix d d (Flat p)) :
    ‖(x*y).map (te p I) - x.map (te p I) * y.map (te p I)‖ ≤
      (p : ℝ)⁻¹ * (‖x.map (te p I)‖ * ‖y.map (te p I)‖) := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  have h (k : d) : ‖te p I (x i k * y k j)‖ ≤ ‖x.map (te p I)‖ * ‖y.map (te p I)‖ := by
    rw [map_mul]
    exact (norm_mul_le ..).trans (mul_le_mul (MNA.entry_le (x.map _) i k)
      (MNA.entry_le (y.map _) k j) (norm_nonneg _) (norm_nonneg _))
  have hc := carries I (by positivity) Finset.univ _ (fun k _ ↦ h k)
  simp only [map_mul] at hc
  exact hc

end OAI.ArithmeticGeometry.Langlands.Sen.CC
