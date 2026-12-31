module

public import OAI.ArithmeticGeometry.Langlands.FF.Build.Newton
public import OAI.ArithmeticGeometry.Langlands.FF.Build.Factor
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitTerm

/-!
# Division on plus regions

The non-plus region analogue follows easier by approximation. For plus
we show the image of restriction in the non-plus ring is saturated
for division by t, using a growth characterization.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open NumberTheory.Langlands

open Filter Topology

open B NumberTheory.Langlands.Witt

/-- Drop any plus condition. -/
def wide (I : Region) : Region := { I with plus := False }

lemma wide_le (I : Region) : wide I ≤ I := ⟨.rfl, False.elim⟩

section
variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I : Region}

variable (p R I) in
def restriction := res p R (wide_le I)

omit [Theory] in
lemma split_digits (x : Bounded p R) :
    ∃ y : Laurent p (unitBall R), ∃ z : Bounded p R, x = Bounded.of y + z ∧
      ∀ i, z.digit i ≠ 0 → 1 < ‖z.digit i‖ := by
  let f (i : ℤ) := if ‖x.digit i‖ ≤ 1 then x.digit i else 0
  obtain ⟨k, hk⟩ := x.eventually_digit_zero
  have hf (i) : ‖f i‖ ≤ 1 := by unfold f; split <;> simp_all only [norm_zero, zero_le_one]
  obtain ⟨w, hw⟩ := Bounded.exists_digit (p := p) f
    ⟨k, fun i hi => by simp [f, hk i hi]⟩ ⟨1, hf⟩
  obtain ⟨y, hy⟩ := (Bounded.exists_of_iff w).mpr (fun i => by rw [hw]; exact hf i)
  refine ⟨y, x-w, by rw [hy, add_sub_cancel], fun i => ?_⟩
  have e : (x-w).digit i = if ‖x.digit i‖ ≤ 1 then 0 else x.digit i := by
    rw [← Bounded.digit_toLaurent, map_sub]
    exact Laurent.digit_sub_mask _ hw i
  rw [e]
  split
  · simp
  · exact fun _ => lt_of_not_ge ‹_›

omit [Theory] in
lemma negative_growth {z : Bounded p R} (h : ∀ i, z.digit i ≠ 0 → 1 < ‖z.digit i‖)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hz : 0 < z.gauss a) :
    z.gauss a < z.gauss b := by
  obtain ⟨i, hi⟩ := Bounded.exists_weight_eq_gauss ha z
  have hne : z.digit i ≠ 0 := by
    rintro he
    rw [← hi, Bounded.weight, he, norm_zero, Real.zero_rpow ha.ne', mul_zero] at hz
    exact lt_irrefl _ hz
  rw [← hi]
  refine lt_of_lt_of_le ?_ (Bounded.weight_le_gauss (ha.trans hab) z i)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (h i hne) hab)
    (zpow_pos (p_pos p) _)

variable [WittData]

lemma mem_range_of_descending (hp : I.plus) (full : I.Full) (x : B p R (wide I))
    (h : ∀ y, AntitoneOn (fun s => gauss s (x - restriction p R I y)) I.carrier) :
    x ∈ Set.range (restriction p R I) := by
  refine mem_of_approx (isClosed_range_res (wide_le I) .rfl) (fun a ha b hb hab ε he => ?_)
  obtain ⟨c, hac⟩ := exists_gt a
  have hc := full hp a ha c hac.le
  let f := ofBounded p R (I := wide I) not_false
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := exists_approx (denseRange_ofBounded not_false x) a c he
  obtain ⟨y, z, rfl, hz⟩ := split_digits w
  let u := ofLaurent p R I y
  let v := x - restriction p R I u
  refine ⟨_, ⟨u, rfl⟩, ?_⟩
  suffices ha' : gauss a v < ε by
    have hb' : gauss b v < ε := (h u ha hb hab).trans_lt ha'
    rw [← neg_sub x, gauss_neg, gauss_neg]
    exact max_lt ha' hb'
  erw [map_add, ofBounded_of, ← res_ofLaurent (h := wide_le I)] at hw
  change max (gauss a (restriction p R I u + f z - x))
    (gauss c (restriction p R I u + f z - x)) < _ at hw
  rw [show restriction p R I u + f z - x = f z - v by unfold v; abel] at hw
  obtain ⟨ha', hc'⟩ := max_lt_iff.mp hw
  by_contra! hv
  have ga : z.gauss a = gauss a v :=
    (gauss_ofBounded ha z).symm.trans (gauss_eq_of_sub_lt (f z) v (ha'.trans_le hv))
  have pos : 0 < z.gauss a := ga.symm ▸ (he.trans_le hv)
  have grow := negative_growth hz (I.pos ha) hac pos
  have hc'' : gauss c (f z) ≤ gauss a v := by
    rw [← sub_add_cancel (f z) v]
    exact (gauss_add ..).trans (max_le (hc'.le.trans hv) (h u ha hc hac.le))
  exact grow.not_ge ((gauss_ofBounded (I := wide I) hc z).symm.trans_le (hc''.trans_eq ga.symm))

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable [NormedAlgebra (Cp p) A]
variable [Estimates]

omit [WittData] [Estimates] in
lemma gauss_t_scale (hp : I.plus) (full : I.Full) {s : ℝ} (hs : s ∈ I) :
    gauss (s*p) (t p A (wide I)) = (p : ℝ)⁻¹ * gauss s (t p A (wide I)) := by
  have fit : Region.Fits ((p : ℝ)^(1 : ℤ)) (wide I) (wide I) :=
    ⟨fun u hu => full hp u hu _ (by
      rw [zpow_one]
      exact (lt_mul_of_one_lt_right (I.pos hu) (one_lt_p p)).le), id⟩
  have e := gauss_phi (h := fit) hs (t p A (wide I))
  rw [phi_t', zpow_one, zpow_one, gauss_smul, Padic.norm_p] at e
  exact e.symm

lemma anti_div (hp : I.plus) (full : I.Full)
    (x : Bt p A (wide I)) {w} (hw : restriction p _ I w = t p A (wide I) * x) :
    AntitoneOn (fun s => gauss s x) I.carrier := by
  by_cases hx : x = 0
  · intro a _ b _ _
    simp [hx]
  have upper := full hp
  suffices ha : AntitoneOn (newton x) I.carrier from fun a ha' b hb hab =>
    (Real.log_le_log_iff (gauss_pos b hx) (gauss_pos a hx)).mp (ha ha' hb hab)
  refine antitone_of_growth upper (convex_newton x) (one_lt_p p) (-Real.log (p : ℝ)⁻¹)
    (fun s hs _ => ?_)

  have hsp := lt_mul_of_one_lt_right (I.pos hs) (one_lt_p p)
  have ht := upper s hs _ hsp.le
  have e (u) (hu : u ∈ I) :
      gauss u w = gauss u (t p A (wide I)) * gauss u x :=
    (gauss_res (h := wide_le I) hu w).symm.trans (by
      rw [← strict_t.eq (I := wide I) hu, ← hw]; rfl)
  have g := gauss_antitone w hp hs ht hsp.le
  rw [e s hs, e _ ht, gauss_t_scale hp full hs, mul_comm (p : ℝ)⁻¹, mul_assoc] at g
  have g' := (mul_le_mul_iff_right₀ (gauss_pos s t_ne)).mp g
  have l := Real.log_le_log (mul_pos (inv_pos_p p) (gauss_pos _ hx)) g'
  rw [Real.log_mul (inv_pos_p p).ne' (gauss_pos _ hx).ne'] at l
  exact sub_le_iff_le_add.mpr ((le_neg_add_iff_add_le).mpr l)

variable [Theta] [Perfectoid p A]

lemma Vanishes.dvd {x : Bt p A I} (hx : Vanishes x) (full : I.Full) : t p A I ∣ x := by
  by_cases hp : I.plus
  · obtain ⟨z, hz⟩ := vanishes_t_dvd (hx.res (wide_le I)) not_false
    have hz' : z ∈ Set.range (restriction p _ I) :=
      mem_range_of_descending hp full z (fun y => anti_div hp full _
        (w := x - t p A I * y) (by
          unfold restriction
          rw [map_sub, map_mul, res_t', hz, mul_sub]))
    obtain ⟨y, rfl⟩ := hz'
    refine ⟨y, res_injective (wide_le I) ?_⟩
    rw [map_mul, res_t']
    exact hz
  exact vanishes_t_dvd hx hp

omit [WittData] [Estimates] [Theta] [Perfectoid p A] in
lemma assoc_phi_t {J : Region} (n : ℤ) (h : Region.Fits ((p : ℝ)^n) I J) :
    Associated (t p A J) (phi p _ n h (t p A I)) := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hu := (isUnit_iff_ne_zero.mpr (zpow_ne_zero n hp)).map
    (algebraMap ℚ_[p] (Bt p A J))
  rw [phi_t', Algebra.smul_def, mul_comm]
  exact ⟨hu.unit, by rw [hu.unit_spec]⟩

lemma t_pow_dvd (full : I.Full) (x : Bt p A I) (n : ℕ) :
    t p A I ^ n ∣ x ↔ ∀ (i : ℤ) (h : (p : ℝ)^i ∈ I),
      t p A .unit ^ n ∣ phi p _ i (Region.fits_unit h) x := by
  constructor
  · intro hx i h
    refine ((assoc_phi_t i (Region.fits_unit h)).pow_pow.dvd).trans ?_
    rw [← map_pow]
    exact map_dvd _ hx
  intro hx
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    have hv : Vanishes x := fun i h => (theta_kernel _).mpr <|
      (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (hx i h)
    obtain ⟨y, rfl⟩ := hv.dvd full
    rw [pow_succ']
    refine mul_dvd_mul dvd_rfl (ih y (fun i h => ?_))
    have ha := assoc_phi_t (A := A) i (Region.fits_unit h)
    have h' := hx i h
    rw [map_mul, pow_succ'] at h'
    -- change RHS first factor up to association
    obtain ⟨z, hz⟩ := h'.trans (mul_dvd_mul ha.symm.dvd (dvd_refl _))
    rw [mul_assoc] at hz
    exact ⟨z, strict_t.regular.left hz⟩

end

lemma divisors [Theory] [WittData] [Theta] [Estimates] : TLaws ∧ Divisors := by
  constructor
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ =>
      { summable_t := fun _ => summable_t'
        res_t := res_t'
        phi_t := phi_t'
        t_regular := fun _ => strict_t.regular
        theta_eq_zero_iff := theta_kernel
        sep := fun hx => separated_xiP (fun n => assoc_unit.pow_pow.dvd.trans (hx n)) }⟩
  · exact {
      t_pow_dvd := t_pow_dvd
      isUnit_t := isUnit_t
      gauss_mul_t := fun hs x => by rw [mul_comm, strict_t.eq hs, mul_comm]
      xiP_dvd_iff := xiP_dvd_iff
      isUnit_xiP := isUnit_xiP
      associated_xi_xiP := fun _ => associated_xi_xiP
      associated_xiP_t := associated_xiP_t
      gauss_xiP := gauss_xiP
      associated_mu_t := associated_mu_t
      mu_sq_dvd := fun _ => mu_sq_dvd }

end OAI.ArithmeticGeometry.Langlands.FF.Build
