module

public import OAI.ArithmeticGeometry.Langlands.Adic.SharpRide
public import OAI.ArithmeticGeometry.Langlands.Adic.Degree
public import OAI.ArithmeticGeometry.Langlands.Adic.SmallField
public import OAI.NumberTheory.Langlands.Uniformizer
public import OAI.NumberTheory.Langlands.TeichmullerRepresentatives

/-!
# The uniformizer case of riding a tilt motion

If a tilt motion moves a uniformizer system close to the right untilt
value, the Fontaine kernel remains arbitrarily deep (to that same
depth), and we get a map on a Cp quotient, compatible with the
local base.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]
local notation "O" => unitBall (Cp p)
local notation "C♭" => Tilt p (Cp p)
local notation "O♭" => unitBall C♭

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open IsLocalRing

lemma agree_of_uniformizer {A : Type*} [CommRing A] (f g : integers K →+* A)
    {π : integers K} (hπ : IsUnif (π : K))
    (h : f π = g π) (ht : ∀ x, f (teich K x) = g (teich K x))
    (hn : IsNilpotent (g π)) : ∀ x, f x = g x := by
  have a (x : integers K) (n : ℕ) : g π ^ n ∣ f x - g x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      let y := residue _ x
      have d : π ∣ x - teich K y := by
        have : x - teich K y ∈ maximalIdeal (integers K) ^ 1 := by
          rw [pow_one, ← residue_eq_zero_iff, map_sub, residue_teich, sub_eq_zero]
        rw [integers.dvd_iff, hπ.ord_eq]
        simpa using integers.mem_maximalIdeal_pow.mp this
      obtain ⟨z, hz⟩ := d
      rw [sub_eq_iff_eq_add.mp hz, map_add, map_add, ht, add_sub_add_right_eq_sub,
        map_mul, map_mul, h, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ (ih z)
  obtain ⟨n, hn⟩ := hn
  intro x
  simpa [hn, sub_eq_zero] using a x n

lemma sharpInt_surjective : Function.Surjective (Tilt.sharpInt : O♭ →*₀ O) := by
  intro x
  obtain ⟨a, ha⟩ := exists_sharp x.val
  exact ⟨⟨a, (Tilt.norm_sharp _).symm.trans_le (ha ▸ x.prop)⟩, Subtype.ext ha⟩

variable {y : Tilt p (Cp p) →+* Tilt p (Cp p)} {hy : ∀ x, ‖y x‖ = ‖x‖}

lemma Rides.finite {D : ℝ} {r : O →+* Cut p D} (hr : Rides y hy r)
    {f : ℕ} (hf : 0 < f) (j : ℕ) (hyf : FiniteFrob y (f * j))
    {x : O} (hx : x ^ p ^ f = x) : r x = cut p D x := by
  obtain ⟨a, ha, ha'⟩ := periodic_lift hf (x := x.val) (congrArg Subtype.val hx)
  have hya : y a = a := by
    rw [hyf a f hf ha]
    clear hyf
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, ha]
  let b : O♭ := ⟨a, by change ‖a‖ ≤ _; rw [← Tilt.norm_sharp, ha']; exact x.prop⟩
  rw [← show Tilt.sharpInt b = x from Subtype.ext ha', ← hr]
  exact congrArg (fun t : O♭ => cut p D (Tilt.sharpInt t)) (Subtype.ext hya)

theorem pole_rides (y : C♭ →+* C♭) (hy : ∀ x, ‖y x‖ = ‖x‖)
    {f : ℕ} (hf : 0 < f) (j : ℕ) (hyf : FiniteFrob y (f * j))
    (i : integers K →+* O) (hK : resCard K = p ^ f)
    {π : integers K} (hπ : IsUnif (π : K))
    {u : integers K} (e : ℕ) (hu : π ^ e = p * u)
    (he : Depth p (i π ^ e) 1)
    {z : O♭} (hz : Tilt.sharpInt z = i π)
    {H : ℕ} (h : Deep p ((y z.val).sharp - z.val.sharp) H) :
    ∃ r : O →+* Cut p H, Rides y hy r ∧ ∀ x, r (i x) = cut p H (i x) := by
  let Y := unitBall.map y (fun a => (hy a).le)
  let b := Tilt.sharpInt (Y z)
  have cp (n : ℕ) (hn : n ≤ H) : cut p n b = cut p n (i π) := by
    rw [← hz]
    exact cut_eq.mpr (h.mono (by exact_mod_cast hn))
  have rel : i π ^ e = p * i u := by rw [← map_pow, hu, map_mul, map_natCast]
  have agree (n : ℕ) (hn : n ≤ H) (r : O →+* Cut p n) (hr : Rides y hy r) :
      ∀ x, r (i x) = cut p n (i x) := by
    apply agree_of_uniformizer (r.comp i) ((cut p n).comp i) hπ
    · rw [RingHom.comp_apply, RingHom.comp_apply, ← cp n hn, ← hz]
      exact (hr z).symm
    · intro x
      exact hr.finite hf j hyf (x := i (teich K x)) (by
        rw [← hK, ← map_pow, ← map_pow, pow_resCard])
    · refine ⟨e * n, ?_⟩
      rw [RingHom.comp_apply, pow_mul, ← map_pow, rel, map_mul, map_natCast, mul_pow,
        cut_pow_zero le_rfl, zero_mul]
  obtain ⟨v, hv⟩ := sharpInt_surjective (i u)
  let ξ := WittVector.teichmuller p z ^ e - p * WittVector.teichmuller p v
  have gen : Ainf.Generator ξ := by
    apply Ainf.generator_of_norm
    · unfold ξ
      rw [map_sub, map_pow, map_mul, map_natCast, Ainf.theta_teichmuller,
        Ainf.theta_teichmuller, hz, hv, rel, sub_self]
    · have hξ : ξ.coeff 0 = z ^ e := by
        rw [← WittVector.constantCoeff_apply]
        unfold ξ
        rw [map_sub, map_pow, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, sub_zero]
        simp
      have hnorm : ‖z ^ e‖ = ‖i π ^ e‖ := by
        rw [← hz, ← map_pow]; exact (Tilt.norm_sharp _).symm
      rw [hξ, hnorm, he.norm_eq, pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]
  suffices s : ∀ n : ℕ, n ≤ H → Deep p (riding y hy ξ) n by
    obtain ⟨r, hr⟩ := rides_of_generator y hy gen (s H le_rfl)
    exact ⟨r, hr, agree H le_rfl r hr⟩
  intro n
  induction n with
  | zero => intro; rw [Nat.cast_zero]; exact ball_deep_zero _
  | succ n ih =>
    intro hn
    have hn' := (Nat.le_succ _).trans hn
    obtain ⟨r, hr⟩ := rides_of_generator y hy gen (ih hn')
    unfold ξ
    rw [map_sub, map_pow, map_mul, map_natCast, riding_teich, riding_teich]
    change Deep p (b ^ e - p * Tilt.sharpInt (Y v)) _
    have h1 : Deep p (b ^ e - p * i u) n.succ := cut_eq.mp (by
      rw [← rel, map_pow, map_pow, cp _ hn])
    refine h1.trans ?_
    have h2 : Deep p (i u - Tilt.sharpInt (Y v)) n := cut_eq.mp (by
      rw [← agree n hn' r hr, ← hv]; exact (hr v).symm)
    rw [← mul_sub, Nat.cast_succ, add_comm]
    exact ball_depth.deep.mul h2

end OAI.ArithmeticGeometry.Langlands.Adic
