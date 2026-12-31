module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Actual.Shape
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.FDisk

/-!
## Realization of the bounded disk axiom

A regular element x of BCris, after multiplication by a power of
ξ₁, is on the closed FF disk. This gives a function on the bounded
open disk.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

namespace Actual

open ArithmeticGeometry.Langlands.FF

variable [PeriodRings] [PeriodRingModel] [Theory] [Theta] [PeriodRealization]
variable [WittData] [Divisors] [TLaws]
variable (p : ℕ) [Fact p.Prime]

private abbrev Plus := Bt p (Cp p) .allPlus
private abbrev Circle := Bt p (Cp p) .unit

private abbrev leg (i : ℤ) : Plus p →ₐ[ℚ_[p]] Circle p :=
  B.phi p _ i (fits_allPlus_zpow ..)

omit [WittData] [Divisors] [TLaws] in
private lemma leg_eq (i : ℤ) (y) :
    castO p (BdRPlus.ofCircle p (leg p i y)) = j p (-i) (BCris.ofPlus p y) := by
  change _ = algebraMap _ (BdR p) ((BCris.phi p ^ (- -i)) (BCris.ofPlus p y))
  rw [neg_neg, phi_plus, BCris.map_ofPlus, B.res_phi]

omit [WittData] [Divisors] in
private lemma leg_div (i : ℤ) (x : BCris p) (hx : j p (-i) x ∈ O p)
    (y) (k : ℕ) (e : BCris.ofPlus p y = BCris.t p ^ k * x) :
    t p (Cp p) .unit ^ k ∣ leg p i y := by
  apply ((BdRPlus.hull p).pow_dvd_ι _ _).mp
  obtain ⟨v, hv⟩ := hx
  have he : BdRPlus.ofCircle p (leg p i y) =
      (BdRPlus.ofCircle p (leg p i (t ..))) ^ k * v := by
    apply BdRPlus.injective
    rw [leg_eq, map_mul, map_pow, leg_eq, hv, BCris.ofPlus_t, e, map_mul, map_pow]
  change BdRPlus.ofCircle p (t ..) ^ k ∣ BdRPlus.ofCircle p (leg p i y)
  rw [he, leg, phi_t, Algebra.smul_def, map_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_left ..) k) _

private abbrev boundary : Plus p := B.ofLaurent _ _ _ (BKF.xi p 1)

omit [PeriodRings] [PeriodRingModel] [PeriodRealization] [Divisors] in
private lemma boundary_div : t p (Cp p) .unit ∣ leg p (-1) (boundary p) := by
  rw [leg, boundary, B.phi_ofLaurent]
  change _ ∣ B.ofLaurent _ _ _ (phiQ _ _ (incQ _ _))
  rw [phiQ_inc, phi_ξ, add_neg_cancel]
  change _ ∣ B.ofWitt p _ _ (ξ p 0)
  rw [← theta_eq_zero_iff, theta_ofWitt, (generator p).1]; rfl

private abbrev restr : Plus p →ₐ[ℚ_[p]] FDisk p :=
  B.res _ _ (Region.le_allPlus _)
private abbrev bd : FDisk p := restr p (boundary p)

private lemma extend (x : BCris p) (hx : ∀ f : ℤ, f < 1 → j p f x ∈ O p)
    (y) (k : ℕ) (e : BCris.ofPlus p y = BCris.t p ^ k * x) :
    t p (Cp p) (tail p) ^ k ∣ bd p ^ k * restr p y := by
  apply (t_pow_dvd Region.full_plusTail _ _).mpr
  intro i hi
  have le : -1 ≤ i :=
    (zpow_le_zpow_iff_right₀ (one_lt_p p)).mp (by rw [zpow_neg_one]; exact hi)
  rw [map_mul, map_pow, bd, restr, B.phi_res, B.phi_res]
  rcases le.eq_or_lt with hi|hi
  · subst i
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (boundary_div p) _) _
  exact dvd_mul_of_dvd_right (leg_div p i x (hx _ (by omega)) _ _ e) _

private abbrev diskPt : FDisk p →+* BdR p :=
  (castO p).comp ((BdRPlus.ofCircle p).comp (B.res p _
    (Region.unit_le (show (1 : ℝ) ∈ tail p from
      (inv_lt_one_of_one_lt₀ (one_lt_p p)).le)))).toRingHom

omit [WittData] [Divisors] [TLaws] in
private lemma diskPt_restr (y) :
    diskPt p (restr p y) = algebraMap _ (BdR p) (BCris.ofPlus p y) := by
  rw [BCris.map_ofPlus]
  apply congrArg (castO p)
  exact congrArg (BdRPlus.ofCircle p) (B.res_res _)

private lemma disk_extends (x : BCris p) (hx : ∀ f : ℤ, f < 1 → j p f x ∈ O p) :
    ∃ (k : ℕ) (z : FDisk p),
      diskPt p (bd p) ^ k * algebraMap _ (BdR p) x = diskPt p z := by
  obtain ⟨k, y, e⟩ := BCris.clear x
  obtain ⟨z, hz⟩ := extend p x hx y k e
  have rt : restr p (t ..) = t .. := res_t _
  have h := congrArg (diskPt p) hz
  rw [← rt, map_mul, map_pow, diskPt_restr p y, e, map_mul, map_pow, map_mul, map_pow, diskPt_restr p (t ..),
      BCris.ofPlus_t, mul_left_comm] at h
  exact ⟨k, z, (((BCris.isUnit_t p).map _).pow _).mul_left_cancel h⟩

omit [PeriodRings] [PeriodRingModel] [Theory] [Theta] [PeriodRealization] [WittData] [Divisors] [TLaws] in
private lemma transfer {A C F D : Type} [CommRing A] [CommRing C] [CommRing F] [CommRing D]
    (a : A →+* F) (inj : Function.Injective a)
    (b : A) (d : A →+* D) (unit : IsUnit (d b))
    (c : C →+* F) (ext : ∀ x, ∃ (k : ℕ) (z:A), a b ^ k * c x = a z) :
    ∃ g : C →+* D, ∀ x z, c x = a z → g x = d z := by
  choose k r eq using ext
  choose v ev using fun x => (unit.pow (k x)).exists_right_inv
  let g x := v x * d (r x)
  have test (x) (n : ℕ) (z) (h : a b ^ n * c x = a z) :
      d b ^ n * g x = d z := by
    have cross : b ^ n * r x = b ^ k x * z := inj (by
      rw [map_mul, map_mul, map_pow, map_pow, ← h, ← eq, mul_left_comm])
    unfold g
    rw [mul_left_comm, ← map_pow, ← map_mul, cross, map_mul, map_pow, ← mul_assoc,
        mul_comm (v x), ev, one_mul]
  have base x z (h : c x = a z) : g x = d z := by
    simpa using test x 0 z (by simpa using h)
  have add x y : g (x + y) = g x + g y := by
    let n := k y + k x
    have clear z (m) (e : n = m + k z) :
        a b ^ n * c z = a (b ^ m * r z) := by
      rw [e, pow_add, mul_assoc, eq, map_mul, map_pow]
    apply (unit.pow n).mul_left_cancel
    rw [mul_add, test x n _ (clear _ _ rfl), test y n _ (clear _ _ (add_comm ..)), ← map_add]
    apply test
    rw [map_add, map_add, mul_add, clear x _ rfl, clear y _ (add_comm ..)]
  have mul x y : g (x * y) = g x * g y := by
    apply (unit.pow (k x + k y)).mul_left_cancel
    nth_rw 2 [pow_add]
    rw [mul_mul_mul_comm _ _ (g x), test _ _ _ (eq x), test _ _ _ (eq y), ← map_mul]
    apply test
    rw [map_mul, map_mul, pow_add, mul_mul_mul_comm, eq, eq]
  exact ⟨⟨⟨⟨g, by simpa using base 1 1 (by simp)⟩, mul⟩,
    by simpa using base 0 0 (by simp), add⟩, base⟩

lemma sees : Nonempty (shape p).Sees := by
  obtain ⟨d, hd⟩ := disk_of_FF p
  have inj : Function.Injective (diskPt p) := fun _ _ h =>
    B.res_injective _ (BdRPlus.ofCircle_injective p (BdRPlus.injective p h))
  have line (a) : onto p a = restr p (B.ofLaurent _ _ _ a) :=
    (B.res_ofLaurent _).symm
  have unit : IsUnit (d (bd p)) := by
    rw [bd, boundary, ← line, BKF.xi, hd]
    exact Bench.ξ_unit (x := RingHom.id _) (b := board p) rfl
      (Fact.out : p.Prime).pos 1 (by simp)
  let c : (shape p).shore →+* BdR p :=
    (algebraMap (BCris p) (BdR p)).comp (shape p).shore.subtype
  obtain ⟨g, hg⟩ := transfer _ inj _ _ unit c
    (fun x => disk_extends p _ x.property)
  refine ⟨⟨g, fun a => ?_⟩⟩
  rw [← hd]
  apply hg
  rw [line, diskPt_restr]
  rfl

end Actual
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
