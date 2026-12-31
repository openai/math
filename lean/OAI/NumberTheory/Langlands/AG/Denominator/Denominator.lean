module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Denominators in a Noetherian normal ring

If d∤a, multiplying a/d by a scalar we can maximize the denominator ideal,
producing a prime. At such prime every nonzero scalar in R exits R after
repeatedly multiplying by the fraction (determinant trick); just before
exiting we obtain an element not in the prime. This gives both minimality
and the DVR power comparisons.
-/

namespace OAI.NumberTheory.Langlands.AG.Denominator

variable {R : Type} [CommRing R]

def colon (d a : R) : Ideal R :=
  Submodule.comap (LinearMap.mulLeft R a) (Ideal.span {d})

lemma mem {d a x : R} : x ∈ colon d a ↔ d ∣ a * x :=
  Ideal.mem_span_singleton

lemma le_mul (d a b : R) : colon d a ≤ colon d (a * b) := by
  intro x hx
  rw [mem, mul_right_comm]
  exact dvd_mul_of_dvd_left (mem.mp hx) _

variable [IsNoetherianRing R] {d a : R}

/-- Maximize while avoiding S. -/
lemma maximize (S : Submonoid R) (h : ∀ x ∈ S, x ∉ colon d a) :
    ∃ b, (colon d (a * b)).IsPrime ∧ ∀ x ∈ S, x ∉ colon d (a * b) := by
  let T := {p | ∃ b, p = colon d (a * b) ∧ ∀ x ∈ S, x ∉ p}
  have hT : T.Nonempty := ⟨_, 1, by rw [mul_one], h⟩
  obtain ⟨p, hp, max⟩ : ∃ p ∈ T, ∀ q ∈ T, p ≤ q → q ≤ p := by
    exact ⟨_, wellFounded_gt.min_mem _ hT, fun q hq le =>
      by_contra fun hn => wellFounded_gt.not_lt_min _ hq (lt_of_le_not_ge le hn)⟩
  obtain ⟨b, rfl, hb⟩ := hp
  have rule (x) (hx : ∀ t ∈ S, x * t ∉ colon d (a*b)) (y)
      (hy : x*y ∈ colon d (a*b)) : y ∈ colon d (a*b) :=
    max _ ⟨b*x, mul_assoc a b x ▸ rfl, fun t ht h' => hx t ht
      (mem.mpr ((mul_assoc (a*b) x t) ▸ mem.mp h'))⟩ (le_mul d (a*b) x)
      (by rwa [mem, mul_assoc, ← mem])
  refine ⟨b, ⟨fun e => hb 1 S.one_mem (by rw [e]; trivial), ?_⟩, hb⟩
  intro x y hxy
  refine or_iff_not_imp_left.mpr fun hn => rule x (fun t ht h => hn ?_) y hxy
  exact rule t (fun t' ht' => hb _ (S.mul_mem ht ht')) x (mul_comm x t ▸ h)

variable [IsDomain R] [IsIntegrallyClosed R]

local notation "K" => FractionRing R
local notation "j" => algebraMap R K

def HasPole (p : Ideal R) (z : K) : Prop :=
  (¬ IsIntegral R z) ∧ ∀ x ∈ p, ∃ y, z * j x = j y

omit [IsNoetherianRing R] in
lemma pole (hd : d ≠ 0) (hp : (colon d a).IsPrime) :
    HasPole (colon d a) (j a / j d) := by
  have hd' : j d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd
  constructor
  · intro h
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
    have e : a = d * b := IsFractionRing.injective R K
      (by rw [map_mul, mul_comm]; exact (div_eq_iff hd').mp hb.symm)
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (mem.mpr (by rw [mul_one]; exact ⟨_, e⟩)))
  · intro x hx
    obtain ⟨y, hy⟩ := mem.mp hx
    exact ⟨y, by rw [div_mul_eq_mul_div, ← map_mul, hy, map_mul, mul_div_cancel_left₀ _ hd']⟩

variable {p q : Ideal R} {z : FractionRing R}

omit [IsIntegrallyClosed R] in
/-- Some iterate exits R. -/
lemma unbounded (h : ¬ IsIntegral R z) (x : R) (hx : x ≠ 0) :
    ¬ ∀ n : ℕ, z^n * j x ∈ (1 : Submodule R K) := by
  intro he
  let N := Submodule.span R (Set.range (fun n : ℕ => z^n * j x))
  have le : N ≤ 1 := Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact he n)
  have mem (n : ℕ) : z^n * j x ∈ N := Submodule.subset_span ⟨n, rfl⟩
  refine h (isIntegral_of_smul_mem_submodule N ?_ ((Submodule.fg_unit 1).of_le le) z ?_)
  · intro e
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx
      (by simpa [e] using mem 0)
  · have : N ≤ N.comap (LinearMap.mulLeft R z) := Submodule.span_le.mpr (by
      rintro _ ⟨n, rfl⟩
      change z * _ ∈ N
      simpa [pow_succ', mul_assoc] using mem (n+1))
    exact fun _ hx => this hx

omit [IsIntegrallyClosed R] in
lemma jump (h : HasPole p z) (le : q ≤ p) {x : R} (hx : x ≠ 0) (hx' : x ∈ q) :
    ∃ b ∈ q, ∃ c ∉ q, z * j b = j c ∧ ∃ n : ℕ, 0 < n ∧ z^n * j x = j c := by
  by_contra hn
  refine unbounded h.1 _ hx (fun n => ?_)
  obtain ⟨b, _, e⟩ : ∃ b ∈ q, z^n * j x = j b := by
    induction n with
    | zero => exact ⟨_, hx', by simp⟩
    | succ n ih =>
      obtain ⟨b, hb, e⟩ := ih
      obtain ⟨c, hc⟩ := h.2 b (le hb)
      have e' : z^(n+1) * j x = j c := by rw [pow_succ', mul_assoc, e, hc]
      exact ⟨c, by_contra fun he => hn ⟨_, hb, c, he, hc, _, Nat.succ_pos _, e'⟩, e'⟩
  exact Submodule.mem_one.mpr ⟨b, e.symm⟩

public lemma obstruction (hd : d ≠ 0) (ha : ¬ d ∣ a) :
    ∃ p : PrimeSpectrum R, Minimal (fun q => d ∈ q.asIdeal) p ∧
      ∃ b ∈ p.asIdeal, ∃ c ∉ p.asIdeal, a * b = d * c := by
  obtain ⟨r, hp, -⟩ := maximize (a := a) (d := d) ⊥ (by rintro _ rfl; simpa [mem])
  have hm : d ∈ colon d (a*r) := mem.mpr (dvd_mul_left ..)
  have h := pole hd hp
  obtain ⟨b, hb, c, hc, e, -⟩ := jump h le_rfl hd hm
  refine ⟨⟨_, hp⟩, ⟨hm, ?_⟩, _, Ideal.mul_mem_left _ r hb, c, hc, ?_⟩
  · intro q hq le t ht
    obtain ⟨b, hb, c, hc, e, -⟩ := jump h le hd hq
    obtain ⟨u, hu⟩ := h.2 t ht
    have et : c * t = u * b := IsFractionRing.injective R K (by
      rw [map_mul, map_mul, ← e, mul_right_comm, hu])
    exact (q.isPrime.mem_or_mem (et.symm ▸ Ideal.mul_mem_left _ u hb)).resolve_left hc
  · refine IsFractionRing.injective R K ?_
    rw [← mul_assoc, map_mul, map_mul _ d c, mul_comm (j d)]
    rw [div_mul_eq_mul_div] at e
    exact (div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd)).mp e

public lemma relate (hd : d ≠ 0) (ha : a ≠ 0) (m : PrimeSpectrum R)
    (hm : Minimal (fun q => d ∈ q.asIdeal) m) :
    ∃ n l : ℕ, 0 < n ∧ ∃ b ∉ m.asIdeal, ∃ c ∉ m.asIdeal, a ^ n * b = d ^ l * c := by
  by_cases ha' : a ∈ m.asIdeal
  swap
  · exact ⟨1, 0, one_pos, 1, m.isPrime.one_notMem, a, ha', by simp⟩
  obtain ⟨r, hp, ho⟩ := maximize (d := d) (a := 1) m.asIdeal.primeCompl (by
    intro x hx hx'
    rw [mem, one_mul] at hx'
    exact hx (Ideal.mem_of_dvd _ hx' hm.1))
  let t : PrimeSpectrum R := ⟨_, hp⟩
  obtain rfl : t = m := hm.eq_of_le (mem.mpr (dvd_mul_left ..)) (fun x hx => by_contra fun hn => ho _ hn hx)
  have h := pole hd hp
  obtain ⟨_, _, v, hv, -, n, hn, en⟩ := jump h le_rfl hd hm.1
  obtain ⟨_, _, w, hw, -, l, -, el⟩ := jump h le_rfl ha ha'
  refine ⟨n, l, hn, v^l, t.asIdeal.primeCompl.pow_mem hv _, w^n, t.asIdeal.primeCompl.pow_mem hw _,
    IsFractionRing.injective R K ?_⟩
  simp only [map_mul, map_pow, ← en, ← el, mul_pow, ← pow_mul]
  rw [Nat.mul_comm n l, mul_left_comm, mul_comm (j a ^ n), mul_left_comm]

end OAI.NumberTheory.Langlands.AG.Denominator
