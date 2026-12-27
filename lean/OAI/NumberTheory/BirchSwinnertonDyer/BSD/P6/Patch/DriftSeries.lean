module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Cloud

/-!
Integrating divisibility across slices, allowing inversion of $p$.
The key in `cloud_pay` is to choose a component whose constant
coefficient is nonzero (not divisible by p in the vertical case). Divisibility
on a tail of slices then gives one cloud denominator for the whole
tuple of power series.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open PowerSeries Filter
open scoped PowerSeries.WithPiTopology

variable (p : Primes) {R : Type} [CommRing R] {V : Prop}

section
variable [IsNoetherianRing R] (S : Submonoid R) (P : PowerSeries R → Prop)

/-- Determinant trick by Noetherian induction. -/
private theorem ascend (f : PowerSeries R)
    (step : ∀ g, P g → ∃ a, constantCoeff a ∈ S ∧ ∃ b, P b ∧ f ∣ a * g - X * b)
    (I : Ideal (PowerSeries R)) (hf : f ∈ I)
    (g : PowerSeries R) (hg : P g) :
    ∃ a, constantCoeff a ∈ S ∧ a * g ∈ I := by
  induction I using WellFoundedGT.induction generalizing g with
  | ind I ih =>
    by_cases hi : g ∈ I
    · exact ⟨1, by simp [hi]⟩
    let J := I ⊔ Ideal.span {g}
    have lt : I < J :=
      lt_of_le_not_ge le_sup_left fun le => hi (le ((le_sup_right : Ideal.span {g} ≤ J)
        (Ideal.mem_span_singleton.mpr dvd_rfl)))
    obtain ⟨a, ha, b, hb, dab⟩ := step g hg
    obtain ⟨t, ht, tb⟩ := ih J lt (lt.le hf) b hb
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.mp tb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨t * a - X * c, by simpa using S.mul_mem ht ha, ?_⟩
    rw [show (t * a - X * c) * g = t * (a * g - X * b) + X * y by
      rw [show y = t * b - g * c from eq_sub_of_add_eq e]; ring]
    exact I.add_mem (I.mul_mem_left _ (I.mem_of_dvd dab hf)) (I.mul_mem_left _ hy)

end

variable [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]

private theorem dvd0 {f g : PowerSeries R}
    (h : ∀ᶠ k : ℕ in atTop, evalY p (some k) R f ∣ evalY p (some k) R g) :
    constantCoeff f ∣ constantCoeff g := by
  have cl : IsClosed (Set.range (fun x : R × R => (x.1, x.1 * x.2))) :=
    (isCompact_range (continuous_fst.prodMk (continuous_fst.mul continuous_snd))).isClosed
  obtain ⟨⟨a, b⟩, hab⟩ := cl.mem_of_tendsto
    ((tendsto_evalY p f).prodMk_nhds (tendsto_evalY p g)) (h.mono fun k hk => by
      obtain ⟨c, hc⟩ := hk
      exact ⟨(_, c), Prod.ext rfl hc.symm⟩)
  obtain ⟨rfl, hg⟩ := Prod.mk.inj hab
  exact ⟨b, hg.symm⟩

variable [IsDomain R]

private theorem cloud_dvd (hp : Prime (p.val : R)) {f g : PowerSeries R}
    (nf : constantCoeff f ≠ 0) (vf : V → ¬ (p.val : R) ∣ constantCoeff f)
    (h : ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
      evalY p (some k) R f ∣ (p.val : R)^n * evalY p (some k) R g) :
    ∃ a ∈ cloud p V R, f ∣ a * g := by
  -- Determinant trick; reduce to constant term divisibility.
  simp_rw [← Ideal.mem_span_singleton]
  apply ascend (vapor p V R) (fun z => ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
      evalY p (some k) R f ∣ (p.val : R)^n * evalY p (some k) R z)
    f _ _ (Ideal.mem_span_singleton.mpr dvd_rfl) g h
  intro z hz
  let s := multiplicity (p.val : R) (constantCoeff f)
  obtain ⟨r, er : constantCoeff f = _ ^ s * _, nr⟩ :=
    (FiniteMultiplicity.of_prime_left hp nf).exists_eq_pow_mul_and_not_dvd
  have vs (v : V) : s = 0 := by
    by_contra n
    exact vf v (er.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ n) _)
  refine ⟨(p.val : PowerSeries R)^s, ⟨s, vs, by simp⟩, ?_⟩
  suffices hc : constantCoeff f ∣ constantCoeff ((p.val : PowerSeries R)^s * z) by
    obtain ⟨c, hc⟩ := hc
    obtain ⟨b, eb⟩ : X ∣ (p.val : PowerSeries R)^s * z - f * C c :=
      X_dvd_iff.mpr (by rw [map_sub, hc]; simp)
    refine ⟨b, ?_, ⟨C c, sub_eq_of_eq_add (eq_add_of_sub_eq' eb)⟩⟩
    filter_upwards [hz] with k hk
    obtain ⟨n, hn⟩ := hk
    refine ⟨n + (k+1), ?_⟩
    rw [pow_add, mul_assoc,
      show (p.val : R)^(k+1) = evalY p (some k) R X by simp [evalY_X, dotY],
      ← map_mul, ← eb, map_sub, mul_sub, map_mul, mul_left_comm]
    exact dvd_sub (dvd_mul_of_dvd_right hn _)
      (by rw [map_mul]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  -- Value of f carries the same p-part on every sufficiently close slice.
  refine dvd0 p ?_
  filter_upwards [hz, eventually_ge_atTop s] with k hk ks
  obtain ⟨t, et⟩ := (pow_dvd_pow (p.val : R) (Nat.succ_le_succ ks)).trans (evalY_close p k f)
  let u := r + p.val * t
  have nu : ¬ (p.val : R) ∣ u := fun h => nr ((dvd_add_left (dvd_mul_right ..)).mp h)
  have ef : evalY p (some k) R f = (p.val : R)^s * u := by
    rw [eq_add_of_sub_eq' et, er, pow_succ, mul_assoc, ← mul_add]
  rw [ef] at hk ⊢
  rw [map_mul, map_pow, map_natCast]
  apply mul_dvd_mul_left
  obtain ⟨n, hn⟩ := hk
  obtain ⟨v, ev⟩ := (dvd_mul_left u ((p.val : R)^s)).trans hn
  obtain ⟨w, rfl⟩ := hp.pow_dvd_of_dvd_mul_left n nu (ev ▸ dvd_mul_right ..)
  exact ⟨w, mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) (by rw [ev, mul_left_comm])⟩

/-- Integration lemma. -/
theorem cloud_pay (hp : Prime (p.val : R))
    {ι : Type*} (f g : ι → PowerSeries R)
    (hf : ∃ i, constantCoeff (f i) ≠ 0 ∧ (V → ¬ (p.val : R) ∣ constantCoeff (f i)))
    (h : ∀ᶠ k : ℕ in atTop, Pay (Submonoid.powers (p.val : R))
      (evalY p (some k) R ∘ g) (evalY p (some k) R ∘ f)) :
    Pay (cloud p V R) g f := by
  obtain ⟨i, ni, vi⟩ := hf
  obtain ⟨a, ha, b, eb⟩ := cloud_dvd p hp (g := g i) ni vi (by
    filter_upwards [h] with k hk
    obtain ⟨_, ⟨n, rfl⟩, c, e⟩ := hk
    exact ⟨n, c, (e i).trans (mul_comm ..)⟩)
  have nz : f i ≠ 0 := by rintro e; simp [e] at ni
  refine ⟨a, ha, b, fun j => mul_left_cancel₀ nz ?_⟩
  rw [← mul_assoc _ b, ← eb, mul_assoc, mul_left_comm]
  congr 1
  apply evalY_ext p hp.ne_zero
  filter_upwards [h] with k hk
  obtain ⟨_, ⟨n, rfl⟩, c, e⟩ := hk
  simp only [Function.comp_apply] at e
  exact mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) (by
    rw [map_mul, map_mul, ← mul_assoc _ (evalY _ _ _ (g i)), e, mul_left_comm,
      e, ← mul_assoc, mul_comm c])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
