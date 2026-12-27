module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Galois coefficient rings

Finite rings and adic coefficients. We also prove some elementary facts
about changing coefficients.

`GalTag A` allows finite commutative rings, p-adic integers and p-adic
rationals. The Galois action is on cohomology with untwisted coefficients.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-- Tag for commutative coefficient rings on which Galois acts. -/
inductive GalTag : (A : Type) → [CommRing A] → Type 1
| fin (A : Type) [CommRing A] [Finite A] : GalTag A
| z (p : ℕ) [Fact p.Prime] : GalTag ℤ_[p]
| q (p : ℕ) [Fact p.Prime] : GalTag ℚ_[p]

attribute [class] GalTag
attribute [instance low] GalTag.fin
attribute [instance] GalTag.z GalTag.q

namespace GalTag

variable {A B : Type} [a : CommRing A] [b : CommRing B]

variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime]

theorem factor_finite [Finite A] (u : ℤ_[p] →+* A) :
    ∃ (n : ℕ) (v : ZMod (p ^ n) →+* A), v.comp (PadicInt.toZModPow n) = u := by
  have hu : RingHom.ker u ≠ ⊥ := by
    have : Infinite ℤ_[p] := Infinite.of_injective _ Nat.cast_injective
    exact fun h => Infinite.not_finite (Finite.of_injective u ((RingHom.injective_iff_ker_eq_bot u).mpr h))
  obtain ⟨n,h⟩ := PadicInt.ideal_eq_span_pow_p hu
  rw [← PadicInt.ker_toZModPow] at h
  refine ⟨n, _, RingHom.liftOfSurjective_comp _ (ZMod.ringHom_surjective _) ⟨u,h.ge⟩⟩

private theorem probes_fin [Finite A] (u v : ℤ_[p] →+* A) : u = v := by
  obtain ⟨n, w, h⟩ := factor_finite (u.prod v)
  change (RingHom.fst A A).comp (u.prod v) = (RingHom.snd A A).comp (u.prod v)
  rw [← h, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  congr 1
  exact Subsingleton.elim ..

private theorem probes_z (u v : ℤ_[p] →+* ℤ_[p]) : u = v :=
  PadicInt.toZModPow_eq_iff_ext.mp (fun _ => probes_fin ..)

theorem nonunit : ¬ IsUnit (p : ℤ_[p]) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [PadicInt.isUnit_iff, PadicInt.norm_p]
  exact (inv_lt_one_of_one_lt₀ hp).ne

/-! Suppose `u : ℤₚ → ℚᵣ`. For any `x`, `1 + p*s*x^(p+1)` has a
`(p+1)`-th root, where we can choose `s` so `p*s` has valuation one
at `r`. This forces `u x` integral. -/

open Polynomial in
private theorem exists_pow (x : ℤ_[p]) : ∃ y : ℤ_[p], y ^ (p+1) = 1 + p * x := by
  let f : Polynomial ℤ_[p] := X ^ (p+1) - C (1 + p * x)
  have h1 : ‖aeval (1 : ℤ_[p]) f‖ < 1 := by
    have h2 : ‖(p : ℤ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _)
      (mt PadicInt.isUnit_iff.mpr nonunit)
    unfold f
    rw [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self_apply, one_pow,
      sub_add_cancel_left, norm_neg, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt h2
  have h2 : ‖aeval (1 : ℤ_[p]) (derivative f)‖ = 1 := by
    have : ‖((p+1 : ℕ) : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by simp)
    unfold f
    rw [derivative_sub, derivative_C, derivative_X_pow]
    simpa using this
  obtain ⟨y,hy,-⟩ := hensels_lemma (F := f) (a := 1) (by rwa [h2, one_pow])
  exact ⟨y, by simpa [f, sub_eq_zero] using hy⟩

private theorem integral (x y c : ℚ_[p]) {n : ℕ} (hn : 1 < n) (hc : c.valuation = 1)
    (e : y ^ n = 1 + c * x ^ n) : ‖x‖ ≤ 1 := by
  rw [Padic.norm_le_one_iff_val_nonneg]
  by_contra! h
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hz : c * x ^ n ≠ 0 := mul_ne_zero hc0 (pow_ne_zero _ hx)
  have ez : (c * x ^ n).valuation = 1 + n * x.valuation := by
    rw [Padic.valuation_mul hc0 (pow_ne_zero _ hx), hc, Padic.valuation_pow]
  have : (n : ℤ) * x.valuation < -1 :=
    lt_of_le_of_lt (b := (n : ℤ) * -1) (mul_le_mul_of_nonneg_left (by omega) (by omega))
      (by omega)
  have e' : y ^ n + -1 = c * x ^ n := by rw [e]; ring
  have hneg : 0 ≤ (-1 : ℚ_[p]).valuation := (Padic.norm_le_one_iff_val_nonneg _).mp (by simp)
  have h1 := Padic.le_valuation_add (e' ▸ hz : y ^ n + -1 ≠ 0)
  rw [e', ez, Padic.valuation_pow] at h1
  have hy : y ≠ 0 := by
    intro hy
    rw [hy, Padic.valuation_zero] at h1
    omega
  have h2 := Padic.le_valuation_add (e ▸ pow_ne_zero _ hy)
  rw [← e, ez, Padic.valuation_one, Padic.valuation_pow] at h2
  have eq : (n : ℤ) * y.valuation = 1 + n * x.valuation := by omega
  have hd : (n : ℤ) ∣ 1 := ⟨y.valuation - x.valuation, by rw [mul_sub]; omega⟩
  norm_cast at hd
  exact hn.ne' (Nat.eq_one_of_dvd_one hd)

theorem probe_integral (u : ℤ_[p] →+* ℚ_[r]) (x : ℤ_[p]) : ‖u x‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hr : r.Prime := Fact.out
  obtain ⟨s,hc⟩ : ∃ s : ℕ, ((p : ℚ_[r]) * s).valuation = 1 := by
    by_cases e : p = r
    · subst r
      exact ⟨1, by rw [Nat.cast_one, mul_one, Padic.valuation_p]⟩
    · refine ⟨r, ?_⟩
      have h : ¬ r ∣ p := (hp.dvd_iff_eq hr.ne_one).not.mpr e
      rw [Padic.valuation_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hr.ne_zero),
        Padic.valuation_p, Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd h]
      simp
  obtain ⟨y,e⟩ := exists_pow ((s : ℤ_[p]) * x ^ (p+1))
  refine integral (u x) (u y) _ (n := p+1) (by have := hp.pos; omega) hc ?_
  rw [← map_pow, e, ← mul_assoc]
  simp

theorem probe_factor (u : ℤ_[p] →+* ℚ_[r]) :
    ∃ v : ℤ_[p] →+* ℤ_[r], (algebraMap _ _).comp v = u := by
  let v : ℤ_[p] →+* ℤ_[r] :=
    { toFun := fun a => ⟨u a, probe_integral u a⟩
      map_zero' := Subtype.ext (map_zero u)
      map_one' := Subtype.ext (map_one u)
      map_add' := fun a b => Subtype.ext (map_add u a b)
      map_mul' := fun a b => Subtype.ext (map_mul u a b) }
  exact ⟨v, rfl⟩

theorem probe_eq_z (u : ℤ_[p] →+* ℤ_[r]) : p = r := by
  by_contra h
  have hc : Nat.Coprime p r := (Nat.coprime_primes Fact.out Fact.out).mpr h
  have hu : IsUnit (r : ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr hc)
  apply nonunit (p := r)
  simpa only [map_natCast] using hu.map u

theorem probe_eq (u : ℤ_[p] →+* ℚ_[r]) : p = r :=
  probe_eq_z (probe_factor u).choose

theorem probe_eq_field (u : ℚ_[p] →+* ℚ_[r]) : p = r :=
  probe_eq (u.comp (algebraMap _ _))

private theorem not_probe (u : ℚ_[p] →+* ℤ_[r]) : False := by
  have hr := (Fact.out : r.Prime).ne_zero
  have hu : IsUnit (r : ℚ_[p]) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hr)
  apply nonunit (p := r)
  simpa only [map_natCast] using hu.map u

theorem probes [s : GalTag A] (u v : ℤ_[p] →+* A) : u = v := by
  cases s
  · exact probes_fin ..
  · obtain rfl := probe_eq_z u
    exact probes_z ..
  · obtain rfl := probe_eq u
    obtain ⟨f,rfl⟩ := probe_factor u
    obtain ⟨g,rfl⟩ := probe_factor v
    rw [probes_z f g]

theorem probes_field [GalTag A] (u v : ℚ_[p] →+* A) : u = v :=
  IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (probes ..)

private theorem no_fin [Finite A] [CharZero B] (f : A →+* B) : False := by
  have := f.charZero
  exact Infinite.not_finite (Finite.of_injective _ (Nat.cast_injective (R := A)))

private theorem tag_heq (s : GalTag A) (t : GalTag B)
    (h : A = B) (e : a ≍ b) : s ≍ t := by
  have hh : Nonempty ((A →+* B) × (B →+* A)) := by
    subst h; obtain rfl := eq_of_heq e; exact ⟨.id _, .id _⟩
  obtain ⟨⟨f,g⟩⟩ := hh
  cases s <;> cases t
  · subst h; obtain rfl := eq_of_heq e; rfl
  · exact (no_fin f).elim
  · exact (no_fin f).elim
  · exact (no_fin g).elim
  · obtain rfl := probe_eq_z f
    rfl
  · exact (not_probe g).elim
  · exact (no_fin g).elim
  · exact (not_probe f).elim
  · obtain rfl := probe_eq_field f
    rfl

instance : Subsingleton (GalTag A) := ⟨fun s t => eq_of_heq (tag_heq s t rfl .rfl)⟩

/-- Reduce a claim about change of coefficients to the following: composition and identity,
finite rings, reduction from ℤₚ, extension ℤₚ→ℚₚ, trivial ring target. -/
theorem maps
    {P : ∀ (A B : Type) [CommRing A] [CommRing B] [GalTag A] [GalTag B],
      (A →+* B) → Prop}
    (comp : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
      [GalTag A] [GalTag B] [GalTag C] (f : A →+* B) (g : B →+* C),
      P A B f → P B C g → P A C (g.comp f))
    (refl : ∀ (A : Type) [CommRing A] [GalTag A], P A A (.id _))
    (finite : ∀ (A B : Type) [CommRing A] [CommRing B] [Finite A] [Finite B] f, P A B f)
    (red : ∀ (p : ℕ) [Fact p.Prime] n, P ℤ_[p] (ZMod (p ^ n)) (PadicInt.toZModPow n))
    (ext : ∀ (p : ℕ) [Fact p.Prime], P ℤ_[p] ℚ_[p] (algebraMap _ _))
    (triv : ∀ (A B : Type) [CommRing A] [CommRing B] [GalTag A] [GalTag B]
      [Subsingleton B] f, P A B f) :
    ∀ (A B : Type) [CommRing A] [CommRing B] [GalTag A] [GalTag B] f, P A B f := by
  intro A B a b s t f
  cases s <;> cases t
  · exact finite ..
  · exact (no_fin f).elim
  · exact (no_fin f).elim
  · obtain ⟨n,g,rfl⟩ := factor_finite f
    exact comp _ _ _ _ _ (red _ n) (finite ..)
  · obtain rfl := probe_eq_z f
    rw [probes f (.id _)]
    exact refl _
  · obtain rfl := probe_eq f
    rw [probes f (algebraMap _ _)]
    exact ext _
  · rename_i l _ _
    cases subsingleton_or_nontrivial B
    · exact triv ..
    · have : Infinite ℚ_[l] := Infinite.of_injective _ Nat.cast_injective
      exact (Infinite.not_finite (Finite.of_injective _ f.injective)).elim
  · exact (not_probe f).elim
  · obtain rfl := probe_eq_field f
    rw [probes_field f (.id _)]
    exact refl _

end GalTag

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
