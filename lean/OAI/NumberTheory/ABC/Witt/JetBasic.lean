module

public import OAI.NumberTheory.ABC.Witt.Eval
public import OAI.NumberTheory.ABC.Witt.WeightsBasic

/-!
# Elementary Witt jets

Equality of jets (`Jet`) is defined using a lower bound on weights,
after translation. Here are the basic consequences: coefficient
interpretation, compatibility with degree cutoffs and point evaluation,
and ring congruence rules.
-/

public section

namespace OAI.NumberTheory.ABC.Witt.Jet

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
variable {z : σ → W p s R} {d e : ℝ} {f g u v : WP σ s R}

theorem high (h : Jet z d f g) : High (wt p) d (shift z (f - g)) := h

theorem mono (h : Jet z d f g) (he : e ≤ d) : Jet z e f g :=
  h.high.mono he

@[simp, refl] theorem refl (f : WP σ s R) : Jet z d f f := by
  simp [Jet]

theorem coeff (h : Jet z d f g) {m : σ × Fin s →₀ ℕ}
    (hm : Finsupp.weight (wt p) m ≤ d) :
    (shift z f).coeff m = (shift z g).coeff m := by
  simpa only [map_sub, coeff_sub, sub_eq_zero] using h.high.coeff_eq_zero hm

theorem iff_coeff :
    Jet z d f g ↔ ∀ m : σ × Fin s →₀ ℕ, Finsupp.weight (wt p) m ≤ d →
      (shift z f).coeff m = (shift z g).coeff m := by
  refine ⟨fun h _ => h.coeff, fun h m hm => lt_of_not_ge fun hw => ?_⟩
  exact mem_support_iff.mp hm (by rw [map_sub, coeff_sub, h m hw, sub_self])

theorem waeval (h : Jet z d f g) (hd : 0 ≤ d) :
    waeval z f = waeval z g := by
  rw [← constantCoeff_shift, ← constantCoeff_shift]
  exact h.coeff (m := 0) (by simpa)

@[symm] theorem symm (h : Jet z d f g) : Jet z d g f :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).symm

theorem trans (h : Jet z d f g) (h' : Jet z d g u) : Jet z d f u :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).trans (h'.coeff hm)

theorem of_eq (h : f = g) : Jet z d f g := h ▸ refl _

theorem add (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f + u) (g + v) := by
  rw [Jet, add_sub_add_comm, map_add]
  exact h.high.add h'.high

theorem neg (h : Jet z d f g) : Jet z d (-f) (-g) := by
  simpa only [Jet, neg_sub_neg] using h.symm

theorem sub (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f - u) (g - v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sub_zero_iff : Jet z d (f - g) 0 ↔ Jet z d f g := by
  rw [Jet, Jet, sub_zero]

theorem mul_left (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (u * f) (u * g) := by
  rw [Jet, ← mul_sub, map_mul]
  exact h.high.mul_left fun i => pow_nonneg (Nat.cast_nonneg _) _

theorem mul_right (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (f * u) (g * u) := by
  rw [mul_comm f, mul_comm g]
  exact h.mul_left u

theorem mul (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f * u) (g * v) :=
  (h.mul_right u).trans (h'.mul_left g)

theorem smul (h : Jet z d f g) (r : R) :
    Jet z d (r • f) (r • g) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact h.mul_left _

theorem pow (h : Jet z d f g) (n : ℕ) : Jet z d (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem sum {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  rw [Jet, ← Finset.sum_sub_distrib, map_sum]
  exact High.sum fun i hi => (h i hi).high

theorem prod {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  rw [← Finset.prod_attach, ← Finset.prod_attach _ b]
  exact Finset.prod_hom_rel (refl _) fun i _ _ => (h i i.property).mul

theorem map (h : Jet z d f g) {S : Type*} [CommRing S] (φ : R →+* S) :
    Jet (fun i => W.map φ (z i)) d (map φ f) (map φ g) := by
  rw [Jet, ← map_sub, ← map_shift]
  exact h.high.map φ

end OAI.NumberTheory.ABC.Witt.Jet
