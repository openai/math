module

public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.Order.Filter.FilterProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Hit.Sample
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Hilbert specialization via relatively closed germ maps
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P8.Affine

open Polynomial Filter

/-- An ultrafilter family of rational points. The germ map is injective,
and anything integral over the image belongs to the image. -/
structure Draw (R : Type) [CommRing R] where
  I : Type
  u : Ultrafilter I
  point : I → R →+* ℚ
  sep {x : R} : x ≠ 0 → ∀ᶠ i in u, point i x ≠ 0
  closed {p : R[X]} (hp : p.Monic) (y : I → ℚ)
    (hy : ∀ᶠ i in u, (p.map (point i)).eval (y i) = 0) :
    ∃ x, ∀ᶠ i in u, point i x = y i

namespace Draw

section Poly

variable {I : Type} (u : Ultrafilter I)

abbrev π : (I → ℚ) →+* Germ u.toFilter ℚ := Germ.coeRingHom _
abbrev atIdx (i : I) : (I → ℚ) →+* ℚ := Pi.evalRingHom _ i

lemma π_eq_iff (a b : I → ℚ) :
    π u a = π u b ↔ ∀ᶠ i in u, a i = b i := Germ.coe_eq

lemma π_surjective : Function.Surjective (π u) :=
  fun a => Germ.inductionOn a (fun b => ⟨b, rfl⟩)

lemma poly_zero_iff (p : (I → ℚ)[X]) :
    p.map (π u) = 0 ↔ ∀ᶠ i in u, p.map (atIdx i) = 0 := by
  constructor
  · intro h
    have : ∀ᶠ i in u, ∀ n ∈ p.support, p.coeff n i = 0 := by
      rw [Finset.eventually_all]
      intro n _
      apply (π_eq_iff u _ 0).mp
      rw [← coeff_map, h]; simp
    filter_upwards [this] with i hi
    ext n
    rw [coeff_map, coeff_zero]
    by_cases hn : n ∈ p.support
    · exact hi n hn
    · rw [notMem_support_iff.mp hn, map_zero]
  · intro h
    ext n
    rw [coeff_map, coeff_zero, ← map_zero (π u), π_eq_iff]
    filter_upwards [h] with i hi
    change atIdx i (p.coeff n) = 0
    rw [← coeff_map, hi, coeff_zero]

lemma poly_eq_iff (p q : (I → ℚ)[X]) :
    p.map (π u) = q.map (π u) ↔ ∀ᶠ i in u, p.map (atIdx i) = q.map (atIdx i) := by
  simpa only [Polynomial.map_sub, sub_eq_zero] using poly_zero_iff u (p - q)

/-- Represent families of polynomials, assuming bounded degree. -/
lemma represents {d : ℕ} (f : I → ℚ[X]) (h : ∀ᶠ i in u, (f i).natDegree ≤ d) :
    ∃ p : (I → ℚ)[X], ∀ᶠ i in u, p.map (atIdx i) = f i := by
  refine ⟨∑ n ∈ Finset.range (d+1), C (fun i => (f i).coeff n) * X ^ n, ?_⟩
  filter_upwards [h] with i hi
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  exact ((f i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hi)).symm

/-- Non-units a.e. specialize to a non-unit at the germ. -/
lemma poly_not_unit (p : (I → ℚ)[X])
    (h : ∀ᶠ i in u, ¬ IsUnit (p.map (atIdx i))) :
    ¬ IsUnit (p.map (π u)) := by
  intro hp
  obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hp
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (π u) (π_surjective u) q
  rw [← Polynomial.map_mul, ← Polynomial.map_one (π u), poly_eq_iff] at hq
  obtain ⟨i, h1, h2⟩ := (h.and hq).exists
  rw [Polynomial.map_mul, Polynomial.map_one] at h2
  exact h1 (isUnit_iff_exists_inv.mpr ⟨_, h2⟩)

end Poly

variable {R : Type} [CommRing R] (D : Draw R)

abbrev K := Germ D.u.toFilter ℚ
abbrev family : R →+* (D.I → ℚ) := RingHom.pi D.point
abbrev germ : R →+* D.K := (π D.u).comp D.family

lemma detect {x : R} (h : ∀ᶠ i in D.u, D.point i x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨_, h1, h2⟩ := (h.and (D.sep hx)).exists
  exact h2 h1

lemma germ_injective : Function.Injective D.germ := by
  refine (injective_iff_map_eq_zero D.germ).mpr fun x h => D.detect ?_
  exact (π_eq_iff D.u _ 0).mp (h.trans (map_zero _).symm)

lemma in_range {z : D.K} (hz : D.germ.IsIntegralElem z) :
    ∃ x, D.germ x = z := by
  obtain ⟨p, hp, hz⟩ := hz
  obtain ⟨y, rfl⟩ := π_surjective D.u z
  rw [← eval_map, ← Polynomial.map_map, eval_map_apply, ← map_zero (π D.u), π_eq_iff] at hz
  have hy : ∀ᶠ i in D.u, (p.map (D.point i)).eval (y i) = 0 := by
    filter_upwards [hz] with i hi
    change (p.map ((atIdx i).comp D.family)).eval (atIdx i y) = 0
    rw [← Polynomial.map_map, eval_map_apply]
    exact hi
  obtain ⟨x, hx⟩ := D.closed hp y hy
  exact ⟨x, (π_eq_iff ..).mpr hx⟩

lemma irreducible_germ {p : R[X]} (hp : p.Monic) (hir : Irreducible p) :
    Irreducible (p.map D.germ) := by
  have lift (f : D.K[X]) (hf : f.Monic) (h : f ∣ p.map D.germ) :
      f ∈ lifts D.germ := by
    let := D.germ.toAlgebra
    exact (lifts_iff_coeff_lifts _).mpr fun i =>
      D.in_range (isIntegral_coeff_of_dvd p f hp hf h i)
  rw [(hp.map _).irreducible_iff_natDegree]
  constructor
  · intro h
    have : p = 1 :=
      Polynomial.map_injective _ D.germ_injective (h.trans (Polynomial.map_one _).symm)
    exact hir.not_isUnit (this ▸ isUnit_one)
  · intro f g hf hg h
    obtain ⟨a, ha⟩ := lift f hf ⟨g, h.symm⟩
    obtain ⟨b, hb⟩ := lift g hg ⟨f, h.symm.trans (mul_comm ..)⟩
    subst f; subst g
    have : p = a * b :=
      Polynomial.map_injective _ D.germ_injective (by rw [Polynomial.map_mul]; exact h.symm)
    rcases hir.isUnit_or_isUnit this with ha|hb
    · exact Or.inl (natDegree_eq_zero_of_isUnit (ha.map (mapRingHom D.germ)))
    · exact Or.inr (natDegree_eq_zero_of_isUnit (hb.map (mapRingHom D.germ)))

theorem irreducible {p : R[X]} (hp : p.Monic) (hir : Irreducible p) :
    ∀ᶠ i in D.u, Irreducible (p.map (D.point i)) := by
  by_contra! H
  have hf : ∀ᶠ i in D.u, ∃ a b, p.map (D.point i) = a*b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    filter_upwards [H] with i hi
    have hh : ¬ IsUnit (p.map (D.point i)) := by
      rw [(hp.map _).isUnit_iff, ← ne_eq, ← (hp.map _).natDegree_pos,
        hp.natDegree_map, hp.natDegree_pos, ne_eq, ← not_congr hp.isUnit_iff]
      exact hir.not_isUnit
    rw [irreducible_iff, and_iff_right hh] at hi
    push Not at hi
    exact hi
  obtain ⟨a, h⟩ := hf.choice
  obtain ⟨b, h⟩ := h.choice
  have bound (i : D.I) (q : ℚ[X]) (hd : q ∣ p.map (D.point i)) :
      q.natDegree ≤ p.natDegree :=
    (natDegree_le_of_dvd hd (hp.map _).ne_zero).trans_eq (hp.natDegree_map _)
  obtain ⟨f, hf⟩ := represents D.u a (h.mono fun i hi => bound i _ ⟨_, hi.1⟩)
  obtain ⟨g, hg⟩ := represents D.u b (h.mono fun i hi =>
    bound i _ ⟨_, hi.1.trans (mul_comm ..)⟩)
  have he : p.map D.germ = f.map (π D.u) * g.map (π D.u) := by
    rw [← Polynomial.map_map, ← Polynomial.map_mul, poly_eq_iff]
    filter_upwards [h, hf, hg] with i hi h1 h2
    rw [Polynomial.map_map, Polynomial.map_mul, h1, h2]
    exact hi.1
  rcases (D.irreducible_germ hp hir).isUnit_or_isUnit he with hu|hu
  · refine poly_not_unit _ _ ?_ hu
    filter_upwards [h, hf] with i hi h1
    rw [h1]; exact hi.2.1
  · refine poly_not_unit _ _ ?_ hu
    filter_upwards [h, hg] with i hi h2
    rw [h2]; exact hi.2.2

/-! ## Adjoining another variable -/

lemma sep_poly {p : R[X]} (hp : p ≠ 0) : ∀ᶠ i in D.u, p.map (D.point i) ≠ 0 := by
  filter_upwards [D.sep (leadingCoeff_ne_zero.mpr hp)] with i hi
  intro h
  apply hi
  rw [leadingCoeff, ← coeff_map, h, coeff_zero]

lemma closed_poly [IsDomain R] {p : R[X][X]} (hp : p.Monic) (y : D.I → ℚ[X])
    (hy : ∀ᶠ i in D.u, (p.map (mapRingHom (D.point i))).eval (y i) = 0) :
    ∃ a : R[X], ∀ᶠ i in D.u, a.map (D.point i) = y i := by
  -- A root in polynomials has bounded degree.
  obtain ⟨t, ht⟩ : ∃ t, p.eval t ≠ 0 := by
    by_contra! hn
    exact hp.ne_zero (Polynomial.funext fun t => by simp [hn])
  have bound : ∀ᶠ i in D.u, (y i).natDegree ≤ max t.natDegree (p.eval t).natDegree := by
    filter_upwards [D.sep_poly ht, hy] with i h hi
    let f := mapRingHom (D.point i)
    have hd := sub_dvd_eval_sub (f t) (y i) (p.map f)
    rw [hi, sub_zero, eval_map_apply] at hd
    have hb := natDegree_le_of_dvd hd h
    nth_rw 1 [← sub_sub_cancel (f t) (y i)]
    exact (natDegree_sub_le _ _).trans
      (max_le_max natDegree_map_le (hb.trans natDegree_map_le))
  obtain ⟨z, hz⟩ := represents D.u y bound
  let := D.germ.toAlgebra
  let := Polynomial.algebra R D.K
  have hint : IsIntegral R[X] (z.map (π D.u)) := by
    refine ⟨p, hp, ?_⟩
    change p.eval₂ (mapRingHom ((π D.u).comp D.family)) ((mapRingHom (π D.u)) z) = 0
    rw [← eval_map, ← mapRingHom_comp, ← Polynomial.map_map, eval_map_apply]
    apply (poly_zero_iff ..).mpr
    filter_upwards [hy, hz] with i hi hz
    change (mapRingHom (atIdx i)) _ = 0
    change (mapRingHom (atIdx i)) z = y i at hz
    rw [← eval_map_apply, Polynomial.map_map, mapRingHom_comp, hz]
    exact hi
  obtain ⟨a, ha⟩ : z.map (π D.u) ∈ lifts D.germ :=
    (lifts_iff_coeff_lifts _).mpr fun i => D.in_range (hint.coeff i)
  have he : (a.map D.family).map (π D.u) = z.map (π D.u) := by
    rw [Polynomial.map_map]; exact ha
  refine ⟨a, ?_⟩
  filter_upwards [hz, (poly_eq_iff ..).mp he] with i h1 h2
  rw [Polynomial.map_map] at h2
  exact h2.trans h1

/-- Extend a good draw to one on R[X] by appending a good draw on ℚ[X]. -/
def extend [IsDomain R] (E : Draw ℚ[X]) : Draw R[X] where
  I := D.I × E.I
  u := D.u.bind (fun i => E.u.map (Prod.mk i))
  point := fun ij => (E.point ij.2).comp (mapRingHom (D.point ij.1))
  sep h := (D.sep_poly h).mono fun _ => fun hi => E.sep hi
  closed {p} hp y hy := by
    change ∀ᶠ i in D.u, ∀ᶠ j in E.u, (p.map ((E.point j).comp
      (mapRingHom (D.point i)))).eval (y (i,j)) = 0 at hy
    simp_rw [← Polynomial.map_map] at hy
    obtain ⟨z, hz⟩ := (hy.mono fun i hi =>
      E.closed (hp.map _) (fun j => y (i,j)) hi).choice
    obtain ⟨a, ha⟩ := D.closed_poly hp z (by
      filter_upwards [hy, hz] with i hy hz
      apply E.detect
      filter_upwards [hy, hz] with j hy hz
      rw [← eval_map_apply, hz]; exact hy)
    refine ⟨a, ?_⟩
    change ∀ᶠ i in D.u, ∀ᶠ j in E.u, E.point j (a.map (D.point i)) = y (i,j)
    filter_upwards [hz, ha] with i hz ha
    rw [ha]; exact hz

def pull {S : Type} [CommRing S] (e : S ≃+* R) : Draw S where
  I := D.I
  u := D.u
  point i := (D.point i).comp e
  sep {x} h := D.sep (show e x ≠ 0 by simpa using h)
  closed hp y hy := by
    simp_rw [← Polynomial.map_map] at hy
    obtain ⟨x, hx⟩ := D.closed (hp.map _) y hy
    obtain ⟨x, rfl⟩ := e.surjective x
    exact ⟨x, hx⟩

def base : Draw ℚ where
  I := Unit
  u := pure ()
  point _ := .id _
  sep h := Eventually.of_forall fun _ => h
  closed _ y _ := ⟨y (), Eventually.of_forall fun _ => rfl⟩

def affine (E : Draw ℚ[X]) : (n : ℕ) → Draw (MvPolynomial (Fin n) ℚ)
  | 0 => base.pull (MvPolynomial.isEmptyAlgEquiv ..).toRingEquiv
  | n+1 => ((affine E n).extend E).pull (MvPolynomial.finSuccEquiv ..).toRingEquiv

end Draw
end BSD.P8.Affine
end

/-! ## A draw for the affine line, from the interpolation argument -/

noncomputable section

namespace BSD.P8.Affine

open Polynomial Filter
open BSD.Modular.Switch Hit

namespace Line

lemma as_eval {R : Type} [CommRing R] (p : ℚ[X][X])
    (h : ℚ →+* R) (q : R[X]) :
    Hit.subst p h q = (p.map (mapRingHom h)).eval q := by
  rw [Hit.subst, spec,
    show eval₂RingHom (C.comp h) X = mapRingHom h from by ext <;> simp]

lemma root_push {R S : Type} [CommRing R] [CommRing S] {p : ℚ[X][X]}
    {h : ℚ →+* R} (k : ℚ →+* S) (f : R →+* S) (q : R[X]) :
    (Hit.subst p h q).map f = Hit.subst p k (q.map f) := by
  rw [as_eval, as_eval]
  change (mapRingHom f) _ = _
  rw [← eval_map_apply, Polynomial.map_map, mapRingHom_comp,
    show f.comp h = k from Subsingleton.elim ..]
  rfl

/-- Arithmetic version of the avoidance argument. Instead of assuming
no geometric polynomial root, ask just that there is none over ℚ.
There is then none over the ultrapower either. -/
lemma avoids {p : ℚ[X][X]} (hc : Clean p)
    (h : ∀ q, p.eval q ≠ 0) :
    ∀ᶠ t in sample, ∀ y, (spec p (.id _) t).eval y ≠ 0 := by
  apply clean_avoids hc
  intro q hq
  have hh := root_push (p := p) (h := Ultra.c.codRestrict Ultra.T Ultra.cT)
    Ultra.c Ultra.T.subtype q
  rw [hq, Polynomial.map_zero] at hh
  obtain ⟨z, hz⟩ := Polynomial.map_surjective (Draw.π (hyperfilter ℕ))
    (Draw.π_surjective _) (q.map Ultra.T.subtype)
  have hs : (Hit.subst p (Pi.constRingHom ℕ ℚ) z).map
      (Draw.π (hyperfilter ℕ)) = 0 := by
    rw [root_push Ultra.c, hz]
    exact hh.symm
  obtain ⟨i, hi⟩ := ((Draw.poly_zero_iff ..).mp hs).exists
  rw [root_push (.id ℚ), as_eval] at hi
  exact h _ (by simpa using hi)

/-- First sample a rational center, then use the HIT sample about it. -/
def centers : Filter ℚ :=
  cofinite.bind fun a : ℚ => sample.map (· + a)

instance : centers.NeBot := by
  refine ⟨fun hh => ?_⟩
  have h : ∅ ∈ centers := by rw [hh]; trivial
  change ∀ᶠ a : ℚ in cofinite, ∀ᶠ _ in sample, False at h
  exact h.exists.choose_spec.exists.choose_spec

lemma centers_le : centers ≤ cofinite := by
  intro S hS
  refine Eventually.of_forall (f := cofinite) fun a => ?_
  exact ((add_left_injective a).tendsto_cofinite.mono_left sample_cofinite) hS

lemma sep_iff {K : Type} [Field K] [CharZero K] (f : ℚ[X] →+* K)
    {p : ℚ[X][X]} (hp : p.Monic) :
    (p.map f).Separable ↔ f (p.resultant (derivative p)) ≠ 0 := by
  rw [Separable, ← isUnit_resultant_iff_isCoprime (hp.map f), isUnit_iff_ne_zero,
    natDegree_derivative, natDegree_derivative p, hp.natDegree_map,
    derivative_map, resultant_map_map]

lemma separable {p : ℚ[X][X]} (hp : p.Monic) (hir : Irreducible p) :
    ∀ᶠ a in cofinite, (p.map (evalRingHom a)).Separable := by
  let f := algebraMap ℚ[X] (FractionRing ℚ[X])
  have hir' : Irreducible (p.map f) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hir
  have hn : p.resultant (derivative p) ≠ 0 := by
    intro h
    exact (sep_iff f hp).mp hir'.separable (by rw [h, map_zero])
  simp only [sep_iff _ hp, coe_evalRingHom]
  simpa [eventually_cofinite] using _root_.Polynomial.finite_setOfPred_isRoot hn

abbrev shift (a : ℚ) : ℚ[X] →+* ℚ[X] := (taylorAlgHom a).toRingHom

lemma shift_shift (a : ℚ) : (shift (-a)).comp (shift a) = .id _ := by
  ext <;> simp [shift]

lemma spec_shift {R : Type} [CommRing R] (p : ℚ[X][X]) (f : ℚ →+* R) (a : ℚ) (t : R) :
    spec (p.map (shift a)) f t = spec p f (t + f a) := by
  rw [spec, spec, Polynomial.map_map]
  congr 1
  ext <;> simp [shift]

lemma avoids_irreducible {p : ℚ[X][X]} (hp : p.Monic) (hir : Irreducible p)
    (h : ∀ q, p.eval q ≠ 0) :
    ∀ᶠ t in centers, ∀ y, (p.map (evalRingHom t)).eval y ≠ 0 := by
  change ∀ᶠ a in cofinite, ∀ᶠ t in sample, ∀ y, (p.map (evalRingHom (t+a))).eval y ≠ 0
  filter_upwards [separable hp hir] with a ha
  have hc : Clean (p.map (shift a)) := by
    refine ⟨hp.map _, ?_⟩
    intro k _ f y
    rw [spec_shift, zero_add, spec,
      show eval₂RingHom f (f a) = f.comp (evalRingHom a) from by ext <;> simp,
      ← Polynomial.map_map, derivative_map, eval_map, eval_map]
    exact ha.eval₂_derivative_ne_zero f
  have hn : ∀ q, (p.map (shift a)).eval q ≠ 0 := by
    intro q hq
    apply h (shift (-a) q)
    have := congrArg (shift (-a)) hq
    rwa [map_zero, ← eval_map_apply, Polynomial.map_map, shift_shift, Polynomial.map_id] at this
  filter_upwards [avoids hc hn] with t ht
  rwa [spec_shift] at ht

abbrev U := Ultrafilter.of centers

lemma closed {p : ℚ[X][X]} (hp : p.Monic) (y : ℚ → ℚ)
    (hy : ∀ᶠ t in U, (p.map (evalRingHom t)).eval (y t) = 0) :
    ∃ q : ℚ[X], ∀ᶠ t in U, evalRingHom t q = y t := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases hir : Irreducible p
    · obtain ⟨q, hq⟩ : ∃ q, p.eval q = 0 := by
        by_contra! h
        obtain ⟨t, h1, h2⟩ := (hy.and
          ((avoids_irreducible hp hir h).filter_mono (Ultrafilter.of_le _))).exists
        exact h2 _ h1
      have hdiv : p ∣ X - C q :=
        (irreducible_X_sub_C q).dvd_symm hir (dvd_iff_isRoot.mpr hq)
      refine ⟨q, ?_⟩
      filter_upwards [hy] with t ht
      have : ((X - C q).map (evalRingHom t)).eval (y t) = 0 :=
        eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdiv) ht
      symm
      simpa [sub_eq_zero] using this
    · have ne : p ≠ 1 := by
        rintro rfl
        simpa using hy.exists
      rw [hp.irreducible_iff_natDegree, and_iff_right ne] at hir
      push Not at hir
      obtain ⟨f,g,hf,hg,rfl,h1,h2⟩ := hir
      rw [natDegree_mul hf.ne_zero hg.ne_zero] at hd
      simp only [Polynomial.map_mul, eval_mul, mul_eq_zero, Ultrafilter.eventually_or] at hy
      rcases hy with hy | hy
      · exact ih _ (by omega) hf hy rfl
      · exact ih _ (by omega) hg hy rfl

end Line

open Line in
public def drawLine : Draw ℚ[X] where
  I := ℚ
  u := U
  point := evalRingHom
  sep {x} hx := by
    apply Eventually.filter_mono ((Ultrafilter.of_le centers).trans centers_le)
    simpa [eventually_cofinite] using _root_.Polynomial.finite_setOfPred_isRoot hx
  closed := closed

end BSD.P8.Affine

end
end OAI.NumberTheory.BirchSwinnertonDyer
