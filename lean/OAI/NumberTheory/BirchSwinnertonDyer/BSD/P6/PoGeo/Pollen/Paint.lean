module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Formal

/-!
## Painting blueprints with specified jets

We choose branch polynomials to prescribe coefficients of a normalized
inverse square root series at the cusp. In `Allows.color`, surjectivity
of the linearizations lets us prescribe the images of the first two
positive-order coefficients without changing the branch polynomial at the cusp.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen

open Polynomial

variable {d : ℕ} {K : Type} [CommRing K]

/-- Add a scalar polynomial times a direction, preserving the Fermat specialization. -/
def tint (p : Blueprint d K) (h : Specimen d K)
    (g : K[X]) (hg : eval 1 g = 0) : Blueprint d K where
  toSpecimen := Specimen.ofHomog _ (p.homog.add ((h.homog.map C).C_mul g))
  at_one := by
    apply Specimen.Q_inj
    rw [← p.at_one, Specimen.bc_Q, Specimen.ofHomog_Q, Specimen.bc_Q]
    simp [hg]

lemma tint_Q (p : Blueprint d K) (h : Specimen d K)
    (g : K[X]) (hg : eval 1 g = 0) :
    (tint p h g hg).Q = p.Q + MvPolynomial.C g * MvPolynomial.map C h.Q :=
  by simp [tint]

variable {R S : Type} [CommRing R] [CommRing S]

def pigment (p : Specimen d K) (a : K →+* R) (x : Fin (d+1) → R) : R :=
  MvPolynomial.eval₂Hom a x p.Q

lemma map_pigment (p : Specimen d K) (a : K →+* R) (x : Fin (d+1) → R)
    (g : R →+* S) :
    g (pigment p a x) = pigment p (g.comp a) (g ∘ x) :=
  MvPolynomial.eval₂_comp_left ..

lemma pigment_bc (p : Specimen d K) (a : K →+* R) (g : R →+* S) (x : Fin (d+1) → S) :
    pigment (p.bc a) g x = pigment p (g.comp a) x := by
  rw [pigment, Specimen.bc_Q, MvPolynomial.eval₂Hom_map_hom]
  rfl

lemma pigment_eq (p : Specimen d K) (a : K →+* R) (x : Fin (d+1) → R) :
    pigment p a x = MvPolynomial.eval x (p.bc a).Q := by
  rw [Specimen.bc_Q, MvPolynomial.eval_map]
  rfl

lemma pigment_affine (p : Specimen d K) (a : K →+* R) (x : Fin d → R) :
    pigment p a (Fin.cons 1 x) = MvPolynomial.eval₂Hom a x p.q.val := by
  rw [pigment_eq, Specimen.eval_Q_cons, Specimen.bc_q, Poly.val_bc, MvPolynomial.eval_map]
  rfl

lemma pigment_tint (p : Blueprint d K) (h : Specimen d K)
    (g : K[X]) (hg : eval 1 g = 0) (b : K[X] →+* R) (x : Fin (d+1) → R) :
    pigment (tint p h g hg).toSpecimen b x =
      pigment p.toSpecimen b x + b g * pigment h (b.comp C) x := by
  rw [pigment, tint_Q, map_add, map_mul, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_map_hom]
  rfl

/-- Branch window at point `v`: evaluated in homogeneous coordinates,
shifted by substituting `t ↦ v+X`. -/
def window (p : Blueprint d K) (a : K →+* R) (x : Fin (d+1) → R)
    (v : K) : R[X] :=
  pigment p.toSpecimen (eval₂RingHom (C.comp a) (C (a v) + X)) (C ∘ x)

lemma window_tint (p : Blueprint d K) (h : Specimen d K)
    (g : K[X]) (hg : eval 1 g = 0) (a : K →+* R) (x : Fin (d+1) → R) (v : K) :
    window (tint p h g hg) a x v = window p a x v +
      eval₂RingHom (C.comp a) (C (a v) + X) g * C (pigment h a x) := by
  rw [window, pigment_tint, window, map_pigment]
  congr 3
  ext
  simp

lemma map_window (p : Blueprint d K) (a : K →+* R) (x : Fin (d+1) → R)
    (v : K) (g : R[X] →+* S) :
    g (window p a x v) =
      pigment p.toSpecimen
        (eval₂RingHom ((g.comp C).comp a) ((g.comp C) (a v) + g X))
        (g.comp C ∘ x) := by
  rw [window, map_pigment]
  congr 1
  ext <;> simp

lemma window_const (p : Blueprint d K) (a : K →+* R) (x : Fin (d+1) → R)
    (v : K) :
    PowerSeries.constantCoeff ↑(window p a x v) =
      pigment (p.toSpecimen.bc (evalRingHom v)) a x := by
  change Polynomial.constantCoeff (window p a x v) = _
  rw [map_window, pigment_bc]
  congr 1
  · ext <;> simp
  · funext i; simp

lemma tint_atZero_Q (p : Blueprint d K) (h : Specimen d K)
    (g : K[X]) (hg : eval 1 g = 0) :
    (tint p h g hg).atZero.Q =
      p.atZero.Q + MvPolynomial.C (eval 0 g) * h.Q := by
  have hh : (evalRingHom 0).comp C = RingHom.id K := by ext; simp
  simp [Blueprint.atZero, Specimen.bc_Q, tint_Q, MvPolynomial.map_map, hh, MvPolynomial.map_id]

def revise (p : Blueprint d K) (h : Specimen d K) {N : ℕ}
    (hN : 0 < N) (j : ℕ) : Blueprint d K :=
  tint p h ((1-X)^N * X^j) (by simp [hN.ne'])

lemma atZero_revise (p : Blueprint d K) (h : Specimen d K) {N : ℕ}
    (hN : 0 < N) {j : ℕ} (hj : 0 < j) :
    (revise p h hN j).atZero = p.atZero := by
  apply Specimen.Q_inj
  simp [revise, tint_atZero_Q, hj.ne']

lemma revise_aux (p : Blueprint d K) (h : Specimen d K)
    (a : K →+* R) (x : Fin (d+1) → R) {N : ℕ} (hN : 0 < N) (j : ℕ) :
    PowerSeries.X ^ N ∣ (window (revise p h hN j) a x 1 :
      PowerSeries R) - (window p a x 1 : PowerSeries R) := by
  rw [revise, window_tint, map_mul, map_pow, map_pow, map_sub]
  simp
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd
    (by simp) N) _) _

lemma revise_cusp (p : Blueprint d K) (h : Specimen d K)
    (a : K →+* R) (x : Fin (d+1) → R) {N : ℕ} (hN : 0 < N) (j : ℕ) :
    window (revise p h hN j) a x 0 =
      window p a x 0 + X^j * ((1-X)^N * C (pigment h a x)) := by
  rw [revise, window_tint, map_mul, map_pow, map_pow, map_sub]
  simp
  ring

/-- A blueprint property persists through cusp revisions. -/
structure Allows (P : Blueprint d K → Prop) : Prop where
  init : ∃ p, P p
  steps : ∃ N, ∃ hN : 0 < N, ∀ p, P p → ∀ h j, P (revise p h hN j)

lemma Allows.cusp {P : Blueprint d K → Prop} (hP : Allows P) (h : Specimen d K) :
    ∃ p, P p ∧ p.atZero = h := by
  obtain ⟨p, hp⟩ := hP.init
  obtain ⟨N, hN, hs⟩ := hP.steps
  refine ⟨_, hs p hp (Specimen.ofHomog _ (h.homog.sub p.atZero.homog)) 0, ?_⟩
  apply Specimen.Q_inj
  simp [revise, tint_atZero_Q]

/-- Auxiliary-window requirements. -/
structure Colorful (F : Type) [Field F] {V : Type} [AddCommGroup V] [Module F V]
    [Algebra ℚ R]
    (a : K →+* R) (x : Fin (d+1) → R) (ℓ : R →+ V)
    (m N : ℕ) (p : Blueprint d K) : Prop where
  sparse : ∀ k < N, ¬m ∣ k → PowerSeries.coeff k (root (window p a x 1 : PowerSeries R)) = 0
  sees : ∀ ps : List R, (∀ c ∈ ps, ∃ h : Specimen d K, pigment h a x = c) →
    ℓ ps.prod ∈ MaxJet.jets F ℓ N ↑(window p a x 1)

theorem exists_colorful (F : Type) [Field F] [CharZero F]
    {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [Algebra ℚ R]
    (a : K →+* R) (x : Fin (d+1) → R) (ℓ : R →+ V)
    (hx : pigment (fermat d K) a x = 1) (m : ℕ) (hm : m ≠ 0) :
    ∃ N > 0, ∃ P : Blueprint d K → Prop,
      Allows P ∧ ∀ p, P p → Colorful F a x ℓ m N p := by
  let Q (p : Blueprint d K) : PowerSeries R := window p a x 1
  let D := Set.range fun h : Specimen d K => pigment h a x
  have hq (p) : PowerSeries.constantCoeff (Q p) = 1 := by
    unfold Q
    rw [ window_const, p.at_one, hx]
  have start : ∃ p, Q p = 1 := by
    let p : Blueprint d K := ⟨(fermat d K).bc C, by rw [bc_fermat, bc_fermat]⟩
    refine ⟨p, ?_⟩
    have : window p a x 1 = C (pigment (fermat d K) a x) := by
      rw [window, map_pigment]
      change pigment ((fermat d K).bc C) _ _ = _
      rw [pigment_bc]
      congr 1
      ext
      simp
    simp [Q, this, hx]
  have vary : ∀ p, ∀ h ∈ D, ∀ n : ℕ, 0 < n →
      ∃ p', Q p' = Q p + PowerSeries.X^n * PowerSeries.C h := by
    rintro p _ ⟨h, rfl⟩ n hn
    refine ⟨tint p h ((X-1)^n) (by simp [hn.ne']), ?_⟩
    unfold Q
    rw [window_tint, map_pow, map_sub]
    simp
    rw [mul_comm]
  obtain ⟨p, N, hN, e⟩ := MaxJet.exists_jet F ℓ Q D hq start vary m hm
  refine ⟨N, hN, fun r => PowerSeries.X^N ∣ Q r - Q p, ?_, ?_⟩
  · refine ⟨⟨p, by simp⟩, N, hN, fun r hr h j => ?_⟩
    rw [← sub_add_sub_cancel (Q (revise _ _ _ _)) (Q r)]
    exact dvd_add (revise_aux ..) hr
  · intro r hr
    exact ⟨(e _ (hq _) hr).1, (e _ (hq _) hr).2⟩

/-- Normalize the window by a scalar to reach value 1. -/
def tintBase (a : K →+* R) (x : Fin (d+1) → R)
    (v : K) (u : R) (p : Blueprint d K) : R[X] :=
  C u * window p a x v

variable [Algebra ℚ R]

/-- Normalized inverse root. -/
def shade (a : K →+* R) (x : Fin (d+1) → R)
    (v : K) (u : R) (p : Blueprint d K) : PowerSeries R :=
  root (tintBase a x v u p : PowerSeries R)

lemma isRoot_shade {a : K →+* R} {x : Fin (d+1) → R}
    {v : K} {u : R} {p : Blueprint d K}
    (h : u * pigment (p.toSpecimen.bc (evalRingHom v)) a x = 1) :
    IsRoot (tintBase a x v u p : PowerSeries R) (shade a x v u p) := by
  apply isRoot
  rw [tintBase, coe_mul, map_mul, window_const]
  simpa using h

/-- Match two cusp coefficients independently, in any persistent class of
blueprints. The only input is reachability by the linearizations. -/
lemma Allows.color
    {V : Type} [AddCommGroup V] [IsAddTorsionFree V]
    {P : Blueprint d K → Prop} (hP : Allows P) (base : Specimen d K)
    (a : K →+* R) (x : Fin (d+1) → R) (u : R)
    (ℓ : R →+ V) (v w : V)
    (norm : u * pigment base a x = 1)
    (hit : ∀ y, ∃ h : Specimen d K, ℓ (u * pigment h a x) = y) :
    ∃ p, P p ∧ p.atZero = base ∧
      ℓ (PowerSeries.coeff 1 (shade a x 0 u p)) = v ∧
      ℓ (PowerSeries.coeff 2 (shade a x 0 u p)) = w := by
  let f (p : Blueprint d K) (j : ℕ) := ℓ (PowerSeries.coeff j (shade a x 0 u p))
  have hs {p} (hp : P p) (e : p.atZero = base) (j : ℕ) (hj : 0 < j) (z : V) :
      ∃ r, P r ∧ r.atZero = base ∧ f r j = z ∧ ∀ k < j, f r k = f p k := by
    obtain ⟨N, hN, step⟩ := hP.steps
    obtain ⟨h, hh⟩ := hit ((f p j + f p j) - (z + z))
    let r := revise p h hN j
    have e' : r.atZero = base := (atZero_revise _ _ _ hj).trans e
    refine ⟨r, step p hp h j, e', ?_⟩
    let Q (t : Blueprint d K) : PowerSeries R := tintBase a x 0 u t
    have ht t (et : t.atZero = base) : IsRoot (Q t) (shade a x 0 u t) :=
      isRoot_shade (show u * pigment t.atZero a x = _ by rwa [et])
    let g : PowerSeries R := PowerSeries.C u *
      ((1-PowerSeries.X)^N * PowerSeries.C (pigment h a x))
    have diff : Q r = Q p + PowerSeries.X^j * g := by
      simp only [Q, r, tintBase, revise_cusp, coe_mul, coe_add, coe_pow, coe_sub,
        coe_one, coe_C, coe_X, g]
      ring
    constructor
    · have e₀ := (ht p e).variation_low (ht r e') diff hj
      have g₀ : PowerSeries.constantCoeff g = u * pigment h a x := by simp [g]
      rw [g₀, two_mul] at e₀
      have h₀ := congrArg ℓ e₀
      rw [map_add, map_add, map_sub, hh, map_zero] at h₀
      change (f r j - f p j) + (f r j - f p j) + _ = 0 at h₀
      apply nsmul_right_injective (by decide : (2 : ℕ) ≠ 0)
      simp only [two_nsmul]
      linear_combination (norm := abel) h₀
    · exact fun k hk => congrArg ℓ ((ht r e').coeff_congr (ht p e)
        (by rw [diff, add_sub_cancel_left]; exact dvd_mul_right _ _) hk)
  obtain ⟨p, hp, e⟩ := hP.cusp base
  obtain ⟨p₁, hp₁, e₁, h₁, -⟩ := hs hp e 1 (by decide) v
  obtain ⟨p₂, hp₂, e₂, h₂, lo⟩ := hs hp₁ e₁ 2 (by decide) w
  exact ⟨_, hp₂, e₂, (lo 1 (by decide)).trans h₁, h₂⟩

omit [Algebra ℚ R] in
/-- The window lies in the subalgebra generated by the parameter and the
constant coordinates. For the differential equation input. -/
lemma window_mem [Algebra K R] (p : Blueprint d K) (x : Fin (d+1) → R)
    (v : K) (S : Subalgebra K (PowerSeries R))
    (hx : ∀ i, PowerSeries.C (x i) ∈ S) (hv : PowerSeries.X ∈ S) :
    (window p (algebraMap K R) x v : PowerSeries R) ∈ S := by
  unfold window pigment
  have sc (a : K) : PowerSeries.C (algebraMap K R a) ∈ S := by
    rw [← PowerSeries.algebraMap_apply]; exact S.algebraMap_mem a
  induction p.Q using MvPolynomial.induction_on with
  | C u =>
    rw [MvPolynomial.eval₂Hom_C]
    induction u using Polynomial.induction_on' with
    | add _ _ h k => rw [map_add, coe_add]; exact S.add_mem h k
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp
      exact S.mul_mem (sc _) (S.pow_mem (S.add_mem (sc _) hv) _)
  | add _ _ h k => rw [map_add, coe_add]; exact S.add_mem h k
  | mul_X _ i h =>
    rw [map_mul, coe_mul]
    exact S.mul_mem h (by simpa using hx i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen
