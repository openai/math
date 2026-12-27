module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Auxiliary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Chi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Setting for star curves

Heegner sign character via discriminant −7.
Gaussian action on the stars and twisting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
def sign : Γ →* ℤˣ := L.chi.geo.toHomUnits

lemma sign_neg {g : Γ} (h : cycMod ℚ 7 g = -1) : sign g = -1 := by
  apply Units.ext
  change L.chi.geo g = -1
  rw [MulChar.geo_apply, h, inv_neg_one, Units.val_neg, Units.val_one, L.chi_neg_one]

lemma ramified : ∃ g ∈ (ratPlace seven).inertia, sign g = -1 := by
  obtain ⟨g, hg, he⟩ := exists_inertia_cyc seven (-1)
  exact ⟨g,hg,sign_neg he⟩

def scene : Scenario where
  χ := sign
  τ := ramified.choose
  neg := ramified.choose_spec.2
  ram := ramified.choose_spec.1
  away h _ hg := Units.ext (L.chi.geo_inertia _ (not_dvd h) hg)
  inert {p ℓ} h := sign_neg (Units.ext
    ((cycMod_arithFrob (ratPlace ℓ) (not_dvd (p := seven)
      (fun e ↦ h.ne_seven (congrArg _ e)))).trans (cast_neg_one h.seven)))
  lc := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro g
    have e : sign ⁻¹' {sign g} = L.chi.geo ⁻¹' {L.chi.geo g} :=
      Set.ext fun _ ↦ Units.val_inj.symm
    rw [e]
    exact IsLocallyConstant.iff_isOpen_fiber_apply.mp L.chi.geo_isLocallyConstant g

lemma root_discr {a : Ω} (ha : a^2+a+2=0) : (2*a+1)^2 = -7 := by
  linear_combination 4 * ha

lemma gal_discr {δ : Ω} (hδ : δ^2 = -7) (g : Γ) : g δ = (scene.χ g).val • δ := by
  rw [zsmul_eq_mul]
  exact L.delta_gal_of_sq _ hδ g

lemma fixed_discr {δ : Ω} (hδ : δ^2 = -7) {g : Γ} (hg : scene.χ g = 1) : g δ = δ := by
  rw [gal_discr hδ, hg, Units.val_one, one_smul]

lemma fixed_root {a : Ω} (ha : a^2+a+2=0) {g : Γ} (hg : scene.χ g = 1) : g a = a := by
  have h := fixed_discr (root_discr ha) hg
  rw [map_add, map_mul, map_ofNat, map_one] at h
  linear_combination h / 2

lemma conjugate_root {a : Ω} (ha : a^2+a+2=0) {g : Γ} (hg : scene.χ g = -1) :
    g a = -1-a := by
  have h := gal_discr (root_discr ha) g
  rw [map_add, map_mul, map_ofNat, map_one, hg, Units.val_neg, Units.val_one, neg_one_smul] at h
  linear_combination h / 2

variable (d d' : ℕ) [NeZero d] [NeZero d']

private lemma twist_pos {u : Ω} (h : u^4*d^2=(d' : Ω)^2)
    (g : Γ) (hg : g u = u) (P : (E d).pts Ω) :
    g • twist d d' u h P = twist d d' u h (g • P) := by
  refine (map_twist d d' u h g.toAlgHom P).trans ?_
  congr 2

lemma twist_neg {u : Ω} (h : u^4*d^2=(d' : Ω)^2)
    (g : Γ) (hg : g u = -u) (P : (E d).pts Ω) :
    g • twist d d' u h P = -twist d d' u h (g • P) := by
  rcases eq_or_ne P 0 with rfl|hn
  · simp
  apply xy_ext
  · simp only [ne_eq, smul_eq_zero_iff_eq]
    exact (twist d d' u h).map_ne_zero_iff.mpr hn
  · simp only [ne_eq, neg_eq_zero]
    exact (twist d d' u h).map_ne_zero_iff.mpr ((smul_eq_zero_iff_eq g (x := P)).not.mpr hn)
  · simp [hg]
  · simp [hg]
    ring

omit [NeZero d] in
lemma imag_u : iQbar^4*d^2=(d : Ω)^2 := by
  rw [show 4 = 2*2 by rfl, pow_mul, iQbar_sq, neg_one_sq, one_mul]

def starGauss : Gauss (E d) where
  ne_zero := by decide
  B := (twist d d _ (imag_u d)).toAddMonoidHom
  anti g hg := twist_neg _ _ _ g (by rw [gal_iQbar,hg]; simp)
  sq P := by
    change twist d d _ (imag_u d) (twist d d _ (imag_u d) P) = _
    rw [neg_one_smul]
    rcases eq_or_ne P 0 with rfl|hn
    · simp
    apply xy_ext
    · exact (twist d d _ (imag_u d)).map_ne_zero_iff.mpr
        ((twist d d _ (imag_u d)).map_ne_zero_iff.mpr hn)
    · simpa using hn
    · simp [iQbar_sq]
    · simp [← mul_assoc, ← pow_add]
      rw [show 6 = 2*3 by rfl, pow_mul, iQbar_sq]
      ring

lemma twist_discr {δ : Ω} (hδ : δ^2 = -7) (h : δ^4*d^2=(d' : Ω)^2) (g : Γ) (P) :
    twist d d' δ h ((scene.χ g).val • g • P) = g • twist d d' δ h P := by
  have hg := gal_discr hδ g
  rcases Int.units_eq_one_or (scene.χ g) with he|he
  · rw [he, Units.val_one, one_smul] at hg ⊢
    exact (twist_pos _ _ h g hg P).symm
  · rw [he, Units.val_neg, Units.val_one, neg_one_smul] at hg ⊢
    rw [map_neg, twist_neg _ _ h g hg]

open scoped LocalNorm
variable {p ℓ : Nat.Primes}

def starModel (hd : d = 1 ∨ d = 7) (h : Admissible p ℓ) : Plain (W d) ℓ where
  I := {
    W := modelR d (O ℓ)
    ell := elliptic_modelR d ((unit_two h.ne_two).mul (by
      rcases hd with rfl|rfl
      · simp
      · simpa using unit_seven h.ne_seven)) }
  eqn := (modelR_eq _ _).symm

def starShape (hd : d = 1 ∨ d = 7) (two : ∀ x : (E d).pts ℚ_[2], ∃ y, p.val • y = x) :
    Shape (E d) p where
  two := two
  cm := starGauss d
  meek := Reduction.meek (fun _ h ↦ (starModel d hd h).reduction)

def starScreen (h : Admissible p ℓ) : Screen (E 1) p ℓ :=
  (starModel 1 (.inl rfl) h).reduction.screen (starGauss 1) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
