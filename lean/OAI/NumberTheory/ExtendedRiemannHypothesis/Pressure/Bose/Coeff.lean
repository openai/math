module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Press

/-!
# Basic identities on coefficients and scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

theorem coe_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    ↑(MvPolynomial.map φ p) = MvPowerSeries.map φ (p : MvPowerSeries σ R) := by
  ext
  simp [MvPolynomial.coeff_map]

open Graded

variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)

theorem ext {T U : Bose R L X} (label : T.label = U.label) (row : T.row = U.row)
    (I : T.I = U.I) (loc : T.loc ≍ U.loc) (tap : T.tap ≍ U.tap) : T = U := by
  cases T; cases U; dsimp at *
  cases I
  cases loc; cases tap
  subst_vars
  rfl

lemma map_map (φ : R →+* S) (ψ : S →+* S') :
    (T.map φ).map ψ = T.map (ψ.comp φ) :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_map ..)

lemma map_id : T.map (RingHom.id R) = T :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_id ..)

@[simp] lemma powers_zero : T.powers 0 = 1 := by simp [powers]

lemma powers_single (i : T.I) (n : ℕ) :
    T.powers (Finsupp.single i n) = T.tap i ^ n :=
  Finsupp.prod_single_index (pow_zero _)

lemma powers_add (d e : T.I →₀ ℕ) : T.powers (d + e) = T.powers d * T.powers e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)

lemma powers_map (φ : R →+* S) (d : T.I →₀ ℕ) :
    (T.map φ).powers d = Signal.map φ (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
  rfl

lemma powers_comap {L' : Type} (f : L' → L) (d : T.I →₀ ℕ) :
    (T.comap f).powers d = Signal.comap f (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
  rfl

lemma powers_addRows {Y : Type} (r : Y → Pair) (d : T.I →₀ ℕ) :
    (T.addRows r).powers d = Signal.rename Sum.inl (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
  rfl

lemma map_addRows {Y : Type} (r : Y → Pair) (φ : R →+* S) :
    (T.addRows r).map φ = (T.map φ).addRows r :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <| funext fun _ => Signal.map_rename ..)

variable (t : ℝ)

lemma graded_coeff (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    (T.graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * (T.powers d.2 l : MvPowerSeries X R)) := rfl

lemma graded_map_coeff (φ : R →+* S) (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    ((T.map φ).graded t (BoseWeight.map φ w)).coeff l d = φ ((T.graded t w).coeff l d) := by
  erw [graded_coeff, BoseWeight.map_apply, powers_map, Signal.map_apply, coe_map,
    ← map_mul, MvPowerSeries.coeff_map]

variable [Finite L] [Finite X]

/-- Pressure after changing coefficient ring. -/
lemma press_map (T : Bose R L X) (φ : R →+* S) (P : Pricing S K) (t : ℝ)
    (w : BoseWeight K L X) :
    (T.map φ).press P t w = T.press (P.comp φ) t w :=
  congrArg (fun U : Bose K L X => (U.graded t w).pressure P.price) (T.map_map φ P.map)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
