module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.GW
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Witt

/-!
# Geometric global and full local rings

`Gc` and `Lf` are the p-adic completions of the Laurent polynomial and
Laurent series rings over geometric Witt vectors respectively.
The base `Lf` is auxiliary: we later pass to a periodic subring.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer Function Crystal

/-- p-adic completion. -/
def CP (p : ℕ) (A : Type) [CommRing A] : Type := Weak p (⊤ : Subring A)

namespace CP
variable {A B : Type} [CommRing A] [CommRing B] (p : ℕ)

instance : CommRing (CP p A) := inferInstanceAs (CommRing (Weak p (⊤ : Subring A)))
instance : IsAdicComplete (powerIdeal p (CP p A)) (CP p A) := Weak.adicComplete p

def of : A →+* CP p A := inWeak p ⊤
lemma dense : Dense p (of (A := A) p) := dense_weak p ⊤

lemma regular (h : IsRegular (p:A)) : IsRegular (p:CP p A) :=
  Weak.isRegular p ⊤ h

def map (f : A →+* B) : CP p A →+* CP p B :=
  Weak.map p f (fun _ _ => trivial)
lemma map_of (f : A →+* B) (x : A) :
    map p f (of p x) = of p (f x) :=
  Weak.map_inWeak p f _ _

def equiv (e : A ≃+* B) : CP p A ≃+* CP p B :=
  RingEquiv.ofRingHom (map p e) (map p e.symm)
    (by
      apply RingHom.ext
      apply (dense p).ext (map_add _) (map_add _)
      intro x; rw [RingHom.comp_apply, map_of, map_of]; simp)
    (by
      apply RingHom.ext
      apply (dense p).ext (map_add _) (map_add _)
      intro x; rw [RingHom.comp_apply, map_of, map_of]; simp)

lemma equiv_of (e : A ≃+* B) (x : A) :
    equiv p e (of p x) = of p (e x) :=
  map_of p e.toRingHom x

def deriv (d : Derivation ℤ A A) : Derivation ℤ (CP p A) (CP p A) :=
  weakD p d (fun _ _ => trivial)

lemma deriv_of (d : Derivation ℤ A A) (x : A) :
    deriv p d (of p x) = of p (d x) :=
  weakD_in ..

def red {n : ℕ} {f : A →+* B} (h : Reduction (p^n) f) : CP p A →+* B :=
  weakReduce p ⊤ n f h.powKill

lemma red_of {n : ℕ} {f : A →+* B} (h : Reduction (p^n) f) (x : A) :
    red p h (of p x) = f x :=
  weakReduce_inWeak ..

lemma reduction_red {n : ℕ} {f : A →+* B} (h : Reduction (p^n) f) :
    Reduction (p^n) (red p h) := reduction_weak ⊤ h

def red1 {f : A →+* B} (h : Reduction p f) : CP p A →+* B :=
  weakReduce p ⊤ 1 f (by rw [pow_one,h.kill])

lemma red1_of {f : A →+* B} (h : Reduction p f) (x : A) :
    red1 p h (of p x) = f x := weakReduce_inWeak ..

lemma reduction_red1 {f : A →+* B} (h : Reduction p f) :
    Reduction p (red1 p h) := reduction_weak_one ⊤ h

end CP

variable (p : ℕ) [Fact p.Prime]

/-! ## Global -/

abbrev Gc := CP p (LaurentPolynomial (W p))

lemma regular_Gc : IsRegular (p:Gc p) := CP.regular p (regular_G (regular_W p))

def rGc : Gc p →+* Gg p := CP.red1 p (reduction_Gmap (reduction_rW p))

def rGn (n : ℕ) : Gc p →+* LaurentPolynomial (Wn p n) :=
  CP.red p (reduction_Gmap (reduce_mk p n))

def aGc : Gc p ≃+* Gc p := CP.equiv p (Gequiv (aW p))
def φGc := (aGc p).symm

def σGc : Gc p →+* Gc p := CP.map p (Gσ p (aW p))
def δGc : Derivation ℤ (Gc p) (Gc p) := CP.deriv p (Gδ)

lemma reduction_rGc : Reduction p (rGc p) := CP.reduction_red1 ..

lemma reduction_rGn (n : ℕ) : Reduction (p^n) (rGn p n) := CP.reduction_red ..

lemma rGc_of (x : LaurentPolynomial (W p)) :
    rGc p (CP.of p x) = Gmap (rW p) x := CP.red1_of ..

lemma rGn_of (n : ℕ) (x : LaurentPolynomial (W p)) :
    rGn p n (CP.of p x) = Gmap (ModPower.mk p n) x := CP.red_of ..

lemma aGc_of (x : LaurentPolynomial (W p)) :
    aGc p (CP.of p x) = CP.of p (Gequiv (aW p) x) :=
  CP.equiv_of ..

lemma σGc_of (x : LaurentPolynomial (W p)) :
    σGc p (CP.of p x) = CP.of p (Gσ p (aW p) x) :=
  CP.map_of ..

lemma δGc_of (x : LaurentPolynomial (W p)) :
    δGc p (CP.of p x) = CP.of p (Gδ x) :=
  CP.deriv_of ..

lemma δGc_σ : ∀ x, δGc p (σGc p x) = p * σGc p (δGc p x) := by
  refine (CP.dense p).ext (by simp) (by simp [mul_add]) ?_
  intro x
  rw [σGc_of, δGc_of, δGc_of, σGc_of, Gδ_σ, map_mul, map_natCast]

lemma aGc_σ : ∀ x, aGc p (σGc p x) = σGc p (aGc p x) := by
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [σGc_of, aGc_of, aGc_of, σGc_of]
  exact congrArg _ (Gmap_σ p (s := (aW p).toRingHom)
    (r := (aW p).toRingHom) (fun _ => rfl) x)

lemma aGc_δ : ∀ x, aGc p (δGc p x) = δGc p (aGc p x) := by
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [δGc_of, aGc_of, aGc_of, δGc_of]
  exact congrArg _ (Gmap_δ (aW p).toRingHom x)

lemma rGc_a : ∀ x, rGc p (aGc p x) = Gequiv (ak p) (rGc p x) := by
  have := haus_zero (reduction_rGc p).kill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [aGc_of, rGc_of, rGc_of]
  ext; rw [coeff_Gmap, coeff_Gequiv, rW_a, coeff_Gequiv, coeff_Gmap]

lemma rGc_δ : ∀ x, rGc p (δGc p x) = Gδ (rGc p x) := by
  have := haus_zero (reduction_rGc p).kill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [δGc_of, rGc_of, rGc_of, Gmap_δ]

lemma frob_σGc : FrobLift p (σGc p) := by
  suffices h : ∀ x, rGc p (σGc p x) = Gσ p (frobenius (k p) p) (rGc p x) by
    intro x; rw [← (reduction_rGc p).eq_iff, h, Gσ_frobenius, map_pow]
  have := haus_zero (reduction_rGc p).kill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [σGc_of, rGc_of, rGc_of]
  apply Gmap_σ; exact rW_a p

lemma rGn_a (n : ℕ) : ∀ x, rGn p n (aGc p x) = Gequiv (aWn p n) (rGn p n x) := by
  have := haus_pow (reduction_rGn p n).powKill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [aGc_of, rGn_of, rGn_of]
  ext; rw [coeff_Gmap, coeff_Gequiv, coeff_Gequiv, coeff_Gmap, aWn_mk]

lemma rGn_σ (n : ℕ) : ∀ x, rGn p n (σGc p x) = Gσ p (aWn p n) (rGn p n x) := by
  have := haus_pow (reduction_rGn p n).powKill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [σGc_of, rGn_of, rGn_of]
  apply Gmap_σ; intro; exact (aWn_mk ..).symm

lemma rGn_δ (n : ℕ) : ∀ x, rGn p n (δGc p x) = Gδ (rGn p n x) := by
  have := haus_pow (reduction_rGn p n).powKill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [δGc_of, rGn_of, rGn_of, Gmap_δ]

lemma lang_aGc : Lang (aGc p) :=
  lang_complete _ (reduction_rGc p) (lang_Gequiv (lang_ak p)) (rGc_a p)

/-! ## Local -/

abbrev Lf := CP p (LaurentSeries (W p))

lemma regular_Lf : IsRegular (p:Lf p) := CP.regular p (regular_L (regular_W p))

def rLf : Lf p →+* LaurentSeries (k p) := CP.red1 p (reduction_Lmap (reduction_rW p))

def rLfn (n : ℕ) : Lf p →+* LaurentSeries (Wn p n) :=
  CP.red p (reduction_Lmap (reduce_mk p n))

def aLf : Lf p ≃+* Lf p := CP.equiv p (Lequiv (aW p))
def φLf := (aLf p).symm

def σLf : Lf p →+* Lf p := CP.map p (Lσ p (aW p))
def δLf (v : Bool) : Derivation ℤ (Lf p) (Lf p) := CP.deriv p (Lδ v)

lemma reduction_rLf : Reduction p (rLf p) := CP.reduction_red1 ..

lemma reduction_rLfn (n : ℕ) : Reduction (p^n) (rLfn p n) := CP.reduction_red ..

lemma rLf_of (x : LaurentSeries (W p)) :
    rLf p (CP.of p x) = Lmap (rW p) x := CP.red1_of ..

lemma rLfn_of (n : ℕ) (x : LaurentSeries (W p)) :
    rLfn p n (CP.of p x) = Lmap (ModPower.mk p n) x := CP.red_of ..

lemma aLf_of (x : LaurentSeries (W p)) :
    aLf p (CP.of p x) = CP.of p (Lequiv (aW p) x) :=
  CP.equiv_of ..

lemma σLf_of (x : LaurentSeries (W p)) :
    σLf p (CP.of p x) = CP.of p (Lσ p (aW p) x) :=
  CP.map_of ..

lemma δLf_of (v : Bool) (x : LaurentSeries (W p)) :
    δLf p v (CP.of p x) = CP.of p (Lδ v x) :=
  CP.deriv_of ..

lemma δLf_σ (v : Bool) : ∀ x, δLf p v (σLf p x) = p * σLf p (δLf p v x) := by
  refine (CP.dense p).ext (by simp) (by simp [mul_add]) ?_
  intro x
  rw [σLf_of, δLf_of, δLf_of, σLf_of, Lδ_σ, map_mul, map_natCast]

lemma aLf_σ : ∀ x, aLf p (σLf p x) = σLf p (aLf p x) := by
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [σLf_of, aLf_of, aLf_of, σLf_of]
  exact congrArg _ (Lmap_σ p (s := (aW p).toRingHom)
    (r := (aW p).toRingHom) (fun _ => rfl) x)

lemma aLf_δ (v : Bool) : ∀ x, aLf p (δLf p v x) = δLf p v (aLf p x) := by
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [δLf_of, aLf_of, aLf_of, δLf_of]
  exact congrArg _ (Lmap_δ v (aW p).toRingHom x)

lemma rLf_a : ∀ x, rLf p (aLf p x) = Lequiv (ak p) (rLf p x) := by
  have := haus_zero (reduction_rLf p).kill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [aLf_of, rLf_of, rLf_of]
  ext; rw [coeff_Lmap, coeff_Lequiv, rW_a, coeff_Lequiv, coeff_Lmap]

lemma rLf_δ (v : Bool) : ∀ x, rLf p (δLf p v x) = Lδ v (rLf p x) := by
  have := haus_zero (reduction_rLf p).kill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [δLf_of, rLf_of, rLf_of, Lmap_δ]

lemma frob_σLf : FrobLift p (σLf p) := by
  suffices h : ∀ x, rLf p (σLf p x) = Lσ p (frobenius (k p) p) (rLf p x) by
    intro x; rw [← (reduction_rLf p).eq_iff, h, Lσ_frobenius, map_pow]
  have := haus_zero (reduction_rLf p).kill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [σLf_of, rLf_of, rLf_of]
  apply Lmap_σ; exact rW_a p

lemma rLfn_a (n : ℕ) : ∀ x, rLfn p n (aLf p x) = Lequiv (aWn p n) (rLfn p n x) := by
  have := haus_pow (reduction_rLfn p n).powKill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [aLf_of, rLfn_of, rLfn_of]
  ext; rw [coeff_Lmap, coeff_Lequiv, coeff_Lequiv, coeff_Lmap, aWn_mk]

lemma rLfn_σ (n : ℕ) : ∀ x, rLfn p n (σLf p x) = Lσ p (aWn p n) (rLfn p n x) := by
  have := haus_pow (reduction_rLfn p n).powKill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [σLf_of, rLfn_of, rLfn_of]
  apply Lmap_σ; intro; exact (aWn_mk ..).symm

lemma rLfn_δ (n : ℕ) (v : Bool) : ∀ x, rLfn p n (δLf p v x) = Lδ v (rLfn p n x) := by
  have := haus_pow (reduction_rLfn p n).powKill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [δLf_of, rLfn_of, rLfn_of, Lmap_δ]

lemma lang_aLf : Lang (aLf p) :=
  lang_complete _ (reduction_rLf p) (lang_Lequiv (lang_ak p)) (rLf_a p)

/-! ## Maps -/

lemma periodic_Gc (x : Gc p) : x ∈ periodic p (aGc p) := by
  refine periodic_all (reduction_rGc p) (fun b => ?_) x
  obtain ⟨y,e,hy⟩ := lang_returns_lift (lang_aGc p)
    (reduction_rGc p) (rGc_a p) (returns_Gg p b)
  exact ⟨y,hy.periodic_mem p,e⟩

def cGW : GW p →+* Gc p :=
  Weak.map p (Gmap (Int.castRingHom _)) bot_le

lemma cGW_of (x : LaurentPolynomial ℤ) :
    cGW p (GW.of p x) = CP.of p (Gmap (Int.castRingHom _) x) :=
  Weak.map_inWeak p _ bot_le x

lemma cGW_σ : ∀ x, cGW p (σGW p x) = σGc p (cGW p x) := by
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x; rw [σGW_of, cGW_of, cGW_of, σGc_of]
  apply congrArg; apply Gmap_σ; simp

lemma cGW_δ : ∀ x, cGW p (δGW p x) = δGc p (cGW p x) := by
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x; rw [δGW_of, cGW_of, cGW_of, δGc_of, Gmap_δ]

lemma aGc_cGW : ∀ x, aGc p (cGW p x) = cGW p x := by
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x; rw [cGW_of, aGc_of]
  apply congrArg; ext
  rw [coeff_Gequiv, coeff_Gmap, Int.coe_castRingHom, map_intCast]

lemma rGc_cGW : ∀ x, rGc p (cGW p x) = cG p (rGW p x) := by
  have := haus_zero (reduction_rGc p).kill
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x; rw [cGW_of, rGc_of, rGW_of, cG]
  ext; simp [coeff_Gmap]

lemma rGn_cGW (n : ℕ) :
    ∀ x, rGn p n (cGW p x) = Gmap (ModPower.map p n (zW p)) (rGWn p n x) := by
  have := haus_pow (reduction_rGn p n).powKill
  refine (GW.dense p).ext (by simp) (by simp) ?_
  intro x; rw [cGW_of, rGn_of, rGWn_of]
  ext; simp [coeff_Gmap]

def ιf (v : Bool) : Gc p →+* Lf p := CP.map p (ι v)

lemma ιf_of (v : Bool) (x : LaurentPolynomial (W p)) :
    ιf p v (CP.of p x) = CP.of p (ι v x) :=
  CP.map_of ..

lemma ιf_a (v : Bool) : ∀ x, ιf p v (aGc p x) = aLf p (ιf p v x) := by
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [aGc_of, ιf_of, ιf_of, aLf_of, Lequiv_ι]

lemma ιf_σ (v : Bool) : ∀ x, ιf p v (σGc p x) = σLf p (ιf p v x) := by
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [σGc_of, ιf_of, ιf_of, σLf_of, ι_Gσ]

lemma ιf_δ (v : Bool) : ∀ x, ιf p v (δGc p x) = δLf p v (ιf p v x) := by
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [δGc_of, ιf_of, ιf_of, δLf_of, ι_Gδ]

lemma rLf_ιf (v : Bool) : ∀ x, rLf p (ιf p v x) = ι v (rGc p x) := by
  have := haus_zero (reduction_rLf p).kill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [ιf_of, rLf_of, rGc_of, Lmap_ι]

lemma rLfn_ιf (n : ℕ) (v : Bool) : ∀ x, rLfn p n (ιf p v x) = ι v (rGn p n x) := by
  have := haus_pow (reduction_rLfn p n).powKill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x; rw [ιf_of, rLfn_of, rGn_of, Lmap_ι]

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
