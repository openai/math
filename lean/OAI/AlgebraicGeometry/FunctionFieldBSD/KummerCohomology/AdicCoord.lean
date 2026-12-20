module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coord
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Etale

/-!
# Adic coordinates via Tate bases
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Deep OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {k K : Type} [CommRing k] [CommRing K] {ℓ : ℕ} [Fact ℓ.Prime]
  {X Y : Scheme.{0}} (z : EtBasis ℓ k)

def expTower (s : X ⟶ Sp k) (i : ℤ) : (Et.tower X ℓ i).Hom (tower ℓ X i) where
  f n := (exp ((z.atLevel n).sp.pull s) i).toAddMonoidHom
  comm {m n} h x := by
    have e := lower_exp (pow_dvd_pow ℓ h) ((z.atLevel n).sp.pull s) (i := i) x
    rw [KummerRoot.lower_pull, KummerRoot.lower_sp, z.compat h] at e
    exact e

lemma expTower_bijective (s : X ⟶ Sp k) (i : ℤ) (n) :
    Bijective ((expTower z s i).f n) := (exp _ i).bijective

def expZ (s : X ⟶ Sp k) (i : ℤ) : Et.cohomZ X ℓ i ≃ₗ[ℤ_[ℓ]] HZ ℓ X i :=
  (expTower z s i).limEquiv (expTower_bijective z s i)

def expQ (s : X ⟶ Sp k) (i : ℤ) : Et.cohomQ X ℓ i ≃ₗ[ℚ_[ℓ]] HQ ℓ X i :=
  (expTower z s i).ratEquiv (expTower_bijective z s i)

variable {i : ℤ}

lemma expZ_val (s : X ⟶ Sp k) (x : Et.cohomZ X ℓ i) (n) :
    expZ z s i x n = exp ((z.atLevel n).sp.pull s) i (x n) := rfl

lemma expQ_toRat (s : X ⟶ Sp k) (x : Et.cohomZ X ℓ i) :
    expQ z s i ((Et.tower X ℓ i).toRat x) = toQ ℓ X i (expZ z s i x) :=
  (expTower z s i).rat_toRat x

lemma pullZ_expZ (t : Y ⟶ Sp k) (f : X ⟶ Y) (x : Et.cohomZ Y ℓ i) :
    pullZ ℓ i f (expZ z t i x) = expZ z (f ≫ t) i (Et.pullZ ℓ i f x) :=
  ATower.Lim.ext fun n => by
    rw [pullZ_val, expZ_val, expZ_val, pull_exp, KummerRoot.pull_comp]
    rfl

lemma pullQ_expQ (t : Y ⟶ Sp k) (f : X ⟶ Y) (x : Et.cohomQ Y ℓ i) :
    pullQ ℓ i f (expQ z t i x) = expQ z (f ≫ t) i (Et.pullQ ℓ i f x) := by
  obtain ⟨q,x,rfl⟩ := (Et.tower Y ℓ i).exists_smul_toRat x
  rw [map_smul, map_smul, map_smul, map_smul, expQ_toRat, pullQ_toQ, pullZ_expZ,
    Et.pullQ, ATower.Hom.rat_toRat, expQ_toRat]

lemma expZ_map (σ : k →+* K) (s : X ⟶ Sp K) (x : Et.cohomZ X ℓ i) :
    expZ z (s ≫ Sp.map σ) i x = expZ (z.map σ) s i x :=
  ATower.Lim.ext fun n => by
    rw [expZ_val, expZ_val, KummerRoot.pull_comp, KummerRoot.pull_sp, EtBasis.map_atLevel]

lemma expQ_map (σ : k →+* K) (s : X ⟶ Sp K) (x : Et.cohomQ X ℓ i) :
    expQ z (s ≫ Sp.map σ) i x = expQ (z.map σ) s i x := by
  obtain ⟨q,x,rfl⟩ := (Et.tower X ℓ i).exists_smul_toRat x
  rw [map_smul, map_smul, expQ_toRat, expQ_toRat, expZ_map]

lemma relation_expZ (z' : EtBasis ℓ k) (a b : ℕ)
    (h : ∀ n, (z.atLevel n).ζ ^ a = (z'.atLevel n).ζ ^ b)
    (s : X ⟶ Sp k) (x : Et.cohomZ X ℓ i) :
    a • expZ z s i x = b • expZ z' s i x :=
  ATower.Lim.ext fun n => by
    rw [ATower.Lim.nsmul_apply, ATower.Lim.nsmul_apply, expZ_val, expZ_val]
    apply relation_exp
    simpa only [map_pow] using! congrArg (fun v => s.appTop (Sp.global v)) (h n)

lemma relation_expQ (z' : EtBasis ℓ k) (a b : ℕ)
    (h : ∀ n, (z.atLevel n).ζ ^ a = (z'.atLevel n).ζ ^ b)
    (s : X ⟶ Sp k) (x : Et.cohomQ X ℓ i) :
    a • expQ z s i x = b • expQ z' s i x := by
  obtain ⟨q,x,rfl⟩ := (Et.tower X ℓ i).exists_smul_toRat x
  rw [map_smul, map_smul, smul_comm a q, smul_comm b q, expQ_toRat, expQ_toRat,
    ← map_nsmul, ← map_nsmul _ b, relation_expZ z z' a b h]

lemma semilinear_expZ {s : X ⟶ Sp k} {t : Y ⟶ Sp k}
    (σ : k →+* k) (a b : ℕ)
    (hσ : ∀ n (u : k), u ^ (ℓ ^ n : ℕ) = 1 → σ u ^ a = u ^ b)
    (f : X ⟶ Y) (hf : f ≫ t = s ≫ Sp.map σ) (x : Et.cohomZ Y ℓ i) :
    a • pullZ ℓ i f (expZ z t i x) =
    b • expZ z s i (Et.pullZ ℓ i f x) := by
  rw [pullZ_expZ, hf, expZ_map]
  exact relation_expZ _ _ _ _ (fun n => hσ n _ (z.atLevel n).pow_eq_one) _ _

lemma semilinear_expQ {s : X ⟶ Sp k} {t : Y ⟶ Sp k}
    (σ : k →+* k) (a b : ℕ)
    (hσ : ∀ n (u : k), u ^ (ℓ ^ n : ℕ) = 1 → σ u ^ a = u ^ b)
    (f : X ⟶ Y) (hf : f ≫ t = s ≫ Sp.map σ) (x : Et.cohomQ Y ℓ i) :
    a • pullQ ℓ i f (expQ z t i x) =
    b • expQ z s i (Et.pullQ ℓ i f x) := by
  rw [pullQ_expQ, hf, expQ_map]
  exact relation_expQ _ _ _ _ (fun n => hσ n _ (z.atLevel n).pow_eq_one) _ _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
