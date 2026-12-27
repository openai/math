module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.TateGm

/-!
# Positive Roots of Unity

The fixed embedding of ℚbar into ℂ normalizes primitive roots of
unity (`bettiRoot`). We package the resulting identifications
ℤ/n ≅ μₙ and ℤp ≅ ℤp(1).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable {n : ℕ}

lemma bettiRoot_ne_zero (n : ℕ) : bettiRoot n ≠ 0 := by
  intro h
  have e := bettiRoot_complex n
  rw [h, map_zero] at e
  exact Complex.exp_ne_zero _ e.symm

/-- Positive root of unity as a unit. -/
def bettiRootUnit (n : ℕ) : (AlgebraicClosure ℚ)ˣ :=
  Units.mk0 _ (bettiRoot_ne_zero n)

@[simp] lemma bettiRootUnit_val (n : ℕ) :
    (bettiRootUnit n).val = bettiRoot n := rfl

lemma bettiRootUnit_primitive (hn : n ≠ 0) :
    IsPrimitiveRoot (bettiRootUnit n) n :=
  IsPrimitiveRoot.of_map_of_injective (f := Units.coeHom _) (bettiRoot_primitive hn)
    Units.val_injective

variable {K : Type} [Field K]
variable [NeZero n]

/-- ℤ/n ≅ μₙ over an extension of ℚbar. -/
def bettiRootIsoOver (i : AlgebraicClosure ℚ →+* K) (n : ℕ) [NeZero n] :
    ZMod n ≃+ Additive (rootsOfUnity n K) :=
  let h : IsPrimitiveRoot (Units.map i.toMonoidHom (bettiRootUnit n)) n :=
    (bettiRootUnit_primitive (NeZero.ne n)).map_of_injective
      (Units.map_injective i.injective)
  h.zmodEquivZPowers.trans (MulEquiv.toAdditive (MulEquiv.subgroupCongr h.zpowers_eq))

/-- ℤ/n ≅ μₙ in ℚbar. -/
def bettiRootIso (n : ℕ) [NeZero n] :
    ZMod n ≃+ Additive (rootsOfUnity n (AlgebraicClosure ℚ)) :=
  bettiRootIsoOver (.id _) n

lemma bettiRootIsoOver_int (i : AlgebraicClosure ℚ →+* K) (x : ℤ) :
    (bettiRootIsoOver i n x).toMul.val.val = i (bettiRoot n) ^ x := by
  rw [bettiRootIsoOver, AddEquiv.trans_apply, IsPrimitiveRoot.zmodEquivZPowers_apply_coe_int]
  exact Units.val_zpow_eq_zpow_val _ _

lemma bettiRootIsoOver_val (i : AlgebraicClosure ℚ →+* K) (x : ZMod n) :
    (bettiRootIsoOver i n x).toMul.val.val = i (bettiRoot n) ^ x.val := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, zpow_natCast] using
    bettiRootIsoOver_int (n := n) i x.val

lemma bettiRootIso_int (x : ℤ) :
    (bettiRootIso n x).toMul.val.val = bettiRoot n ^ x :=
  bettiRootIsoOver_int (.id _) x

lemma bettiRootIso_val (x : ZMod n) :
    (bettiRootIso n x).toMul.val.val = bettiRoot n ^ x.val :=
  bettiRootIsoOver_val (.id _) x

lemma bettiRootIsoOver_injective (i : AlgebraicClosure ℚ →+* K) :
    Function.Injective (fun x => (bettiRootIsoOver i n x).toMul.val.val) :=
  fun _ _ h => (bettiRootIsoOver i n).injective
    (Additive.toMul.injective (Subtype.ext (Units.ext h)))

lemma bettiRootIso_injective :
    Function.Injective (fun x => (bettiRootIso n x).toMul.val.val) :=
  bettiRootIsoOver_injective (.id _)

lemma bettiRoot_zpow_inj {x y : ℤ} :
    bettiRoot n ^ x = bettiRoot n ^ y ↔ (x : ZMod n) = y := by
  rw [← bettiRootIso_int, ← bettiRootIso_int]
  exact bettiRootIso_injective.eq_iff

lemma bettiRootIsoOver_mul (i : AlgebraicClosure ℚ →+* K) (x y : ZMod n) :
    (bettiRootIsoOver i n (x*y)).toMul.val.val =
      (bettiRootIsoOver i n y).toMul.val.val ^ x.val := by
  nth_rw 1 [← ZMod.natCast_zmod_val x]
  rw [← nsmul_eq_mul, map_nsmul]
  rfl

lemma bettiRootIsoOver_cyc [CharZero K] (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (σ : GalAbs K) (x : ZMod n) :
    (bettiRootIsoOver i n ((cycMod K n σ).val * x)).toMul.val.val =
      σ (bettiRootIsoOver i n x).toMul.val.val := by
  rw [bettiRootIsoOver_mul]
  exact (cycMod_spec σ (congrArg Units.val (show (bettiRootIsoOver i n x).toMul.val ^ n = 1
    from (bettiRootIsoOver i n x).toMul.property))).symm

lemma bettiRootIso_cyc (σ : GalAbs ℚ) (x : ZMod n) :
    (bettiRootIso n ((cycMod ℚ n σ).val * x)).toMul.val.val =
      σ (bettiRootIso n x).toMul.val.val :=
  bettiRootIsoOver_cyc (.id _) σ x

lemma bettiRootIsoOver_reduce {m : ℕ} [NeZero m] (i : AlgebraicClosure ℚ →+* K)
    (x : ZMod (n*m)) :
    (bettiRootIsoOver i n (ZMod.castHom (dvd_mul_right n m) (ZMod n) x)).toMul.val.val =
      (bettiRootIsoOver i (n*m) x).toMul.val.val ^ m := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, bettiRootIsoOver_int, bettiRootIsoOver_int, ← zpow_natCast,
    ← zpow_mul, mul_comm z, zpow_mul, zpow_natCast, ← map_pow,
    bettiRoot_mul_pow n m (NeZero.ne _)]

namespace GS.Gm

variable (p : Nat.Primes)

/-- Canonical generator of ℤp(1), as Tate module of the multiplicative
group, over any field with a fixed embedding of ℚbar into its closure. -/
def bettiGenOver (i : AlgebraicClosure ℚ →+* AlgebraicClosure K) : (Gm K).Tp p where
  seq k := unit.symm (Units.map i.toMonoidHom (bettiRootUnit ((p : ℕ)^k)))
  zero' := ext_val (by
    change i (bettiRoot _) = 1
    rw [pow_zero, bettiRoot_one, map_one])
  step' k := ext_val (by
    change i (bettiRoot _) ^ (p : ℕ) = i (bettiRoot _)
    rw [← map_pow, pow_succ, bettiRoot_mul_pow _ _ p.prop.ne_zero])

def bettiGen : (Gm ℚ).Tp p := bettiGenOver p (.id _)

section

variable (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)

lemma bettiGenOver_val (k : ℕ) :
    (unit (bettiGenOver p i k)).val = i (bettiRoot ((p : ℕ)^k)) := rfl

lemma bettiGenOver_primitive (k : ℕ) :
    IsPrimitiveRoot (unit (bettiGenOver p i k)).val ((p : ℕ)^k) :=
  (bettiRoot_primitive (pow_ne_zero k p.prop.ne_zero)).map_of_injective i.injective

lemma bettiGenOver_one_ne_zero : bettiGenOver p i 1 ≠ 0 :=
  fun h => (bettiGenOver_primitive p i 1).ne_one (by rw [pow_one]; exact p.prop.one_lt)
    (by rw [h, unit_zero]; rfl)

/-- Betti-normalized basis of the Tate module of Gm. -/
def bettiGenOverT : ℤ_[p] ≃ₗ[ℤ_[p]] (Gm K).Tp p :=
  genT (bettiGenOver_one_ne_zero p i)

lemma bettiGenOverT_apply (x : ℤ_[p]) :
    bettiGenOverT p i x = x • bettiGenOver p i := rfl

lemma bettiGenOverT_val (x : ℤ_[p]) (k : ℕ) :
    (unit (bettiGenOverT p i x k)).val =
      (bettiRootIsoOver i _ (PadicInt.toZModPow k x)).toMul.val.val := by
  rw [bettiGenOverT_apply, Tate.smul_apply, bettiRootIsoOver_val, ← bettiGenOver_val]
  rfl

lemma bettiGenOverT_symm_val (x : (Gm K).Tp p) (k : ℕ) :
    (bettiRootIsoOver i _ (PadicInt.toZModPow k ((bettiGenOverT p i).symm x))).toMul.val.val =
      (unit (x k)).val := by
  rw [← bettiGenOverT_val, LinearEquiv.apply_symm_apply]

lemma bettiGenOverT_symm_act [CharZero K] (σ : GalAbs K) (x : (Gm K).Tp p) :
    (bettiGenOverT p i).symm ((Gm K).ρT p σ x) =
      (cyc K p σ).val * (bettiGenOverT p i).symm x := by
  rw [ρT_cyc, map_smul, smul_eq_mul]

end

lemma bettiGen_val (k : ℕ) :
    (unit (bettiGen p k)).val = bettiRoot ((p : ℕ)^k) := rfl

lemma bettiGen_primitive (k : ℕ) :
    IsPrimitiveRoot (unit (bettiGen p k)).val ((p : ℕ)^k) :=
  bettiGenOver_primitive p (.id _) k

lemma bettiGen_one_ne_zero : bettiGen p 1 ≠ 0 :=
  bettiGenOver_one_ne_zero p (.id _)

def bettiGenT : ℤ_[p] ≃ₗ[ℤ_[p]] (Gm ℚ).Tp p :=
  bettiGenOverT p (.id _)

lemma bettiGenT_apply (x : ℤ_[p]) : bettiGenT p x = x • bettiGen p := rfl

lemma bettiGenT_val (x : ℤ_[p]) (k : ℕ) :
    (unit (bettiGenT p x k)).val =
      (bettiRootIso _ (PadicInt.toZModPow k x)).toMul.val.val :=
  bettiGenOverT_val p (.id _) x k

lemma bettiGenT_symm_val (x : (Gm ℚ).Tp p) (k : ℕ) :
    (bettiRootIso _ (PadicInt.toZModPow k ((bettiGenT p).symm x))).toMul.val.val =
      (unit (x k)).val :=
  bettiGenOverT_symm_val p (.id _) x k

lemma bettiGenT_symm_act (σ : GalAbs ℚ) (x : (Gm ℚ).Tp p) :
    (bettiGenT p).symm ((Gm ℚ).ρT p σ x) =
      (cyc ℚ p σ).val * (bettiGenT p).symm x :=
  bettiGenOverT_symm_act p (.id _) σ x

end GS.Gm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
