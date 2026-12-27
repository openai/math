module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist

/-!
# Tate twisting

Compatibility of `Air` and Tate twists. Adapted from `BKTwist.lean`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open CategoryTheory Function

variable (p : Nat.Primes) (V : CRep ℚ_[p] (Gp p)) [ContinuousSMul ℚ_[p] V]
  (n : ℤ)

namespace Air

lemma mem_twist (x : Periods p V) :
    BDR.t p ^ (-n) • x ∈ space p (V.tateTwist p n) ↔ x ∈ space p V := by
  have hn := zpow_ne_zero (-n) (BDR.t_ne_zero p)
  apply and_congr
  · apply Filter.eventually_congr
    exact Filter.Eventually.of_forall fun g => by
      rw [Periods.gal_twist_period, smul_right_inj hn]
  · apply forall_congr'
    intro l
    rw [Periods.smul_apply, smul_eq_mul]
    refine ⟨fun h => ?_, (BDR.cris p).mul_mem (BDR.t_power_cris p _)⟩
    have := (BDR.cris p).mul_mem (BDR.t_power_cris p (- -n)) h
    rwa [zpow_neg, inv_mul_cancel_left₀ hn] at this

/-- Twisting is an equivalence on potential crystalline periods. -/
def twist : Air p V ≃ₗ[Snow p] Air p (V.tateTwist p n) where
  toFun x := ⟨BDR.t p ^ (-n) • x.val, (mem_twist ..).mpr x.property⟩
  invFun x := ⟨BDR.t p ^ n • x.val, (mem_twist p V n _).mp (by
    rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero n (BDR.t_ne_zero p))]
    exact x.property)⟩
  left_inv x := ext (show BDR.t p ^ n • BDR.t p ^ (-n) • x.val = _ by
    rw [zpow_neg, smul_inv_smul₀ (zpow_ne_zero n (BDR.t_ne_zero p))])
  right_inv x := ext (show BDR.t p ^ (-n) • BDR.t p ^ n • x.val = _ by
    rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero n (BDR.t_ne_zero p))])
  map_add' x y := ext (smul_add _ x.val y.val)
  map_smul' a x := ext (smul_comm _ a x.val)

lemma val_twist (x : Air p V) : (twist p V n x).val = BDR.t p ^ (-n) • x.val :=
  rfl

lemma gal_twist (g : Gp p) (x : Air p V) :
    gal p _ g (twist p V n x) = twist p V n (gal p V g x) :=
  ext (Periods.gal_twist_period (base p) V n g _)

section

variable {p V} {W : CRep ℚ_[p] (Gp p)} [ContinuousSMul ℚ_[p] W]

lemma map_twist (f : V ⟶ W) (x : Air p V) :
    map p (f.tateTwist p n) (twist p V n x) = twist p W n (map p f x) := rfl

lemma bijective_twist {f : V ⟶ W} (h : Bijective (map p f)) :
    Bijective (map p (f.tateTwist p n)) := by
  have e : (map p (f.tateTwist p n) : _ → _) =
      (twist p W n) ∘ (map p f) ∘ (twist p V n).symm := by
    funext x
    rw [comp_apply, comp_apply, ← map_twist, LinearEquiv.apply_symm_apply]
  rw [e]
  exact (twist p W n).bijective.comp (h.comp (twist p V n).symm.bijective)

end

variable [Module.Finite ℚ_[p] V]

lemma phi_twist (x : Air p V) :
    phi p _ (twist p V n x) = (p : ℚ_[p])^(-n) • twist p V n (phi p V x) :=
  ext (Periods.ext fun l => BDR.phi_t_zpow_mul (-n) (x.mem_st l))

lemma zpow_phi_twist (i : ℤ) (x : Air p V) :
    (phi p _ ^ i) (twist p V n x) =
      (p : ℚ_[p])^(-n*i) • twist p V n ((phi p V ^ i) x) := by
  induction i using int_induction with
  | h => rw [zpow_zero, mul_zero, zpow_zero, zpow_zero, one_smul]; rfl
  | hs i =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply]
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    rw [mul_add, mul_one, zpow_add₀ hp, mul_comm (_ ^ (-n)), mul_smul,
      ← phi_twist, ← map_smul (phi p (V.tateTwist p n)), (phi p _).injective.eq_iff]

lemma weil_twist (w : WeilP p) (x : Air p V) :
    weil p _ w (twist p V n x) = (p : Snow p)^(n*w.deg) • twist p V n (weil p V w x) := by
  rw [weil_apply, zpow_phi_twist, neg_mul_neg, map_smul, gal_twist, weil_apply,
      ← IsScalarTower.algebraMap_smul (Snow p), map_zpow₀, map_natCast]

end Air

variable {p V}

lemma IsPCris.twist (h : IsPCris p V) : IsPCris p (V.tateTwist p n) :=
  let ⟨K,h⟩ := h
  ⟨K,(h.twist n).iso (V.tateTwistRes p K.iota K.cyc_iota n).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
