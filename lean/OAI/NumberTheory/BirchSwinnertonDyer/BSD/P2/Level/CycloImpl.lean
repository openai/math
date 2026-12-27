module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalCyclo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.CycloTower

/-! Global specialization of cyclotomic bound. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level

open Common

lemma upper_eq_bot (F : Level) [Places F] (p : Nat.Primes) (r : ℝ)
    (h : (ratPlace p).absUpper r ≤ F.res.ker)
    (w : FPlace F) (hw : w.p = p) :
    w.upper ℚ r = ⊥ := by
  let a := F.toIntermediateField.val
  have e : (GalAbs.quotient a).toMonoidHom = F.res :=
    MonoidHom.ext fun g ↦ AlgEquiv.ext fun x ↦ Subtype.ext
      ((GalAbs.quotient_apply a g x).trans (coe_res g x).symm)
  obtain ⟨σ,hσ⟩ := FPlace.exists_smul_eq
    (((ratPlace p).below_over a).trans (show w.below ℚ = ratPlace p by rw [w.below_rat,hw]).symm)
  rw [← hσ,FPlace.upper_smul,← FPlace.map_absUpper,e,
    show ((ratPlace p).absUpper r).map F.res = ⊥ from
      bot_unique (Subgroup.map_le_iff_le_comap.mpr h),Subgroup.map_bot]

lemma absUpper_le_cycMod_ker (p : Nat.Primes) (n : ℕ) {r : ℝ} (hr : n < r) :
    (ratPlace p).absUpper r ≤ (cycMod ℚ (p.val^n)).ker := by
  rintro _ ⟨σ,hσ,rfl⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (p.val^n)
  refine Units.ext ?_
  rw [Units.val_one,← Nat.cast_one,cycMod_unique_nat _ hζ,pow_one]
  apply (ratPlace p).prolong.injective

  refine ((Place.finite (ratPlace p)).loc_apply σ ζ).trans ?_
  exact localUpper_fix_cyclo (ratPlace p).Completion p.val n
    (LocalFld.val_padic_p p.val) p.property.ne_zero hr σ hσ ((ratPlace p).prolong ζ)
    (by rw [← map_pow,hζ.pow_eq_one,map_one])

theorem upper_cycloTower_bound' (F : Level) (p : Nat.Primes) :
    ∃ C : ℝ, ∀ (n : ℕ) [Places (F.cycloTower p n)] (w : FPlace (F.cycloTower p n)),
      w.p = p → ∀ r : ℝ, n + C ≤ r → w.upper ℚ r = ⊥ := by
  obtain ⟨s,hs⟩ := exists_localUpper_le (ratPlace p).Completion
    (F.res.ker.comap (ratPlace p).loc.toMonoidHom)
    (F.isOpen_ker_res.preimage (ratPlace p).loc.continuous)
  refine ⟨max s 1, ?_⟩
  intro n _ w hw r hr
  rw [add_max,max_le_iff] at hr
  refine upper_eq_bot _ p r ?_ w hw
  rw [ker_cycloTower]
  exact le_inf (Subgroup.map_le_iff_le_comap.mpr
    ((antitone_localUpper _ (show s ≤ r by linarith)).trans hs))
    (absUpper_le_cycMod_ker p n (by linarith))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level
