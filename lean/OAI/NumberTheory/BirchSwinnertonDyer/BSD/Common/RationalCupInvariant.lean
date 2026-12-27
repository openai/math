module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pairs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Talk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ.Fraction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cochains
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Rational invariant

Over any nonarchimedean local field of characteristic zero, define
the invariant on $H^2(ℤ_p(1))$ and $H^2(ℚ_p(1))$ modulo a choice of
orientation via algebraic closures. It extends the BHN invariant
of our convention in the sense of reduction to finite levels.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Function _root_.CategoryTheory CategoryTheory CRep

namespace tateZ

section
variable {K : Type} [Field K] [CharZero K]
  (p : Nat.Primes) (e : AlgebraicClosure ℚ →+* AlgebraicClosure K) (j : ℕ)

/-- Reduction via an orientation. -/
def toMu : AHom (tateZ K p 1) (muRep K (p.val ^ j)) where
  hom := (muRep.orient e _).toAddMonoidHom.comp (PadicInt.toZModPow j).toAddMonoidHom
  comm g x := by
    change muRep.orient e _ (PadicInt.toZModPow _ _) =
      (muRep K (p.val^j)).ρ g (muRep.orient e _ (PadicInt.toZModPow _ x))
    rw [tateZ_ρ, tateChar_one, Algebra.algebraMap_self, RingHom.id_apply, map_mul,
      cyc_toZModPow, muRep.ρ_orient]
  cont := by
    have lc := QModZ.padicStep_lc (p := p) j
    rw [continuous_iff_continuousAt]
    intro x
    refine (continuousAt_const (y := muRep.orient e _ (PadicInt.toZModPow j x))).congr ?_
    filter_upwards [lc.eventually_eq x] with z hz
    exact congrArg (muRep.orient e _) ((QModZ.padicStep_eq_iff ..).mp hz).symm

lemma toMu_apply (x : ℤ_[p]) :
    toMu p e j x = muRep.orient e _ (PadicInt.toZModPow j x) := by rfl

lemma toMu_surjective : Surjective (toMu p e j) := by
  intro x
  obtain ⟨k,rfl⟩ := (muRep.orient e _).surjective x
  exact ⟨(k.val : ℤ_[p]), by rw [toMu_apply, map_natCast, ZMod.natCast_zmod_val]⟩

lemma toMu_eq_zero (x : ℤ_[p]) :
    toMu p e j x = 0 ↔ (p : ℤ_[p]) ^ j ∣ x := by
  rw [toMu_apply, EmbeddingLike.map_eq_zero_iff,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

local notation "T" => tateZ K p 1

private def modMu : AHom ((T).modPow j) (muRep K (p.val ^ j)) where
  hom := ModPow.lift p j (toMu p e j).hom fun _ => muRep.killedBy ..
  comm g x := by
    obtain ⟨x,rfl⟩ := ModPow.mk_surjective p j x
    rw [modPow_ρ_mk, ModPow.lift_mk, ModPow.lift_mk]
    exact (toMu p e j).comm g x
  cont := continuous_of_discreteTopology

private lemma modMu_mk (x : T) :
    modMu p e j (ModPow.mk p j x) = toMu p e j x :=
  ModPow.lift_mk p j _ (fun _ => muRep.killedBy ..) x

private lemma bij_modMu : Bijective (modMu p e j) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := ModPow.mk_surjective p j x
    rw [modMu_mk, toMu_eq_zero, ModPow.mk_eq_zero]
    rintro ⟨y,rfl⟩
    exact ⟨y, by rw [nsmul_eq_mul, Nat.cast_pow]⟩
  · intro x
    obtain ⟨x,rfl⟩ := toMu_surjective p e j x
    exact ⟨_, modMu_mk ..⟩

end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  (p : Nat.Primes) (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)
local notation "T" => tateZ K p 1
local notation "p₀" => p.val

private def bite (j : ℕ) : ((T).modPow j).H 2 →+ QModZ :=
  (muInv K _).comp ((modMu p e j).H 2)

private lemma modH_bijective (j : ℕ) : Bijective ((modMu p e j).H 2) :=
  (modMu p e j).H_bijective (bij_modMu ..) (by
    exact ((modMu p e j).cont.isClosedEmbedding (bij_modMu ..).1).isInducing) _

private lemma bite_injective (j : ℕ) : Injective (bite p e j) := by
  intro x y h
  apply (modH_bijective p e j).1
  apply muInv_injective K _
  rw [bite, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at h
  exact h

private lemma bite_range (j : ℕ) (x : QModZ) (h : p₀^j • x = 0) :
    ∃ y, bite p e j y = x := by
  obtain ⟨z,rfl⟩ := (muInv_range K _ _).mpr h
  obtain ⟨y,rfl⟩ := (modH_bijective p e j).2 z
  exact ⟨y,rfl⟩

private lemma bite_eq (j : ℕ) (x : (T).H 2) :
    bite p e j (((T).toModPow j).H 2 x) = muInv K _ ((toMu p e j).H 2 x) := by
  have h : toMu p e j = (modMu p e j).comp (((T).toModPow j).toAHom) :=
    AHom.ext fun x => (modMu_mk p e j x).symm
  rw [h, AHom.comp_H, Hom.toAHom_H]
  rfl

private lemma bite_pulse (j : ℕ) (z : ((T).modPow j).cochains.X 2)
    (hz : ((T).modPow j).cochains.d 2 (2+1) z = 0) :
    bite p e j (((T).modPow j).cochains.cls 2 z hz) =
      Br.pulse K (fun g h => muRep.toUnits K _ (modMu p e j (z ![g,h]))) := by
  rw [bite, AddMonoidHom.comp_apply, AHom.H_cls, ← Br.pulse_mu]
  rfl

private lemma bite_step (j : ℕ) (x : ((T).modPow (j+1)).H 2) :
    p₀ • bite p e (j+1) x = bite p e j (((T).modPowDesc (Nat.le_succ j)).H 2 x) := by
  obtain ⟨z,hz,rfl⟩ := ((T).modPow (j+1)).cochains.exists_cls 2 x
  rw [bite_pulse, ← map_nsmul, CochainComplex.homologyMap_cls, bite_pulse]
  refine congrArg (Br.pulse K) ?_
  funext g h
  suffices ∀ y : (T).modPow (j+1),
      p₀ • muRep.toUnits K _ (modMu p e (j+1) y) =
      muRep.toUnits K _ (modMu p e j ((T).modPowDesc (Nat.le_succ j) y))
      from this (z ![g,h])
  intro y
  obtain ⟨y,rfl⟩ := ModPow.mk_surjective p _ y
  apply unitsRep.ext
  rw [unitsRep.val_nsmul, muRep.val_toUnits, muRep.val_toUnits, modPowDesc_mk,
    modMu_mk, modMu_mk, toMu_apply, toMu_apply]

  rw [← muRep.val_orient_cast _ _ _ _ (pow_succ p₀ j).symm
      (pow_dvd_pow p₀ (Nat.le_succ _)), ZMod.castHom_apply,
      PadicInt.cast_toZModPow j (j+1) (Nat.le_succ _)]

private theorem towerLimit : IsTowerLimit
    (fun j => ((T).modPowDesc (Nat.le_succ j)).H 2)
    (fun j => ((T).toModPow j).H 2) := by
  have ff (j : ℕ) : Finite (((T).modPow j).cochains.homology (2-1)) :=
    ((T).modPow j).finite_H_local _
  exact (T).cochains_tower.homology 2

private theorem value_exists (x : (T).H 2) :
    ∃ a : ℤ_[p], ∀ j, QModZ.padicStep j a = bite p e j (((T).toModPow j).H 2 x) := by
  refine QModZ.exists_padicStep _ ?_ ?_
  · rw [bite_eq, ← one_smul ℕ (muInv _ _ _)]
    convert nsmul_muInv K (p₀ ^ 0) ((toMu p e 0).H 2 x) using 1
    congr 1
  · intro j
    rw [bite_step, (towerLimit p).comm]

private def value : (T).H 2 →+ ℤ_[p] where
  toFun x := (value_exists p e x).choose
  map_zero' := QModZ.padicStep_ext _ _ (fun j => by
    rw [(value_exists ..).choose_spec, map_zero, map_zero, map_zero])
  map_add' x y := QModZ.padicStep_ext _ _ (fun j => by
    rw [map_add, (value_exists ..).choose_spec, (value_exists ..).choose_spec,
      (value_exists ..).choose_spec, map_add, map_add])

private lemma step_value (x : (T).H 2) (j : ℕ) :
    QModZ.padicStep j (value p e x) = bite p e j (((T).toModPow j).H 2 x) :=
  (value_exists ..).choose_spec j

private lemma value_bijective : Bijective (value p e) := by
  constructor
  · intro x y h
    refine (towerLimit p).ext (fun j => bite_injective p e j ?_)
    rw [← step_value, ← step_value, h]
  · intro a
    choose y hy using fun j => bite_range p e j (QModZ.padicStep j a) (by
      rw [← QModZ.mem_torsion, ← QModZ.padicStep_range]; exact ⟨_,rfl⟩)
    obtain ⟨x,hx⟩ := (towerLimit p).exists_lift y (fun j => bite_injective p e j (by
      rw [← bite_step, hy, hy, QModZ.padicStep_succ]))
    exact ⟨x,QModZ.padicStep_ext _ _ fun j => by rw [step_value, hx, hy]⟩

private theorem linear_auto {A : Type} [AddCommGroup A] [Module ℤ_[p] A]
    (f : A →+ ℤ_[p]) (c : ℤ_[p]) (x : A) :
    f (c • x) = c • f x :=
  (FGP.towerLimit p _).ext fun j =>
    (ModPow.map_smul_to ((ModPow.mk p j).comp f) c x).trans
      (map_smul (ModPow.mkₗ p j) c (f x)).symm

/-- Local invariant with orientation $e$. -/
def inv : (tateZ K p 1).H 2 ≃ₗ[ℤ_[p]] ℤ_[p] :=
  .ofBijective { value p e with
    map_smul' := linear_auto p (value p e)
  } (value_bijective p e)

lemma padicStep_inv (j : ℕ) (x) :
    QModZ.padicStep j (inv p e x) = muInv K _ ((toMu p e j).H 2 x) :=
  (step_value ..).trans (bite_eq ..)

lemma padicStep_inv_cls (j : ℕ) (x : (T).cochains.X 2)
    (hx : (T).cochains.d 2 (2+1) x = 0) :
    QModZ.padicStep j (inv p e ((T).cochains.cls 2 x hx)) =
      Br.talk e (p₀^j) (fun g h => PadicInt.toZModPow j (x ![g,h])) := by
  rw [padicStep_inv, AHom.H_cls, ← Br.pulse_mu, Br.talk_apply]; rfl

lemma padicStep_inv_cup
    (j : ℕ) {M N : CRep ℤ_[p] (GalAbs K)} (P : Pair M N (tateZ K p 1))
    (x : M.Z1) (y : N.Z1) :
    QModZ.padicStep j (inv p e (P.cup (H1.mk x) (H1.mk y))) =
      Br.talk e (p₀^j) (fun g h => PadicInt.toZModPow j (P.map (x g) (N.ρ g (y h)))) := by
  rw [P.cup_mk, padicStep_inv_cls]
  rfl

lemma inv_res
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
    [FiniteDimensional K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (x) :
    inv p (i.toRingHom.comp e) (resH p i 1 2 x) =
      Module.finrank K L • inv p e x := by
  refine QModZ.padicStep_ext _ _ (fun j => ?_)
  rw [map_nsmul, padicStep_inv, padicStep_inv, ← muInv_res₂ _ _ i]
  obtain ⟨z,hz,rfl⟩ := (T).cochains.exists_cls 2 x
  refine congrArg (muInv L _) ?_
  change _ = (muRep.along _ i).H 2 ((muRep K _).restH _ 2 _)
  rw [CochainComplex.homologyMap_cls, AHom.H_cls, AHom.H_cls,
    CochainComplex.homologyMap_cls, CochainComplex.homologyMap_cls]
  refine CochainComplex.cls_congr _ _ (ContinuousMap.ext fun v => ?_)

  suffices ∀ w : ℤ_[p], toMu p (i.toRingHom.comp e) j w =
      muRep.along _ i (toMu p e j w) from this (z (GalAbs.restrict i ∘ v))
  intro w
  apply muRep.ext
  rw [toMu_apply, toMu_apply, muRep.val_along, muRep.val_orient, muRep.val_orient, map_pow]
  rfl

end tateZ

namespace tateQ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  (p : Nat.Primes) (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)

private lemma inv_into :
    InvertsP ((algebraMap ℤ_[p] ℚ_[p]).toSemilinearMap.comp (tateZ.inv p e).toLinearMap) := by
  exact (tateZ.lattice K p 1).invertsP.transport (tateZ.inv p e).symm
    (LinearEquiv.refl ℚ_[p] ℚ_[p]) fun x => by
      change algebraMap _ _ (tateZ.inv p e _) = _
      rw [LinearEquiv.apply_symm_apply]; rfl

/-- Local invariant with orientation $e$. -/
def inv : (tateQ K p 1).H 2 ≃ₗ[ℚ_[p]] ℚ_[p] :=
  ((tateZ.lattice K p 1).invertsP_H 2).congr (inv_into p e)

lemma inv_inc (x) :
    inv p e ((tateZ.inc K p 1).H 2 x) = (tateZ.inv p e x : ℚ_[p]) :=
  ((tateZ.lattice K p 1).invertsP_H 2).congr_apply (inv_into p e) x

lemma inv_res
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
    [FiniteDimensional K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (x) :
    inv p (i.toRingHom.comp e) (resH p i 1 2 x) =
      Module.finrank K L • inv p e x := by
  suffices (inv p (i.toRingHom.comp e)).toLinearMap.comp (resH p i 1 2).hom =
    Module.finrank K L • (inv p e).toLinearMap from LinearMap.congr_fun this x
  refine ((tateZ.lattice K p 1).invertsP_H 2).ext fun y => ?_
  change inv p _ (resH p i 1 2 ((tateZ.inc K p 1).H 2 y)) =
    Module.finrank K L • inv p e ((tateZ.inc K p 1).H 2 y)
  rw [← tateZ.inc_resH, inv_inc, tateZ.inv_res, inv_inc]
  exact map_nsmul (algebraMap ℤ_[p] ℚ_[p]) _ _

end tateQ
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
