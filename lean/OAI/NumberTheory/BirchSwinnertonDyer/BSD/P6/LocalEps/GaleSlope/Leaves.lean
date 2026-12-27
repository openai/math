module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GaleTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Artin

/-! # Twist stability and the Artin case of eligibility -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


variable {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V]
variable {m : ℕ}
section twist
variable [ContinuousSMul ℚ_[p] V] (n : ℤ)

def Leaf.twist (L : Leaf V m) : Leaf (V.tateTwist p n) m where
  D := L.D.map (Air.twist p V n).toLinearMap
  gal_mem g := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,L.gal_mem g hx,(Air.gal_twist p V n g x).symm⟩
  phi_mem := by
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearEquiv.coe_coe, Air.phi_twist]
    apply Submodule.smul_of_tower_mem
    exact ⟨_,L.phi_mem hx,rfl⟩
  wind_mem := by
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearEquiv.coe_coe, Air.weil_twist]
    exact Submodule.smul_mem _ _ ⟨_,L.wind_mem hx,rfl⟩
  a := (p : ℚ_[p]) ^ (n*m) * L.a
  ne := mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)) L.ne
  scalar := by
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearEquiv.coe_coe, ← map_pow, Air.weil_twist, WeilP.deg_pow,
      WeilP.deg_frob, mul_one, map_pow, L.scalar x hx, ← IsScalarTower.algebraMap_smul (Snow p) L.a, map_smul, IsScalarTower.algebraMap_smul, mul_smul,
      ← IsScalarTower.algebraMap_smul (Snow p) ((p : ℚ_[p]) ^ (n*m)), map_zpow₀, map_natCast]

def Fan.twist (P : Fan V m) : Fan (V.tateTwist p n) m where
  ι := P.ι
  l i := (P.l i).twist n
  decmp := by
    let e := Air.twist p V n
    change DirectSum.IsInternal (fun i => (P.l i).D.map e.toLinearMap)

    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact LinearMap.iSupIndep_map _ e.injective P.decmp.submodule_iSupIndep
    · rw [← Submodule.map_iSup, P.decmp.submodule_iSup_eq_top, Submodule.map_top,
        LinearMap.range_eq_top.mpr e.surjective]

lemma Eligible.twist (h : Eligible V) : Eligible (V.tateTwist p n) := by
  obtain ⟨m,hm,⟨P⟩⟩ := h.split
  exact ⟨h.full.twist n,m,hm,⟨P.twist n⟩⟩

lemma smoke_twist : smoke (V.tateTwist p n) = smoke V := by
  funext τ
  rw [smoke, smoke, ← LinearMap.trace_conj' _ (Air.twist p V n)]
  congr 1
  ext x : 1
  obtain ⟨x,rfl⟩ := (Air.twist p V n).surjective x
  rw [Air.weil_twist, WeilP.deg_inertia, mul_zero, zpow_zero, one_smul,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

end twist

lemma Eligible.artin (h : ∀ᶠ g in 𝓝 1, V.ρ g = 1) : Eligible V := by
  have := V.ρ.ker.quotient_finite_of_isOpen (V.ρ.ker.isOpen_of_mem_nhds h)
  let g := QuotientGroup.mk' V.ρ.ker (WeilP.frob p).gal
  apply Eligible.of_scalar (IsPCris.artin h) (orderOf_pos g) 1 one_ne_zero
  intro x
  obtain ⟨x,rfl⟩ := (Air.artinEquiv p V h).surjective x
  have he : V.ρ ((WeilP.frob p).gal ^ orderOf g) = 1 :=
    (QuotientGroup.eq_one_iff _).mp ((map_pow (QuotientGroup.mk' V.ρ.ker) _ _).trans
      (pow_orderOf_eq_one g))
  rw [← map_pow, Air.weil_artinEquiv, WeilP.gal_pow, he, LinearMap.baseChange_one,
    End.one_apply, one_smul]

lemma smoke_artin (h : ∀ᶠ g in 𝓝 1, V.ρ g = 1) (τ : localInertia ℚ_[p]) :
    smoke V τ = algebraMap ℚ_[p] _ (LinearMap.trace _ _ (V.ρ τ)) := by
  let e := Air.artinEquiv p V h
  rw [smoke, ← LinearMap.trace_baseChange, ← LinearMap.trace_conj' _ e]
  congr 1
  ext x : 1
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact Air.weil_artinEquiv p V h _ x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
