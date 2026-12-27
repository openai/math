module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerRes

/-!
# Kummer classes are exponential

By existence of the pole primitive, and averaging its lift after extension
to a model.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Hodge CRep
open scoped TensorProduct BSD.ModuleTop

variable {p : Nat.Primes}

namespace GS

variable (K : Base p) (Y : GS K) [Y.IsSemiAV]

/-- Rationalization of the Tate module. -/
@[expose] def tpToVp : SHom (algebraMap ℤ_[p] ℚ_[p]) (Y.TpRep p) (Y.VpRep p) where
  hom := {
    toFun v := (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v
    map_add' := TensorProduct.tmul_add _
    map_smul' c v := by rw [TensorProduct.tmul_smul, algebraMap_smul] }
  comm _ _ := rfl
  cont := Continuous.tmul _ continuous_const continuous_id'

lemma bkExp_kummer_iff (y) {c} (hc : Y.IsKummer p y c) (u) :
    bkExp K (Y.VpRep p) u = (Y.tpToVp K).H1 (Y.kummer p y) ↔
      HasLog K (Y.VpRep p) (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g) u := by
  obtain ⟨z,hz,he⟩ := (Y.isKummer_iff p _ _).mp hc
  rw [he, SHom.H1_mk,bkExp_eq_iff, ← funext hz]
  rfl

open scoped LocalIntAlgebra

private lemma capture (M : GroupModel (LocalInt K) Y)
    [M.scheme.IsSmooth] [M.scheme.Separated] [M.scheme.FiniteType]
    [CategoryTheory.IsIso M.generic]
    (ht : M.scheme.IntTateResults K)
    (h : IsDR K (Y.VpRep p)) (y : Y.bounded) :
    (Y.tpToVp K).H1 (Y.kummer p y.val) ∈ (bkExp K (Y.VpRep p)).range := by
  obtain ⟨n,hn,x,hx⟩ := M.placed_multiple y
  apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ_[p]).mpr hn)).mp
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul]
  obtain ⟨e⟩ := ht.pairing
  obtain ⟨a,ha⟩ := M.scheme.intArc_exists K ht (M.scheme.lieExtend (CpInt p) x)
  obtain ⟨c,hc,hp,hf⟩ := M.pole_kummer e ha
  obtain ⟨u,hu⟩ := hp.reads h
  rw [← hx]
  exact ⟨u,(Y.bkExp_kummer_iff K _ hc _).mpr ⟨_,hp,hf,hu⟩⟩

lemma kummer_mem_range (h : IsDR K (Y.VpRep p)) (y : Y.bounded) :
    (Y.tpToVp K).H1 (Y.kummer p y.val) ∈ (bkExp K (Y.VpRep p)).range := by
  apply Y.with_model
  intro L _ _ M _ _ _ _ ht
  obtain ⟨c,hc⟩ := Y.exists_isKummer p y.val
  obtain ⟨t,ht⟩ := Y.log_descent K L h (fun h x _ hx => by
    obtain ⟨u,hu⟩ := capture L _ M ht h x
    exact ⟨u, (bkExp_kummer_iff _ _ _ hx _).mp hu⟩) y c hc
  exact ⟨_,(Y.bkExp_kummer_iff K _ hc _).mpr ht⟩

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
