module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carriage
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Kernel
import OAI.NumberTheory.Langlands.ProductFormula

/-!
# Idèles and the inverse Picard map
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open GlobalLanglandsGroup Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

variable [HasPicard K] (g K)

lemma Config.pic_roundTrip [Picard K] :
    g.RoundTrip (fun a x => ∃ z, ZF.subtype K g.i z = a ∧
      IdeleClass.mk g.E x = (picard K g.i z)⁻¹) where
  board t := by
    obtain ⟨z,hz⟩ := (Picard.surjective (K := K) g.i) (IdeleClass.mk g.E t)⁻¹
    refine ⟨_, (g.frob_one_iff _).mpr ⟨z,rfl⟩, z, rfl, ?_⟩
    rw [hz, inv_inv]
  get h := by
    obtain ⟨z,rfl⟩ := (g.frob_one_iff _).mp h
    obtain ⟨x,hx⟩ := IdeleClass.mk_surjective g.E (picard K g.i z)⁻¹
    exact ⟨x,z,rfl,hx⟩
  rep := by rintro _ _ _ ⟨z,rfl,h⟩ k; exact ⟨z,rfl,k.symm.trans h⟩
  time := by
    rintro _ _ ⟨z,rfl,h⟩
    rw [← IdeleClass.time_mk, h, map_inv, Picard.time, inv_inv]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas
