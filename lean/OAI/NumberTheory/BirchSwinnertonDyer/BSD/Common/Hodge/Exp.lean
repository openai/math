module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods.PeriodsBasis

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Boundary

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open CategoryTheory CRep

variable {p : Nat.Primes} {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}

lemma NoCrisFixed.zero_invariant (h : NoCrisFixed K V) (x : V)
    (hx : ∀ g, V.ρ g x = x) : x = 0 := by
  let d : Cris K V :=
    ⟨Periods.pure p V x, fun g => by rw [Periods.gal_pure, hx],
      fun _ => (BDR.cris p).algebraMap_mem _⟩
  have hd := h d (D.ext (periods_phi_pure K V x))
  exact Periods.pure_injective p V ((congrArg D.val hd).trans (map_zero _).symm)

lemma NoCrisFixed.invariants (h : NoCrisFixed K V) : V.invariants = ⊥ :=
  le_bot_iff.mp fun x hx => h.zero_invariant x hx

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

lemma bkExp_eq_iff (x : Tangent K V) (z : V.Z1) :
    bkExp K V x = H1.mk z ↔ HasLog K V z x := by
  exact goodExp K V x z

lemma NoCrisFixed.bkExp_injective (h : NoCrisFixed K V) :
    Function.Injective (bkExp K V) := by
  intro x y e
  obtain ⟨z,ez⟩ := H1.mk_surjective (bkExp K V y)
  exact ((bkExp_eq_iff x z).mp (e.trans ez.symm)).unique ((bkExp_eq_iff y z).mp ez.symm) h

lemma bkExp_mk_eq_iff (d : DR K V) (z : V.Z1) :
    bkExp K V (Tangent.mk K V d) = H1.mk z ↔
      ∃ b, Primitive .cris K V z b ∧ Periods.phi p V b = b ∧
        b + d.val ∈ Periods.fil p V 0 := by
  rw [bkExp_eq_iff]
  refine ⟨?_, fun ⟨b,h,f,l⟩ => ⟨b,h,f,d,rfl,l⟩⟩
  rintro ⟨b,h,f,d',e,l⟩
  refine ⟨b,h,f,?_⟩
  have ht : d.val - d'.val ∈ Periods.fil p V 0 := by
    change d - d' ∈ DR.fil K V 0
    rw [← Tangent.mk_eq_zero, map_sub, e, sub_self]
  simpa [add_assoc] using Submodule.add_mem _ l ht

lemma bkExp_map {W : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W] (f : V ⟶ W) (x : Tangent K V) :
    bkExp K W (Tangent.map K f x) = f.H1 (bkExp K V x) := by
  obtain ⟨z,e⟩ := H1.mk_surjective (bkExp K V x)
  rw [← e, Hom.H1_mk, bkExp_eq_iff]
  exact ((bkExp_eq_iff x z).mp e.symm).map f

lemma bkExp_res (L : Base p) (h : K ≤ L) (d : DR K V) :
    bkExp L _ (Tangent.mk L _ (D.res .dr K V L h d)) =
      V.restH1 (K.res L h) (bkExp K V (Tangent.mk K V d)) := by
  obtain ⟨z,e⟩ := H1.mk_surjective (bkExp K V (Tangent.mk K V d))
  rw [← e, restH1_mk, bkExp_mk_eq_iff]
  obtain ⟨b,hb,f,r⟩ := (bkExp_mk_eq_iff d z).mp e.symm
  exact ⟨b, ⟨hb.coeff, fun _ => by rw [Periods.gal_res]; exact hb.coboundary _⟩, f, r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
