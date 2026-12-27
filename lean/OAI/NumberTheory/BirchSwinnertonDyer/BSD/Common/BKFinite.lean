module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRegular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Descent


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable {p : Nat.Primes}

open CRep
namespace Hodge

variable {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}

lemma NoCrisFixed.sub_phi_bijective [Module.Finite ℚ_[p] V]
    (h : NoCrisFixed K V) :
    Function.Bijective (1 - Cris.phi K V : Module.End ℚ_[p] (Cris K V)) := by
  have hi : Function.Injective (1 - Cris.phi K V : Module.End ℚ_[p] (Cris K V)) :=
    (injective_iff_map_eq_zero _).mpr fun x hx => h x (sub_eq_zero.mp hx).symm
  have : Module.Finite ℚ_[p] (Cris K V) := D.padicFinite
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

lemma Primitive.phi {z b} (hb : Primitive .cris K V z b) :
    Primitive .cris K V z (Periods.phi p V b) where
  coeff l := BDR.phi_mem_cris (hb.coeff l)
  coboundary g := by
    rw [Periods.gal_phi K V g b (fun l => BDR.cris_le_st p (hb.coeff l)),
      ← map_sub, hb.coboundary, periods_phi_pure]

lemma HasPrimitive.exists_fixed [Module.Finite ℚ_[p] V]
    {z} (hz : HasPrimitive .cris K V z) (h : NoCrisFixed K V) :
    ∃ b, Primitive .cris K V z b ∧ Periods.phi p V b = b := by
  obtain ⟨b,hb⟩ := hz
  have hsub := hb.sub hb.phi
  let v : Cris K V :=
    ⟨b - Periods.phi p V b, fun g => by
      rw [← sub_eq_zero, hsub.coboundary, Pi.sub_apply, sub_self, map_zero],
      hsub.coeff⟩
  obtain ⟨x,hx⟩ := h.sub_phi_bijective.2 v
  refine ⟨b - x.val, ⟨fun l => (BDR.cris p).sub_mem (hb.coeff l) (x.property.2 l),
    fun g => ?_⟩, ?_⟩
  · rw [map_sub, x.property.1 g, sub_sub_sub_cancel_right, hb.coboundary]
  · rw [map_sub, eq_comm, sub_eq_sub_iff_sub_eq_sub]
    exact (congrArg D.val hx).symm

/-- Finiteness iff the cocycle has a fixed crystalline primitive with polar readout. -/
lemma hasPrimitive_cris_iff (d : IsDR K V) (h : NoCrisFixed K V) (z) :
    HasPrimitive .cris K V z ↔ ∃ u, HasLog K V z u := by
  refine ⟨fun hz => ?_, fun ⟨_, hu⟩ => hu.hasPrimitive⟩
  have := d.finite
  obtain ⟨b,hb,hf⟩ := hz.exists_fixed h
  obtain ⟨u,hu⟩ := hb.reads d
  exact ⟨u, b, hb, hf, hu⟩

/-- The exponential maps onto exactly the finite classes.
For injectivity see `NoCrisFixed.bkExp_injective`. -/
lemma mem_range_bkExp_iff [IsModuleTopology ℚ_[p] V]
    (d : IsDR K V) (h : NoCrisFixed K V) (z : V.Z1) :
    H1.mk z ∈ (bkExp K V).range ↔ HasPrimitive .cris K V z := by
  have := d.finite
  simp only [LinearMap.mem_range, bkExp_eq_iff, hasPrimitive_cris_iff d h]

end Hodge

namespace GS

open Hodge
open scoped BSD.ModuleTop TensorProduct

variable (K : Base p) (Y : GS K) [Y.IsSemiAV]

lemma bkExp_padicLog (x : Y.bounded) :
    bkExp K (Y.VpRep p) ((Y.lieChart K).symm (Y.padicLog x)) =
      (Y.tpToVp K).H1 (Y.kummer p x.val) := by
  obtain ⟨z,hz⟩ := Y.exists_isKummer p x.val
  exact (Y.bkExp_kummer_iff K _ hz _).mpr (Y.hasLog K x z hz)

/-- The finite classes are spanned by Kummer of bounded points. -/
lemma range_bkExp :
    (bkExp K (Y.VpRep p)).range = Submodule.span ℚ_[p]
      (Set.range (fun x : Y.bounded => (Y.tpToVp K).H1 (Y.kummer p x.val))) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    have hp : ‖(p.val : K)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
      exact Padic.norm_p_lt_one
    obtain ⟨n,x,hx⟩ := (Y.eventually_exists_padicLog p hp (Y.lieChart K u)).exists
    have hn : ((p.val ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast pow_ne_zero n p.prop.ne_zero
    apply (Submodule.smul_mem_iff _ hn).mp
    refine Submodule.subset_span ⟨x, ?_⟩
    refine (Y.bkExp_padicLog K x).symm.trans ?_
    rw [hx, map_nsmul, LinearEquiv.symm_apply_apply, map_nsmul,
      Nat.cast_smul_eq_nsmul]
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_, Y.bkExp_padicLog K x⟩

lemma hasPrimitive_cris_iff_mem_span (z : (Y.VpRep p).Z1) :
    HasPrimitive .cris K (Y.VpRep p) z ↔
      H1.mk z ∈ Submodule.span ℚ_[p]
        (Set.range (fun x : Y.bounded => (Y.tpToVp K).H1 (Y.kummer p x.val))) := by
  rw [← range_bkExp]
  exact (mem_range_bkExp_iff (Y.lieComparison K).isDR (Y.lieComparison K).noCrisFixed z).symm

end GS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
