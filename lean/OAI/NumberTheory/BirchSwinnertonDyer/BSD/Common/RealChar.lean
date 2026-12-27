module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
public import Mathlib.Topology.Instances.ZMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Chain resolution removing real-place tails

Periodic resolution with the mod-4 cyclotomic character, with terms
having no high cohomology.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function

lemma double_neg_one : CRep.Double (-1 : (ZMod 4)ˣ) :=
  ⟨by decide, by decide⟩

variable (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes)

def realChar (h : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ S) : GalS K S →ₜ* (ZMod 4)ˣ :=
  let ψ : GalAbs K →ₜ* (ZMod 4)ˣ := ⟨cycMod K 4, by
    apply continuous_of_continuousAt_one (cycMod K 4)
    rw [ContinuousAt, nhds_discrete (α := (ZMod 4)ˣ), map_one, Filter.tendsto_pure]
    exact (cycMod_open_ker K 4).mem_nhds (map_one _)⟩
  have h4 : SupportedOn S 4 := (SupportedOn.prime h).pow 2
  GalRam.lift ψ fun v hv _ hg => cycMod_inertia v (fun hd => hv (h4 v.p hd)) hg

variable {K S} (h : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ S)

lemma realChar_arch (r : Ref K) (v : IPlace K) :
    Injective ((realChar K S h).comp (GalS.loc S r (.infinite v))) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  change cycMod K 4 (GalAbs.restrict (r (.infinite v)) g) = 1 at hg
  rw [cycMod_galRestrict] at hg
  by_contra ne
  exact double_neg_one.ne ((cycMod_conjugation _ _
    v.toComplex.toAlgHom.toRingHom (arch_local_conj v ne)).symm.trans hg)

namespace CRep

variable {R : Type} [CommRing R]

lemma subsingleton_H_realChar_place (r : Ref K) (v : Place K)
    (M : CRep R (GalAbs v.Completion)) [Finite M] [DiscreteTopology M]
    (i : ℤ) (hi : 2 < i) :
    Subsingleton ((M.table ((realChar K S h).comp (GalS.loc S r v))).H i) := by
  cases v with
  | finite v => exact subsingleton_H_local _ i hi
  | infinite v => exact subsingleton_H_table _ _ (realChar_arch h r v) (by omega)

lemma subsingleton_H_realChar (M : CRep R (GalS K S)) [DiscreteTopology M]
    (a : Admissible S M) (i : ℤ) (hi : 2 < i) :
    Subsingleton ((M.table (realChar K S h)).H i) := by
  let N := M.table (realChar K S h)
  let r := Ref.canon K
  have := a.finite
  exact ⟨fun _ _ => (N.bijective_locH r (admissible_table _ _ a) i hi).1
    ((N.localHEquiv r i).injective (funext fun v =>
      (subsingleton_H_realChar_place h r v (M.loc r v) i hi).allEq ..))⟩

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
