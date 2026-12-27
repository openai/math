module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Fundamental
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact

/-!
# Positivity and duality
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
open Module Function CategoryTheory
open scoped BSD.ModuleTop

variable {p : Nat.Primes} {K : Base p} {V : CRep ℚ_[p] (GalAbs K)} {lo hi : ℤ}

lemma Weights.positive_fil (w : Weights K V lo hi) (h : 0 < lo) :
    DR.fil K V 0 = ⊥ :=
  le_bot_iff.mp (le_trans (DR.fil_anti K V (show 1-lo ≤ 0 by omega)) w.2.le)

lemma Weights.mk_bijective (w : Weights K V lo hi) (h : 0 < lo) :
    Bijective (Tangent.mk K V) :=
  ⟨(injective_iff_map_eq_zero _).mpr fun x e => by
    rwa [Tangent.mk_eq_zero, w.positive_fil h, Submodule.mem_bot] at e, Tangent.mk_surjective K V⟩

lemma Weights.noCrisFixed_of_negative (w : Weights K V lo hi) (h : hi < 0) :
    NoCrisFixed K V := by
  intro x hx
  ext l
  have hy : Cris.toDR K V x ∈ DR.fil K V (-hi) := by rw [w.1]; trivial
  have hy' : x.val l ∈ BDR.fil p (-hi) := hy l
  obtain ⟨a,ea⟩ := BDR.fundamental_inj (x.property.2 l)
    (DFunLike.congr_fun (congrArg D.val hx) l)
    ((BDR.mem_fil_zero _).mp (BDR.fil_anti p (by omega) hy'))
  rw [← ea] at hy'
  rw [← ea, (((embedded p).algebraMap_mem_fil_iff ..).mp hy').resolve_left (by omega), map_zero]
  rfl

lemma NoCrisFixed.of_injective (h : NoCrisFixed K V) {W : CRep ℚ_[p] (GalAbs K)}
    (f : W ⟶ V) (hf : Injective f.hom) : NoCrisFixed K W := by
  intro x hx
  apply D.map_injective .cris hf
  rw [map_zero]
  exact h (Cris.map K f x) (by rw [Cris.phi_map, hx])

lemma NoCrisFixed.of_iso (h : NoCrisFixed K V) {W : CRep ℚ_[p] (GalAbs K)}
    (e : W ≅ V) : NoCrisFixed K W :=
  h.of_injective e.hom (LeftInverse.injective (g := e.inv.hom)
    (fun x => congrArg (fun f => f x) e.hom_inv_id))

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

lemma IsAdm.tateDual {k} (h : IsAdm k K V) :
    IsAdm k K (V.tateDual p) :=
  h.dual.twist 1

lemma IsPotST.tateDual (h : IsPotST K V) :
    IsPotST K (V.tateDual p) :=
  h.dual.twist 1

lemma Weights.tateDual (w : Weights K V lo hi) (h : IsDR K V) :
    Weights K (V.tateDual p) (1-hi) (1-lo) := by
  rw [sub_eq_neg_add, sub_eq_neg_add]
  exact (w.dual h).twist 1

lemma Weights.tateDual_noCrisFixed (w : Weights K V 2 hi) (h : IsDR K V) :
    NoCrisFixed K (V.tateDual p) :=
  (w.tateDual h).noCrisFixed_of_negative (by decide)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
