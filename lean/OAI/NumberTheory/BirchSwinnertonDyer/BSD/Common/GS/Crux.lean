module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerPolar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddLift

/-!
# Identification

Evaluate a division row on the pole. Both that value and η
have root variation; comparing Galois differences forces equality
to first order incl. residue. On the one hand the row on the pole
reads (on residue) minus the row on the tangent projection for Kummer.
On the other hand η reads minus the Lie coordinate of the logarithm.
This identifies the row and proves the division formula.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open Hodge CategoryTheory Module IntArc
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes} (K : Base p)

lemma direct (Y : GS K) [Y.IsSemiAV] (M : GroupModel (LocalInt K) Y)
    [IsIso M.generic] [M.scheme.IsSmooth] [M.scheme.Separated] [M.scheme.FiniteType]
    (ht : M.scheme.IntTateResults K) :
    Y.HasDivision K (Y.lieChart K).toLinearMap := by
  intro l
  obtain ⟨q,hq⟩ := (Y.lieComparison K).isDR.exists_row (Y.qTate K l)
    (Y.qTate_galois K l) (Y.theta_qTate K l)
  suffices h : ∀ v, q.tan ((Y.lieChart K).symm v) = l v by
    refine ⟨_, fun d => ?_, hq⟩
    rw [q.per_d, ← h, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  intro v
  obtain ⟨n,hn,x,hv⟩ := M.placed_log v
  rw [← smul_right_inj (show (n : K) ≠ 0 by exact_mod_cast hn)]
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul, ← map_nsmul, ← hv]
  choose a ha using fun j => M.scheme.intArc_exists K ht
    (cpZeta p j • M.scheme.lieExtend (CpInt p) x)
  have h0 : (a 0).x = _ := ha 0
  rw [cpZeta_zero, one_smul] at h0
  have hs j : (a j).m 0 = M.scheme.expPath p x (cpZeta p j) := by
    rw [(a j).start,ha]; rfl
  obtain ⟨e⟩ := ht.pairing
  obtain ⟨η,hη,hθ,hg⟩ := M.eta_exists (map_nsmul M.lie _ x) a hs l
  have rd := M.reads e (Y.lieComparison K).noCrisFixed
    (J := (Y.lieChart K).symm.toLinearMap.toAddMonoidHom) (Y.isLieChart K) h0
  apply (q.reads_iff rd _).mp
  have hv : RootVaries (fun j => q.per (M.pole e (a j))) :=
    varies_period e _ M.includeTate (fun j => by rw [h0]; exact ha j) q
  refine (hv.compare hη K ?_ 0).agrees hθ
  intro j
  filter_upwards [hg j,GroupModel.cpZeta_fixed K j] with g hg hh
  obtain ⟨t,ht⟩ := (a j).exists_shift g (by rw [hs,map_expPath,hh])
  rw [hg t ht, ← q.gal, ← map_sub, M.pole_shift e ht,
    ← M.tpCp_onTp, ← Y.qTate_one K l]
  exact hq _

variable (L : Base p) [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)]
    (Y : GS K) [Y.IsSemiAV] (l : Dual K Y.Lie)

local notation "Z" => Y.bc (algebraMap K L)
local notation "l'" => Y.lieDualBC (algebraMap K L) l
local notation "u" => Iso.hom (Y.moveVp K L)
local notation "J" => Jet p 2
open scoped TensorProduct

local instance : IsScalarTower K L J := .to₁₂₄ K L (PadicAlgCl p) J

lemma qTate_move (w : Y.Vp p) :
    qTate L Z l' (u w) = Y.qTate K l w := by
  let f : Y.pts J →+ (Z).pts J :=
    Y.map (.id _) (IsScalarTower.algebraMap_eq K L J)
  let g : Y.pts (Cp p) →+ (Z).pts (Cp p) :=
    Y.map (.id _) (IsScalarTower.algebraMap_eq K L (Cp p))
  have hf x : thetaPt L Z (f x) = g (Y.thetaPt K x) := by
    refine (Y.map_map ..).trans ?_
    symm
    exact Y.map_map ..
  have ht v : tpCp L Z (Y.resTp p (K.prolong L) v) = Tate.map g (Y.tpCp K v) := by
    refine Tate.ext fun n => ?_
    rw [tpCp_apply, resTp_apply]
    change _ = g (Y.tpCp K v n)
    rw [tpCp_apply]
    refine (Y.map_map ..).trans ((Y.map_map ..).trans (Y.map_congr ?_ _)).symm
    exact RingHom.ext fun a => congrArg (algebraMap _ (Cp p)) (K.clos_prolong L a).symm
  induction w using _root_.TensorProduct.inductionOn with
  | add => simp_all only [map_add]
  | tmul a v =>
    rw [show a = a • (1 : ℚ_[p]) from by simp, ← TensorProduct.smul_tmul',
      map_smul,map_smul,map_smul]
    congr 1
    change qTate L Z l' ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] Y.resTp p (K.prolong L) v) = _
    rw [qTate_one,qTate_one,ht]
    refine (Y.jetReading K l).division_naturality p (Y.jet_hasLifts K l)
      (jetReading L Z l') f g id continuous_id' hf ?_ (fun x hx =>
        Y.map_mem_bddFamilies (.id _) (fun c => ⟨c,fun _ h => h⟩) _ hx)
      (jet_hasLifts L Z l') _
    intro x hx
    change Y.thetaPt K x = 0 at hx
    change jetDelta L Z l' (f x) = Y.jetDelta K l x
    rw [jetDelta_eq L Z _ (by rw [hf,hx,map_zero]), jetDelta_eq K Y _ hx]
    exact Y.sqCoord_bc _ (.id _) (IsScalarTower.algebraMap_eq K L J)
      (Jet.tangentIdeal_sq p) (Jet.tangentIdeal_sq p) (fun _ h => h) l l' (Y.lieDualBC_baseChange _ l)
      ⟨x,Y.mem_tangentIdeal K _ hx⟩

lemma descent (h : HasDivision L Z (lieChart L Z).toLinearMap) :
    Y.HasDivision K (Y.lieChart K).toLinearMap := by
  intro l
  obtain ⟨q,hq,hm⟩ := h (Y.lieDualBC (algebraMap K L) l)
  refine ⟨q.comp (Periods.map p (u).hom), fun d => ?_, fun v => ?_⟩
  · let z := Y.lieChart K (Tangent.mk K _ d)
    have hd : lieChart L Z (Tangent.mk L _ (Y.moveDR K L d)) =
        Y.lieBaseChange (algebraMap K L) z := by
      rw [← (lieChart L Z).eq_symm_apply]
      exact Y.move_fit K L (lieComparison L Z).noCrisFixed
        (Y.lieChart K).symm.toLinearMap.toAddMonoidHom (Y.isLieChart K)
        (lieChart L Z).symm.toLinearMap.toAddMonoidHom (isLieChart L Z)
        ((Y.lieChart K).symm_apply_apply _).symm
    change q (Y.moveDR K L d).val = algebraMap _ _ (l z)
    rw [hq,LinearEquiv.coe_coe,hd,lieDualBC_baseChange, ← IsScalarTower.algebraMap_apply]
  · rw [LinearMap.comp_apply,Periods.map_pure, ← qTate_move K L Y l]
    exact hm _

public theorem divisionImpl :
    Y.HasDivision K (Y.lieChart K).toLinearMap := by
  apply Y.with_model
  intro L _ _ M _ _ _ _ ht
  exact descent K L Y (direct L _ M ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
