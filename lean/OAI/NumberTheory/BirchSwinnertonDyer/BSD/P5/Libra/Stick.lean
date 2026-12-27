module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet.GJetT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Petal.Petal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Quill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeaderJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Drizzle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport

/-!
# The rain equation at a bead
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

/-! ## Rain

The second-jet coefficient of an inverse-phase row into the double Tate.
-/

namespace BSD.P5.Libra

open Common Hodge P4

variable (V : Primary) (h : V.obj.DRWeights 0 1) (p : Nat.Primes)
  (v : Matrix Unit V.obj.ι ℤ) (x : V.dR p)

def slant (g : GalAbs ℚ) : Matrix Unit V.obj.ι ℤ_[p] :=
  (double.obj.act p g⁻¹ : Matrix Unit Unit ℤ_[p]) * v.castInt ℤ_[p] * V.obj.act p g

lemma cont_slant : Continuous (slant V p v) :=
  (((double.obj.continuous_act p).comp continuous_inv).matrix_mul continuous_const).matrix_mul
    (V.obj.continuous_act p)

def runoff (g : GalAbs ℚ) : BDR p :=
  BDR.t p ^ 2 * ∑ i, algebraMap _ _ (slant V p v g () i) * Periods.col p x.val i

include h in
lemma clearsRain (i : V.obj.ι) :
    ∃ y : BDRPlus p, algebraMap _ _ y = BDR.t p * Periods.col p x.val i := by
  have wx : x ∈ DR.fil (base p) (V.obj.localRep p).V (-1) := by
    rw [((MatRep.drWeights_iff ..).mp (h.localRep p)).2.1]
    trivial
  rw [← BDR.mem_plus]
  have hx : Periods.col p x.val i ∈ BDR.fil p (-1) := wx (LinearMap.proj i)
  rw [BDR.mem_fil, zpow_neg, zpow_one, div_inv_eq_mul] at hx
  rwa [mul_comm]

def rainfall (g : GalAbs ℚ) : BDRPlus p :=
  BDRPlus.t p * ∑ i, algebraMap _ _ (slant V p v g () i) * (clearsRain V h p x i).choose

lemma rainfall_eq (g) :
    algebraMap _ (BDR p) (rainfall V h p v x g) = runoff V p v x g := by
  rw [rainfall, runoff, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, (clearsRain V h p x i).choose_spec, ← IsScalarTower.algebraMap_apply]
  unfold BDR.t
  ring

def rain : GJet p 2 where
  toFun g := algebraMap _ _ (rainfall V h p v x g)
  continuous_toFun := by
    -- As for `P4.Primary.betaCoeff`, check continuity
    -- directly after projection (no BDRPlus topology needed).
    have hc : Continuous (algebraMap ℤ_[p] (Jet p 2)) := by
      rw [IsScalarTower.algebraMap_eq _ ℚ_[p] _]
      exact (continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val
    simp only [rainfall, map_mul, map_sum, ← IsScalarTower.algebraMap_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (hc.comp ((cont_slant V p v).matrix_elem () i)).mul continuous_const)

lemma rain_apply (g) : rain V h p v x g = algebraMap _ _ (rainfall V h p v x g) := rfl

lemma rain_last : rain V h p v x * GJet.t p 2 = 0 := by
  ext g
  rw [ContinuousMap.mul_apply, ContinuousMap.zero_apply, rain_apply, GJet.t_apply,
    ← map_mul, Jet.eq_zero, rainfall, mul_right_comm, ← sq]
  exact dvd_mul_right ..

lemma rain_vanish (hx : V.tan p x = 0) : rain V h p v x = 0 := by
  have hx' : x ∈ V.fil p := by rwa [← V.ker_tan]
  have plus i : Periods.col p x.val i ∈ BDR.plus p := by
    rw [← BDR.mem_fil_zero]
    exact hx' (LinearMap.proj i)
  ext g
  have d : ∑ i, algebraMap _ _ (slant V p v g () i) * Periods.col p x.val i ∈ BDR.plus p :=
    (BDR.plus p).sum_mem fun i _ => (BDR.plus p).mul_mem
      ((BDR.mem_plus ..).mpr ⟨_, (IsScalarTower.algebraMap_apply _ (BDRPlus p) _ _).symm⟩)
      (plus i)
  obtain ⟨y, hy⟩ := (BDR.mem_plus ..).mp d
  rw [ContinuousMap.zero_apply, rain_apply, Jet.eq_zero]
  refine ⟨y, BDRPlus.inj p ?_⟩
  rw [rainfall_eq, runoff, map_mul, map_pow, hy]
  rfl

end BSD.P5.Libra

/-! ## Bead comparison -/

namespace BSD.P5.Libra

open Common Hodge P2 P4 WX SharedCat Log
open scoped ObjLinear

variable (V : Primary) (hv : V.obj.DRWeights 0 1) (p : Nat.Primes)
  (v : Matrix Unit V.obj.ι ℤ)

private lemma slant_eq (d : V.dR p) (g : GalAbs ℚ) :
    (slant V p v g).map (algebraMap _ (BDR p)) * V.periodCol d =
      algebraMap _ (BDR p) (rainfall V hv p v d g) •
        (double.periodCol (doubleCol p) : Matrix Unit Unit (BDR p)) := by
  rw [rainfall_eq, runoff]
  refine Matrix.ext fun _ _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  change _ = _ * Periods.col p (doubleCol p).val ()
  rw [doubleCol_per, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (BDR.t_ne_zero p)),
    one_mul]
  rfl

variable {C : Context} {W : WX C}

lemma stick (H : W.Header) (i : W.α)
    {sx : (H.tray (H.D V 2)).Solid} {sy : (H.tray (H.D double 2)).Solid}
    (f : H.slotF p (H.D V 2) ⟶ H.slotF p (H.D double 2))
    (hf : sx.TraceF sy f ((quill V hv v W H.x H.s.hi).tip (H.cuts 2) p)) :
    Petal.Falls (H.bead i) V p
      ((H.eval p i).map (H.record (H.G p) (H.D V 2) (H.D double 2) f))
      (rain V hv p v) where
  last := rain_last V hv p v
  vanish := rain_vanish V hv p v
  measure d := by
    rw [Petal.ink, H.bead_jet, H.bead_jetD, H.bead_jetD, Columns.push_col, Columns.push_col,
      H.dVP_col, H.dVP_col]
    erw [← Functor.map_comp, ← Functor.map_comp, ← H.record_comp, ← H.record_comp]
    apply congrArg (H.eval p i).map
    apply congrArg (H.record (H.G p) (H.S 2) (H.D double 2))
    exact drip (H.chamber 2) V double p v (quill V hv v W H.x H.s.hi) f hf hv
      (weight_double.mono (by decide) le_rfl) d (doubleCol p) _ _
      (rain_apply V hv p v d) (slant_eq V hv p v d)

end BSD.P5.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
