module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Path.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DivisionCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Activate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Path.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pool.Path

open Common Hodge P5.Lie Disp
open scoped _root_.Matrix
variable (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)
    {ι : Type} (b : Module.Basis ι ℚ Y.Lie) (k : ι)

private def label (l : Y.cof.ι → ℤ) (g : GalAbs ℚ) :=
  Y.cof.act p g⁻¹ *ᵥ fun j => (l j : ℤ_[p])

private def pair : Y.cof.ι → BDRPlus p :=
  Y.primary.betaPair p (dual Y p b k)

private theorem h_pair (d : DR (base p) (Y.cof.localRep p).V) :
    ∑ j, algebraMap _ (BDR p) (pair Y p b k j) * d.val (LinearMap.proj j) =
      algebraMap _ _ ((Y.lieBasisOver ℚ_[p] b).coord k
        (Y.cofLieChart p (Tangent.mk (base p) _ d))) := by
  refine (Y.primary.betaPair_col p (dual Y p b k) d).trans ?_
  rw [dual, OneMotive.tangentBasis, OneMotive.cofLieChart_empty]
  rfl

private theorem pairing (l : Y.cof.ι → ℤ) (g : GalAbs ℚ) :
    (∑ j, l j • col Y p b k j) g =
      ∑ j, algebraMap _ (Jet p 2) (pair Y p b k j) * algebraMap _ _ (label Y p l g j) := by
  simp only [col, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  simp only [Primary.betaCoeff_apply, Primary.betaPhase_map, Matrix.vecMul, dotProduct,
    label, Matrix.mulVec, Matrix.map_apply, map_sum, map_mul,
    ← IsScalarTower.algebraMap_apply, zsmul_eq_mul, map_intCast,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    (mul_comm _ _).trans (mul_assoc ..)

variable {Y p} {s : Set (Y.pts (AlgebraicClosure ℚ))} {D : Stage Y s} (r : Reading p D)

private def value (x : Spot Y s) (g : GalAbs ℚ) : Y.pts (Jet p 2) :=
  Y.mapPts (ContinuousMap.evalAlgHom ℚ _ g) (r.pt x)

private theorem residue (x : Spot Y s) (g : GalAbs ℚ) (l : Y.cof.ι → ℤ) (n : ℕ)
    (hx : x.val = Y.emptyMotive.endpoint (p.val^n) l) :
    Y.mapPts (Jet.θ.restrictScalars ℚ) (value r x g) =
      Y.mapPts (cpProlong p) (Y.tateCofEquiv p (label Y p l g) n) := by
  erw [label, Y.tateCofEquiv_act, Y.tateCofEquiv_int p l, GS.ρT_apply_apply, GS.tpCof_apply, ←hx]
  have h := congrArg (Y.mapPts (ContinuousMap.evalAlgHom ℚ _ g)) (r.res_pt x)
  rw [value, GS.mapPts_mapPts]
  rw [GS.mapPts_mapPts, GS.mapPts_mapPts] at h
  refine h.trans ?_
  change _ = Y.mapPts _ (Y.mapPts (g⁻¹).toAlgHom _)
  rw [GS.mapPts_mapPts]
  exact congrArg (fun f => Y.mapPts f x.val) (AlgHom.ext fun z => phase_apply p z g)

variable [Y.Separated]

private theorem delta (x : Spot Y s) (g : GalAbs ℚ) (n : ℕ)
    (h : p.val^n • value r x g ∈ Y.reductionKernel (Jet.tangentIdeal p)) :
    (diffLog (b.coord k)).val (p.val^n • r.pt x) g =
      (Y.sqLogCoord _ (Jet.tangentIdeal_sq p) (b.coord k) ⟨_, h⟩).val := by
  change ContinuousMap.evalAlgHom ℚ _ g _ = _
  rw [Differential.travel]
  · rw [map_nsmul]
    exact diffLog_val _ _ ⟨_, h⟩
  · rw [map_nsmul]
    exact small_fault (Jet.tangentIdeal_sq p) (reduce.mp h)

variable (Y p)

theorem divisionBound :
    DivisionBound Y.emptyMotive (b.coord k) (col Y p b k) := by
  intro s D r I n l x hx
  have h (j : I × GalAbs ℚ) := residue r (x j.1) j.2 (l j.1) (n j.1 ^ 2) (hx j.1)
  obtain ⟨C, hC⟩ := Y.cof_division p b k (pair Y p b k) (h_pair Y p b k)
    _ _ _ (r.bounded _ _) h
  refine ⟨max C 0, fun i => ?_⟩
  rw [← algebraMap_smul ℚ_[p] (_ : ℚ) (_ : GJet p 2), map_inv₀, map_natCast, norm_smul, norm_inv, mord,
    Nat.cast_pow, norm_pow]
  have hp : 0 < ‖(p.val : ℚ_[p])‖ :=
    norm_pos_iff.mpr (by exact_mod_cast p.prop.pos.ne')
  rw [inv_mul_le_iff₀ (pow_pos hp _), mul_comm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro g
  erw [ContinuousMap.add_apply, pairing Y p b k (l i) g,
    delta _ _ _ _ _ _ (Y.mem_division p _ _ _ (h (i, g)))]
  exact (hC (i, g)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

end BSD.P4.Pool.Path

namespace BSD.P4.Pool

open Common

variable {C : Context} (P : Pool C)
    (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ Y.Lie)

/-- Combining the inputs for thick-band path approximation. -/
theorem choirImpl
    (hdr : ∀ B : Bead C, Disjoint B.support P.supp →
      let j : Native C Y.primary (B.S 2).rational (B.D Y.primary 2).rational :=
        fun p u => (B.jetD Y.primary p 2).row u
      P.Horizontal j) :
    P.Choir p (P.J Y.primary).rational.proj (P.cp Y p b) (P.cr Y b) := by
  have := Y.separated_field
  refine Path.choir_of_link b ?_ (fun B => B.jetClear_of p (B.jet_small p 2))
    (fun i => Path.divisionBound Y p b i)
  intro R h
  have hd : Disjoint (Path.bead R).support P.supp :=
    h.symm.mono_left R.head_subset
  exact ⟨⟨_, (hdr _ hd).read p, fun l =>
    P.activate_period _ Y.emptyMotive hd l (.inr rfl)⟩⟩

end BSD.P4.Pool

end OAI.NumberTheory.BirchSwinnertonDyer
