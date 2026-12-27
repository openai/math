module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.AbGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Range
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BettiConj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BridgePeriod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobTracks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Per

/-!
# The holomorphic period column of H¹
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped _root_.Topology Common.Analytic

open Common Sing Function
namespace Ell.Tuning

variable {K : Type} [Field K] (A : AV K) (b : K →+* Qbar)

/-! ## Rows -/

section

variable (G : GS ℂ) [G.IsSmooth] [G.GeomConnected]

def tooth : G.lattice →+ Dual ℚ ((Betti (G.pt (.id ℂ)) ℚ).slice 1) where
  toFun y :=
    { toFun := fun x => G.evalLatticeEquiv ℚ x y
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem tooth_sep (x) (h : ∀ y, tooth G y x = 0) : x = 0 := by
  apply (G.evalLatticeEquiv ℚ).injective
  rw [map_zero]
  exact LinearMap.ext h

private theorem tooth_read (x) (y : G.lattice) :
    BC.row (tooth G y) x = G.evalLatticeEquiv ℂ (inflateN _ ℂ 1 x) y := by
  induction x with
  | add _ _ h k => simp [h, k]
  | tmul a x =>
    rw [BC.row_tmul, inflateN_tmul, map_smul, LinearMap.smul_apply,
      G.evalLatticeEquiv_apply]
    change _ = a • G.evalLattice ℂ (bCoeff _ _ x.val) y
    rw [G.evalLattice_bCoeff]
    change a * algebraMap ℚ ℂ (G.evalLatticeEquiv ℚ x y) = _
    rw [G.evalLatticeEquiv_apply]
    rfl

end

/-! ## Holomorphic period column -/

theorem ensign (ℓ : Dual K A.Lie) :
    ∃ v ∈ (page A b).D, v ∈ (page A b).F 1 ∧
      ∀ y, BC.row (tooth (A.bc (arch b)) y) v = A.lieDualBC (arch b) ℓ y := by
  let G := A.toGS.bc (arch b)
  let m := A.lieDualBC (arch b) ℓ
  obtain ⟨v, hv⟩ := (A.qp.inflateN_bijective ℂ (arch b) 1).surjective
    ⟨_, G.deg_period_ensign m⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · obtain ⟨w, _, hw⟩ := A.per_ensign (arch b) ℓ
    apply A.qp.mem_realizeN_D_of b
    rw [hv]
    exact ⟨w, hw⟩
  · rw [page, A.qp.mem_realizeN_F b _ _ _, hv]
    change (G.scene (.id ℂ)).period (G.ensign m) ∈ _
    rw [Stage.period_def, Stage.record_cl _ (G.holds_ensign m)]
    exact (A.qp.dRF_tracks_bc (arch b) (A.qp_proj.bc _) 1).cl_mem
      (G.high_ensign m) (G.holds_ensign m).cycle
  · intro y
    rw [tooth_read]
    erw [hv]
    rw [GS.evalLatticeEquiv_apply]
    exact G.evalLattice_period_ensign m y

/-- Weight one (with ε-error). -/
theorem page_weight : RangeWt (page A b) 1 1 := by
  intro ε hε
  filter_upwards [Weight.eventually_weight_realizeN A.qp b 1 hε] with fr hf z hz
  obtain ⟨_, lo, _, hi⟩ := hf _ z hz
  simpa using And.intro lo (hi A.qp_proj)

/-! ## Real period determinant -/

variable (A : AV ℚ)

private theorem period_aux (b : ℚ →+* Qbar) (σ : ℚ →+* ℂ)
    {ι : Type} (e : Basis ι ℚ A.Lie) (y : (A.bc σ).lattice) (i) :
    (page A b).Period ((A.lieBasisBC σ e).repr y i) := by
  obtain rfl : σ = arch b := Subsingleton.elim ..
  obtain ⟨v, hv, _, h⟩ := ensign A b (e.coord i)
  rw [← GS.lieBasisBC_coord] at h
  exact ⟨_, _, hv, h y⟩

theorem period_coord {ι : Type} (e : Basis ι ℚ A.Lie) (y : A.betti) (i) :
    (page A (algebraMap ℚ Qbar)).Period ((A.lieBasisOver ℂ e).repr y i) :=
  period_aux A _ _ e y i

theorem real_period (b : Basis (Fin A.dim) ℚ A.Lie) (x : A.realLattice) (i) :
    (page A (algebraMap ℚ Qbar)).Period ((A.lieBasisOver ℝ b).repr x i) := by
  have h := period_coord A b (A.realToBetti x) i
  rw [GS.realToBetti_coe, GS.lieBasisOver_repr_lieExtendOver] at h
  exact h

theorem period_det :
    ∃ (M : Matrix (Fin A.dim) (Fin A.dim) ℂ) (q : ℚ), (A.period : ℂ) = q * M.det ∧
      ∀ i j, (page A (algebraMap ℚ Qbar)).Period (M i j) := by
  let b := finBasisOfFinrankEq _ _ A.finrank_realLattice_av
  let M := (A.lieBasisOver ℝ A.neronBasis).toMatrix (fun i => (b i).val)
  have : ∃ q : ℚ, A.period = q * M.det := by
    rw [A.period_eq_det b, Basis.det_apply]
    change ∃ _, _ * |M.det| = _
    rcases le_total 0 M.det with h|h
    · exact ⟨A.realComponents, by simp [abs_of_nonneg h]⟩
    · exact ⟨-A.realComponents, by simp [abs_of_nonpos h]⟩
  obtain ⟨q, e⟩ := this
  refine ⟨(algebraMap ℝ ℂ).mapMatrix M, q, ?_, fun i j => ?_⟩
  · rw [e, ← RingHom.map_det]
    simp
  · exact real_period A A.neronBasis (b j) i

end Ell.Tuning

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
