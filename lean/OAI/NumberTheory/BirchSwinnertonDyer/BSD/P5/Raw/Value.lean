module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockFace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Raw.StatementsRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Turn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TorusDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Calibrate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Suspend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Period
import Mathlib.Analysis.Complex.IsIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Perennial.Ladder

/-!
# Log entries as periods

The marked period matrix is made of periods of our pair, evaluated
on rational Betti vectors. This gives:
* low-degree field membership;
* orbit interpretation: we can act by Galois in `See` via
  the explicit `OneMotive` action on the columns (here and below,
  `hands`).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate Filter
open scoped BSD.Common.Analytic

namespace BSD.P5.Raw

open BSDSpec.Raw P6.Higher

variable {K : Type} [Field K]

private theorem inflated (D : Dia (QP K)) (b : K →+* Qbar) (i : ℤ)
    (x : (D.eval (Alg K)).H) (hx : (D.eval (Alg K)).H.Deg i x) :
    ∃ v ∈ (D.realizeN b i).D,
      ((D.pt (arch b)).inflateN ℂ i v).val = D.per (arch b) x := by
  obtain ⟨v, hv⟩ := (D.inflateN_bijective ℂ (arch b) i).2 ⟨_, (D.per (arch b)).deg₀ hx⟩
  have e := congrArg Subtype.val hv
  exact ⟨v, D.mem_realizeN_D_of b i ⟨x, e.symm⟩, e⟩

open BSDSpec.Periods in
private theorem relative {Y X : QP K} (u : Y ⟶ X) [IsClosedImmersion u.hom.scheme.left]
    (b : K →+* Qbar) {z} (p : (u.realizeRelN b 1).Period z) : z ∈ low := by
  have := u.prop_bc @IsClosedImmersion inferInstance b
  obtain ⟨Z, h⟩ := P6.PoGeo.suspend (u.bc b)
  obtain ⟨_, f, hf⟩ := h 1
  have hp := (u.hom_rel_bc_seatN b (.id _) 1).period_of_inj Function.injective_id p
  have hp := Rzn.period_spec.mp (f.period_of_inj hf hp).tau_mul
  rw [zpow_one] at hp
  rw [← inv_mul_cancel_left₀ tau_ne_zero z]
  refine low.mul_mem (low.inv_mem ?_) ?_
  · exact low.mul_mem (low.mul_mem (ofNat_mem ..)
      (IntermediateField.subset_adjoin _ _ (.inr (.inl rfl))))
      (IntermediateField.subset_adjoin _ _ (.inl (_root_.Complex.isIntegral_I ℚ).isAlgebraic))
  · apply IntermediateField.subset_adjoin
    refine .inr (.inr ⟨_, _, _, _, ?_, hp⟩)
    exact Perennial.presented_base Z 2

open TensorProduct ExtQ
open scoped _root_.Matrix

namespace Spindle

variable {G : GroupQP ℚ} {a : Shape} {M : OneMotive G.toGS a} (S : Spindle G M)

private abbrev Sheet := (S.gear.B ℚ).slice 1

private abbrev Prism : Rzn S.Sheet := S.drum.realizeN bℚ 1

variable (F : Type) [Field F] [CharZero F]

private def silver : F ⊗[ℚ] S.Sheet →ₗ[F] M.shape → F :=
  S.wheel _ ∘ₗ (S.gear.B F).sliceIn F 1 ∘ₗ S.gear.inflateN F 1

private theorem silver_change {L : Type} [Field L] [CharZero L]
    (σ : F →+* L) (x) :
    S.silver L (changeV σ x) = σ ∘ S.silver F x := by
  change S.wheel _ (S.gear.inflateN _ _ _).val = σ ∘ S.wheel _ (S.gear.inflateN _ _ _).val
  rw [Dia.coe_inflateN, Dia.coe_inflateN, ← changeV_baseChange, Dia.inflate_changeV,
    wheel_ext]

private def line (v : M.shape → ℤ) : S.Sheet →ₗ[ℚ] ℚ where
  toFun x := S.wheel _ x.val ⬝ᵥ (fun i => (v i : ℚ))
  map_add' x y := by simp [add_dotProduct]
  map_smul' a x := by simp [smul_dotProduct]

private theorem row_line (v : M.shape → ℤ) (x) :
    BC.row (S.line v) x = S.silver F x ⬝ᵥ (fun i => (v i : F)) := by
  induction x with
  | add x y hx hy => simp [hx, hy, add_dotProduct]
  | tmul a x =>
    rw [BC.row_tmul]
    change a * algebraMap ℚ F (S.wheel _ x.val ⬝ᵥ _) =
      S.wheel _ (S.gear.inflateN F 1 (a ⊗ₜ x)).val ⬝ᵥ _
    rw [Dia.coe_inflateN, LinearMap.baseChange_tmul, Dia.inflate_tmul, map_smul,
      wheel_ext, smul_dotProduct]
    simp [dotProduct]

variable [G.toGS.IsSemiAV]

private theorem silver_spin (g : GalAbs ℚ) (x) :
    S.silver ℚ_[2] (S.Prism.ρ g x) ᵥ*
      (M.cof.act little g).map (algebraMap ℤ_[little] ℚ_[little]) =
        S.silver ℚ_[2] x := by
  change S.wheel _ (S.gear.inflateN _ _ _).val ᵥ* _ = _
  rw [Dia.inflateN_realizeN_ρ]
  exact S.spin little g (S.gear.inflateN _ _ x).2

private theorem silver_spinC (g : GalAbs ℚ) (x) :
    S.silver ℂ (S.Prism.rhoC g x) ᵥ* (M.cof.act little g).map glide =
      S.silver ℂ x := by
  refine induction_changeV dy (motive := fun y =>
    S.silver ℂ (S.Prism.rhoC g y) ᵥ* (M.cof.act little g).map glide = S.silver ℂ y) x ?_ ?_ ?_
  · intro y
    rw [Rzn.rhoC_changeV, silver_change, silver_change, ← S.silver_spin g y]
    exact funext (fun _ => (dy.map_vecMul ..).symm)
  · intro y z hy hz
    simp [Matrix.add_vecMul, hy, hz]
  · intro a y hy
    simp [Matrix.smul_vecMul, hy]

private theorem line_spin (g : GalAbs ℚ) (x) (v : M.shape → ℤ) :
    BC.row (S.line v) (S.Prism.rhoC g x) =
      S.silver ℂ x ⬝ᵥ hands M g⁻¹ (fun i => (v i : ℂ)) := by
  rw [S.row_line, ← S.silver_spinC g x, ← Matrix.dotProduct_mulVec]
  congr 1
  change _ = hands M g (hands M g⁻¹ _)
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end Spindle

private lemma entries (G : GroupQP ℚ) [G.toGS.IsSemiAV] {a : Shape}
    (M : OneMotive G.toGS a) (ℓ : G.Lie →ₗ[ℚ] ℚ) (v : M.shape → ℤ) :
    let r := (G.lieDualOver ℂ ℓ).comp M.per
    let w : M.shape → ℂ := fun i => v i
    See (r w) (fun g => r (hands M g⁻¹ w)) ∧ r w ∈ low := by
  intro r w
  obtain ⟨S⟩ := spindle_exists G M
  have := S.closed
  obtain ⟨p, hp, e⟩ := S.dial_period (arch Spindle.bℚ) ℓ
  obtain ⟨x, hx, ex⟩ := inflated _ _ 1 p hp
  have f : S.silver ℂ x = _ :=
    (congrArg (S.wheel _) ex).trans e
  have prod (u) : S.silver ℂ x ⬝ᵥ u = r u := by
    rw [dotProduct_comm, f]
    simp [r, OneMotive.per_apply, dotProduct]
  have z : r w = BC.row (S.line v) x := by rw [Spindle.row_line, prod]
  rw [z]
  constructor
  · have elig : S.Prism.Eligible := P6.PoGeo.pair_eligibleN ..
    exact (see elig (S.line v) hx).congr (Eventually.of_forall fun g =>
      (S.line_spin g x v).trans (prod _))
  · exact relative S.j Spindle.bℚ ⟨_, x, hx, rfl⟩

variable (A : AV ℚ) [A.BlochSetup]

private theorem quasi : QProj A.G.space := by
  have : IsAffineHom A.projG.space.scheme.left := A.smoothExact_G.affine
  have : Smooth A.projG.space.scheme.left := A.smoothExact_G.smooth
  exact A.qProj.of_affineHom A.projG.space

public theorem clock_entries (i j : A.MarkIdx) :
    See (A.perG i j) (fun g => row A i (ρU A g⁻¹ (column A j))) ∧
      (A.perG i j : ℂ) ∈ low := by
  have : A.G.Separated := ⟨A.G.space.model, (quasi A).separated⟩
  let G : GroupQP ℚ := ⟨A.G, inferInstance, inferInstance, inferInstance, quasi A⟩
  have : G.toGS.IsSemiAV := inferInstanceAs (A.G.IsSemiAV)
  have e : (A.basisGOver ℂ).coord i = A.G.lieDualOver ℂ (A.basisG.coord i) :=
    A.G.lieBasisBC_coord _ _ _
  rw [← row_column, row, e]
  exact entries G (pendulum A) (A.basisG.coord i) (columnZ A j)

end BSD.P5.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
