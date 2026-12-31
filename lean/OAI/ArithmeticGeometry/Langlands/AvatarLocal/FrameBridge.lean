module

public import OAI.ArithmeticGeometry.Langlands.Lubin.Frame
public import OAI.NumberTheory.Langlands.HTFrameAPI
public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.ArithmeticGeometry.Langlands.Lubin.Raw
import OAI.NumberTheory.Langlands.PeriodMatrix

/-!
# From Lubin frames to local realizations
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.AvatarLocal

open FRep Filter Topology LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "E" => PEmbedding p K
local notation "Rep" => FRep k (AbsGal K)

open Module Lubin
variable [PeriodRings] [PeriodRingFacts] [GeoFrameAPI]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {hp : (resChar K).val = p} {X : FRep (QpBar p) (AbsGal K)}
  {b : Basis ι (QpBar p) X}
  {A : Matrix ι ι (QpBar p)} {w : Gp p → ℤ}
  (F : Lubin.Frame hp (X.toMatrix b) A w)

include F

omit [PeriodRingFacts] [GeoFrameAPI] in
theorem crystalline : X.CrisAdmissible (pGal K p hp) :=
  X.admissible_of_matrix (BCris.rep _) b F.isUnit (fun g => F.galois g)

omit [GeoFrameAPI] in
theorem geometric (hc : X.IsContinuous) : X.LocalGeometric where
  isContinuous := hc
  dRAdmissible _ := Admissible.map_period (crystalline F)
    (IsScalarTower.toAlgHom ℚ_[p] _ _) (fun _ _ => (BdR.smul_cris _ _).symm)

theorem ht (hg : X.LocalGeometric) (a : E → ℤ)
    (ha : ∀ σ, w σ = a (target hp σ)) (τ : E) :
    X.localHT τ = Multiset.replicate X.dim (a τ) := by
  let c := pClosure K p hp
  have hc := isometry_pClosure K p hp
  obtain ⟨σ,hσ⟩ := c.exists_map_label hc τ
  have hτ : target hp σ = τ := by
    apply Subtype.ext
    ext x
    apply σ.injective
    apply c.bar.injective
    rw [hσ, target_apply, σ.apply_symm_apply]
    exact c.bar_emb _ _
  have hfr : HTFrame.IsFrame c σ (X.toMatrix b) (fun _ => w σ) (F.reduce σ) := by
    refine ⟨F.isUnit_reduce σ, ?_⟩
    filter_upwards [F.eventually_reduce σ] with g hg
    refine hg.trans ?_
    ext i j
    rw [HTFrame.diagonal, Matrix.mul_diagonal, Matrix.smul_apply, Algebra.smul_def,
        map_zpow₀, mul_comm]
  rw [(hg.htFrame c hc τ σ hσ b).2 _ _ hfr, ha, hτ]
  rw [Multiset.map_const', dim, Module.finrank_eq_card_basis b]
  rfl

end OAI.ArithmeticGeometry.Langlands.AvatarLocal

namespace OAI.ArithmeticGeometry.Langlands.AvatarLocal

open FRep Module

/-- Bridge to WD crystalline matrix criterion. -/
class MatrixCriterion [PeriodRings] [LocalWDData] : Prop where
  of_frame
      {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime] {hp : (resChar K).val = p}
      {ι : Type} [Fintype ι] [DecidableEq ι]
      {X : FRep (QpBar p) (AbsGal K)}
      {b : Basis ι (QpBar p) X}
      {A : Matrix ι ι (QpBar p)} {w : Gp p → ℤ}
      (F : Lubin.Frame hp (X.toMatrix b) A w) (hg : X.LocalGeometric) :
    X.localWD.N = 0 ∧
      ∃ c : Basis ι (QpBar p) X.localWD.r, ∀ v, (LocalWeil.degree K v).toAdd = 1 →
        X.localWD.r.toMatrix c (v⁻¹) = A

end OAI.ArithmeticGeometry.Langlands.AvatarLocal
