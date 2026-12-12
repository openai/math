module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitLimitSocle
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tensor
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight

/-!
# Hodge width at the collision limit
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
variable {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)}

variable {b : NearbyMark B}

open _root_.Topology NormedSpace
open scoped Real Matrix.Norms.Elementwise

local notation "θ" => (2 * π * Complex.I : ℂ)
local notation "σ" => (algebraMap ℚ ℂ)

open Groups
variable [Tangent.Current]

abbrev bank {V : PeriodVariation B n} (c : BoundaryVariation b V) (y) (p) :=
  hem c ⊔ (c.fiber y).F p

-- cf G.Kites.Shimmy.play_act
lemma strict {V : PeriodVariation B n} (c : BoundaryVariation b V) (y) (p) :
    ((c.fiber y).F (p+1)).map c.nc.mulVecLin = hem c ⊓ (c.fiber y).F p := by
  let M := c.fiber y
  let M' : MHS n := ⟨_,_,fun _ => M.defined_W _, M.opposed.shift 1 1⟩
  have h : M.IsHom M' c.nc := by
    refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨c.N,rfl⟩,?_,?_⟩
    · intro m
      change ((c.fiber y).W m).map _ ≤ (c.fiber y).W (m-2)
      rw [c.W,c.W,show m-2-V.w=m-V.w-2 by omega]
      rintro _ ⟨x,hx,rfl⟩
      exact OAI.NumberTheory.Transcendence.MumfordTate.Spec.mw_lower hx
    · rintro i _ ⟨x,hx,rfl⟩
      exact c.lowers y i x hx
  change (M.F _).map _ = _
  rw [h.strictF]
  change _ ⊓ M.F (p+1-1) = _
  rw [add_sub_cancel_right]

lemma hem_res {V : PeriodVariation B n} (c : BoundaryVariation b V) (y) :
    glSub (c.P y) (LinearMap.range (V.res (B.D.loc y)).mulVecLin) = hem c := by
  let a := Units.mk0 _ Complex.two_pi_I_ne_zero
  apply msq_glSub_range (a := a⁻¹ • c.P y)
  change c.nc * (θ⁻¹ • (c.P y).val) = _
  rw [Matrix.mul_smul,BoundaryVariation.nc, ← c.residue,inv_smul_smul₀ Complex.two_pi_I_ne_zero]

lemma push_F {V : PeriodVariation B n} (c : BoundaryVariation b V) (y) (p) :
    (c.fiber y).F p = glSub (c.P y) (V.Fd (B.base.pt (B.D.loc y)) p) := by
  rw [c.F]; rfl

lemma ConvolvedVariation.wide (f : ConvolvedVariation D T W) (c : BoundaryVariation b W) (y)
    {h} (hh : ∀ x, T.High x h) :
    ¬ fold c ≤ bank c y (h+1) := by
  obtain ⟨high,wide⟩ := (f.boundary (B.D.loc y)).width h (hh _)
  have th : (c.fiber y).F h = ⊤ := by rw [push_F, high, map_top]
  have full : ((c.fiber y).F (h+1)) ⊔ LinearMap.ker c.nc.mulVecLin = ⊤ := by
    rw [← Submodule.comap_map_eq,strict,th,inf_top_eq,hem]
    exact top_unique (fun x _ => ⟨x,rfl⟩)
  intro l
  have k : bank c y (h+1) = ⊤ :=
    top_unique (full.ge.trans (sup_le le_sup_right (le_sup_left.trans l)))
  rw [bank, ← hem_res c y, push_F, ← map_sup, sup_comm] at k
  exact wide ((glSub _).injective (k.trans (map_top _).symm))
