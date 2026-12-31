module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Pose
public import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Statements for the return and decision corollaries of P5 bridge

We also define some objects for stating comparison results.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open _root_.MeasureTheory Set

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W} {X : W}
variable {K : Type}
variable {Ω : Type}

/-! ## Decisions -/

section

variable [MeasurableSpace K] [MeasurableSpace Ω] {ι : Type} [Fintype ι]

/-- Expected maximum of the conditional prizes. -/
def prize (m : Measure Ω) (g : Ω → K) (T : ι → Ω → ℝ) : ℝ :=
  ∫ ω, ⨆ i, m[T i|MeasurableSpace.comap g inferInstance] ω ∂m

namespace Joint

variable [TopologicalSpace Ω] (J : Joint H L Ω)

/-- Overlap fraction under the pin on y. -/
def chance (y : L.pred X) (x : H.pred X) (ω : Ω) : ℝ :=
  rk ((J.left ω) x ⊓ (J.right ω) y) / rk y

/-- Values achievable with high choices and a low pin. -/
def values (m : Measure Ω) (T : ι → Ω → ℝ) : Set ℝ :=
  {v | ∃ (X : W) (y : L.pred X) (x : ι → H.pred X), 0 < rk y ∧
    Finset.univ.SupIndep x ∧ v = ∫ ω, ∑ r, J.chance y (x r) ω * T r ω ∂m}

/-- Conclusion of bridge:decision. -/
def Decision (g : Ω → K) (m : Measure Ω) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] [Nonempty ι] (T : ι → Ω → ℝ),
    (∀ i, Integrable (T i) m) → (∀ i, 0 ≤ᵐ[m] T i) →
    IsLUB (J.values m T) (prize m g T)

end Joint
end

/-! ## Returns -/

variable [TopologicalSpace Ω]

namespace Joint

open MeasureTheory.Langlands

variable (J : Joint H L Ω)

/-- Distance between two cuts seen in a point. -/
def delta (x : H.pred X) (y : L.pred X) (ω : Ω) : ℝ :=
  dist ((J.left ω) x) ((J.right ω) y)

variable [Group K]

/-- High claims a return via M. Conclusion of bridge:return (state also after swapping). -/
structure Returns [MeasurableSpace Ω] (i : M.Emb H) (j : M.Emb L)
    (a : M.RightAct K) (g : Ω → K) (m : Measure Ω) : Prop where
  factor {X : W} (ω : Ω) (x : H.pred X) (y : L.pred X) :
    J.left ω x ≤ J.right ω y →
    ∃ z : M.pred X, x ≤ i z ∧ j (a.act (g ω)⁻¹ z) ≤ y
  nearest {X : W} (x : H.pred X) :
    ∃ z : M.pred X, IsLeast (range fun z => dist x (i z)) (dist x (i z)) ∧
      ∀ ω, IsLeast (range fun y => J.delta x y ω) (dist x (i z))
  support {X : W} (x : H.pred X) (y : L.pred X) :
    0 ∈ (mapOrZero (J.delta x y) m).support ↔
      ∃ z : M.pred X, x = i z ∧ ∃ k, y = j (a.act k z)

end Joint

/-! ## Duality -/

variable (J : Joint H L Ω)

theorem Joint.overlap_op (x : H.pred X) (y : L.pred X) (ω : Ω) :
    rk ((J.left ω).op (H.toOp _ x) ⊓ (J.right ω).op (L.toOp _ y)) =
      H.mass X - rk x - rk y + rk (J.left ω x ⊓ J.right ω y) := by
  have h := rk_sup_add_rk_inf (J.left ω x) (J.right ω y)
  rw [WireSys.Emb.rk_app, WireSys.Emb.rk_app] at h
  rw [WireSys.Emb.op_apply, WireSys.Emb.op_apply, ← WireSys.toOp_sup, WireSys.rk_toOp,
    ← (J.left ω).mass_eq]
  linarith

/-- The same sample space with orientations reversed. -/
def Joint.op : Joint H.op L.op Ω where
  world ω := (J.world ω).op
  complete _ := inferInstance
  independent _ := inferInstance
  left ω := (J.left ω).op
  right ω := (J.right ω).op
  overlap {X} x y := by
    obtain ⟨x, rfl⟩ := (H.toOp X.unop).surjective x
    obtain ⟨y, rfl⟩ := (L.toOp X.unop).surjective y
    exact (continuous_const.add (J.overlap x y)).congr fun ω => (J.overlap_op x y ω).symm

variable [Group K]

def opAct (a : M.RightAct K) : M.op.RightAct K where
  act k := (a.act k).op
  act_one := by rw [a.act_one]; rfl
  act_mul g h := by rw [a.act_mul]; rfl

/-! ## Motion -/

variable [M.Complete] [H.Complete]

/-- High image in the indicated motion. -/
def seen (i : M.Emb H) (a : M.RightAct K) (k : K) (G : Score (M.pred X)) : Score (H.pred X) :=
  ((i.comp (a.act k)).rankHom X).mapScore G

end OAI.ArithmeticGeometry.Langlands.Viaduct
