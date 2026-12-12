module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.HodgeSteps
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Shifts on the extension

Complexified Betti shifts. Block form over the fibers.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

section
variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n] (X : ArithmeticSystem 2 H n)
variable {u v w : H.Mark}

def stepMat (e : H.loc u = H.loc v) : Matrix n n ℂ :=
  ((X.shift u v e).val.map (algebraMap ℚ ℂ))

lemma step_rfl (u : H.Mark) :
    stepMat X (u := u) rfl = 1 := by
  rw [stepMat, ArithmeticSystem.shift_rfl, Units.val_one]; exact (algebraMap ℚ ℂ).mapMatrix.map_one

lemma step_trans (e : H.loc u = H.loc v) (d : H.loc v = H.loc w) :
    stepMat X (e.trans d) = stepMat X d * stepMat X e := by
  rw [stepMat, X.shift_trans u v w e d, Units.val_mul]
  exact (algebraMap ℚ ℂ).mapMatrix.map_mul ..

lemma step_const {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (s t : C(T,H.Mark)) (e : ∀ x, H.loc (s x) = H.loc (t x)) (x y) :
    stepMat X (e x) = stepMat X (e y) := by
  rw [stepMat,X.shift_eq s t e x y]; rfl
end

section
variable {m n : Type}

def topV : (m ⊕ n → ℂ) →ₗ[ℂ] (m → ℂ) where
  toFun v := v ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def baseV : (m ⊕ n → ℂ) →ₗ[ℂ] (n → ℂ) where
  toFun v := v ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def riseV : (m → ℂ) →ₗ[ℂ] (m ⊕ n → ℂ) where
  toFun v := Sum.elim v 0
  map_add' _ _ := by funext i; cases i; rfl; symm; exact add_zero _
  map_smul' _ _ := by funext i; cases i; rfl; symm; exact mul_zero _

lemma extV {x y : m ⊕ n → ℂ} (a : topV x = topV y) (b : baseV x = baseV y) :
    x = y := funext (Sum.rec (congrFun a) (congrFun b))

lemma rise_top (v : m → ℂ) : topV (riseV (n := n) v) = v := rfl
lemma rise_base (v : m → ℂ) : baseV (riseV (n := n) v) = 0 := rfl

lemma rise_of {v : m ⊕ n → ℂ} (e : baseV v = 0) :
    riseV (topV v) = v := extV rfl e.symm
end

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

/-- Interior marked fiber. -/
abbrev lens (b : B.U.Mark) := h.choice.view h.geom b

variable {b c : B.U.Mark}

lemma same {u : M.Fiber b} {v : M.Fiber c} (e : B.U.loc b = B.U.loc c)
    (z : (h.lens b).z u = (h.lens c).z v) :
    G.U.loc u = G.U.loc v :=
  G.open.ext_pt (by rw [h.choice.loc_base u.prop, h.choice.loc_base v.prop,e]) z

lemma same_z {u : M.Fiber b} {v : M.Fiber c} (e : G.U.loc u = G.U.loc v) :
    (h.lens b).z u = (h.lens c).z v :=
  congrArg (fun p => p G.open.z) e

variable {u : M.Fiber b} {v : M.Fiber c}

lemma same_base (e : G.U.loc u = G.U.loc v) : B.U.loc b = B.U.loc c := by
  rw [← h.choice.loc_base u.prop, ← h.choice.loc_base v.prop, e]

lemma same_see (e : G.U.loc u = G.U.loc v) :
    G.H.loc ((h.lens b).see u) = G.H.loc ((h.lens c).see v) := by
  change G.H.loc (M.lift.lift u) = G.H.loc (M.lift.lift v)
  rw [Pass.loc_lift,Pass.loc_lift,e]

lemma step_block (e : G.U.loc u = G.U.loc v) :
    ∃ A, stepMat L.L e = fromBlocks (stepMat L.V.toArithmeticSystem (h.same_see e)) A 0
      (stepMat L.X (h.same_base e)) := by
  obtain ⟨u,hu⟩ := u; obtain ⟨v,hv⟩ := v
  change _ = b at hu; change _ = c at hv
  subst b c
  obtain ⟨A,p⟩ := h.block _ _ e
  refine ⟨A.map (algebraMap ℚ ℂ), ?_⟩
  rw [stepMat, p]
  ext (_|_) (_|_)
  · rfl
  · rfl
  · exact map_zero (algebraMap ℚ ℂ)
  · rfl

lemma step_base (e : G.U.loc u = G.U.loc v) (x) :
    baseV (stepMat L.L e *ᵥ x) = stepMat L.X (h.same_base e) *ᵥ baseV x := by
  obtain ⟨_,k⟩ := h.step_block e
  rw [k, fromBlocks_mulVec, zero_mulVec,zero_add]; rfl

lemma step_rise (e : G.U.loc u = G.U.loc v) (x) :
    stepMat L.L e *ᵥ riseV x = riseV (stepMat L.V.toArithmeticSystem (h.same_see e) *ᵥ x) := by
  obtain ⟨_,k⟩ := h.step_block e
  rw [k,fromBlocks_mulVec,show (riseV x ∘ Sum.inr) = (0 : G.Index n → ℂ) from rfl,
    mulVec_zero, mulVec_zero, zero_mulVec,add_zero, add_zero]; rfl

lemma step_bell (e : G.U.loc u = G.U.loc v) (x) :
    stepMat L.L e *ᵥ riseV (L.bell (h.lens b) u x) =
      riseV (L.bell (h.lens c) v x) := by
  rw [h.step_rise,bell_eq,bell_eq,h.same_z e,mulVec_mulVec]
  congr 2
  exact congrArg Units.val (h.split_sound.P_eq _ _ (h.same_see e)).symm

lemma step_note (e : G.U.loc u = G.U.loc v) (x) :
    stepMat L.L e *ᵥ riseV (L.note (h.lens b) u x) =
      riseV (L.note (h.lens c) v x) := by
  rw [note_eq,note_eq,map_smul,map_smul,mulVec_smul,h.step_bell,h.same_z e,
    show G.eval (place B b) = G.eval (place B c) from
      congrArg (fun p => G.eval (B.loc.pt p)) (h.same_base e)]
