module

public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.RealCoeff

public import OAI.NumberTheory.Langlands.AG.BivReal
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.WeakCone

/-!
# Real Chow measurements
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  {X Y : Space k}

namespace RA

open Classical in
def read (μ : CH X →ₗ[ℚ] ℚ) (z : CH X) : RA X →ₗ[ℝ] ℝ :=
  if _h : Good X then
    LinearMap.liftBaseChange ℝ ((Algebra.linearMap ℚ ℝ) ∘ₗ μ ∘ₗ
      ((A.cap (𝟙 X)).toLinearMap.flip z))
  else 0

def measure : CH X → RA X →ₗ[ℝ] ℝ := read (chDeg X)

def area [Good (pt k)] (θ : Op (toPt X)) : RA X →ₗ[ℝ] ℝ :=
  measure (θ.eval (ptClass k))

variable [Good X] [Good Y] (μ : CH X →ₗ[ℚ] ℚ) (z : CH X) {f : Y ⟶ X}

lemma read_of (x : A X) : read μ z (of x) = (μ (x.eval z) : ℝ) := by
  open Classical in
    rw [read, dite_eq_left (inferInstance : Good X)]
  simp [of, A.cap_id]

lemma read_one : read μ z 1 = (μ z : ℝ) := by
  rw [← map_one (of (X := X)), read_of, ← A.cap_id]
  simp

lemma read_mul (x : A X) (y : RA X) :
    read μ z (of x * y) = read μ (x.eval z) y := by
  induction y using induction with
  | of' t =>
    rw [mul_comm, ← map_mul, read_of, read_of, ← A.cap_id, map_mul]; rfl
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add]
  | smul _ _ i => rw [mul_smul_comm,map_smul,i,map_smul]

lemma read_pull (ν : CH Y →ₗ[ℚ] ℚ) (α : Op f)
    (h : ∀ z, ν (α.eval z) = μ z) (x : RA X) :
    read ν (α.eval z) (pull f x) = read μ z x := by
  induction x using induction with
  | of' x =>
    rw [pull_of, read_of, read_of, ← h]
    rw [← A.cap_id, A.cap_pull, Category.id_comp]
    exact congrArg _ (congrArg ν (α.exchange x (.id_horiz _) z).symm)
  | add _ _ i j => rw [map_add,map_add,i,j,map_add]
  | smul _ _ i => rw [map_smul,map_smul,i,map_smul]

lemma read_integral (hf : BProper f) (α : Op f)
    (ν : CH Y →ₗ[ℚ] ℚ) (h : ∀ z, μ (push f z) = ν z) (y : RA Y) :
    read μ z (integral α y) = read ν (α.eval z) y := by
  induction y using induction with
  | of' y =>
    rw [integral_of, read_of, read_of, ← A.cap_id,
      α.cap_integral hf (.id_horiz _), h]
    rfl
  | add _ _ i j => rw [map_add,map_add,i,j,map_add]
  | smul _ _ i => rw [map_smul,map_smul,i,map_smul]

variable [Good (pt k)]

lemma measure_integral (hf : BProper f) (hx : BProper (toPt X))
    (α : Op f) (y : RA Y) :
    measure z (integral α y) = measure (α.eval z) y := by
  apply read_integral _ _ hf
  intro w
  change ptDeg k (push _ _) = ptDeg k (push _ _)
  rw [← push_comp hf hx]
  congr 3

lemma area_integral (hf : BProper f) (hx : BProper (toPt X))
    (θ : Op (toPt X)) (α : Op f) (y : RA Y) :
    area θ (integral α y) =
      area (θ.thenAs α (show f ≫ toPt X = toPt Y from Subsingleton.elim ..)) y := by
  rw [area, measure_integral _ hf hx, area, Op.thenAs_eval _ _ _ hf.rep]

end RA

namespace GD
variable [Orientation k] [ChernAPI k]

def pigment (G : GD X) : EPic G →+ RA X :=
  AddMonoidHom.mk' (EPic.lift (fun L => RA.of (c1 L.val)) (fun L M e => by
    rw [show c1 L.val = c1 M.val from c1_iso ((EQC.forget G).mapIso e)]))
    (by
      intro x y
      induction x with | cls L =>
      induction y with | cls M =>
      rw [← ELine.cls_mul, EPic.lift_cls, EPic.lift_cls, EPic.lift_cls, ← map_add, ← c1_mul]
      rfl)

/-- Underlying real first Chern class. -/
def stain (G : GD X) : G.lineR →ₗ[ℝ] RA X := RealCoeff.lift G.pigment

variable {G : GD X} {H : GD Y} {f : Y ⟶ X}

lemma stain_cls (L : ELine G) :
    G.stain (RealCoeff.of L.cls) = RA.of (c1 L.val) := by
  rw [stain, RealCoeff.lift_of]
  rfl

lemma stain_pull (F : H.Map G f) (x : G.lineR) :
    H.stain (linePull F x) = RA.pull f (G.stain x) := by
  induction x using RealCoeff.inductionOn with
  | of' x =>
    induction x with | cls L =>
    rw [show linePull F (RealCoeff.of L.cls) = RealCoeff.of (L.pull F).cls from
      linePull_tmul F 1 _, stain_cls, stain_cls, RA.pull_of, ← c1_pull]
    rfl
  | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]
  | smul _ _ i => rw [map_smul,map_smul,i,map_smul,map_smul]

end OAI.NumberTheory.Langlands.AG.GD
