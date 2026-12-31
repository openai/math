module

public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.Excess
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
import OAI.NumberTheory.Langlands.AG.Op.Kernel
import OAI.NumberTheory.Langlands.AG.QC.TensorIso
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval

/-!
# Spawning the center class

Criteria to use the kernel calculation for a blowup-like square,
with the exceptional-divisor operation a localized Euler cut.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X R C D : Space k}

lemma dual_charge [ChernAPI k] (L : QC.Line X) : c1 L.dual = -c1 L := by
  have unit : c1 (QC.Line.one X) = 0 := by
    have e : c1 ((QC.Line.one X).mul L) = c1 L := c1_iso (QC.tensorLid _)
    rw [c1_mul, add_eq_right] at e
    exact e
  rw [eq_neg_iff_add_eq_zero, ← c1_mul]
  exact (c1_iso L.evalIso).trans unit

/-- Criteria on a square. In intended usage we have a modification f,
the square cartesian with base the center i, exceptional divisor
a projective bundle and L cutting out that divisor. -/
structure RisingSquare (j : D ⟶ R) (p : D ⟶ C) (f : R ⟶ X) (i : C ⟶ X)
    (L : QC.Line R) (N : QC C) (m : ℕ) : Prop where
  proper : BProper f
  glue : OpGlueSquare j p f i
  normal : ∃ Q : Op p, Q.Strong (1-m) ∧ Q.NormalBundle (-c1 (L.pull j)) (chern N) m

variable {j : D ⟶ R} {p : D ⟶ C} {f : R ⟶ X} {i : C ⟶ X}
  {L : QC.Line R} {N : QC C} {m : ℕ}
  [CycleAPI k] [FlatAPI k] [EulerAPI k] [OpDetectAPI k]

/-- The supported lift and its exact restrictions. -/
lemma RisingSquare.spawn (rise : RisingSquare j p f i L N m)
    (sq : IsPullback j p f i) (pi : BProper i)
    (mj : IsPullback (𝟙 D) (𝟙 D) j j) (mi : IsPullback (𝟙 C) (𝟙 C) i i)
    (e : L.sheaf.Sec) (ce : Carries j e.zeroSet) (pos : 0 < m) :
    ∃ I : Op i, I.HasDegree m ∧ I.base sq.flip =
      Op.capOut (A.excess p (-c1 (L.pull j)) (chern N) m) j (eulerAt e j) ∧
      I.base mi = chern N m := by
  obtain ⟨_, strong, bundle⟩ := rise.normal
  refine bundle.kernel_excess sq rise.glue pi.rep mj mi (eulerAt_degree L.isLine e ce le_rfl)
    ?_ pos strong rise.proper (pi.base sq.flip) (fun _ d => OpDetectAPI.neg d (by decide))
  rw [eulerAt_base L.isLine e ce le_rfl, neg_neg]
  have hd : (e.pull j).zeroSet ⊆ ptMap j ⁻¹' e.zeroSet := by rw [e.zeroSet_pull]
  have := eulerAt_top (L.isLine.pull j) _ (ce.base mj) hd
  rwa [Op.post_id _ (.id _)] at this

end OAI.NumberTheory.Langlands.AG
