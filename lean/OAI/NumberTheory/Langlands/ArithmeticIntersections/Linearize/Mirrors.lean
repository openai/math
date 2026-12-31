module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Auxiliary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Atlas.GenericEmbedding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Law.API
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.NumberTheory.Langlands.ScoreOpposite
import OAI.NumberTheory.Langlands.ModelProperties

/-!
# The split extension as an auxiliary place
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Geometry.Langlands

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Abel D]
  [Measured D] [TensorMeasured D]

theorem mirrors_flags [LengthComplete D] (F : TFun C D)
    [∀ A : Row C, ComplementedLattice (Sb (F A.obj))]
    (h : ∀ A : Row C, len D (F A.obj) = A.dim) :
    Mirrors (F.flags h) := by
  intro A x hx
  have shift' (t : ℝ) :
      F.toFlag h A (shift 0 t) = shift 0 t := rfl
  have bdd (z) : IsScalarBound 0 (F.toFlag h A z) ↔ IsScalarBound 0 z := by
    simp only [IsScalarBound, ← shift', OrderIso.le_iff_le]
  obtain ⟨y,o,b,g⟩ := (F.toFlag h A x).exists_opposite
  obtain ⟨w, rfl⟩ := (F.toFlag h A).surjective y
  refine ⟨w, (bdd _).mp (b ((bdd _).mpr hx)), ?_, fun t => ?_⟩
  · apply (F.toFlag h A).injective
    rw [coneAdd, TFun.toFlag_dilate, TFun.toFlag_interp]
    exact o
  · have pay (a b) : gap (F.toFlag h A a) (F.toFlag h A b) = A.dim * gap a b := by
      simp [gap_eq, ← map_sup, Score2.rk_eq, F.mean_toFlag, mul_sub]
    apply mul_left_cancel₀ A.dim_ne_zero
    rw [← pay, ← pay, shift', shift', g]


open LMS

theorem Atlas.mirror [HasWireRealizations.{0}] [Split.Law] [QLinear C]
    {G : LMS C} [G.Cone] [G.Pure] [∀ A, LampOK (G A)] [∀ A, Recognized (G A)]
    {W : WireSys C} [W.Independent] (T : Atlas G W) :
    ∃ S : LMS C, S.Cone ∧ Nonempty (G.Embedding S) ∧ Mirrors S := by
  obtain ⟨V, ⟨e⟩, _, _, _⟩ := Split.Law.exists_extension W
  obtain ⟨m⟩ := (inferInstance : Nonempty V.Model)
  let T' := (T.push e).push m.cut
  have (A : Row C) : ComplementedLattice (Sb (m.wire A.obj)) := by
    change ComplementedLattice (m.wire.wireSys.pred A.obj)
    exact OrderIso.complementedLattice (α := V.pred A.obj)
      { toEquiv := Equiv.ofBijective m.cut.app ⟨m.cut.injective, fun x => m.surjective x⟩
        map_rel_iff' := m.cut.app_le_app }
  exact ⟨_, inferInstance, ⟨T'.embedding⟩, mirrors_flags _ _⟩
