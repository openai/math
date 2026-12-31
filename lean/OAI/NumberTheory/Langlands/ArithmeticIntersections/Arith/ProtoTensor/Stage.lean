module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor.Bundle
public import OAI.NumberTheory.Langlands.ProtoResolution
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.AF.Resolves.Extend
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import Mathlib.Tactic.LinearCombination

/-!
# Constructing the arithmetic category

Paper 1, Prop. `amb:envelope`. We assume in this file that generic fiber, tensor
and weight have been extended to exact completion. We prove the torsion, degree
and flatness properties, in particular that bundles are exactly the image of
segments up to isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor

open scoped Ac

attribute [local instance] bundleTensor

variable {g : Gen}

/-- Underlying resolution data. -/
structure Stage (P : ProtoTensor g) where
  C : Ac.{0}
  [abel : Abel C]
  [qlinear : QLinear C]
  [tensor : Tensor C]
  [rightExact : TensorRightExact C]
  i : TFun P.env.B C
  res : P.env.Resolution i.toAF
  η : TFun C g.G
  exact : η.Exact
  comp : TI (i.seq η) P.fiberT
  w : C → ℝ
  add : ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃p : Mor Y Z⦄, ShortExactA f p → w Y = w X + w Z
  w_i : ∀ x, w (i x) = P.env.weight x

namespace Stage

open CategoryTheory.Langlands

attribute [instance] abel qlinear tensor rightExact

variable {P : ProtoTensor g} (S : P.Stage)

/-- Generic fiber identification. -/
@[instance_reducible]
def genIso (x : P.env.B) : IsoA (S.η (S.i x)) (P.env.gen x) :=
  S.comp.app x

theorem natural {x y : P.env.B} (f : Mor x y) :
    S.η.map (S.i.map f) ≫ₐ (S.genIso y).hom =
      (S.genIso x).hom ≫ₐ P.env.gen.map f :=
  S.comp.natural f

theorem natural_inv {x y : P.env.B} (f : Mor x y) :
    P.env.gen.map f ≫ₐ (S.genIso y).inv =
      (S.genIso x).inv ≫ₐ S.η.map (S.i.map f) :=
  S.comp.toAI.symm.natural f

theorem detect_i (x : P.env.B) : DetectInto S.η.toAF (S.i x) := by
  intro Y f hf
  obtain ⟨y, p, hp⟩ := S.res.resolves.cover Y
  apply hp.cancel.mp
  obtain ⟨k, hk⟩ := S.res.resolves.full (p ≫ₐ f)
  have hz : k = 0 := by
    apply P.env.ext
    apply (S.genIso y).hom_epic.cancel.mp
    rw [← S.natural, hk, AF.map_seq, hf]
    simp
  simp [← hk, hz]

/-- Every object has a bundle quotient with torsion kernel. -/
theorem quotient (A : S.C) :
    ∃ (z : P.env.B) (q : Mor A (S.i z)), q.Epic ∧ (S.η.map q).Monic := by
  obtain ⟨y, p, hp⟩ := S.res.resolves.cover A
  obtain ⟨x, f, hf⟩ := S.res.resolves.present hp
  obtain ⟨z, k, hk, he⟩ := ProtoAdd.Saturated.cokernel S.res.saturated f
  have hη : ExactA (S.η.map (S.i.map f)) (S.η.map (S.i.map k)) :=
    he.of_iso (S.genIso _).symm (S.genIso _).symm (S.genIso _).symm
      (S.natural_inv _) (S.natural_inv _)
  have hz : S.i.map f ≫ₐ S.i.map k = 0 :=
    S.detect_i z (by rw [AF.map_seq, hη.seq_eq_zero])
  let q := hf.exact.desc hp (S.i.map k) hz
  have hq : p ≫ₐ q = S.i.map k := by simp [q]
  have ek := (S.res.epic _).mpr hk
  rw [← hq] at ek hη
  have ef := S.exact hf
  refine ⟨z, q, ek.of_seq, ?_⟩
  rw [AF.map_seq] at hη
  rw [Mor.monic_iff_ker, ← ef.epic.pull_injective.eq_iff,
    ← Mor.ker_seq, Mor.pull_bot, ← hη.range, ef.exact.range]

theorem tors_max (A : S.C) :
    ∃ U : Sb A, IsZeroA (S.η U.obj) ∧ ∀ V : Sb A, IsZeroA (S.η V.obj) → V ≤ U := by
  obtain ⟨z, q, _, hm⟩ := S.quotient A
  refine ⟨q.ker, ?_, fun V hv => ?_⟩
  · have h := (S.exact.map_exact q.exact_ker).monic_iff.mp hm
    exact (S.exact.map_monic q.ker.incl_monic).cancel.mp (by rw [h]; simp)
  · rw [← V.range_incl, Mor.range_le_ker_iff]
    exact S.detect_i _ (hv.eq_from _)

theorem detect_iff (A : S.C) :
    DetectInto S.η.toAF A ↔ ∃ x, Nonempty (IsoA A (S.i x)) := by
  constructor
  · intro h
    obtain ⟨z, q, hq, hm⟩ := S.quotient A
    have m := q.exact_ker.monic_iff.mpr
      (h ((S.exact.map_exact q.exact_ker).monic_iff.mp hm))
    exact ⟨z, ⟨(m.isIso hq).iso⟩⟩
  · rintro ⟨x, ⟨e⟩⟩ Y f hf
    apply e.hom_monic.cancel.mp
    rw [Mor.zero_seq]
    apply S.detect_i
    rw [AF.map_seq, hf, Mor.zero_seq]

theorem w_zero : S.w 0 = 0 := by
  simpa using (S.add (isoshort (IsoA.refl 0))).symm

theorem w_iso {A B : S.C} (e : IsoA A B) : S.w A = S.w B := by
  simpa only [S.w_zero, add_zero] using (S.add (isoshort e)).symm

theorem w_pos (A : S.C) (g0 : IsZeroA (S.η A)) (h : ¬ IsZeroA A) : 0 < S.w A := by
  obtain ⟨y, p, hp⟩ := S.res.resolves.cover A
  obtain ⟨x, f, hf⟩ := S.res.resolves.present hp
  have hη := S.exact hf
  have he : (P.env.gen.map f).IsIso :=
    (S.res.monic.mp hf.monic).isIso
      ((hη.exact.epic_iff.mpr (g0.eq_to _)).of_iso _ _ (S.natural f))
  by_contra! hc
  have u : f.IsIso := P.env.isIso_of_le _ he (by
    rw [← S.w_i, ← S.w_i, S.add hf]
    exact add_le_of_nonpos_right hc)
  have hz := hf.exact.epic_iff.mp (S.i.map_isIso u).epic
  exact h (hp.cancel.mp (by simp [hz]))

/-- Tensoring with any bundle preserves monomorphisms in the resolution, hence is exact. -/
theorem exact_left (A : S.C) (h : DetectInto S.η.toAF A) :
    (tLeft A).Exact := by
  obtain ⟨x, ⟨e⟩⟩ := (S.detect_iff _).mp h
  apply S.res.resolves.exact_of_mono (tLeft_rightExact A)
  intro y z f m
  have n : (S.i.map (x ◁ₐ f)).Monic :=
    S.res.monic.mpr ((tLeft_exact _).map_monic (S.res.monic.mp m))
  let d (u : P.env.B) : IsoA (A ⊗ₒ S.i u) (S.i (x ⊗ₒ u)) :=
    (e.tensor (IsoA.refl _)).trans (S.i.mul x u)
  have nat : (A ◁ₐ S.i.map f) ≫ₐ (d z).hom =
      (d y).hom ≫ₐ S.i.map (x ◁ₐ f) := by
    change _ ≫ₐ e.hom ▷ₐ _ ≫ₐ _ = (e.hom ▷ₐ _ ≫ₐ _) ≫ₐ _
    rw [Mor.seq_assoc, ← S.i.mul_nat_left, ← Mor.seq_assoc, wl_seq_wr,
      ← Mor.seq_assoc, wr_seq_wl]
  have m' := (d y).hom_monic.seq n
  rw [← nat] at m'
  exact m'.of_seq

theorem w_tensor_i (A : S.C) (h : DetectInto S.η.toAF A) (y : P.env.B) :
    S.w (A ⊗ₒ S.i y) = g.rank (S.η A) * S.w (S.i y) + S.w A * g.rank (S.η (S.i y)) := by
  obtain ⟨x, ⟨e⟩⟩ := (S.detect_iff _).mp h
  rw [S.w_iso ((e.tensor (IsoA.refl _)).trans (S.i.mul x y)),
    g.rank_iso ((S.η.iso e).trans (S.genIso x)), g.rank_iso (S.genIso y),
    S.w_iso e, S.w_i, S.w_i, S.w_i, P.weight_tensor]

theorem w_tensor (A B : S.C) (h : DetectInto S.η.toAF A) :
    S.w (A ⊗ₒ B) = g.rank (S.η A) * S.w B + S.w A * g.rank (S.η B) := by
  obtain ⟨y, p, hp⟩ := S.res.resolves.cover B
  obtain ⟨x, f, hf⟩ := S.res.resolves.present hp
  have hd : S.w (A ⊗ₒ S.i y) = S.w (A ⊗ₒ S.i x) + S.w (A ⊗ₒ B) :=
    S.add (S.exact_left _ h hf)
  rw [S.w_tensor_i _ h, S.w_tensor_i _ h, S.add hf, g.rank_exact (S.exact hf)] at hd
  linear_combination -hd

/-- The arithmetic category on exact completion. -/
@[instance_reducible]
def over : g.Over where
  C := S.C
  ηT := S.η
  exact := S.exact
  rightExact_left := tLeft_rightExact
  deg := S.w
  deg_exact := S.add
  tors_max' := S.tors_max
  cover' A := by
    obtain ⟨x, p, hp⟩ := S.res.resolves.cover A
    exact ⟨_, p, S.detect_i x, hp⟩
  unit_bundle' := (S.detect_iff _).mpr ⟨_, ⟨S.i.unit⟩⟩
  deg_pos' := S.w_pos
  exact_left' := S.exact_left
  bundle_tensor' A B h k := by
    obtain ⟨x, ⟨e⟩⟩ := (S.detect_iff _).mp h
    obtain ⟨y, ⟨f⟩⟩ := (S.detect_iff _).mp k
    exact (S.detect_iff _).mpr ⟨_, ⟨(e.tensor f).trans (S.i.mul x y)⟩⟩
  deg_tensor' := S.w_tensor

end Stage
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor
