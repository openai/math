module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Reversal of cuts: cylinders and metric properties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable {P Q : R.G}

theorem cut_left (X : Sb P) :
    r.cut ((Sb.pair P Q).left X) =
      (r.mul P Q).hom.push ((Sb.pair (r.g P) (r.g Q)).left (r.cut X)) := by
  rw [Sb.pair_left, Sb.pair_left, ← X.ker_proj,
    (tRight_exact Q).sub_ker, cut_ker, cut_ker,
    (tRight_exact (r.g Q)).sub_range, ← Mor.range_seq]
  have e := r.mon.mul_nat X.proj (aid Q)
  rw [Contra.map_aid] at e
  change (r.g.map (X.proj ▷ₐ Q)).range =
    ((r.g.map X.proj) ▷ₐ (r.g Q) ≫ₐ (r.mon.mul P Q).hom).range
  rw [e, (r.mon.mul _ _).hom_epic.range_seq]

theorem cut_right (Y : Sb Q) :
    r.cut ((Sb.pair P Q).right Y) =
      (r.mul P Q).hom.push ((Sb.pair (r.g P) (r.g Q)).right (r.cut Y)) := by
  rw [Sb.pair_right, Sb.pair_right, ← Y.ker_proj,
    (tLeft_exact P).sub_ker, cut_ker, cut_ker,
    (tLeft_exact (r.g P)).sub_range, ← Mor.range_seq]
  have e := r.mon.mul_nat (aid P) Y.proj
  rw [Contra.map_aid] at e
  change (r.g.map (P ◁ₐ Y.proj)).range =
    (r.g P ◁ₐ r.g.map Y.proj ≫ₐ (r.mon.mul P Q).hom).range
  rw [e, (r.mon.mul _ _).hom_epic.range_seq]

theorem rk_cut (X : Sb P) :
    Ranked.rk (r.cut X) = Ranked.rk (⊤ : Sb P) - Ranked.rk X := by
  rw [Sb.rk_top]
  exact r.rank_cut X

theorem gap_cut (X Y : Sb P) : gap (r.cut X) (r.cut Y) = gap Y X := by
  rw [gap_eq, ← cut_inf, rk_cut, rk_cut, gap, inf_comm]
  abel

theorem isometry_cut : Isometry (r.cut (P := P)) :=
  Isometry.of_dist_eq fun X Y => by
    change gap _ _ + gap _ _ = gap _ _ + gap _ _
    rw [gap_cut, gap_cut, add_comm]

def cutIsom (P : R.G) : Sb P ≃ᵢ Sb (r.g P) :=
  ⟨(r.cutEquiv P).toEquiv, r.isometry_cut⟩

theorem visible_cut (A : R.Bundle) (X : A.Cut) :
    (r.bundle A).Visible (r.cut X) ↔ A.Visible X := by
  let e : A.Cut ≃ₜ (r.bundle A).Cut := (r.cutIsom A.gen).toHomeomorph
  let M := {Y | (r.bundle A).Rational Y}
  have h : e ⁻¹' M = {Z | A.Rational Z} := Set.ext (r.rational_cut A)
  change X ∈ e ⁻¹' closure M ↔ X ∈ closure {Z | A.Rational Z}
  rw [e.preimage_closure, h]

include r

theorem isDense [IsDense R] : IsDense S where
  dense A X := (r.symm.visible_cut A X).mp ((r.symm.bundle A).visible_of_dense _)

theorem lengthComplete [LengthComplete R.G] : LengthComplete S.G :=
  lengthComplete_iff.mpr fun P => (r.symm.cutIsom P).completeSpace

theorem coherent [Coherent R] : Coherent S where
  toLengthComplete := r.lengthComplete
  bounded A := by
    obtain ⟨c, h⟩ := Coherent.bounded (r.symm.bundle A)
    refine ⟨c + A.deg, fun X => ?_⟩
    rw [EReal.coe_add, ← EReal.sub_le_iff_le_add (by simp) (by simp),
      ← r.symm.d_cut]
    exact h _
  usc A := upperSemicontinuous_iff_isClosed_preimage.mpr fun a => by
    have h := (Coherent.usc (r.symm.bundle A)).comp
      (r.symm.isometry_cut (P := A.gen)).continuous
    have e : A.d ⁻¹' Set.Ici a =
        ((r.symm.bundle A).d ∘ r.symm.cut) ⁻¹' Set.Ici (a - ↑A.deg) := by
      refine Set.ext fun X => ?_
      change a ≤ A.d X ↔ _ ≤ (r.symm.bundle A).d (r.symm.cut X)
      rw [d_cut, EReal.sub_le_iff_le_add (by simp) (by simp), EReal.sub_add_cancel]
    exact e.symm ▸ h.isClosed_preimage _

omit r in
private theorem generated_sub_quot (A : R.Bundle) {p : Mor A.gen Q} {i : Mor P Q}
    (hp : p.Epic) (hi : i.Monic) : Generated P := by
  let X := p.pull i.range
  have e : (X.incl ≫ₐ p).range = i.range := by
    rw [Mor.range_seq, X.range_incl]
    exact hp.push_pull _
  obtain ⟨q, h⟩ := hi.exists_lift _ e.le
  refine ⟨A, X, q, ?_⟩
  rw [← h, Mor.range_seq] at e
  rw [Mor.epic_iff_range]
  exact hi.push_injective (by rw [e, Mor.push_top])

theorem trimmed [Trimmed R] : Trimmed S where
  generated Z := by
    obtain ⟨A, X, p, hp⟩ := Trimmed.generated (r.symm.g Z)
    have h : (r.g.map X.incl).Epic := r.anti.epic_iff.mpr X.incl_monic
    have hi : (r.g.map p).Monic := r.anti.monic_iff.mpr hp
    exact generated_sub_quot (r.bundle A) h ((r.symm.bounce Z).hom_monic.seq hi)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
