module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope

/-!
# Slices of arithmetic

For restricting e.g. to rationally based bundles. If all subobjects are
retained then we have strength, and fullness is inherited.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

structure Map.Slice (m : Map R S) : Prop where
  subC : ∀ X, Function.Surjective (m.c.sub (X := X))
  subG : ∀ P, Function.Surjective (m.g.sub (X := P))

theorem AddMap.fiber_sub_eq (m : AddMap R S) (A : R.Bundle) (U : Sb A.obj) :
    (m.bundle A).fiber (m.c.sub U) = m.g.sub (A.fiber U) := by
  rw [show m.c.sub U = _ from (rfl : _ = (m.c.map U.incl).range),
    ← Bundle.mapIn_range, m.bundle_mapIn, (IsoA.hom_epic _).range_seq,
    ← m.exactG.sub_range, Bundle.mapIn_range, Sb.range_incl]

namespace Map

variable (m : Map R S)

theorem rk_subG {P : R.G} (X : Sb P) : rk (m.g.sub X) = rk X :=
  ((len S.G).rk_monic (m.exactG.map_monic X.incl_monic)).trans (m.rank_eq _)

theorem deg_subC {X : R.C} (U : Sb X) : S.deg (m.c.sub U).obj = R.deg U.obj :=
  (S.deg_range_of_monic (m.exactC.map_monic U.incl_monic)).trans (m.deg_eq _)

theorem isometry_subG (P : R.G) : Isometry (m.g.sub (X := P)) := by
  refine Isometry.of_dist_eq (fun X Y => ?_)
  rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq, ← m.exactG.sub_sup,
    ← m.exactG.sub_inf, rk_subG, rk_subG]

theorem isometry_subC (X : R.C) [IsTorsion X] [IsTorsion (m.c X)] :
    Isometry (m.c.sub (X := X)) := by
  refine Isometry.of_dist_eq (fun U V => ?_)
  rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq, ← m.exactC.sub_sup, ← m.exactC.sub_inf,
    S.rk_sb, S.rk_sb, deg_subC, deg_subC]; rfl

namespace Slice

variable {m} (h : m.Slice)
include h

theorem cutExact : m.CutExact := by
  intro A W
  unfold Bundle.d
  refine ((h.subC A.obj).iSup_comp _).symm.trans ?_
  simp only [m.fiber_sub_eq, m.faithfulG.sub_inj, m.deg_subC]

theorem strong : m.Strong := by
  intro A J x
  have k (X : A.Cut) : S.rank (m.g.sub X).obj = R.rank X.obj := m.rk_subG X
  unfold Bundle.tiltSup
  refine ((h.subG A.gen).iSup_comp _).symm.trans ?_
  simp only [h.cutExact A, List.map_map, Function.comp_def, ← m.exactG.sub_inf, k]

theorem neutralObj (X : R.C) : NeutralObj (m.c X) ↔ NeutralObj X := by
  constructor
  · exact fun n => ⟨(m.deg_eq _).symm.trans n.deg, fun U => m.deg_subC U ▸ n.nonpos _⟩
  · intro n
    refine ⟨(m.deg_eq _).trans n.deg, fun U => ?_⟩
    obtain ⟨U,rfl⟩ := h.subC X U
    rw [m.deg_subC]
    exact n.nonpos _

theorem neutral (A : R.Bundle) : (m.bundle A).Neutral ↔ A.Neutral := by
  rw [Bundle.neutral_iff, Bundle.neutral_iff]; exact h.neutralObj A.obj

theorem neutralTensor [S.NeutralTensor] : R.NeutralTensor where
  unit := (h.neutral _).mp ((NeutralTensor.unit (R := S)).of_iso m.tc.unit.symm)
  tensor a b := (h.neutral _).mp
    ((((h.neutral _).mpr a).tensor ((h.neutral _).mpr b)).of_iso (m.tc.mul ..).symm)

theorem coherent [S.Coherent] : R.Coherent where
  toLengthComplete := lengthComplete_iff.mpr fun P =>
    let e : Sb P ≃ᵢ Sb (m.g P) :=
      ⟨Equiv.ofBijective _ ⟨m.faithfulG.sub_injective,h.subG _⟩, m.isometry_subG P⟩
    e.completeSpace_iff.mpr inferInstance
  bounded A := by
    obtain ⟨c,b⟩ := Coherent.bounded (m.bundle A)
    exact ⟨c,fun X => h.cutExact A X ▸ b _⟩
  usc A := by
    rw [show A.d = (m.bundle A).d ∘ m.g.sub from (funext (h.cutExact A)).symm]
    exact (Coherent.usc _).comp (m.isometry_subG _).continuous

theorem complete [S.Complete] : R.Complete where
  complete_torsion X _ := by
    have : IsTorsion (m.c X) := ⟨(m.g.map_isZero (IsTorsion.zero (X := X))).of_iso
      (m.fiber.app X)⟩
    let e : Sb X ≃ᵢ Sb (m.c X) :=
      ⟨Equiv.ofBijective _ ⟨m.faithfulC.sub_injective,h.subC _⟩, m.isometry_subC X⟩
    exact e.completeSpace_iff.mpr inferInstance

theorem isDense [S.IsDense] : R.IsDense where
  dense A := by
    let e : A.Cut ≃ᵢ (m.bundle A).Cut :=
      ⟨Equiv.ofBijective _ ⟨m.faithfulG.sub_injective,h.subG _⟩, m.isometry_subG A.gen⟩
    refine ((m.bundle A).dense.preimage e.toHomeomorph.isOpenMap).mono ?_
    rintro X ⟨U,r⟩
    obtain ⟨U,rfl⟩ := h.subC A.obj U
    exact ⟨U,m.faithfulG.sub_injective ((m.fiber_sub_eq ..).symm.trans r)⟩

theorem slope [R.Coherent] [S.Coherent] (A : R.Bundle) :
    (m.bundle A).slope = A.slope := by
  let j : A.Cut ≃o (m.bundle A).Cut :=
    ⟨Equiv.ofBijective _ ⟨m.faithfulG.sub_injective,h.subG _⟩, m.faithfulG.sub_le_sub⟩
  simpa only [Real.toNNReal_one, one_smul] using
    A.slope_scale (m.bundle A) j zero_lt_one (fun X => by rw [one_mul]; exact m.rk_subG X)
      (fun X => by rw [EReal.coe_one, one_mul]; exact h.cutExact A X)

theorem compatible [S.Compatible] : R.Compatible := by
  let := h.coherent
  let := h.neutralTensor
  refine { convolution := fun A B => ?_ }
  rw [← h.slope, ← h.slope, ← h.slope, ← Compatible.convolution]
  exact Bundle.slope_iso _ _ (m.tc.mul ..).symm

theorem full [S.Full] : R.Full where
  toCompatible := h.compatible
  toComplete := h.complete
  toIsDense := h.isDense

end Slice
end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
