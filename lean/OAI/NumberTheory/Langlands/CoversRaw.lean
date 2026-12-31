module

public import OAI.NumberTheory.Langlands.Low.Covers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalN
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowShadow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PortableRepairAPI.RepairAPI
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.TailTensorBasic
import OAI.NumberTheory.Langlands.LocalStrict

/-!
# Raw window covers via repair
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place) [v.Central]

private theorem stage {A : R.Bundle} (d : ℝ)
    (p : Sb (win d (v.formal A))) :
    ∃ (B : R.Bundle) (f : Mor B.obj A.obj),
      B.rank = A.rank ∧ f.Monic ∧
      ((win d).map (v.formalMap f)).range = p := by
  let U : Sb (v.reduce (-d) 0 A.obj) := v.forgetSb p
  let x := v.grow (-d) 0 A U
  have hx : x ≤ 0 := (v.grow_upper (-d) 0 A U).trans (v.scalarLat_zero A).le
  have h : x.form ≤ A.form := hx
  refine ⟨_, A.fromForm h, rfl, A.fromForm_monic h, ?_⟩
  have em : x.move 0 = x := by ext; simp
  apply v.forgetSb.injective
  change ((v.reduce (-d) 0).map (A.fromForm h)).range = U
  rw [← (v.reduce_rightExact (-d) 0).sub_range, Bundle.range_fromForm,
    v.reduce_shadow _ _ hx, em, v.part_grow, (v.proj_epic _ _ _).push_pull]

variable [SlopeTensor R] [NeutralTensor R]

private theorem engine
    (repair : ∀ (X : R.N) (B : R.Bundle) (f : Mor B.obj (R.nObj X)),
      f.Monic →
      ∃ (Y E : R.N), Langlands.len R.N E = 1 ∧
        Nonempty (IsoA (v.formalN Y) (v.formal (B.tensor (R.ofN E))))) :
    Low.Covers v.formalN.toAF (Langlands.len R.N) := by
  intro d X p
  obtain ⟨B, f, r, m, h⟩ := stage v (A:=R.ofN X) d p
  obtain ⟨Y, E, re, ⟨i⟩⟩ := repair X B f m
  let j : IsoA (v.formalN Y) (v.formal B ⊗ₒ v.formalN E) :=
    i.trans (v.formalMul _ _).symm
  let g : Mor (v.formal B) (v.formalN X) := v.formalMap f
  change ((win d).map g).range = p at h
  refine ⟨Y, E, ?_, re, j.hom ≫ₐ g ⊗ₐ aid _, ?_⟩
  · have mass (A : R.Bundle) : Langlands.len v.Tors (win 1 (v.formal A)) = A.rank := by
      change Langlands.len v.Tors (v.tailT 1 A.obj) = _
      rw [len_tailT, max_eq_left zero_le_one, one_mul]
      exact R.rank_iso A.iso
    change (R.ofN Y).rank = (R.ofN X).rank
    rw [← mass]
    change Langlands.len v.Tors (win 1 (v.formalN Y)) = _
    rw [(Langlands.len _).iso ((win 1).iso i), mass, show (B.tensor _).rank = B.rank *
      (R.ofN E).rank from R.rank_tensor _ _, r,
      show (R.ofN E).rank = 1 from re, mul_one]
  · erw [AF.map_seq, ((win d).iso j).hom_epic.range_seq]
    change (((win d).map g) ⊗ₐ aid _).range = _
    rw [Mor.range_tensor, Mor.range_aid, h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections.Arith

public theorem covers_formalN [PortableRepairAPI]
    (B : Base) [B.Valid] (p : Nat.Primes)
    [SlopeTensor B.R] [NeutralTensor B.R] [(B.prime p).Central] :
    Low.Covers (B.prime p).formalN.toAF (len B.R.N) := by
  apply Place.engine
  intro X A f hf
  obtain ⟨Y,E,le,L,g,h,w⟩ := PortableRepairAPI.repair B p X A f hf
  let v := B.prime p
  have ig : (v.formalMap g).IsIso :=
    Mor.StrictMono.isIso (fun d => (w (-d) 0).1.monic) (fun d => (w (-d) 0).1.epic)
  have ih : (v.formalMap h).IsIso :=
    Mor.StrictMono.isIso (fun d => (w (-d) 0).2.monic) (fun d => (w (-d) 0).2.epic)
  exact ⟨Y,E,le,⟨ig.iso.symm.trans ih.iso⟩⟩

end OAI.NumberTheory.Langlands.Base
