module

public import OAI.NumberTheory.Langlands.ED.AnomalyDefs
public import OAI.NumberTheory.Langlands.ED.EulerCompare
public import OAI.NumberTheory.Langlands.ED.Product
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Arithmetic families, scalar target, rank and degree polynomials

Here a `Scalar.Family` just bundles together validity of the scalar map,
an upper domain, and the pencil hypothesis. This file includes split
formulas for products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

local instance (X : R.B) : IsBundle (R.obj X) := Bundle.isBundle X

theorem brank_nonneg (X : R.B) : 0 ≤ brank X := R.rank_nonneg _

theorem brank_iso {X Y : R.B} (i : IsoA X Y) : brank X = brank Y :=
  R.rank_iso (R.gen.iso i)

theorem bdeg_iso {X Y : R.B} (i : IsoA X Y) : bdeg X = bdeg Y :=
  R.deg_iso (R.obj.iso i)

theorem rk_obj (X : R.B) : R.rk (R.obj X) = brank X :=
  R.rank_iso (R.genericIso.app X)

@[simp] theorem brank_tensor (X Y : R.B) : brank (X ⊗ₒ Y) = brank X * brank Y :=
  R.rank_tensor (R.gen X) (R.gen Y)

@[simp] theorem bdeg_tensor (X Y : R.B) :
    bdeg (X ⊗ₒ Y) = brank X * bdeg Y + bdeg X * brank Y := by
  rw [← rk_obj, ← rk_obj]
  exact R.deg_tensor (R.obj X) (R.obj Y)

@[simp] theorem brank_unit : brank (tUnit R.B) = 1 := R.rank_unit

@[simp] theorem bdeg_unit : bdeg (tUnit R.B) = 0 := R.deg_unit

namespace Scalar

variable {s : Scalar R}

theorem additive_bdeg (s : Scalar R) : AdditiveFor s.target bdeg :=
  fun _ _ _ _ _ h => R.deg_exact h

theorem additive_brank (s : Scalar R) : AdditiveFor s.target brank := by
  intro _ _ _ _ _ h
  simp only [← rk_obj]
  exact R.rk_exact h

theorem preservesTensor (s : Scalar R) : s.target.PreservesTensor where
  left X := {
    linear := fun a Y => (tScalar_tensor_right (s a) (R.obj X) (R.obj Y)).symm
    exact := fun _ _ _ _ _ h => R.exact_left (R.obj X) h
  }
  right Y := {
    linear := fun a X => (tScalar_tensor_left (s a) (R.obj X) (R.obj Y)).symm
    exact := fun _ _ _ _ _ h => R.exact_right (R.obj Y) h
  }

theorem Valid.effective (hs : s.Valid) : s.target.Effective where
  scalar_add a b X := by
    change tScalar (s (a+b)) (R.obj X) = _
    rw [hs.add, tScalar_add]
    rfl
  scalar_mul a b X := by
    change tScalar (s (a*b)) (R.obj X) = _
    rw [hs.mul, tScalar_seq]
    rfl
  scalar_one X := by
    change tScalar (s 1) (R.obj X) = _
    rw [hs.one, tScalar_aid]
    rfl
  natural a _ _ f := tScalar_nat _ (R.obj.map f)
  realization := by
    refine ⟨{
      cat := R.C
      j := R.obj
      bijective := fun _ _ => Function.bijective_id
      short_iff := fun _ _ => Iff.rfl
      retract := ?_
      ext_or_ker := Or.inr ?_
    }⟩
    · intro X Y i p h
      have : IsBundle Y := IsBundle.of_monic (f := i) (by
        intro a b he
        simpa [← Mor.seq_apply, h] using congrArg p.act he)
      exact ⟨(Bundle.of Y).inB, ⟨.refl _⟩⟩
    · intro X Y Z _ _ m _
      have : IsBundle Z := IsBundle.of_monic m
      exact ⟨(Bundle.of Z).inB, ⟨.refl _⟩⟩

variable [Division] {d e : Type} [Fintype d] [Fintype e]

/-- Arithmetic pencil module on an upper domain. -/
structure Family (s : Scalar R) (D : Set (Width d)) (A : Diagram d R.B) : Prop where
  valid : s.Valid
  upper : Upper D
  pencil : IsPencil s.target D A

variable {D : Set (Width d)} {E : Set (Width e)}
variable {A : Diagram d R.B} {B : Diagram e R.B}

theorem Horizontal.family (ha : s.Horizontal A) (hs : s.Valid) : s.Family Set.univ A :=
  ⟨hs, Upper.univ, ha.pencil⟩

theorem Vertical.family (ha : s.Vertical D A) (hs : s.Valid) : s.Family D A :=
  ⟨hs, ha.upper, ha.pencil⟩

namespace Family

open CategoryTheory.Langlands

theorem effective (ha : s.Family D A) : s.target.Effective := ha.valid.effective

variable [PencilExtension.{0}]

theorem isRank (ha : s.Family D A) : IsEuler brank D A (euler brank D A) :=
  ha.pencil.isEuler ha.effective ha.upper s.additive_brank

theorem isDegree (ha : s.Family D A) : IsEuler bdeg D A (euler bdeg D A) :=
  ha.pencil.isEuler ha.effective ha.upper s.additive_bdeg

theorem compare_rank {L : Matrix d e GaussRat} (ha : s.Family D A)
    (hb : s.Family E B) (hc : Compares D A E B L) :
    ∀ W, euler brank D A W = euler brank E B (matAct L W) :=
  hc.isEuler (@brank_iso _) ha.upper ha.isRank hb.isRank

theorem compare_degree {L : Matrix d e GaussRat} (ha : s.Family D A)
    (hb : s.Family E B) (hc : Compares D A E B L) :
    ∀ W, euler bdeg D A W = euler bdeg E B (matAct L W) :=
  hc.isEuler (@bdeg_iso _) ha.upper ha.isDegree hb.isDegree

variable {X : Diagram (d ⊕ e) R.B}

omit [PencilExtension] in
theorem box (ha : s.Family D A) (hb : s.Family E B)
    (hx : IsBox s.target (tensorBi _) D E A B X) : s.Family (joint D E) X :=
  ⟨ha.valid, ha.upper.joint hb.upper, hx.pencil⟩

theorem split_rank (ha : s.Family D A) (hb : s.Family E B)
    (hx : IsBox s.target (tensorBi _) D E A B X) :
    ∀ W V, euler brank (joint D E) X (sumMat W V) =
      euler brank D A W * euler brank E B V := by
  have ex := (ha.box hb hx).isRank
  refine ex.poly.extend_split ha.upper hb.upper
    (F := fun W V => euler brank D A W * euler brank E B V)
    (fun _ => ha.isRank.poly.mul (.const _)) (fun _ => hb.isRank.poly.cmul _) ?_
  intro W hw V hv
  rw [ex.eval (sum_mem_joint hw hv), ha.isRank.eval hw, hb.isRank.eval hv,
    brank_iso (hx.splits.some.iso hw hv)]
  exact (congrArg _ (brank_tensor _ _)).trans (Complex.ofReal_mul ..)

theorem split_degree (ha : s.Family D A) (hb : s.Family E B)
    (hx : IsBox s.target (tensorBi _) D E A B X) :
    ∀ W V, euler bdeg (joint D E) X (sumMat W V) =
      euler brank D A W * euler bdeg E B V + euler bdeg D A W * euler brank E B V := by
  have ex := (ha.box hb hx).isDegree
  refine ex.poly.extend_split ha.upper hb.upper
    (F := fun W V => euler brank D A W * euler bdeg E B V +
      euler bdeg D A W * euler brank E B V)
    (fun _ => .add (ha.isRank.poly.mul (.const _)) (ha.isDegree.poly.mul (.const _)))
    (fun _ => .add (hb.isDegree.poly.cmul _) (hb.isRank.poly.cmul _)) ?_
  intro W hw V hv
  rw [ex.eval (sum_mem_joint hw hv), ha.isRank.eval hw, hb.isRank.eval hv,
    ha.isDegree.eval hw, hb.isDegree.eval hv,
    bdeg_iso (hx.splits.some.iso hw hv)]
  exact (congrArg Complex.ofReal (bdeg_tensor _ _)).trans (by push_cast; rfl)

variable [Division.Laws]

theorem isBox (ha : s.Family D A) (hb : s.Family E B) :
    IsBox s.target (tensorBi _) D E A B (s.prod D E A B) :=
  isBox_tensor ha.effective s.preservesTensor ha.pencil hb.pencil

theorem prod (ha : s.Family D A) (hb : s.Family E B) :
    s.Family (joint D E) (s.prod D E A B) :=
  ha.box hb (ha.isBox hb)

end Family
end Scalar
end OAI.NumberTheory.Langlands.ED
