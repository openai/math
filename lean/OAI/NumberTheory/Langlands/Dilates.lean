module

public import OAI.NumberTheory.Langlands.JetInfo
public import OAI.NumberTheory.Langlands.WireSys.HorizontalHeight
public import OAI.NumberTheory.Langlands.ED.Horizontal

/-! # Dilation of ranks and Gram matrices -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

namespace ED.Scalar

variable {R S : Arith}

/-- A linear transport, scaling rank by k and slope-affine. -/
structure Dilates (s : Scalar R) (t : Scalar S) (m : AddMap R S)
    (k a b : ℝ) : Prop where
  linear (r : K0) (X : R.C) :
    m.c.map (tScalar (s r) X) = tScalar (t r) (m.c X)
  rank (X) : S.rank (m.g X) = k * R.rank X
  affine : m.Affine a b

namespace Dilates

variable {s : Scalar R} {t : Scalar S} {m : AddMap R S} {k a b : ℝ}
  (h : s.Dilates t m k a b)

include h

theorem brank_map (X : R.B) :
    brank (m.bundleAF X) = k * brank X :=
  h.rank (R.gen X)

theorem bdeg_map (X : R.B) :
    bdeg (m.bundleAF X) = a * bdeg X + b * brank X := by
  have e : R.rk (R.obj X) = brank X := R.rank_iso (X : R.Bundle).iso
  rw [← e]
  exact h.affine (R.obj X)

theorem preserves : s.target.Preserves t.target m.bundleAF where
  linear _ X := h.linear _ (R.obj X)
  exact := by
    intro X Y Z f g g'
    exact @m.exactC _ _ _ (R.obj.map f) (R.obj.map g) g'

variable [Division] {d : Type} [Fintype d] {A : Diagram d R.B}

theorem horizontal (ht : t.Valid) (ha : s.Horizontal A) (hk : 0 < k) :
    t.Horizontal (A.post m.bundleAF) where
  pencil := ha.pencil.post ht.effective h.preserves
  pos := by
    rw [Diagram.post_obj, h.brank_map]
    exact mul_pos hk ha.pos

theorem gram_map [PencilExtension.{0}]
    (hs : s.Valid) (ht : t.Valid) (ha : s.Horizontal A) (hk : 0 < k)
    (x y : d → ℂ) :
    (k : ℂ) * gram (A.post m.bundleAF) x y = (a : ℂ) * gram A x y := by
  have e : euler bdeg Set.univ (A.post m.bundleAF) =
      fun W => a * euler bdeg Set.univ A W + b * brank (A 0) := by
    refine ((h.horizontal ht ha hk).family ht).isDegree.eq_of_eval
      Upper.univ (.add (.mul (.const _) (ha.family hs).isDegree.poly) (.const _)) ?_
    intro W hw
    rw [Diagram.post_obj, h.bdeg_map, ha.rank hs W, (ha.family hs).isDegree.eval hw]
    push_cast
    rfl
  rw [gram, gram, e, dxy, dxy, Diagram.post_obj, h.brank_map, Complex.ofReal_mul]
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ this]
  ring

end Dilates

end ED.Scalar

namespace FundamentalCurve.HStage.JetInfo

open ED

variable {R : Arith} [R.NeutralTensor] (U V : R.wires.Sub) (c c' : Bool)

set_option backward.isDefEq.respectTransparency.types false in
private theorem scalar_base (s : Scalar R) (a : K0) :
    U.scalar s c a = ((U.stage c).F.seq (U.stage c).H.objT).mapUnit (s a) := by
  let F := (U.stage c).F
  let m := (U.stage c).H.obj
  let i : Mor (tUnit R.N) (tUnit R.N) := s a
  change m.map (F.unit.hom ≫ₐ F.map i ≫ₐ F.unit.inv) =
    (aid _ ≫ₐ m.map F.unit.hom) ≫ₐ m.map (F.map i) ≫ₐ m.map F.unit.inv ≫ₐ aid _
  simp

variable {U V c c'}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {r : ℝ} {t : Tape P r} {l : t.Label G}
  {m : Sample P G} {w : ℝ} {f : Profile G}

theorem dilates (h : (U.stage c).JetInfo (V.stage c') l m w f) (s : Scalar R) :
    (U.scalar s c).Dilates (V.scalar s c')
      ((U.stage c).jet (V.stage c') l m w 0 f)
      (t.mult * f.mass) (t.mult * f.moment) (l.slots.slot w f).deg where
  linear a X := by
    rw [scalar_base, scalar_base]
    exact h.scalar _ _
  rank := h.rank
  affine := h.affine

end FundamentalCurve.HStage.JetInfo

end OAI.NumberTheory.Langlands
