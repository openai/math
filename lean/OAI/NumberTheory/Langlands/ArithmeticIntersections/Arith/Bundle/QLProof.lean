module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.CategoryTheory.Langlands.QL.QLAbel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Sb.Prod

/-! Quotient loss calculus proof -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {A B C D : R.Bundle}
variable {f : Mor A.obj B.obj} {g : Mor C.obj D.obj}
variable {X : A.Cut} {Y : B.Cut} {Z : C.Cut} {W : D.Cut}

private theorem tor (h : A.QIso B f X Y) : IsTorsion (B.qLoss f Y) := by
  rw [qLoss, ← fiber_eq_top B, fiber_sup, fiber_range A B, h.tgt.fiber_sat, h.range]

private theorem back (h : A.QIso B f X Y) : f.pull (B.sat Y) = A.sat X := by
  rw [← h.pull, h.tgt.sat_pull]

private theorem cod (hx : A.Rational X) : A.coDeg X = R.deg (A.sat X).quot := by
  rw [coDeg, deg, hx.d_eq, EReal.toReal_coe, R.deg_quot]

private theorem comp (h : A.QIso B f X Y) {g : Mor B.obj C.obj}
    (h' : B.QIso C g Y Z) : A.QIso C (f ≫ₐ g) X Z := by
  refine ⟨h.src, h'.tgt, ?_, ?_⟩
  · rw [A.map_seq B, Mor.seq_pull, h'.pull, h.pull]
  · rw [A.map_seq B, Mor.range_seq]
    apply top_unique
    rw [← h'.range, ← Mor.push_top (B.map C g), ← h.range, Mor.push_sup]
    have e : (B.map C g).push Y ≤ Z := (B.map C g).gc _ _ |>.mpr h'.pull.ge
    exact sup_le (sup_le le_sup_left (e.trans le_sup_right)) le_sup_right

private theorem prodSat (hx : A.Rational X) (hz : C.Rational Z) :
    (A.bip C).IsSat (X.prod Z) ((A.sat X).prod (C.sat Z)) := by
  have h := (A.bip C).isSat_ker (hx.quotBundle.bip hz.quotBundle)
    (bip.map (A.sat X).proj (C.sat Z).proj)
  rwa [map_bip_map, hx.quotBundle_map, hz.quotBundle_map,
    bip.ker_map, bip.ker_map, Sb.ker_proj, Sb.ker_proj, Sb.ker_proj, Sb.ker_proj] at h

private theorem ml (A B C : R.Bundle) (f : Mor A.obj B.obj) :
    (C.tensor A).map (C.tensor B) ((tLeft C.obj).map f) = (tLeft C.gen).map (A.map B f) := by
  change (C.tensor A).map (C.tensor B) (aid _ ⊗ₐ f) = aid _ ⊗ₐ _
  rw [map_tensor, map_aid]

private theorem tensorSat (C : R.Bundle) (hx : A.Rational X) :
    (C.tensor A).IsSat ((tLeft C.gen).sub X) ((tLeft C.obj).sub (A.sat X)) := by
  have h := (C.tensor A).isSat_ker (C.tensor hx.quotBundle)
    ((tLeft C.obj).map (A.sat X).proj)
  rwa [ml, hx.quotBundle_map, ← (R.exact_leftG _).sub_ker, ← (R.exact_left _).sub_ker,
    Sb.ker_proj, Sb.ker_proj] at h

private theorem zero (h : A.QIso B f X Y) :
    R.deg (B.qLoss f Y) = 0 ↔ f.range ⊔ B.sat Y = ⊤ := by
  have := tor h
  constructor
  · intro hz
    exact top_unique fun _ _ => Sb.proj_eq_zero.mp ((R.deg_eq_zero.mp hz).all_eq_zero _)
  · intro he
    rw [qLoss, R.deg_quot, he, R.deg_top, sub_self]

public theorem haveQLoss (R : Arith) : HaveQLoss R where
  torsion := tor
  degree {A B f X Y} h := by
    obtain ⟨_, _, s⟩ := QL.shortQuot _ _ _ (back h)
    rw [cod h.src, cod h.tgt, R.deg_exact s, add_sub_cancel_left]
    rfl
  pull_sat := back
  zero_iff := zero
  trans h _ _ _ h' := comp h h'
  loss_add {A B f X Y} h {C g Z} h' _ hl := by
    obtain ⟨_, _, s⟩ := QL.shortComposite f _ _ _ (back h')
    have := tor (comp h h')
    exact hl.add (Y := C.qLoss _ Z) s
  mono h _ hl _ hy hle := by
    have := tor h
    exact hl.le_of_epic (Sb.quotOfLE_epic (sup_le_sup_left ((h.tgt.sat_le_sat hy).mpr hle) _))
  bip h _ _ _ _ _ h' := by
    refine ⟨(prodSat h.src h'.src).rational, (prodSat h.tgt h'.tgt).rational, ?_, ?_⟩
    · rw [map_bip_map, Sb.pull_map_prod, h.pull, h'.pull]
    · rw [map_bip_map, bip.range_map, ← Sb.prod_sup, h.range, h'.range, Sb.prod_top_top]
  loss_bip {A B f X Y} h {C D g Z W} h' _ hl := by
    have := tor h
    have := tor h'
    rw [← hl.add (bip.short_inl _ _), qLoss,
      (prodSat h.tgt h'.tgt).sat_eq, bip.range_map, ← Sb.prod_sup]
    symm
    apply hl.iso
    exact (QL.bipIso _ _).some.symm
  tensor h C := by
    refine ⟨(tensorSat C h.src).rational, (tensorSat C h.tgt).rational, ?_, ?_⟩
    · rw [ml, ← (R.exact_leftG _).sub_pull, h.pull]
    · rw [ml, ← (R.exact_leftG _).sub_range, ← (R.exact_leftG _).sub_sup,
        h.range, AF.sub_top]
  loss_tensor {A B f X Y} h _ hl C := by
    have := tor h
    rw [← hl.tensor, qLoss, (tensorSat C h.tgt).sat_eq]
    symm
    apply hl.iso
    exact (QL.mapIso (R.exact_left C.obj).rightExact f (B.sat Y)).some.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
