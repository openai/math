module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Blot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Glimmer
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AFBasic

/-! # Cylinder error via generic fiber error -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat

open CategoryTheory.Langlands

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    {w : ℝ} {b : Profile G} (v : Vat W U l s w b)
    {a c : W.book U}

local notation "Q" => W.quill U
local notation "S" => W.deck U

private theorem sp_sub {H : Arith} (P : PointFunctor H)
    (C : H.Bundle) {y : C.Cut} {f : Sb C.obj} (h : C.IsSat y f) :
    P.F.sub f = P.sp C y := by
  rw [PointFunctor.sp,h.sat_eq]

variable (x : W.space U)

private theorem stripe (a : W.book U) :
    (v.wet a).fiber ((Q).i a ▷ₐ v.cell.obj).range =
      (tRight v.cell.gen).sub (W.pageCut U a) := by
  unfold wet
  erw [Bundle.fiber_range ((W.script U a).tensor v.cell),Bundle.map_tensor,Bundle.map_aid,
    W.page_map, (TensorExact.tRight_exact _).sub_range]
  rfl

private theorem dist_fiber {H : Arith} (P : PointFunctor H)
    (C : H.Bundle) {X Y : H.C} {f : Mor X C.obj} {g : Mor Y C.obj}
    (hf : f.SatMono) (hg : g.SatMono) :
    dist (P.F.map f).range (P.F.map g).range ≤ dist (C.fiber f.range) (C.fiber g.range) := by
  have F : C.IsSat (C.fiber f.range) f.range := ⟨rfl,hf.bundle⟩
  have G : C.IsSat (C.fiber g.range) g.range := ⟨rfl,hg.bundle⟩
  rw [← P.rightExact.sub_range, ← P.rightExact.sub_range,
    sp_sub P C F,sp_sub P C G,
    P.dist_sp (Bundle.exists_isSat_iff.mp ⟨_,F⟩) (Bundle.exists_isSat_iff.mp ⟨_,G⟩)]
  exact P.point.spDist_le ..

private theorem weave (a : W.book U) :
    (tRight (v.blot x).B).sub ((Q).answer x a) =
      (x.rep.F.mul _ _).inv.push (x.rep.F.map ((Q).i a ▷ₐ v.cell.obj)).range := by
  let P := x.rep.F
  change (tRight (P _)).sub (P.map ((Q).i a)).range =
    (P.mul ..).inv.push (P.map ((Q).i a ▷ₐ _)).range
  rw [(TensorExact.tRight_exact _).sub_range, ← Mor.range_seq,
    ← (P.mul ..).hom_epic.range_seq (_ ≫ₐ (P.mul ..).inv),
    ← Mor.seq_assoc, ← P.mul_nat_right]
  simp
  rfl

theorem error (a : W.book U) :
    dist ((v.blot x).e a).range ((tRight (v.blot x).B).sub ((Q).answer x a)) ≤
      dist ((S).jetCut (S) l s w 0 b (W.pageCut U a))
        ((tRight v.cell.gen).sub (W.pageCut U a)) := by
  erw [weave,blot_e,Mor.range_seq,← v.dip_fiber, ← v.stripe]
  exact (Mor.dist_push_le ..).trans
    (dist_fiber x.rep (v.wet a) (v.dip_sat a) (((Q).ok a).whiskerRight _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat
