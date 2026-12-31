module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# The leaf case

Setting up a scale family of Mirror comparisons. We shall show
compatibility on slots automatically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {ι α : Type} {A : Slots G ι S}

open scoped Pointwise

lemma Leaf.bound (p : Leaf A) (h : A.Seams) :
    Bound (p.palette h) {p.P.wire} where
  bare := A.bare_obj _
  loc := Local.singleton _
  base := h.mobile.supports_obj p.P
  seed := by
    rintro x (⟨_,_,rfl⟩|e)
    · exact h.mobile.supports_slot _ _
    · exact (p.unary e).2

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma Twin.ne_chart {P : Chart G ι} {g : Sym} (w : Twin g {P.wire}) :
    P.wire ≠ (g • P).wire := by simpa using w.away

structure Session (h : A.Seams) (p : Leaf A) (g : Sym)
    (l : Filter α) (b : α → Strip G) where
  twin : Twin g {p.P.wire}
  fine : Tendsto b l (thin 1)
  W : α → MP G ι
  U : MP G ι
  gauge : Gauge l b p.P.width W U


namespace Session

variable {h : A.Seams} {p : Leaf A} {g : Sym} {l : Filter α} {b : α → Strip G}
variable (s : Session h p g l b)

def mirror (i : α) : Mirror (p.palette h) g {p.P.wire} where
  bound := p.bound h
  twin := s.twin
  B := A.obj (p.P.cut (s.W i))
  quotient := ⟨(h.mds.has_slot ..).1,rfl⟩
  supp := h.mobile.supports_obj (p.P.cut (s.W i))
  D := A.tri p.P (g • p.P) (b i).profile
  has := by
    change (A.obj p.P ⊗ᵥ g • A.obj p.P).Has _
    rw [h.mobile.smul_obj]
    exact A.has_tri ..
  both := Supports.tri h.mobile
    (p.P.supports.mono Set.subset_union_left)
    ((p.P.supports.smul g).mono Set.subset_union_right) _

lemma mass : ∀ᶠ i in l, (s.mirror i).mass = (b i).mass := by
  filter_upwards [s.gauge.residual] with i hi
  change (A.obj (p.P.cut _)).rk = _
  rw [h.mds.rk_obj,Chart.width_cut,hi,max_eq_left (b i).mass_pos.le]

lemma twin_B (i) :
    g • (s.mirror i).B = A.obj ((g • p.P).cut (s.W i)) := by
  rw [← Chart.smul_cut,← h.mobile.smul_obj]
  rfl

lemma left (i) :
    (s.mirror i).left .one = A.box p.P ((g • p.P).cut (s.W i)) := by
  rw [Mirror.left,s.twin_B]; rfl

lemma toll (i) (x) :
    (s.mirror i).toll .one x =
      discrepancy A p.P (g • p.P) (b i) (s.W i) x (g • x) := by
  let N := s.mirror i
  have right : g • N.lift .one x =
      (A.obj (g • p.P)).cyl N.B (g • x) := by
    change g • (A.obj p.P).cyl (g • N.B) x = _
    rw [Ivl.cyl,Cut.smul_rect,h.mobile.smul_obj,
      ← Ivl.smul_hi,s.twin.square N.supp]
  rw [Mirror.toll,defect,right,discrepancy,← s.twin_B]
  rfl

private lemma cyl_slot (h : A.Seams) (P Q : Chart G ι) (X Y : MP G ι) :
    (A.obj P).cyl (A.obj (Q.cut Y)) (A.slot P X) =
      (A.box (P.cut X) (Q.cut Y)).lo := by
  rw [Ivl.cyl_eq (h.mds.has_slot ..)]
  rfl

lemma toll_slot (i) (F) :
    (s.mirror i).toll .one (A.slot p.P F) =
      (A.kernel p.P (g • p.P) (b i).profile F (s.W i)).gap
        (A.kernel p.P (g • p.P) (b i).profile (s.W i) F) := by
  rw [s.toll,h.mobile.smul_slot]
  simp only [discrepancy,cyl_slot h]
  rw [A.box_comm ((g • p.P).cut F),Slots.kernel,Slots.kernel,
    Cut.gap,Cut.gap,← inf_assoc,inf_right_comm _ _ (A.tri ..),inf_idem]

end Session
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
