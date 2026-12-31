module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Session.InterpolationTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-!
# Gauge independence

Individual compatibility with respect to one thin filter, one choice
of gauge and one twin implies compatibility universally. Arrange
wires and use transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology
open scoped Pointwise

variable {S : Space}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {A : Slots G ι S}
variable {h : A.Seams} {p : Leaf A} {g : Sym} {l : Filter α} {b : α → Strip G}

lemma discrepancy_smul (h : A.Seams) (P Q : Chart G ι) (c : Strip G) (W)
    (x y : Cut S) (g : Sym) :
    discrepancy A (g • P) (g • Q) c W (g • x) (g • y) =
    discrepancy A P Q c W x y := by
  have cyl (P Q : Chart G ι) (x : Cut S) :
      (A.obj (g • P)).cyl (A.obj ((g • Q).cut W)) (g • x) =
        g • ((A.obj P).cyl (A.obj (Q.cut W)) x) := by
    unfold Ivl.cyl
    rw [Cut.smul_rect,← Chart.smul_cut,← h.mobile.smul_obj,← h.mobile.smul_obj]
    rfl
  simp only [discrepancy,cyl]
  rw [← h.mobile.smul_tri,← Cut.smul_inf,gap_smul]


private lemma align_sym (w : Wire) {g e : Sym}
    (a : w ≠ g • w) (b : w ≠ e • w) :
    ∃ f : Sym, (∀ v ∈ ({w} : Set Wire), f • v = v) ∧
      ∀ v ∈ ({w} : Set Wire), (f*g) • v = e • v := by
  obtain ⟨f,k,hf⟩ := (Local.singleton (g • w)).extend_fix (Local.singleton w)
    (fun _ => e • w) (fun x y _ => Subsingleton.elim x y)
    (by rintro ⟨_,rfl⟩; rfl) (by simpa using a.symm) (fun _ => b.symm)
  refine ⟨f,hf,?_⟩
  rintro _ rfl
  rw [mul_smul]
  exact k ⟨_,rfl⟩

lemma discrepancy_eq (h : A.Seams) {P : Chart G ι} {x : Cut S}
    (sx : Supports {P.wire} x) {g e : Sym}
    (a : P.wire ≠ (g • P).wire) (d : P.wire ≠ (e • P).wire) (c : Strip G) (W) :
    discrepancy A P (g • P) c W x (g • x) =
    discrepancy A P (e • P) c W x (e • x) := by
  obtain ⟨f,k,t⟩ := align_sym P.wire (g:=g) (e:=e) a d
  rw [← discrepancy_smul h _ _ _ _ _ _ f, P.supports f k, sx f k,
    ← mul_smul, ← mul_smul, P.supports.smul_eq t, sx.smul_eq t]

lemma Session.reads_iff (s : Session h p g l b) {x} (sx : Supports {p.P.wire} x)
    {e : Sym} (d : p.P.wire ≠ (e • p.P).wire) :
    s.Reads x ↔
      Tendsto (fun i =>
          discrepancy A p.P (e • p.P) (b i) (s.W i) x (e • x) / (b i).mass)
        l (𝓝 0) := by
  simp only [discrepancy_eq h sx d s.twin.ne_chart, ← s.toll]
  refine ⟨?_,s.tiny⟩
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [s.mass, a _ (half_pos he)] with i m z
  have nn : 0 ≤ (s.mirror i).toll .one x := Cut.gap_nonneg ..
  rw [m] at z
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg nn (b i).mass_pos.le)]
  exact ((div_le_iff₀ (b i).mass_pos).mpr z).trans_lt (half_lt_self he)

/-- Compatibility is independent of all the comparison choices. -/
theorem Readable.any (h : A.Seams) (r : Readable p)
    (t : Tendsto b l (thin 1)) (d : p.P.wire ≠ (g • p.P).wire)
    {W : α → MP G ι} {U : MP G ι} (k : Gauge l b p.P.width W U)
    (x) (a : p.extra x) :
    Tendsto (fun i =>
        discrepancy A p.P (g • p.P) (b i) (W i) x (g • x) / (b i).mass)
      l (𝓝 0) := by
  obtain ⟨hx,sx⟩ := p.unary a
  obtain ⟨β,u,c,e,V,R,n,t',d',k',ok⟩ := r x a

  -- Choose first the passenger twin, then the other twin fixing it.
  have L := Local.singleton p.P.wire
  obtain ⟨f,v⟩ := exists_twin L
  have H := Local.singleton (f • p.P).wire
  have apart : Disjoint ({p.P.wire} : Set Wire) {(f • p.P).wire} := by simpa using v.ne_chart
  obtain ⟨z,w,y⟩ := exists_twin_fix L H apart

  let m : Session h p z l b := ⟨w,t,W,U,k⟩
  let j : Session h p f u c := ⟨v,t',V,R,k'⟩
  exact (m.reads_iff sx d).mp (m.transfer j
    ⟨H,h.mobile.supports_obj _,A.bare_obj _,y,
      Set.disjoint_union_left.mpr ⟨apart,by
        have S := Set.disjoint_image_of_injective (MulAction.injective z) apart
        rw [Set.image_singleton (f:=_) (a:=(f • p.P).wire),y _ rfl] at S
        exact S⟩⟩
    hx sx ((j.reads_iff sx d').mpr ok))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
