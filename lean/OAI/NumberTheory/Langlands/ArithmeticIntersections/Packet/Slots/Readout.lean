module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Sample

/-!
# Corners and invariant probes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q : Chart G ι} {X Y : Cut S}
  {d e : ℝ} {W K : Chart G ι → Cut S}

theorem Generated.inv_cell (h : A.Generated) (d : ℝ) (T : MP G ι) :
    A.Invariant d (A.cell T) :=
  ⟨fun _ => h.mds.has_slot .., fun _ _ => h.mobile.smul_slot .., fun _ _ a => a.slot _⟩

theorem Generated.inv_whole (h : A.Generated) (d : ℝ) :
    A.Invariant d A.whole := by
  refine ⟨fun _ => Ivl.has_hi _, fun _ s => ?_, fun _ _ a => ?_⟩
  · unfold whole; rw [← h.mobile.smul_obj]; rfl
  · exact a.iso.image_hi

theorem corner_dual (A : Slots G ι S) (f : Profile G) (d e W K) :
    A.corner f.dual d e W K = A.corner f e d K W := by
  unfold corner
  congr 1; ext
  constructor
  · rintro ⟨P,Q,n,p,q,rfl⟩
    exact ⟨Q,P,n.symm,q,p,(A.csize_dual ..).symm⟩
  · rintro ⟨P,Q,n,p,q,rfl⟩
    exact ⟨Q,P,n.symm,q,p,A.csize_dual ..⟩

namespace Scene

variable [A.DetectionLaws] (h : A.Scene)
include h

theorem trace_eq (hw : A.Invariant d W) (f : Profile G) (hy : (A.obj Q).Has Y)
    (hp : P.width = d) (n : Apart Q P) (dy : Apart Y P) :
    A.traceFn f d W Q Y = A.csize f P Q (W P) Y := by
  refine IsGreatest.csSup_eq ⟨⟨P,Chart.apart_iff.mp n.symm,dy.symm,hp,rfl⟩, ?_⟩
  rintro _ ⟨R,n',dy',hr,rfl⟩
  have n' := Chart.apart_iff.mpr n'.symm
  obtain ⟨a, ha, da⟩ := h.fresh_iso ((n'.symm.prod dy').symm)
    ((n.symm.prod dy.symm).symm) (hr.trans hp.symm)
  have t : A.Act Q R P a :=
    ⟨h.toGenerated, ha.horizontal, n', n, da.symm.fst.symm⟩
  have sep {α : Type} [MulAction Sym α] {z : α}
      (e : Apart Q z) (e' : Apart Y z) : Apart (A.obj Q, Y) z :=
    ((h.mobile.apart_obj e.symm).prod e'.symm).symm
  have iso : (A.auxBox Q R P a).Iso (A.box R Q) (A.box P Q) :=
    ha.iso.wk (A.bare_obj Q) t.dp' t.dr' t.da'
  have rect := ha.hom.image_rect (hw.has hr) hy (A.bare_obj Q)
    (h.mobile.apart_obj (sep n' dy'.symm))
    (h.mobile.apart_obj (sep n dy))
    (sep t.da da.symm.snd.symm) (hw.apart hr (sep n' dy'.symm))
  have r := A.has_tri R Q f
  unfold csize cspace
  rw [← iso.size_image (r.inf ((hw.has hr).rect hy))]
  apply Ivl.size_mono _ (le_inf _ _)
  · exact (Cut.image_mono le_rfl inf_le_left).trans (t.tri_le f)
  · rw [hw.image hr hp ha] at rect
    exact (Cut.image_mono le_rfl inf_le_right).trans rect.le

theorem sample_trace (hw : A.Invariant d W) (f : Profile G) (hp : P.width = d) :
    A.Sample f P (W P) (A.traceFn f d W) := by
  refine ⟨hw.has hp, hw.supports hp, fun s _ _ hy hn dy => ?_⟩
  rw [hw.smul hp]
  exact h.trace_eq hw f hy (by simpa) (Chart.apart_iff.mpr hn).symm dy.symm

theorem readout (hw : A.Invariant d W) (hk : A.Invariant e K) (f : Profile G)
    (n : P.wire ≠ Q.wire) (hp : P.width = d) (hq : Q.width = e) :
    A.corner f d e W K = A.csize f P Q (W P) (K Q) := by
  refine IsGreatest.csSup_eq ⟨⟨P,Q,n,hp,hq,rfl⟩, ?_⟩
  rintro _ ⟨R,T,n',hr,ht,rfl⟩
  obtain ⟨a,ha⟩ := h.exists_iso (ht.trans hq.symm)
  have v := (h.sample_trace hw f hp).variation h.toGenerated
  have d₁ := Chart.apart_iff.mpr n
  have d₂ := Chart.apart_iff.mpr n'
  rw [← h.trace_eq hw f (hk.has hq) hp d₁.symm (hk.apart hq d₁).symm,
    ← h.trace_eq hw f (hk.has ht) hr d₂.symm (hk.apart ht d₂).symm,
    v.iso ha (hk.has ht), hk.image ht hq ha]

variable [Nonempty ι]

theorem corner_trace (hw : A.Invariant d W) (hk : A.Invariant e K) (f : Profile G)
    (hq : Q.width = e) :
    A.corner f d e W K = A.traceFn f d W Q (K Q) := by
  obtain ⟨P,hp,n⟩ := (Local.singleton Q.wire).exists_width G ι d
  have ds : Apart P Q := Chart.apart_iff.mpr n
  exact (h.readout hw hk f n hp hq).trans
    (h.trace_eq hw f (hk.has hq) hp ds.symm (hk.apart hq ds).symm).symm

theorem variation_trace (hw : A.Invariant d W) (f : Profile G) :
    ∃ p, A.Variation p (A.traceFn f d W) := by
  obtain ⟨P,hp⟩ := Chart.exists_width G ι d
  exact ⟨_, (h.sample_trace hw f hp).variation h.toGenerated⟩

theorem nonneg_corner (hw : A.Invariant d W) (hk : A.Invariant e K) (f : Profile G) :
    0 ≤ A.corner f d e W K := by
  obtain ⟨Q,hq⟩ := Chart.exists_width G ι e
  obtain ⟨_,v⟩ := h.variation_trace hw f
  rw [h.corner_trace hw hk f hq]
  exact v.nonneg (hk.has hq)

theorem le_edge (hw : A.Invariant d W) (hk : A.Invariant e K) (f : Profile G) :
    A.corner f d e W K ≤ A.corner f d e W A.whole := by
  obtain ⟨Q,hq⟩ := Chart.exists_width G ι e
  obtain ⟨_,v⟩ := h.variation_trace hw f
  rw [h.corner_trace hw hk f hq, h.corner_trace hw (h.inv_whole _) f hq]
  exact v.mono (hk.has hq) (A.obj _).has_hi (hk.has hq).2

theorem edge (f : Profile G) (d e : ℝ) (D : A.Divisor) (hd : D.deg < d) :
    A.corner f d e D A.whole = A.number f d e - A.number f (d-D.deg) e := by
  obtain ⟨Q,rfl⟩ := Chart.exists_width G ι e
  obtain ⟨P,rfl,n⟩ := (Local.singleton Q.wire).exists_width G ι d
  have n : P.wire ≠ Q.wire := n
  rw [h.readout (D.invariant _) (h.inv_whole _) f n rfl rfl]
  unfold csize cspace whole
  rw [Ivl.rect_hi_right]
  exact D.cost h n hd f

theorem corner_trace_dual (hw : A.Invariant d W) (hk : A.Invariant e K)
    (f : Profile G) (hp : P.width = d) :
    A.corner f d e W K = A.traceFn f.dual e K P (W P) := by
  rw [← h.corner_trace hk hw _ hp, A.corner_dual]

end Scene
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
