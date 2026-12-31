module

public import OAI.NumberTheory.Langlands.BlochKato.Inset.Crest
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Track
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic

/-!
# Generated lamp grammar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Inset

open Analysis.Langlands

open ArithmeticIntersections.Packet _root_.Filter
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {J : Type} {S : Space} (A : Slots G J S) (k : J) (Q : Pack)

open Topology

open Convolution
variable {A} (m : A.Mobile) (h : A.MDS) (P P' : Chart G J) {u : Set Wire}

include m h in
theorem gen_triangle (f : Age G) (q : Q.wire ∈ u) :
    Generated A u P P' (triangle A P Q f) (triangle A P' Q f) := by
  rw [← sup_eq_left.mpr (has_triangle P Q h f).1,
    ← sup_eq_left.mpr (has_triangle P' Q h f).1]
  refine .span (fun n => ?_)
  unfold tri
  rw [sup_comm, sup_comm (A.obj P').lo]
  exact .span (fun w =>
    .slot _ _ (unit_le ..) ((supports_unit Q m _).mono (Set.singleton_subset_iff.mpr q)))

include h

theorem gen_cap [Nonempty J] (E : Cut S) (e : E ≤ Cut.unit) (s : Supports u E) :
    Generated A u P P'
      ((A.obj P).badge (A.obj P).hi E)
      ((A.obj P').badge (A.obj P').hi E) := by
  obtain ⟨x,w⟩ := MP.exists_mass G J (le_max_right (max P.width P'.width) 0)
  rw [← (h.slot_full P (f:=x)).mpr (by rw [w]; simp),
      ← (h.slot_full P' (f:=x)).mpr (by rw [w]; simp)]
  exact .slot _ _ e s

theorem gen_badge [Nonempty J] {X Y : Cut S} (x : (A.obj P).Has X) (y : (A.obj P').Has Y)
    (g : Generated A u P P' X Y) (E : Cut S) (e : E ≤ Cut.unit) (s : Supports u E) :
    Generated A u P P' ((A.obj P).badge X E) ((A.obj P').badge Y E) := by
  rw [Ivl.badge_eq x e, Ivl.badge_eq y e]
  exact g.inf (gen_cap h _ _ _ e s)

omit h in
theorem gen_divisor (D : A.Divisor) : Generated A u P P' (D P) (D P') := by
  simpa only [Cut.tensor_unit, sup_eq_left.mpr (D.has P).1,
    sup_eq_left.mpr (D.has P').1] using
      (Generated.atom (u:=u) (P:=P) (Q:=P') D Cut.unit le_rfl (by intro g _; simp))

end Inset
end OAI.NumberTheory.Langlands.BlochKato
