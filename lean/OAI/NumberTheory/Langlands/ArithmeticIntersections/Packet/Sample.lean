module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Through
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Sample gains: a passive test away from the packet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

open scoped Pointwise

/-- If two transports of a wire are both fresh, they are conjugate fixing the data. -/
theorem wire_fresh_move {α : Type} [MulAction Sym α] {x : α} {w : Wire} {s t : Sym}
    (hw : Apart x (s • w)) (hv : Apart x (t • w)) :
    ∃ u : Sym, u • s • w = t • w ∧ u • x = x := by
  have a := Local.singleton (s • w)
  have b := Local.singleton (t • w)
  have d := (a.apart_union b).mpr ⟨apart_singleton.mpr hw, apart_singleton.mpr hv⟩
  obtain ⟨p, hp, hx, hd⟩ := (a.union b).apart_set.mp d
  rw [disjoint_union_right] at hd
  obtain ⟨u, he, hu⟩ := a.extend_fix hp (fun _ => t • w)
    (injective_of_subsingleton _) (by rintro ⟨i,rfl⟩; simp)
    hd.1.symm (fun _ => disjoint_singleton_right.mp hd.2)
  exact ⟨u, he ⟨_,rfl⟩, hx _ hu⟩

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S} {P Q : Chart G ι} {X Y : Cut S}

theorem Mobile.smul_csize (m : A.Mobile) (s : Sym) (f : Profile G) (P Q X Y) :
    A.csize f (s • P) (s • Q) (s • X) (s • Y) = A.csize f P Q X Y := by
  unfold csize cspace
  rw [← m.smul_obj, ← m.smul_obj, ← m.smul_box, ← m.smul_tri, ← Cut.smul_rect,
    ← Cut.smul_inf, Ivl.size_smul]

theorem Mobile.exists_sample (m : A.Mobile) (f : Profile G)
    (hx : (A.obj P).Has X) (hs : Supports {P.wire} X) :
    ∃ g, A.Sample f P X g := by
  have fresh (Q : Chart G ι) (Y : Cut S) : ∃ t : Sym, Apart (Q,Y) (t • P) := by
    obtain ⟨t, ht⟩ := P.supported.relocate (Q.supported.prod Y.supported)
    exact ⟨t, ht.symm⟩
  choose t ht using fresh
  refine ⟨fun Q Y => A.csize f (t Q Y • P) Q (t Q Y • X) Y, hx, hs, ?_⟩
  intro s Q Y _ hne d
  obtain ⟨u, hu, e⟩ := wire_fresh_move (x := (Q,Y)) (w := P.wire)
    (s := t Q Y) (t := s)
    (by rw [← Chart.wire_smul]; exact Chart.apart_right.mp (ht Q Y))
    (by rw [← Chart.wire_smul]; exact Chart.apart_right.mp (((Chart.apart_iff.mpr hne).prod d).symm))
  have ⟨e1,e2⟩ := Prod.mk.inj e
  have r : ∀ w ∈ ({P.wire} : Set Wire), (u * t Q Y) • w = s • w := by
    rintro _ rfl
    rwa [mul_smul]
  rw [← m.smul_csize u, e1, e2, ← mul_smul, ← mul_smul, P.supports.smul_eq r, hs.smul_eq r]

variable {f : Profile G} {g : Chart G ι → Cut S → ℝ}

theorem csize_dual (A : Slots G ι S) (f : Profile G) (P Q X Y) :
    A.csize f.dual P Q X Y = A.csize f Q P Y X := by
  unfold csize cspace
  rw [box_comm, tri_dual, Ivl.rect_comm]

theorem Sample.patch (h : A.Sample f P X g) (hy : (A.obj Q).Has Y) (s : Sym)
    (d : Apart (s • P) Q) (dy : Apart (s • P) Y) :
    g Q Y = (A.obj Q).patchSize (A.obj (s • P)) (A.tri Q (s • P) f.dual) Y (s • X) := by
  rw [h.read s hy (Chart.apart_iff.mp d) dy, ← A.csize_dual]
  rfl

theorem Sample.has_smul (h : A.Sample f P X g) (m : A.Mobile) (s : Sym) :
    (A.obj (s • P)).Has (s • X) := by
  rw [← m.smul_obj]
  exact h.has.smul s

theorem Sample.sep (h : A.Sample f P X g) (m : A.Mobile)
    {α : Type} [MulAction Sym α] {y : α} {s : Sym}
    (d : Apart (s • P) y) :
    Apart (A.obj (s • P), s • X) y := by
  refine ((m.apart_obj d.symm).prod ?_).symm
  exact (apart_singleton.mpr (Chart.apart_right.mp d.symm)).of_support
    (Local.singleton _) (by simpa using h.supports.smul s)

theorem Sample.smul_gain (h : A.Sample f P X g) (m : A.Mobile)
    (hy : (A.obj Q).Has Y) (s : Sym) :
    g (s • Q) (s • Y) = g Q Y := by
  obtain ⟨t, d⟩ := P.supported.relocate (Q.supported.prod Y.supported)
  have hy' : (A.obj (s • Q)).Has (s • Y) := by rw [← m.smul_obj]; exact hy.smul _
  rw [h.read t hy (Chart.apart_iff.mp d.fst) d.snd, h.read (s*t) hy',
      mul_smul, mul_smul, m.smul_csize]
  · exact Chart.apart_iff.mp (by rw [mul_smul]; exact d.fst.smul s)
  · rw [mul_smul]
    exact d.snd.smul s

theorem Sample.variation (h : A.Sample f P X g) (w : A.Generated) :
    A.Variation ((A.obj P).size X) g := by
  have m := w.mobile
  refine ⟨fun s P => (m.smul_obj s P).symm,
    fun s _ _ hy => h.smul_gain m hy s,
    fun P => (hiso_ident_of_has (w.mds.has_slot P)).horizontal, ?_, ?_, ?_⟩
  · intro Q
    obtain ⟨s, d⟩ := P.supported.relocate Q.supported
    rw [h.patch (A.obj Q).has_lo s d (m.apart_obj d).loK]
    unfold Ivl.patchSize
    rw [Ivl.rect_lo_left _ (h.has_smul m _),
      inf_eq_right.mpr, Ivl.size_lo]
    exact (A.has_tri ..).1
  · intro Q Y Z hy hz
    obtain ⟨s, d⟩ := P.supported.relocate
      (Q.supported.prod (Y.supported.prod Z.supported))
    rw [h.patch hy s d.fst d.snd.fst, h.patch hz s d.fst d.snd.snd, mul_comm]
    have e : (A.obj P).size X = (A.obj (s • P)).size (s • X) := by
      rw [← m.smul_obj, Ivl.size_smul]
    rw [e]
    exact Ivl.patch_lip hy hz (h.has_smul m _) (A.bare_obj _)
      (h.sep m (m.apart_obj d.fst)) (h.sep m d.snd.fst) (h.sep m d.snd.snd) _
  · intro Q R a U Y Z ha hu hy hz huy hzy
    obtain ⟨s, d⟩ := P.supported.relocate
      (((Q.supported.prod R.supported).prod a.supported).prod
        ((U.supported.prod Y.supported).prod Z.supported))
    have t : A.Act (s • P) Q R a :=
      ⟨w,ha,d.fst.fst.fst,d.fst.fst.snd,d.fst.snd⟩
    have du := d.snd.fst.fst
    have dz := d.snd.snd
    rw [h.patch hu s t.dp du,
      h.patch (hu.inf (ha.hom.rel.rev.has_image Z)) s t.dp (du.infK (t.da.revK.imageK dz)),
      h.patch hy s t.dr d.snd.fst.snd, h.patch hz s t.dr dz]
    exact ha.hom.through (A.has_tri ..) (A.has_tri ..) (t.tri_le _) (h.has_smul m _)
      (A.bare_obj _) hu hz huy hzy
      (h.sep m (m.apart_obj t.dp)) (h.sep m (m.apart_obj t.dr))
      (h.sep m t.da) (h.sep m du) ((m.apart_obj dz.symm).symm)

theorem Generated.probeLaws (w : A.Generated) : A.ProbeLaws :=
  ⟨fun f => w.mobile.exists_sample f, fun h => h.variation w, A.csize_dual⟩

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
