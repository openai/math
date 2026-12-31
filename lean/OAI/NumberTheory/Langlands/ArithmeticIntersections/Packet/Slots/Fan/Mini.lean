module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Fan

/-!
# Microscopic transfer through the knot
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
  {P Q R : Chart G ι} {F : MP G ι}

namespace Fan

open Langlands

variable (h : A.Fan P Q R F) {f v : Profile G} {X T : MP G ι} {M a : Cut S}

include h

/-- `M` in `D`, in row X. View the test in R. -/
theorem gap_meter
    (hd : M ≤ A.tri P Q f)
    (hx : M ≤ (A.obj P).cyl (A.obj Q) (A.slot P X))
    (ht : A.rect P R X T ≤ A.tri P R v) :
    ((A.box P Q).rect (A.obj R) M (A.slot R T)).gap (A.row f P Q R F) ≤
      h.meter f v X := by
  have sep (B C : Chart G ι) (d : Apart B C) (Z : MP G ι) :
      Apart (A.obj B, A.slot B Z) C :=
    ((h.mobile.apart_obj d.symm).prod (h.mobile.apart_slot d.symm _)).symm
  have dq := sep _ _ h.pq X
  have dr := sep _ _ h.pr X
  have de := sep _ _ h.qr.symm T
  have dq' := (h.mobile.apart_obj dq).prod (h.mobile.apart_obj dq).hiK
  have dr' := (h.mobile.apart_obj dr).prod (h.mobile.apart_slot dr T)
  have de' := (h.mobile.apart_obj de).prod (h.mobile.apart_obj de).hiK
  have u : (A.box P Q).rect (A.obj R) M (A.slot R T) ≤
      (A.obj P).rect (A.box Q R) (A.slot P X)
        ((A.obj Q).rect (A.obj R) (A.obj Q).hi (A.slot R T)) := by
    unfold box
    rw [← Ivl.rect_assoc (h.mds.has_slot ..) (A.obj Q).has_hi (h.mds.has_slot ..)
      (A.bare_obj Q) (A.bare_obj R) dq' dr' de'.symm]
    exact Ivl.rect_mono _ _ hx le_rfl
  apply Cut.gap_mono_left
  refine le_inf (le_inf (Ivl.rect_mono _ _ hd (h.mds.has_slot ..).2)
    (u.trans ?_)) (u.trans ?_)
  · unfold box
    rw [Ivl.tensor_comm (A.obj Q), Ivl.rect_comm (A.obj Q),
      ← Ivl.rect_assoc (h.mds.has_slot ..) (h.mds.has_slot ..) (A.obj Q).has_hi
        (A.bare_obj R) (A.bare_obj Q) dr' dq' de']
    exact Ivl.rect_mono _ _ ht le_rfl
  · have l := ((A.obj Q).has_hi.rect (h.mds.has_slot R T)).2
    apply le_trans (b := (A.obj P).cyl (A.box Q R) (A.slot P X))
      (Ivl.rect_mono _ _ le_rfl l)
    rw [← Ivl.corect_lo_right (h.mds.has_slot ..)]
    exact Ivl.corect_mono _ _ (h.mds.slot_mono _ le_sup_right) (A.has_tri ..).1

variable (ha : a.Hom (A.obj P) Ivl.unit)
    (hs : Supports {P.wire} a) (ke : a.ker = A.slot P F)

omit h [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem sep {α : Type} [MulAction Sym α] {z : α} (d : Apart z P) :
    Supports {P.wire} a → Apart z a :=
  (apart_singleton.mpr (Chart.apart_right.mp d)).of_support (Local.singleton _)

include ha hs ke

theorem gap_transfer
    (hm : (A.box P Q).Has M) (dm : Apart R M)
    (hd : M ≤ A.tri P Q f)
    (hx : M ≤ (A.obj P).cyl (A.obj Q) (A.slot P X))
    (ht : A.rect P R X T ≤ A.tri P R v) :
    ((A.obj Q).rect (A.obj R) (((A.obj P).collapse (A.obj Q) a).image M)
      (A.slot R T)).gap (A.tri Q R f.dual) ≤ h.meter f v X := by
  have u := h.gap_meter hd hx ht
  have dq := (h.mobile.apart_obj h.pq).symm
  have iq := h.mobile.apart_obj dq
  have aq := sep dq hs
  have dr := ((h.mobile.apart_obj h.pr).prod (h.mobile.apart_slot h.pr T)).symm
  have de := ((h.mobile.apart_obj h.qr).prod (h.mobile.apart_slot h.qr T)).symm
  have mq := ((h.mobile.apart_obj dm.symm).prod (h.mobile.apart_slot dm.symm T)).symm
  have ir := h.mobile.apart_obj dr
  have ar := sep dr hs
  have ie := h.mobile.apart_obj de
  have ir' := ir.symm.fst.symm
  have ar' := ar.symm.fst.symm
  have ie' := ie.symm.fst
  have asc : A.box P Q ⊗ᵥ A.obj R = A.obj P ⊗ᵥ A.box Q R :=
    Ivl.tensor_assoc (A.bare_obj Q) (A.bare_obj R) iq.symm ir'.symm ie'
  have z : (A.obj P ⊗ᵥ A.box Q R).Has _ :=
    asc ▸ hm.rect (h.mds.has_slot R T)
  have d := h.target_sep f
  have col := ha.collapse (A.bare_obj _) iq aq
  rw [← col.image_rect hm (h.mds.has_slot R T) (A.bare_obj R)
      (ir.tensorI ie) ie (ir.wkK ir.supported_left.apart_unitI ar ie) mq,
    ha.wk_collapse (A.bare_obj _) iq aq (A.bare_obj _) ir' ar' ie']
  have e := ha.collapse_gap z (A.has_tri Q R f.dual) ((A.bare_obj Q).tensor (A.bare_obj R))
    (h.mobile.apart_obj d) (sep d hs)
  rw [ke] at e
  exact e.trans_le u

theorem gap_im (hm : (A.box P Q).Has M)
    {Y : Cut S} (hy : (A.obj Q).Has Y) (dy : Apart Y P) :
    (((A.obj P).collapse (A.obj Q) a).image M).gap Y =
      M.gap ((A.obj P).corect (A.obj Q) (A.slot P F) Y) := by
  have d := ((h.mobile.apart_obj h.pq).prod dy.symm).symm
  rw [ha.collapse_gap hm hy (A.bare_obj _) (h.mobile.apart_obj d) (sep d hs), ke]

theorem gap_im_lower (hm : (A.box P Q).Has M)
    (hx : M ≤ (A.obj P).cyl (A.obj Q) (A.slot P X))
    (hf : Disjoint X F) (hx' : X.mass ≤ P.width - R.width)
    {Y : Cut S} (hy : (A.obj Q).Has Y) (dy : Apart Y P) :
    (A.box P Q).size M - X.mass * (A.obj Q).size Y ≤
      (((A.obj P).collapse (A.obj Q) a).image M).gap Y := by
  rw [h.gap_im ha hs ke hm hy dy, Ivl.gap_eq_size_sub_size (A.box P Q)]
  have d := ((h.mobile.apart_obj h.pq).prod dy.symm).symm
  have d1 := h.mobile.apart_obj d
  have d2 := h.mobile.apart_slot d X
  have d3 := h.mobile.apart_slot d F
  apply sub_le_sub le_rfl
  apply le_trans (Ivl.size_mono _ (inf_le_inf hx le_rfl))
  have ix := h.mds.has_slot P X
  rw [Ivl.cyl_inf_corect ix (h.mds.has_slot ..) hy (A.bare_obj Q)
      (d1.prod (d2.prod d3)),
    (h.mds.add_split hf (by rw [h.cut]; linarith)).2, Ivl.cyl_lo,
    sup_eq_right.mpr (ix.rect hy).1]
  unfold box
  rw [Ivl.size_rect ix hy (A.bare_obj Q) (d1.prod d2), h.mds.size_slot]
  gcongr
  · exact hy.size_nonneg
  · simp

omit ha hs ke
variable [T2Space G] [Infinite ι]

theorem through_unit :
    ∃ a : Cut S, a.Hom (A.obj P) Ivl.unit ∧ Supports {P.wire} a ∧ a.ker = A.slot P F := by
  have l : (P.cut F).width ≤ 1 := by rw [Chart.width_cut, h.cut]; exact h.small
  obtain ⟨i,p,_,⟨hp,sp⟩,eq⟩ := h.freeRetract l
  have s := (h.mds.horizontal_proj P F).hom
  refine ⟨_, s.seq hp, (h.mobile.supports_proj P F).seqK sp, ?_⟩
  rw [← A.ker_proj]
  refine le_antisymm ?_ (Cut.ker_le_seq ..)
  have k := Cut.ker_le_seq (A.proj P F ≫ₖ p) i
  rwa [Cut.seq_assoc, eq, s.rel.seq_ident] at k

variable [A.DetectionLaws] {e : ℝ} {K : Chart G ι → Cut S}

/-- Charge one row for any deficit between corner rate and seed size. -/
theorem charge
    (hk : A.Invariant e K) (hq : Q.width = e)
    (hf : Disjoint X F) (hx : X.mass ≤ P.width - R.width)
    (ht : A.rect P R X T ≤ A.tri P R v) (htm : T.mass ≤ R.width)
    {l : ℝ} (hl : l ≤ T.mass) :
    let H := A.seed (A.gain f R.width T) l Q (K Q)
    (T.mass - l) * (A.corner f P.width e (A.cell X) K -
      X.mass * (A.obj Q).size H) ≤ h.meter f v X := by
  intro H
  obtain ⟨a,ha,hs,ke⟩ := h.through_unit
  let M := A.cspace f P Q (A.slot P X) (K Q)
  let M' := ((A.obj P).collapse (A.obj Q) a).image M
  have hx0 := h.mds.has_slot P X
  have hk0 := hk.has hq
  have ht0 := h.mds.has_slot R T
  have m := h.mobile
  have hm : (A.box P Q).Has M := (A.has_tri ..).inf (hx0.rect hk0)
  have hx1 : M ≤ (A.obj P).cyl (A.obj Q) (A.slot P X) :=
    inf_le_right.trans (Ivl.rect_mono _ _ le_rfl hk0.2)
  have dq := (m.apart_obj h.pq).symm
  have dp := m.apart_obj h.pr.symm
  have de := m.apart_obj h.qr.symm
  have hm' : (A.obj Q).Has M' :=
    (ha.collapse (A.bare_obj _) (m.apart_obj dq) (sep dq hs)).rel.has_image M
  have dm : Apart R M := (Apart.tri m h.pr.symm h.qr.symm _).infK
    (dp.rectK de (m.apart_slot h.pr.symm _) (hk.apart hq h.qr.symm))
  have dm' : Apart R M' :=
    (dp.wkK R.supported.apart_unitI (sep h.pr.symm hs) de).imageK dm
  have g := h.sample_trace (h.inv_cell R.width T) f (P := R) rfl
  have size : (A.obj R).size (A.slot R T) = T.mass := by
    rw [h.mds.size_slot, min_eq_right (htm.trans (le_max_left ..))]
  have w : A.Variation T.mass (A.gain f R.width T) :=
    size ▸ g.variation h.toGenerated
  have sh := w.seed_invariant hk l
  rw [h.readout (h.inv_cell ..) hk f (Chart.apart_iff.mp h.pq) rfl hq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (h.gap_im_lower ha hs ke hm hx1 hf hx (sh.has hq)
      (sh.apart hq h.pq).symm) (sub_nonneg.mpr hl))
  change (T.mass - l) * M'.gap H ≤ _
  have hmK : M' ≤ K Q := by
    apply Cut.gap_eq_zero.mp
    unfold M'
    rw [h.gap_im ha hs ke hm hk0 (hk.apart hq h.pq).symm]
    apply Cut.gap_eq_zero.mpr
    refine le_trans (b := (A.obj Q).cyl (A.obj P) (K Q)) ?_ ?_
    · apply inf_le_right.trans
      rw [Ivl.rect_comm]
      exact Ivl.rect_mono _ _ le_rfl hx0.2
    · rw [← Ivl.corect_lo_left _ hk0]
      exact Ivl.corect_mono _ _ (h.mds.has_slot ..).1 le_rfl
  apply le_trans <| le_sub_comm.mp
    ((w.viable Q).le_seed_penalty l hk0 hm' hmK)
  have val : A.gain f R.width T Q M' = A.csize f.dual Q R M' (A.slot R T) := by
    rw [A.csize_dual]
    exact g.read_self hm' (Chart.apart_iff.mp h.qr.symm) dm'
  rw [val]
  refine le_trans ?_ (h.gap_transfer (f := f) ha hs ke hm dm inf_le_left hx1 ht)
  unfold csize cspace box
  have d := (de.prod dm').symm
  rw [Ivl.gap_eq_size_sub_size (A.obj Q ⊗ᵥ A.obj R), Ivl.size_rect hm' ht0 (A.bare_obj R)
    ((m.apart_obj d).prod (m.apart_slot d _)).symm, size, mul_comm, inf_comm]

end Fan
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
