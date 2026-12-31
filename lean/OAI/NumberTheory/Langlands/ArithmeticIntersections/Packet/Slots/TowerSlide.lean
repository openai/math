module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TowerDivisor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Slide

/-!
# Sliding a divisor across a seam
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {F : MP G ι} {W : Chart G ι → Cut S} {x y : Cut S}
variable {D E : A.Divisor} {X : MP G ι}

namespace Tower

variable (t : A.Tower P Q)
include t

variable [Infinite ι]

lemma laws : A.DeltaLaws P Q := t.toSeams.deltaLaws' t.ne t.p t.q

lemma send (s : A.Tower R Q)
    (x : A.Act Q P R a) (d : D.Rep P R a) (c : D.Clean X) (hr : X.mass < R.width) :
    (A.deltaAct 1 P Q R a).image (A.deltaSlot 1 P Q X) = A.deltaSlot 1 R Q X := by
  have hp : X.mass < P.width := by linarith [d.width,D.nonneg]
  apply Ivl.eq_of_le_of_size_ge (I := A.delta 1 R Q) (x.deltaSlot_le ..)
  rw [(x.subaction _).hom.size_image (A.has_deltaSlot ..), t.laws.slot_size hp,s.laws.slot_size hr,
    x.ker_shadow,d.ker]
  have e : D.deg ≤ (P.cut X).width := by rw [Chart.width_cut]; linarith [d.width]
  have et : A.deltaSlot 1 P Q X ⊓ A.shadow P Q (D P) = (A.delta 1 P Q).lo := by
    rw [inf_comm,deltaSlot_eq]
    change A.shadow P Q (D P) ⊓ A.shadow P Q (A.slot P X) = _
    rw [← t.shadow_inf (D.has P) (t.mds.has_slot ..) (D.apart t.d.symm)
      (t.mobile.apart_slot t.d.symm _), c.inf t.mds e]
    rw [shadow,Ivl.ampSub_lo,← A.lo_delta]
    exact inf_eq_right.mpr (Ivl.le _)
  rw [et,Ivl.size_lo,sub_zero]

end Tower

variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] [Replay S 1]

/-- Two representatives of one divisor, on opposite axes. -/
structure SlidePair (A : Slots G ι S) (D : A.Divisor) (P Q R T : Chart G ι)
    (a b : Cut S) : Prop extends A.Duo P R a Q T b, A.Stations where
  da : D.Rep P R a
  db : D.Rep Q T b

namespace SlidePair

variable (s : A.SlidePair D P Q R T a b)
include s

section
omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry] [Uncountable ι]
  [A.DetectionLaws] [A.ArrowLaws] [Replay S 1]

lemma start : A.Tower P Q :=
  ⟨s.toStations,D.nonneg.trans_lt s.da.lt,D.nonneg.trans_lt s.db.lt,s.at₁.dp.symm⟩

lemma ltower : A.Tower P T :=
  ⟨s.toStations,s.start.p,s.db.pos,s.at₂.dp.symm⟩

lemma rtower : A.Tower R Q :=
  ⟨s.toStations,s.da.pos,s.start.q,s.at₁.dr.symm⟩

end

omit [A.ArrowLaws] in
lemma junction :
    Cut.Junction (A.delta 1 P Q) (A.delta 1 P T) (A.delta 1 R Q)
      (A.deltaAct 1 Q P T b) (A.deltaAct 1 P Q R a) := by
  constructor
  · rw [A.delta_comm 1 P Q,A.delta_comm 1 P T]
    exact s.flip.at₁.epic _ s.db.good
  · exact s.at₁.epic _ s.da.good
  · rw [← s.start.flip.over_eq_ker s.flip.at₁ s.db,← s.start.over_eq_ker s.at₁ s.da]
    exact (s.start.comm (D.invariant _)).symm

abbrev flipMap (_ : A.SlidePair D P Q R T a b) :=
  (A.deltaAct 1 Q P T b).rev ≫ₖ A.deltaAct 1 P Q R a

omit [A.ArrowLaws] in
lemma bridge :
    (A.peak P T).BridgeOn (A.peak R Q) {i | D.Onto i} s.flipMap := by
  refine ⟨s.junction.iso,_,lt_min s.da.pos s.db.pos,?_⟩
  rintro X hx ⟨i,hi,f,hX⟩
  have c : D.Clean X := hX ▸ (show D.Onto i from hi).clean s.mds f
  obtain ⟨hr,ht⟩ := lt_min_iff.mp hx
  have hp : X.mass < P.width := by linarith [s.da.width,D.nonneg]
  have hq : X.mass < Q.width := by linarith [s.db.width,D.nonneg]
  change Cut.image (_ ≫ₖ _) (A.deltaSlot 1 P T X) = _
  rw [s.ltower.laws.slot_comm hp ht, ← s.start.flip.send s.ltower.flip s.flip.at₁ s.db c ht,
    s.junction.image, ← s.start.laws.slot_comm hp hq]
  exact s.start.send s.rtower s.at₁ s.da c hr

lemma transport (E : A.Divisor) :
    s.flipMap.image (A.over E P T) = A.over E R Q := by
  have inf : Set.Infinite {i | D.Onto i} := by
    exact infinite_of_countable_compl (D.countable s.toScene)
  have e : R.width + Q.width = P.width + T.width := by rw [s.da.width,s.db.width]; ring
  rw [over,over,e]
  exact s.bridge.image_ridge (E.invariant _) inf s.ltower.models (by rw [← e]; exact s.rtower.models)

omit [A.ArrowLaws] in
lemma continuation :
    s.flipMap ≫ₖ A.deltaAct 1 Q R T b = A.deltaAct 1 P T R a := by
  have l := s.junction.iso.rel.seq (s.flip.at₂.subaction' 1).hom.rel
  refine s.junction.left.cancel l (s.at₂.subaction _).hom.rel ?_
  rw [← Cut.seq_assoc,s.junction.w,s.interchange]

end SlidePair

lemma SlidePair.slide {L : Chart G ι} {c : Cut S}
    (s : A.SlidePair D P Q R T a b)
    (dc : A.Duo R L c Q T b) (he : E.deg < R.width) (hd : D.deg < L.width) :
    E P ≤ (a ≫ₖ c).ker ↔ c.image (E R) ≤ D L := by
  have he' : E.deg < P.width := by linarith [s.da.width,D.nonneg]
  have l : A.Tower L Q := ⟨s.toStations,D.nonneg.trans_lt hd,s.start.q,dc.at₁.dr.symm⟩
  have k : (A.deltaAct 1 Q L T b).ker = A.shadow L Q (D L) := by
    rw [← l.flip.over_eq_ker dc.flip.at₂ s.db, ← l.comm (D.invariant _), l.over_divisor hd]
  set v := s.flipMap ≫ₖ A.deltaAct 1 R Q L c
  have ev : v ≫ₖ A.deltaAct 1 Q L T b = A.deltaAct 1 P T L (a ≫ₖ c) := by
    rw [show v = s.flipMap ≫ₖ _ from rfl, Cut.seq_assoc, dc.interchange,
      ← Cut.seq_assoc,s.continuation,← s.at₂.seq_deltaAct _ dc.at₂]
  have hv : v.Hom (A.delta 1 P T) (A.delta 1 L Q) :=
    s.junction.iso.hom.seq (dc.at₁.subaction _).hom
  rw [← s.ltower.kill_iff (s.at₂.seq dc.at₂) he', ← ev, Cut.ker_seq, k,
    ← hv.image_le_iff (s.ltower.has _) (has_shadow _ (D.has L)),
    show v = s.flipMap ≫ₖ _ from rfl,Cut.image_seq,s.transport]
  exact s.rtower.test_iff dc.at₁ (D.has L) (D.apart dc.at₁.dr) he

lemma Stations.slide (h : A.Stations) : A.Slide := by
  intro D E P R L a c da hc he hd
  have supp : Supported ((P,R,a),(R,L,c)) :=
    (P.supported.prod (R.supported.prod (Cut.supported _))).prod
      (R.supported.prod (L.supported.prod (Cut.supported _)))
  obtain ⟨Q,q,dq⟩ := supp.external G ι (1+D.deg)
  obtain ⟨T,t,dt⟩ := supp.external G ι 1
  obtain ⟨b,db,d⟩ := D.fresh_rep_to h.toScene dq.symm dt.symm (by rw [q,t,add_sub_cancel_right])
    (by rw [t]; exact zero_lt_one)
  have w := (dq.symm.prod (dt.symm.prod d)).symm
  have s : A.SlidePair D P Q R T a b :=
    ⟨⟨h.toGenerated,da.good.horizontal,db.good.horizontal,w.fst.symm⟩,h,da,db⟩
  exact s.slide ⟨h.toGenerated,hc,db.good.horizontal,w.snd.symm⟩ he hd

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
