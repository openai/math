module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Deck.DeckAction

/-!
# Detection via a passive seam probe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots.Deck

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {D L : A.Deck} {Q : Chart G ι} {a : Cut S}

/-- Passive augmentation of the seam slot on the right. -/
abbrev zTrace (D : A.Deck) (Q X) :=
  ((A.obj D.P).amp (A.zObj 1 Q)).cyl (D.I.map (zStd 1)) (A.deltaSlot 1 Q D.P X)

lemma zRep_trace (D : A.Deck) (Q X) :
    (D.zTrace Q X).ZRep (fun i => D.trail Q (D.trace Q ((lens G).f i) X)) := by
  unfold zTrace
  rw [A.deltaSlot_eq,A.delta_comm]
  exact ((A.zRep_zObj ..).amp _).cyl (.std ..)
    ((A.zRep_hi_delta ..).inf ((A.zRep_zObj ..).ampSub ..))

namespace Flank

variable (d : D.Flank Q)
include d

omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry] in
lemma ok {c} (w : Coat Q c) : D.obj.AmpOK (k := 1) c :=
  ⟨w.bare,w.apart d.apart⟩

omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry] in
lemma zshuffle {c : Ivl (zoom S 1)} (w : Coat Q c) :
    (A.obj D.P).amp c ⊗ᵥ D.I.map (zStd 1) = D.obj.amp c := by
  unfold obj Ivl.amp
  rw [Ivl.map_tensor]
  exact Ivl.tensor_right_comm w.bare (D.bare.map _)
    (w.ok D.gen.mobile d.dp).d.symm D.d.stdIvl.symm.stdIvl (w.apart d.di).stdIvl

lemma has_zTrace (X) : (D.obj.amp (A.zObj 1 Q)).Has (D.zTrace Q X) := by
  rw [← d.zshuffle (D.gen.mobile.coat ..)]
  exact ((A.sub_delta 1 D.P Q).within.has
    ((A.delta_comm 1 Q D.P) ▸ A.has_deltaSlot ..)).cyl _

omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry] in
lemma zshuffle_slot {c : Ivl (zoom S 1)} (w : Coat Q c) (X) :
    ((A.obj D.P).amp c).cyl (D.I.map (zStd 1)) ((A.obj D.P).ampSub c (A.slot D.P X)) =
      D.obj.ampSub c (D.flag X) := by
  unfold Ivl.ampSub flag slotIn obj
  rw [Ivl.map_tensor,Cut.map_cyl]
  exact Ivl.cyl_shuffle ((D.gen.mds.has_slot ..).map _) w.bare (D.bare.map _)
    ((w.ok D.gen.mobile d.dp).d.prod (w.apart (D.gen.mobile.apart_slot d.dp X)).stdCut)
    (D.d.symm.stdIvl.symm.stdIvl.prod (D.dslot X).symm.stdIvl.symm.stdCut) (w.apart d.di).stdIvl

omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry] in
lemma zapart {c : Ivl (zoom S 1)} (w : Coat Q c) :
    Apart (D.I.map (zStd 1)) ((A.obj D.P).amp c) :=
  D.d.symm.stdIvl.symm.stdIvl.tensorI (w.apart d.di).stdIvl.symm

lemma fill (h : A.Seams) {X F : MP G ι} (x : X.mass < Q.width) (e : F.mass = Q.width)
    (r : Disjoint X F) (l : X.mass + F.mass < D.P.width) :
    D.zTrace Q X ⊔ (D.obj.amp (A.zTab 1 Q F)).lo =
      D.obj.ampSub (A.zTab 1 Q F) (D.flag X) := by
  have dp := Chart.apart_iff.mp d.dp
  have q := X.mass_nonneg.trans_lt x
  have x' : X.mass < D.P.width := by linarith
  let w := h.mobile.tab 1 Q F
  rw [zTrace,h.deltaSlot_comm dp x x',← d.zshuffle w,← d.zshuffle_slot w X,
    ← h.fill_deltaSlot dp.symm q e r l]
  exact ((Ivl.IsQuot.refl _).tensor (h.mds.quot_tab ..)).fill_cyl
    ((A.sub_delta ..).within.has (A.has_deltaSlot ..)) (D.bare.map _)
    (d.zapart (h.mobile.coat ..)) (d.zapart w)
    ((D.apart.deltaSlot h.mobile _ d.di.symm _).symm.stdIvl.symm)

end Flank

namespace Scan

variable (s : Scan D L a Q)
include s

lemma image_zTrace (X) :
    (D.obj.ampRel L.obj (A.zObj 1 Q) a).image (D.zTrace Q X) ≤ L.zTrace Q X :=
  (((A.zRep_zObj ..).ampRel ..).image (D.zRep_trace ..)).le (L.zRep_trace ..)
    (.of_forall fun _ => s.image_trace ..)

lemma pass (h : A.Seams) {X F : MP G ι} (x : X.mass < Q.width) (e : F.mass = Q.width)
    (r : Disjoint X F) (ld : X.mass + F.mass < D.P.width) (ll : X.mass + F.mass < L.P.width) :
    D.Pass L a X := by
  have q := X.mass_nonneg.trans_lt x
  let v := h.mobile.coat 1 Q
  let w := h.mobile.tab 1 Q F
  have c : (A.zTab 1 Q F).rk ≠ 0 := by
    rw [h.mds.rk_zTab _ _ q e]
    simpa using (ZRank.pow_m_pos (k := 1)).ne'
  have dx := w.apart (s.d.apart_flag X)
  rw [Pass, ← (s.l.ok w).le_iff c (s.hom.rel.has_image _) (L.has _)
    ((w.apart s.apart).imageK dx) (w.apart (s.l.apart_flag X)),
    ← (s.d.ok w).image (s.l.ok w) (w.apart s.apart) s.hom.rel (D.has X) dx,
    ← s.d.fill h x e r ld,← s.l.fill h x e r ll]
  have f := (h.mds.quot_tab Q 1 F).fwd
  have g (D : A.Deck) : (D.obj.amp (A.zObj 1 Q)).Fwd (D.obj.amp (A.zTab 1 Q F)) :=
    (Ivl.Fwd.refl _).tensor f
  have sq := ((g D).sq (g L) ((s.d.ok v).hom (s.l.ok v) (v.apart s.apart) s.hom)
      ((s.d.ok w).hom (s.l.ok w) (w.apart s.apart) s.hom)).mpr
    ((Ivl.Fwd.refl _).wk (.refl _) f le_rfl)
  rw [← (g D).image_step (s.d.has_zTrace X),← (g L).image_step (s.l.has_zTrace X),
    ← Cut.image_seq,← sq,Cut.image_seq]
  exact Cut.image_mono le_rfl (s.image_zTrace X)

end Scan

lemma Scout.pass [Infinite ι] (s : Scout D L a) (h : A.Seams) : ∀ X, D.Pass L a X := by
  apply pass_all s.hom
  intro hd hl X hx
  obtain ⟨Q,q,d⟩ := ((D.P.supported.prod D.I.supported).prod
    ((L.P.supported.prod L.I.supported).prod a.supported)).external G ι
      (min D.P.width L.P.width / 3)
  have scan : Scan D L a Q :=
    ⟨s,⟨d.fst.fst,d.fst.snd⟩,⟨d.snd.fst.fst,d.snd.fst.snd⟩,d.snd.snd⟩
  have x : X.mass < Q.width := q.symm ▸ hx
  obtain ⟨f,e⟩ := exists_profile_mass G (X.mass_nonneg.trans x.le)
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset X.support
  have e : (Finsupp.single i f : MP G ι).mass = Q.width := by simpa
  have l : X.mass + (Finsupp.single i f : MP G ι).mass < min D.P.width L.P.width := by
    linarith [X.mass_nonneg]
  obtain ⟨dp,dq⟩ := lt_min_iff.mp l
  exact scan.pass h x e (MP.disjoint_single hi f) dp dq

end Slots.Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
