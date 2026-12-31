module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Stitched

/-!
# Moving seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {F F' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]

theorem Guide.pre_sew (h : Guide Q A F P R a) (x : Fronds A) :
    (deltaAct A P Q R a).rev.image (h.dst.sew x) =
      flap A P Q (std (ev x h.src.left)) (zTab A Q F).lo := by
  rw [h.sew_eq,h.pre_stitch_flap (ev_has ..)]

namespace Tow

variable (s : Tow Q c R R' b) (hc : Admit c)
include s hc

/-- Shifting the first input shifts evaluation by the same principal. -/
theorem pre_sew (x : Fronds A) :
    (deltaAct A R Q R' b).rev.image (s.dst.sew x) = s.src.sew (shear hc x) := by
  obtain ⟨F,P,a,h⟩ := s.src.some_guide (A:=A)
  obtain ⟨_,_,_,k,t,e⟩ := h.slide s hc
  apply (pre_inj h.epic (s.row.act.rel.rev.has_image _) (s.src.sew_has _)).mp
  rw [← Cut.image_seq, ← Cut.rev_seq, ← h.row.act_seq s.row, ← e, t.row.act_seq k.row,
    Cut.rev_seq,Cut.image_seq,h.pre_sew,k.pre_sew]
  rw [t.row.pre_flap ((ev_has ..).map _) tab_lo_has (apart_zTab bs t.src.apart _).loK
    (apart_zTab bs t.dst.apart _).loK (apart_zTab bs t.fresh _).loK
    (t.dst.apart_ev x).symm.std.symm,std_pre,t.ev_shear hc t.inner x t.src.left t.dst.left]

end Tow

theorem shear_bot (hc : Admit c) : shear hc ⊥ = ⊥ := by
  apply fronds_ext; intro P i
  obtain ⟨_,_,j,s,k⟩ := hc.out i
  rw [s.ev_shear hc k _ i j,ev_bot,s.rel.rev.image_hi,Cut.ran_rev,s.hom.dom,ev_bot]

namespace Tow

variable (s : Tow Q c P R a) (hc : Admit c)
include s hc

theorem epic_delta : (deltaAct A P Q R a).Epic (delta A P Q) (delta A R Q) := by
  have k : (deltaAct A P Q R a).ker = s.src.sew (shear hc ⊤) := by
    rw [← s.pre_sew,s.dst.sew_top,s.row.act.rel.rev.image_lo,Cut.mulVal_rev]
  apply epic_of_gap s.row.act
  rw [Ivl.rk_eq_gap,k,← s.src.sew_bot,← s.dst.sew_top,← s.dst.sew_bot,
    ← shear_bot hc,s.src.sew_gap,← s.plus,add_right_comm,shear_gap]
  rw [shear_bot,s.dst.sew_gap]

theorem move (x : Fronds A) (hx : (zBox A R).Has X) (hy : (zBox A Q).Has Y)
    (i : Apart P Y) (j : Apart R Y) (r : Apart a Y) (d : Apart X Q) :
    s.src.sew (shear hc x) ≤ flap A P Q ((std a).rev.image X) Y ↔
      s.dst.sew x ≤ flap A R Q X Y := by
  rw [← s.pre_sew, ← s.row.pre_flap hx hy i j r d,
    pre_le (s.epic_delta hc) (s.dst.sew_has x) (has_flap hx hy)]

end Tow

/-- Gutter assay. -/
theorem Couple.ticket (p : Couple P Q) (x : Fronds A) (e : weight F = Q.w)
    (hy : (P.box A).Has b) (d : Apart b Q) :
    p.sew (shear (.tickets F) x) ≤ flap A P Q (std b) (zTab A Q F).lo ↔
      ev x p.left ≤ b := by
  obtain ⟨_,_,h⟩ := p.guide (A:=A) e
  rw [h.sew_eq,h.gutter (ev_has ..) hy (h.src.apart_ev _) d,
    h.ev_shear _ h.inner x h.src.left p.left,pre_le h.toEpic.epic (ev_has ..) hy]

/-- Payout. -/
theorem Couple.prize (p : Couple P Q) (z x : Fronds A) (e : weight F = Q.w) :
    p.sew z ≤ flap A P Q (std (ev x p.left)) (zTab A Q F).lo ↔
      shear (.tickets F) x (P.w+Q.w) ≤ z (P.w+Q.w) := by
  obtain ⟨_,_,h⟩ := p.guide (A:=A) e
  rw [h.sew_eq,h.gutter (ev_has ..) (ev_has ..) (h.src.apart_ev _) (p.apart_ev _),
    ← h.ev_shear (.tickets F) h.inner x h.src.left p.left,ev_le,h.sum]

/-- Two-way movement observes the pullback test through an arbitrary
parallel exterior cut, away from row parameters. The RHS no longer
mentions the particular cut on the row. -/
private theorem observe (hc : Admit c) (x : Fronds A) {Q' : Post G ι} {y : Cut S}
    (s : CutOp c P R a) (ka : Inside a) (t : CutOp c Q' Q b) (kb : Inside b)
    (ip : Inside P) (iq : Inside Q) (qp : Q.Pos) (p : Couple R Q')
    (d : Apart (Q,Q',b) (P,R,a,y))
    (hy : (R.box A).Has y) (e : weight F = Q.w) :
    a.image (ev x ip) ≤ y ↔
      p.sew (shear (.tickets F) x) ≤
        flap A R Q' (std y) ((std b).rev.image (zTab A Q F).lo) := by
  have u : Couple P Q := ⟨ip,iq,s.pos p.pl,qp,d.fst.symm.fst⟩
  have v : Couple P Q' := ⟨ip,p.right,u.pl,p.pr,d.fst.symm.snd.fst⟩
  have s₁ : Tow Q' c P R a := ⟨s,v,p,ka,d.snd.snd.fst.symm.snd.fst⟩
  have t₁ : Tow P c Q' Q b := ⟨t,v.flip,u.flip,kb,d.fst.symm.snd.snd.symm⟩
  have dy := d.snd.snd.snd
  have dx := d.snd.snd.fst.revK.imageK dy
  have aux {α : Type} [MulAction Sym α] {z : α} (k : Apart z (Q,Q',b)) :
      Apart z ((std b).rev.image (zTab A Q F).lo) :=
    k.snd.snd.std.revK.imageK (apart_zTab bs k.fst _).loK
  rw [s.hom.image_le_iff (ev_has ..) hy, ← u.ticket x e (s.rel.rev.has_image _) dx.symm.fst,
    ← s₁.move hc _ (hy.map _) (t.toEpic.std_epic.rel.rev.has_image _) (aux d.fst.symm)
      (aux d.snd.fst.symm) (aux d.snd.snd.fst.symm) dy.symm.snd.fst.symm.std.symm,
    std_pre]
  rw [u.sew_flip, v.sew_flip]
  conv_lhs => rw [flap_comm]
  conv_rhs => rw [flap_comm]
  rw [t₁.move hc _ tab_lo_has ((s.rel.rev.has_image _).map _)
    dx.symm.snd.fst.symm.std dx.symm.fst.symm.std dx.symm.snd.snd.symm.std
    (apart_zTab bs u.apart _).loK.symm]

theorem Post.inside_apart {α : Type*} [MulAction Sym α] {z : α} (h : Supported z) (w) :
    ∃ P : Post G ι, Inside P ∧ P.w = w ∧ Apart P z :=
  let ⟨P,e⟩ := Post.exists_w (G:=G) (ι:=ι) w
  let ⟨g,i,d⟩ := Inside.place P.supported h
  ⟨_,i,by simp [e],d⟩

theorem image_unique (hc : Admit c) (x : Fronds A)
    (s : CutOp c P R a) (t : CutOp c P' R b) (ka : Inside a) (kb : Inside b)
    (ir : Inside R) (ip : Inside P) (ip' : Inside P') :
    a.image (ev x ip) = b.image (ev x ip') := by
  have h := s.rel.has_image (ev x ip)
  have k := t.rel.has_image (ev x ip')
  by_cases n : ¬ R.Pos
  · have e := Post.thin (A:=A) n
    exact le_antisymm (h.2.trans (e.symm.trans_le k.1)) (k.2.trans (e.symm.trans_le h.1))
  replace n := not_not.mp n
  have test {y} (hy : (R.box A).Has y) : a.image (ev x ip) ≤ y ↔ b.image (ev x ip') ≤ y := by
    obtain ⟨Q,iq,q,d⟩ := Post.inside_apart (G:=G) (ι:=ι)
      ((P.supported.prod (R.supported.prod (a.supported.prod y.supported))).prod
        (P'.supported.prod (R.supported.prod (b.supported.prod y.supported)))) R.w
    obtain ⟨Q',ν,i,u,m,f⟩ := hc.into_apart iq d
    have g := (d.symm.prod f.symm).symm
    have qp : Q.Pos := by change Wide _; rw [q]; exact n
    obtain ⟨F,e⟩ := Wide.exists_weight (G:=G) (ι:=ι) qp
    have p : Couple R Q' := ⟨ir,i,n,u.pos qp,f.fst.snd.fst.symm.fst⟩
    rw [observe hc x s ka u m ip iq qp p g.fst hy e,
      observe hc x t kb u m ip' iq qp p g.snd hy e]
  exact le_antisymm ((test k).mpr le_rfl) ((test h).mp le_rfl)

theorem shear_range (hc : Admit c) {x : Fronds A} (h : x ≤ shear hc ⊤) :
    ∃ y, shear hc y = x := range_of_image hc x (fun s t => image_unique hc x s t) h

end OAI.NumberTheory.Langlands.BlochKato.Square
