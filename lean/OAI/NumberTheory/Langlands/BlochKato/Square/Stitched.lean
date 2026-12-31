module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Guide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Amplification
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FoilRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.StationsClosure

/-!
# Independence of amplified stitch coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands Langlands

open Section Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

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

private theorem foil_tab (p : Q.Pos) (e : weight F = Q.w) : Foil 2 Q.wires (tab A Q F) := by
  have u : Q.wires = {Q.h.wire} ∪ {Q.v.wire} := by
    ext; simp [Post.wires,Post.h,Post.v,or_comm]
  rw [u]
  exact (Slots.Seams.foil (A:=A) bs (p false) (congrFun e false)).tensor
    (Slots.Seams.foil bs (p true) (congrFun e true)) (by simpa using Q.ne)


theorem Couple.apart_ev (h : Couple P Q) (x : Fronds A) : Apart (ev x h.left) Q :=
  (ev_apart h.right h.apart.symm x h.left).symm

private theorem transition (p : Couple P Q) (q : Couple P' R)
    (e : P.w = P'.w) (f : weight F = Q.w) (f' : weight F' = R.w)
    (iso : X.Iso (boosted A P Q F) (boosted A P' R F')) (inside : Inside X)
    {δ : ℝ} (δp : 0 < δ)
    (slot : ∀ i (U : MP G ι), U.mass < δ →
      X.image (boost A P Q F (P.slot A i U)) = boost A P' R F' (P'.slot A i U))
    (x : Fronds A) :
    X.image (boost A P Q F (ev x p.left)) = boost A P' R F' (ev x q.left) := by
  obtain ⟨s,hs,u⟩ := (((p.left.box (A:=A)).prod (q.left.box (A:=A))).prod
    (p.right.prod q.right)).prod inside
  simp only [supports_prod] at u
  have l := hs.image pkt
  have d := (Q.wires_apart).mpr p.apart.symm
  have d' := (R.wires_apart).mpr q.apart.symm
  obtain ⟨T,dt,ct,sm⟩ := (bs (A:=A)).exists_tests Set.infinite_univ δp
  let pair (i : Bool) U := (P.slot A i U, P'.slot A i U)
  let H := insert (ev x p.left,ev x q.left) (⋃ i, pair i '' T)
  have ch : H.Countable := (Set.countable_iUnion (fun i => ct.image (pair i))).insert _
  obtain ⟨b,bi,bt,k⟩ := (dataOk (A:=A)).sat.replay_iso (foil_tab p.pr f) (foil_tab q.pr f')
    (P.bare_box A) (P'.bare_box A) (d.boxP bs) (d'.boxP bs) iso l
    ((Q.supports_iff l).mp u.1.2.1) ((R.supports_iff l).mp u.1.2.2)
    u.1.1.1 u.1.1.2 u.2 ch
  have t : Twin A P P' b := by
    apply twin_test bs dt bi
    intro i U m
    exact (k _ _ (.inr (Set.mem_iUnion.mpr ⟨i,U,m,rfl⟩))
      (P.has_slot bs ..) (P'.has_slot bs ..) (d.slotP bs ..)
      (d'.slotP bs ..)).mpr (slot i U (sm U m).1)
  exact (k _ _ (.inl rfl) (ev_has ..) (ev_has ..)
    ((Q.wires_apart).mpr (p.apart_ev x).symm)
    ((R.wires_apart).mpr (q.apart_ev x).symm)).mp (ev_twin x p.left q.left e t ⟨_,hs,bt⟩)

def Guide.stitched (h : Guide Q A F P R a) (x : Fronds A) :=
  h.stitcher.image (boost A P Q F (ev x h.src.left))

theorem Guide.stitched_flip (h : Guide Q A F P R a) (k : Guide R A F' P' Q b)
    (x : Fronds A) : h.stitched x = k.stitched x := by
  have e : P.w = P'.w := by rw [h.sum,k.sum,add_comm]
  let δ := min (min (Q.w false) (Q.w true)) (min (R.w false) (R.w true))
  have v : 0 < δ := lt_min (lt_min (h.dst.pr _) (h.dst.pr _)) (lt_min (h.dst.pl _) (h.dst.pl _))
  have u := k.iso
  rw [delta_comm] at u
  have i : Inside (h.stitcher ≫ₖ k.stitcher.rev) :=
    (h.inside.prod k.inside).imp (by
      intro g hg; rw [Prod.smul_mk,Prod.mk.injEq] at hg
      rw [Cut.smul_seq,Cut.smul_rev,hg.1,hg.2])
  have slot (i) (U : MP G ι) (hu : U.mass < δ) :
      (h.stitcher ≫ₖ k.stitcher.rev).image (boost A P Q F (P.slot A i U)) =
      boost A P' R F' (P'.slot A i U) := by
    simp only [δ,lt_min_iff] at hu
    have q : U.mass < Q.w i := by cases i; exact hu.1.1; exact hu.1.2
    have r : U.mass < R.w i := by cases i; exact hu.2.1; exact hu.2.2
    rw [Cut.image_seq,h.slot_stitch i r,(h.dst.laws (A:=A)).slot_comm i r q,
      ← k.slot_stitch i q,u.rev_image_image (boost_has (P'.has_slot bs ..))]
  have s := transition h.src k.src e h.wt k.wt (h.iso.seq u.rev) i v slot x
  unfold Guide.stitched
  rw [← s,Cut.image_seq,u.image_rev_image (h.iso.rel.has_image _)]

theorem Guide.stitched_same (h : Guide Q A F P R a) (k : Guide Q A F' P' R b)
    (x : Fronds A) : h.stitched x = k.stitched x := by
  obtain ⟨_,_,_,t⟩ := h.dst.flip.some_guide (A:=A)
  rw [h.stitched_flip t,k.stitched_flip t]

theorem Couple.exists_sew (p : Couple R Q) (x : Fronds A) :
    ∃ Y, ∀ {F P a} (h : Guide Q A F P R a), Y = h.stitched x :=
  let ⟨_,_,_,h⟩ := p.some_guide (A:=A)
  ⟨_, fun k => h.stitched_same k x⟩

/-- Evaluation on a seam. -/
def Couple.sew (p : Couple R Q) (x : Fronds A) := (p.exists_sew x).choose

theorem Guide.sew_eq (h : Guide Q A F P R a) (x : Fronds A) :
    h.dst.sew x = h.stitcher.image (boost A P Q F (ev x h.src.left)) :=
  (h.dst.exists_sew x).choose_spec h

namespace Couple

variable (p : Couple P Q)

theorem sew_flip (x : Fronds A) : p.sew x = p.flip.sew x := by
  obtain ⟨_,_,_,h⟩ := p.some_guide (A:=A)
  obtain ⟨_,_,_,k⟩ := p.flip.some_guide (A:=A)
  rw [h.sew_eq,k.sew_eq]
  exact h.stitched_flip k x

theorem sew_has (x : Fronds A) : (delta A P Q).Has (p.sew x) := by
  obtain ⟨_,_,_,h⟩ := p.some_guide (A:=A)
  rw [h.sew_eq]
  exact h.iso.rel.has_image _

theorem sew_gap (x y : Fronds A) :
    (p.sew x).gap (p.sew y) = ZRank.lead 2 (Langlands.gap (y (P.w+Q.w)) (x (P.w+Q.w))) := by
  obtain ⟨_,_,_,h⟩ := p.some_guide (A:=A)
  rw [h.sew_eq,h.sew_eq,h.iso.gap_image (boost_has (ev_has ..)) (boost_has (ev_has ..)),
    h.src.gap h.wt (ev_has ..) (ev_has ..) (h.src.apart_ev x) (h.src.apart_ev y),
    gap_ev,h.sum]

theorem sew_le (x y : Fronds A) :
    p.sew x ≤ p.sew y ↔ y (P.w+Q.w) ≤ x (P.w+Q.w) := by
  rw [← Cut.gap_eq_zero, sew_gap]
  simp

theorem sew_top : p.sew (⊤ : Fronds A) = (delta A P Q).lo := by
  obtain ⟨_,_,_,h⟩ := p.some_guide (A:=A)
  rw [h.sew_eq,ev_top,boost,Ivl.ampSub_lo,h.iso.image_lo]


theorem sew_bot : p.sew (⊥ : Fronds A) = (delta A P Q).hi := by
  obtain ⟨_,_,_,h⟩ := p.some_guide (A:=A)
  rw [h.sew_eq,ev_bot,boost,Ivl.ampSub_hi,h.iso.image_hi]

theorem sew_rank (x : Fronds A) :
    (delta A P Q).hi.gap (p.sew x) = ZRank.lead 2 (rk (x (P.w+Q.w))) := by
  rw [← sew_bot p,sew_gap]
  simp [Langlands.gap]

theorem sew_inf (x y : Fronds A) : p.sew (x ⊓ y) = p.sew x ⊔ p.sew y := by
  obtain ⟨_,_,_,h⟩ := p.some_guide (A:=A)
  rw [h.sew_eq,h.sew_eq,h.sew_eq,ev_inf,
    ← h.iso.image_sup (boost_has (ev_has ..))]
  unfold boost
  rw [Ivl.ampSub_sup _ (bare_zTab ..) (apart_zTab bs (h.src.apart_ev x) _).symm
    (apart_zTab bs (h.src.apart_ev y) _).symm]

open _root_.Filter Topology

theorem sew_iInf_le {κ : Type} {x : κ → Fronds A}
    (hy : (delta A P Q).lo ≤ Y) (h : ∀ i, p.sew (x i) ≤ Y) :
    p.sew (⨅ i, x i) ≤ Y := by
  let B := {z : Fronds A // p.sew z ≤ Y}
  have : Nonempty B := ⟨⊤, (p.sew_top.trans_le hy)⟩
  have : IsCodirectedOrder B := ⟨fun a b => ⟨⟨a.val ⊓ b.val, by
    rw [sew_inf]; exact sup_le a.prop b.prop⟩, inf_le_left (a:=a.val), inf_le_right (b:=b.val)⟩⟩
  let w := P.w + Q.w
  let z := ⨅ i : B, i.val
  have m : z ≤ ⨅ i, x i := le_iInf fun i => iInf_le (fun b : B => b.val) ⟨_,h i⟩
  apply le_trans ((p.sew_le _ _).mpr (m w))
  apply Cut.gap_nonpos.mp
  by_contra! n
  obtain ⟨r,rp,t⟩ := ZRank.exists_pos_lead_lt n
  have := RankMetric.infConvergenceClass (Leaf A w)
  have u : Tendsto (fun i : B => i.val w) atBot (𝓝 (z w)) := by
    rw [show z w = ⨅ i : B, i.val w from iInf_apply ..]
    exact tendsto_atBot_iInf (fun _ _ h => h w)
  have v : Tendsto (fun i : B => Langlands.gap (i.val w) (z w)) atBot (𝓝 0) :=
    (gap_self (z w)) ▸ (continuous_gap.tendsto _).comp (u.prodMk_nhds tendsto_const_nhds)
  obtain ⟨i,s⟩ := (v.eventually (gt_mem_nhds rp)).exists
  have k := t.trans_le (Cut.gap_anti_right i.prop (p.sew z))
  rw [sew_gap,ZRank.lead_lt_lead] at k
  exact k.asymm s

end Couple

end OAI.NumberTheory.Langlands.BlochKato.Square
