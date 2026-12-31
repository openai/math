module

public import OAI.NumberTheory.Langlands.BlochKato.Square.ForkPieces
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Relative cutter restriction and comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {M : Age.Score G} {f : Age G}

namespace Post
variable (P)

theorem tile_proj (h : A.Seams) (i) {U : MP G ι} {j : ι} (hu : U j = 0) (s t) :
    (P.proj A (Pi.single i U)).image (P.tile A j s t) =
      (P.cut (Pi.single i U)).tile A j s t := by
  rw [P.tile_eq,tile_eq]
  cases i
  · rw [P.panel_comm, (P.cut _).panel_comm]
    exact P.panel_proj h _ (epoch_add_sup _ hu _) _
  · exact P.panel_proj h _ (epoch_add_sup _ hu _) _

variable [Infinite ι] (h : A.Seams)
include h

private theorem triAge_cut_single (i) (U : MP G ι) (f) :
    (P.cut (Pi.single i U)).triAge A f =
      P.triAge A f ⊔ P.kernel A (Pi.single i U) := by
  rw [← P.image_proj h _ (P.has_triAge ..)]
  have e := P.epic_proj h (Pi.single i U)
  refine le_antisymm ?_ (e.triAge h f)
  refine triAge_le_of _ h.toGenerated (Set.infinite_univ.sdiff U.support.finite_toSet)
    (e.rel.has_image _).1 fun j hj s t st => ?_
  rw [← P.tile_proj h i (Finsupp.notMem_support_iff.mp hj.2)]
  exact Cut.image_mono_right (P.tile_le_triAge _ j st)

theorem triAge_cut (F) (f) :
    (P.cut F).triAge A f = P.triAge A f ⊔ P.kernel A F := by
  have e : F = Pi.single false (F false) + Pi.single true (F true) :=
    funext (by rintro (_|_) <;> simp)
  rw [e, ← P.cut_cut,triAge_cut_single _ h,triAge_cut_single _ h,kernel_cut,sup_assoc,
    sup_eq_right.mpr (P.kernel_mono h le_self_add)]

end Post

theorem Epic.size_ker (ha : Epic A P Q a) (h : A.Seams) :
    (P.box A).size a.ker = vol P.w - vol Q.w := by
  have e := ha.hom.rank_nullity
  rw [ha.ran,Ivl.size_hi,P.rk_box h,Q.rk_box h] at e
  exact eq_sub_of_add_eq e

theorem Epic.ker_eq_triAge (ha : Epic A P Q a)
    (h : Payload A M) (hf : 0 ≤ f) (hw : Q.w = P.w - Surface.moment f)
    (le : P.triAge A f ≤ a.ker) : a.ker = P.triAge A f := by
  refine ((P.box A).eq_of_le_of_size_ge le ?_).symm
  rw [ha.size_ker h.toSeams,hw]
  exact h.triAge_lower P hf

namespace Cutter

theorem pos_in (ha : Cutter A f P Q a) (hf : 0 ≤ f) : P.Pos := by
  intro i
  have e := ha.pos i
  rw [ha.width,Pi.sub_apply] at e
  have k := Surface.moment_mono hf
  rw [map_zero] at k
  exact e.trans_le (sub_le_self _ (k i))

variable [Infinite ι] (h : Payload A M) (hf : 0 ≤ f)
include h hf

omit h hf [Infinite ι] in
private theorem width_cut (ha : Cutter A f P Q a) (F) :
    (Q.cut F).w = (P.cut F).w - Surface.moment f := by
  rw [Q.w_cut,P.w_cut,ha.width,sub_right_comm]

theorem ker_cut (ha : Cutter A f P Q a) (F) :
    (restrict A Q a F).ker = (P.cut F).triAge A f := by
  have e := ha.toEpic.cut h.toSeams F
  refine e.ker_eq_triAge h hf (ha.width_cut F) ?_
  rw [P.triAge_cut h.toSeams, ← ha.ker]
  exact sup_le (Cut.ker_le_seq ..) e.rel.lo_le_ker

theorem cut (ha : Cutter A f P Q a) {F} (hp : (Q.cut F).Pos) :
    Cutter A f (P.cut F) (Q.cut F) (restrict A Q a F) :=
  ⟨ha.toEpic.cut h.toSeams _,ha.ker_cut h hf _,ha.width_cut _,hp⟩

theorem preimage_kernel (ha : Cutter A f P Q a) (F) :
    a.rev.image (Q.kernel A F) = P.kernel A F ⊔ a.ker := by
  rw [← ker_restrict, ha.ker_cut h hf, P.triAge_cut h.toSeams, sup_comm,ha.ker]

theorem kernel_eq (ha : Cutter A f P Q a) (F) :
    a.image (P.kernel A F) = Q.kernel A F := by
  rw [← ha.epic.image_rev_image (Q.has_kernel h.toSeams _),ha.preimage_kernel h hf,
    ← ha.hom.rev_image_image (P.has_kernel h.toSeams _),
    ha.epic.image_rev_image (ha.rel.has_image _)]

theorem slot_eq (ha : Cutter A f P Q a) (i X) :
    a.image (P.slot A i X) = Q.slot A i X := by
  rw [← P.kernel_single h.toSeams,ha.kernel_eq h hf,Q.kernel_single h.toSeams]

end Cutter

/-- Compare epics with same kernel linked by a twin, assuming both map
slots onto slots. -/
theorem Epic.match_twin (h : A.Seams) {T : Post G ι} {c}
    (ha : Epic A P Q a) (hb : Epic A R T b) (hc : Twin A P R c)
    (ker : c.image a.ker = b.ker)
    (aslot : ∀ i X, a.image (P.slot A i X) = Q.slot A i X)
    (bslot : ∀ i X, b.image (R.slot A i X) = T.slot A i X) :
    ∃ d, Twin A Q T d ∧ Cut.Sq a c d b := by
  have j : Cut.Junction _ _ _ a (c ≫ₖ b) :=
    ⟨ha.epic,(hc.epic.seq hb).epic,by
      rw [Cut.ker_seq,←ker,hc.iso.rev_image_image ha.rel.has_ker]⟩
  refine ⟨_,twin_of_iso h j.iso (fun i X => ?_),j.w⟩
  rw [← aslot,j.image,Cut.image_seq,hc.slot_eq h,bslot]

/-- Twins available at equal widths. -/
def HasTwins (A : Slots G ι S) :=
  ∀ ⦃P Q : Post G ι⦄, P.w = Q.w → ∃ a, Twin A P Q a

namespace Cutter
variable [Infinite ι] (h : Payload A M) (hf : 0 ≤ f)
variable {T : Post G ι}
include h hf

theorem match_twin (ha : Cutter A f P Q a) (hb : Cutter A f R T b)
    {c} (hc : Twin A P R c) :
    ∃ d, Twin A Q T d ∧ Cut.Sq a c d b :=
  ha.toEpic.match_twin h.toSeams hb.toEpic hc
    (by rw [ha.ker,hb.ker,hc.triAge_eq h.toSeams]) (ha.slot_eq h hf) (hb.slot_eq h hf)

private theorem column (t : HasTwins A)
    (ha : Cutter A f P Q a) (hb : Cutter A f R T b)
    {F} (hw : (R.cut F).w = P.w) :
    ∃ c d, Twin A (R.cut F) P c ∧ Twin A (T.cut F) Q d ∧
      Cut.Sq b (R.proj A F ≫ₖ c) (T.proj A F ≫ₖ d) a := by
  have hp : (T.cut F).Pos := by
    intro i
    rw [hb.width_cut,hw,←ha.width]
    exact ha.pos _
  obtain ⟨c,hc⟩ := t hw
  obtain ⟨d,hd,s⟩ := (hb.cut h hf hp).match_twin h hf ha hc
  exact ⟨c,d,hc,hd,(hb.sq h.toSeams F).paste_vert s⟩

theorem fork_image (t : HasTwins A)
    (ha : Cutter A f P Q a) (hb : Cutter A f R T b) (g) :
    Fork A Q (a.image (P.triAge A g)) T (b.image (R.triAge A g)) := by
  intro F hw
  rw [hb.width_cut,ha.width,sub_left_inj] at hw
  obtain ⟨c,d,hc,hd,s⟩ := column h hf t ha hb hw
  exact ⟨d,hd,(s.image _).le.trans (Cut.image_mono_right
    (((R.epic_proj h.toSeams F).seq hc.epic).triAge h.toSeams _))⟩

theorem fork_preimage (t : HasTwins A)
    (ha : Cutter A f P Q a) (hb : Cutter A f R T b) (g) :
    Fork A P (a.rev.image (Q.triAge A g)) R (b.rev.image (T.triAge A g)) := by
  intro F hw
  obtain ⟨c,d,hc,hd,s⟩ := column h hf t ha hb hw
  refine ⟨c,hc,?_⟩
  rw [← ha.hom.image_le_iff
    ((((R.epic_proj h.toSeams F).seq hc.epic)).rel.has_image _) (Q.has_triAge ..),
    ← s.image,hb.epic.image_rev_image (T.has_triAge ..)]
  exact ((T.epic_proj h.toSeams F).seq hd.epic).triAge h.toSeams _

end Cutter

end OAI.NumberTheory.Langlands.BlochKato.Square
