module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutInterchange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameCoord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSumAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Whiskering biproduct frames
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {κ : Type}

namespace FrameSum

variable {S : PP Mat} (F : FrameSum S κ) (I : Ivl S) (J : κ → Ivl S) (K : Ivl S)

@[expose] def wk : FrameSum S κ where
  inc i := (J i).wk I (F.inc i) K
  proj i := I.wk (J i) (F.proj i) K

theorem wk_inc (i) : (F.wk I J K).inc i = (J i).wk I (F.inc i) K := rfl

theorem wk_proj (i) : (F.wk I J K).proj i = I.wk (J i) (F.proj i) K := rfl

end FrameSum

variable {A : Type} [CommRing A] [LinearOrder A]

section
variable {S : MobilePP A}

namespace Apart

variable {Z : Type*} [MulAction Sym Z] {z : Z} {F : FrameSum S κ}

theorem frameInc (d : Apart z F) (i) : Apart z (F.inc i) :=
  d.map (fun F => F.inc i) (fun _ => rfl)

theorem frameProj (d : Apart z F) (i) : Apart z (F.proj i) :=
  d.map (fun F => F.proj i) (fun _ => rfl)

theorem finset_supK {ι : Type*} {s : Finset ι} {X : ι → Cut S} (hs : s.Nonempty)
    (d : ∀ i ∈ s, Apart z (X i)) : Apart z (s.sup X) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => rw [Finset.sup_singleton]; exact d _ (Finset.mem_singleton_self _)
  | cons i s hi hs ih =>
    rw [Finset.sup_cons]
    exact (d _ (Finset.mem_cons_self ..)).supK (ih fun _ h => d _ (Finset.mem_cons_of_mem h))

end Apart

@[simp] protected theorem FrameSum.smul_wk (g : Sym) (F : FrameSum S κ)
    (I : Ivl S) (J : κ → Ivl S) (K : Ivl S) :
    g • F.wk I J K = (g • F).wk (g • I) (g • J) (g • K) :=
  FrameSum.ext (funext fun _ => Cut.smul_wk ..) (funext fun _ => Cut.smul_wk ..)

theorem Supports.frame_wk {s : Set Wire} {F : FrameSum S κ}
    {I : Ivl S} {J : κ → Ivl S} {K : Ivl S}
    (f : Supports s F) (hi : Supports s I) (hj : ∀ i, Supports s (J i)) (hk : Supports s K) :
    Supports s (F.wk I J K) :=
  (FrameSum.supports_iff _).mpr ⟨fun i => (hj i).wkK hi (f.frameInc i) hk,
    fun i => hi.wkK (hj i) (f.frameProj i) hk⟩

end

variable {S : RawSpace A}

namespace Ivl

variable {ι : Type*} {s : Finset ι} {X : ι → Cut S} {K : Ivl S}

theorem rect_finset_sup (I J : Ivl S) {Y : Cut S} (hs : s.Nonempty)
    (b : Y.Bare) (d : ∀ i ∈ s, Apart Y (X i)) :
    I.rect J (s.sup X) Y = s.sup (fun i => I.rect J (X i) Y) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s hi hs ih =>
    have d' : ∀ i ∈ s, Apart Y (X i) := fun _ h => d _ (Finset.mem_cons_of_mem h)
    rw [Finset.sup_cons, Finset.sup_cons,
      rect_sup_left I J b (d i (Finset.mem_cons_self ..)) (Apart.finset_supK hs d'), ih d']

theorem cyl_finset_sup (I : Ivl S) (hs : s.Nonempty)
    (b : K.Bare) (d : ∀ i ∈ s, Apart K (X i)) :
    I.cyl K (s.sup X) = s.sup (fun i => I.cyl K (X i)) :=
  rect_finset_sup I K hs b.hi (fun _ h => (d _ h).symm.hiK.symm)

theorem wk_finset_sup (I J : Ivl S) (hs : s.Nonempty)
    (b : K.Bare) (d : ∀ i ∈ s, Apart K (X i)) :
    I.wk J (s.sup X) K = s.sup (fun i => I.wk J (X i) K) := by
  simp_rw [wk_eq_cyl I J b]
  exact cyl_finset_sup _ hs b d

end Ivl

namespace FrameSum.Good

open Ivl Cut

variable [Fintype κ]
  {F F' : FrameSum S κ} {I I' : Ivl S} {J J' : κ → Ivl S}
  (h : F.Good I J) (h' : F'.Good I' J') {K L : Ivl S}

include h

theorem wk_wk (b : K.Bare) (c : L.Bare)
    (d : Apart K (I,J,F)) (e : Apart L (I,J,F)) (f : Apart K L) :
    (F.wk I J K).wk (I ⊗ᵥ K) (fun i => J i ⊗ᵥ K) L =
      F.wk I J (K ⊗ᵥ L) :=
  FrameSum.ext (funext fun i =>
    (h.inc_hom i).rel.wk_wk b c (d.snd.fst.apply i) d.fst (d.snd.snd.frameInc i)
      (e.snd.fst.apply i) e.fst (e.snd.snd.frameInc i) f)
    (funext fun i =>
      (h.proj_hom i).rel.wk_wk b c d.fst (d.snd.fst.apply i) (d.snd.snd.frameProj i)
        e.fst (e.snd.fst.apply i) (e.snd.snd.frameProj i) f)

variable [Nonempty κ]

theorem wk (b : K.Bare) (d : Apart K (I,J,F)) :
    (F.wk I J K).Good (I ⊗ᵥ K) (fun i => J i ⊗ᵥ K) := by
  have da := d.snd.snd.frameInc
  have db := d.snd.snd.frameProj
  have di := d.snd.fst.apply
  have e i j := (h.inc_hom i).rel.wk_seq (h.proj_hom j).rel b (di i) d.fst (di j) (da i) (db j)
  constructor
  · exact fun i => (h.inc_hom i).wk b (di i) d.fst (da i)
  · exact fun i => (h.proj_hom i).wk b d.fst (di i) (db i)
  · intro i
    rw [wk_inc,wk_proj, ← e, h.inc_proj, wk_ident _ b]
  · intro i j hij
    rw [wk_inc,wk_proj, ← e, h.inc_proj_ne hij, wk_zero _ _ b]
  · rw [← cyl_hi, ← h.full,
      cyl_finset_sup _ Finset.univ_nonempty b (fun i _ => (da i).ranK)]
    exact Finset.sup_congr rfl fun i _ => ran_wk _ _ b (da i)

theorem wk' (b : K.Bare) (d : Apart K (I,J,F)) :
    (F.wk I J K).Good (K ⊗ᵥ I) (fun i => K ⊗ᵥ J i) := by
  simp only [Ivl.tensor_comm K]
  exact h.wk b d

theorem rect_zip {X Y} (hx : ∀ i, (J i).Has (X i)) (hy : K.Has Y)
    (b : K.Bare) (d : Apart (K,Y) (I,J,F)) (dx : ∀ i, Apart (K,Y) (X i)) :
    I.rect K (F.zip X) Y =
      (F.wk I J K).zip (fun i => (J i).rect K (X i) Y) := by
  have da := d.snd.snd.frameInc
  rw [zip, rect_finset_sup _ _ Finset.univ_nonempty (b.has hy)
    (fun i _ => ((da i).imageK (dx i)).symm.snd.symm)]
  exact Finset.sup_congr rfl fun i _ =>
    ((h.inc_hom i).image_rect (hx i) hy b (d.snd.fst.apply i) d.fst (da i) (dx i)).symm

theorem cyl_zip {X} (hx : ∀ i, (J i).Has (X i))
    (b : K.Bare) (d : Apart K (I,J,F)) (dx : ∀ i, Apart K (X i)) :
    I.cyl K (F.zip X) =
      (F.wk I J K).zip (fun i => (J i).cyl K (X i)) :=
  h.rect_zip hx K.has_hi b (d.symm.prod d.symm.hiK).symm
    (fun i => ((dx i).symm.prod (dx i).symm.hiK).symm)

theorem zip_wk_cyl {Y} (hy : K.Has Y) (b : K.Bare) (d : Apart (K,Y) (I,J,F)) :
    (F.wk I J K).zip (fun i => K.cyl (J i) Y) = K.cyl I Y := by
  have t := h.rect_zip (fun i => (J i).has_hi) hy b d (fun i => (d.snd.fst.apply i).hiK)
  simpa only [h.zip_hi, rect_hi_left] using t.symm

include h' in
theorem wk_zipRel {R} (hr : ∀ i, (R i).Rel (J i) (J' i))
    (b : K.Bare) (d : Apart K (I,J,F)) (d' : Apart K (I',J',F'))
    (dr : ∀ i, Apart K (R i)) :
    I.wk I' (F.zipRel F' R) K =
      (F.wk I J K).zipRel (F'.wk I' J' K) (fun i => (J i).wk (J' i) (R i) K) := by
  have da := d.snd.snd.frameInc
  have db := d'.snd.snd.frameInc
  have dr' i := (da i).revK.seqK (dr i)
  rw [zipRel, wk_finset_sup _ _ Finset.univ_nonempty b (fun i _ => (dr' i).seqK (db i))]
  refine Finset.sup_congr rfl fun i _ => ?_
  have g := (h.inc_hom i).rel.rev
  rw [(g.seq (hr i)).wk_seq (h'.inc_hom i).rel b d.fst (d'.snd.fst.apply i) d'.fst
      (dr' i) (db i),
    g.wk_seq (hr i) b d.fst (d.snd.fst.apply i) (d'.snd.fst.apply i) (da i).revK (dr i),
    wk_rev _ _ b]
  rfl

end FrameSum.Good

namespace FrameSum.Good

open Cut

variable [Fintype κ] [Nonempty κ]

section
variable {P : PP Mat} {F F' : FrameSum P κ} {I I' : Ivl P} {J J' : κ → Ivl P}

private theorem transport_pair {K : Ivl P} {R T a b : Cut P}
    (ht : T.Rel I I') (ha : a.Hom K I) (he : R ≫ₖ b ≤ a ≫ₖ T)
    {x y u v : Pt P} (h : x.pair y ∈ R) (i : x.pair u ∈ a) (j : y.pair v ∈ b) :
    u.pair v ∈ T := by
  obtain ⟨_,hx,hy⟩ := pair_mem_seq.mp (he (pair_mem_seq.mpr ⟨_,h,j⟩))
  exact of_sub_mem_ker hy (ht.lo_le_ker (ha.sub_mem i hx))

/-- A criterion for block diagonality of relations via two lax squares. -/
theorem zipRel_eq_of_squares (h : F.Good I J) (h' : F'.Good I' J')
    {R : κ → Cut P} {T : Cut P} (hr : ∀ i, (R i).Rel (J i) (J' i)) (ht : T.Rel I I')
    (hi : ∀ i, R i ≫ₖ F'.inc i ≤ F.inc i ≫ₖ T)
    (hp : ∀ i, T ≫ₖ F'.proj i ≤ F.proj i ≫ₖ R i) :
    F.zipRel F' R = T := by
  refine le_antisymm (Finset.sup_le fun i _ => le_pair.mpr ?_) (le_pair.mpr ?_)
  · intro x y hxy
    obtain ⟨_,g,g'⟩ := pair_mem_seq.mp hxy
    obtain ⟨_,f,f'⟩ := pair_mem_seq.mp g
    exact transport_pair ht (h.inc_hom i) (hi i) f' (pair_mem_rev.mp f) g'
  · intro x y hxy
    obtain ⟨u,hu⟩ := h.exists_coord (ht.dom_le ⟨_,hxy⟩)
    obtain ⟨v,hv⟩ := h'.exists_coord (ht.ran_le ⟨_,hxy⟩)
    exact (h.mem_zipRel h' hr hu hv).mpr fun i =>
      transport_pair (hr i) (h.proj_hom i) (hp i) hxy (hu i) (hv i)

end

theorem zipRel_wk_wk {F : FrameSum S κ} {I K L : Ivl S} {J : κ → Ivl S}
    (h : F.Good I J) {R} (hr : R.Rel K L)
    (bi : I.Bare) (bj : ∀ i, (J i).Bare) (bk : K.Bare) (bl : L.Bare)
    (d : Apart (K,L,R) (I,J,F)) :
    (F.wk I J K).zipRel (F.wk I J L) (fun i => K.wk L R (J i)) = K.wk L R I := by
  refine (h.wk' bk d.symm.fst.symm).zipRel_eq_of_squares
    (h.wk' bl d.symm.snd.fst.symm) (fun i => hr.wk (bj i)) (hr.wk bi) ?_ ?_
  · exact fun i => (h.inc_hom i).interchange_le hr (bj i) bi bk bl
      ((d.snd.fst.apply i).prod (d.fst.prod (d.snd.snd.frameInc i))).symm
  · exact fun i => (h.proj_hom i).interchange_le hr bi (bj i) bk bl
      (d.fst.prod ((d.snd.fst.apply i).prod (d.snd.snd.frameProj i))).symm

end FrameSum.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
