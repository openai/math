module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Bi
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Kernel

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open OAI.NumberTheory.HeckeWeil.AR Sheet Couple
open scoped Classical

variable {k : Kinds} {L R : Slot k}
  {F G H P Q : Face} {A B : HMat ℕ} {c d : Bool}

variable {T : Tower} {C : Sheet}
  {W : Grid T C} {x : C.El} {m : ℝ}

namespace Grid

theorem Sound.flip [C.Length] [C.Linear KB] (g : W.Sound (L+R)) : W.Sound (R+L) :=
  add_comm L R ▸ g

theorem Runs.flip [C.Length] [C.Linear KB] (g : W.Runs (L+R)) : W.Runs (R+L) :=
  add_comm L R ▸ g

theorem X_after (W : Grid T C) (L : Slot k) (Q B) :
    (W.after L).X Q B = (W.freeze Q B).anchorOb L := by
  rw [after, freeze_X, anchorOb, freeze_X, Finset.union_comm, add_comm]

variable [Ambient C] [T.Laws] [HMat.RegionTheory] [SectionsTheory]

namespace Barred

variable (g : W.Barred (L+R))
include g

theorem exists_kernel :
    ∃ m U, (W.after L).StableGrid R.shape false m U ∧
      ∀ ⦃Q B⦄, R.shape.Point Q → R.shape.Valid false B →
        U Q B = (W.freeze Q B).sectionCut L := by
  choose f hf ef using
    (fun (P : {P // L.shape.Point P}) c => g.path_hom P.property c)
  obtain ⟨m, sub⟩ := g.after.stableGrid_joint
    (fun P => g.grid_freeze P.property L.valid_width)
    (fun P => (hf P false).sub (hf P true) (R.shape.dom_closed _))
  refine ⟨_, _, sub, fun Q B hq hb => Cut.ext (fun x => ?_)⟩
  rw [Ob.mem_meets_of_honest, (g.flip.freeze hq hb).mem_cut_iff, ← X_after]
  rw [Subtype.forall]
  refine and_congr_right (fun hx => forall_congr' (fun P => forall_congr' (fun hp => ?_)))
  rw [Arr.mem_ker, Arr.src_sub, ((hf _ _).on hq.node hb).src, and_iff_right hx,
    Arr.sub_apply ((hf _ _).par (hf _ _) hq.node hb), sub_eq_zero,
    ef _ _ hq hb, ef _ _ hq hb]

/-- Spectator independence. -/
theorem dens_freeze (hq : R.shape.Point Q) (hb : R.shape.Valid false B) :
    (W.freeze Q B).dens L = W.response L R := by
  obtain ⟨m, U, u, e⟩ := g.exists_kernel
  have den {F A} (hf : R.shape.Point F) (ha : R.shape.Valid false A) :
      (W.freeze F A).dens L = m / W.massAt (R+L) := by
    have z := g.flip.freeze hf ha
    rw [dens, ← z.cut_len z.ind, ← e hf ha, u.len_eq hf.node ha,
      g.flip.mass_freeze hf ha, mul_div_mul_right _ _ (hf.cap_pos A).ne']
  exact (den hq hb).trans (den g.ind.right.point R.valid_width).symm

theorem spectator {R'} (h : R.Same R') : W.response L R = W.response L R' :=
  (g.dens_freeze (h.shape.point.mpr (g.ind.right.congr h).point) h.valid_width).symm

end Barred

namespace IsGrid

variable (w : W.IsGrid L.shape false m) (i : L.Independent)
include w i

theorem dens_mono (h : L.Same R) (le : L.width ≤ R.width) :
    W.dens L ≤ W.dens R := by
  rw [w.dens_ratio_change i h, dens_ratio, w.massAt i]
  exact w.ratio_mono L.shape.face_empty L.valid_width h.valid_width (.of_le le)

theorem deficit_dens (h : L.Same R) (le : L.width ≤ R.width) :
    1 - W.dens L ≤ L.width.relDelta R.width * (1 - W.dens R) := by
  rw [w.dens_deficit_change i h, dens_deficit, w.massAt i]
  exact w.deficit_mono L.shape.face_empty L.valid_width h.valid_width (.of_le le)

end IsGrid
end Grid

/-! ## Cofinal choice in split widths -/

namespace Couple.Slot

theorem exists_dilate [HMat.RegionTheory] (L : Slot k) (c) {q : ℚ} (hq : 0 ≤ q) :
    ∃ L', L.Same L' ∧ L.shape.part (!c) = L'.shape.part (!c) ∧
      L'.width = L.width + q • (L.shape.part c).I := by
  have hv := ((L.shape.part c).valid_self false).rat_smul q
  have h := L.valid_width.add (hv.mono (L.shape.part_fits c))
  have le : L.width ≤ L.width + q • (L.shape.part c).I := by
    rw [le_add_iff_nonneg_right, ← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_nonneg (by positivity) (Shape.nonneg _)
  obtain ⟨L',s,w⟩ := exists_change h (L.shape.face_empty.cap_self_pos.trans_le
    (L.shape.face_empty.cap_mono le))
  refine ⟨_,s,Shape.I_injective ?_,w⟩
  rw [Shape.I_part, Shape.I_part]
  change _ = L'.width.onSet _
  rw [w, HMat.onSet_add, (L.shape.mono_part c).onSet_not hv, add_zero]

theorem exists_split_ge [HMat.RegionTheory] {S : Slot k}
    (h : (L+R).Same S) (e : (L+R).shape.part (!c) = S.shape.part (!c)) :
    ∃ L' R', L.Same L' ∧ R.Same R' ∧
      L.shape.part (!c) = L'.shape.part (!c) ∧
      R.shape.part (!c) = R'.shape.part (!c) ∧
      S.width ≤ (L'+R').width := by
  obtain ⟨q,hq,le⟩ := HMat.exists_le_rat_smul_of_rowLE
    ((L+R).shape.part c).nonneg (h.shape.symm.part c).fits
  obtain ⟨L',l,el,wl⟩ := L.exists_dilate c hq.le
  obtain ⟨R',r,er,wr⟩ := R.exists_dilate c hq.le
  refine ⟨_,_,l,r,el,er,?_⟩
  rw [width_add, wl, wr, add_add_add_comm, ← width_add, ← smul_add, ← Shape.I_add,
    ← Shape.part_add, ← shape_add]
  nth_rw 1 [width, ← Shape.part_add_part_not S.shape c]
  rw [Shape.I_add, add_comm, ← e]
  exact add_le_add (by
    apply le_trans (le_add_of_nonneg_left ((L+R).shape.part c).nonneg)
    rw [← Shape.I_add, Shape.part_add_part_not]) le

end Couple.Slot

namespace Grid

variable [Ambient C] [T.Laws] [HMat.RegionTheory] [SectionsTheory]

namespace Runs

variable (g : W.Runs (L+R))
include g

theorem exists_split_dens (c : Bool) {ε : ℝ} (he : 0 < ε) :
    ∃ L' R', L.Same L' ∧ R.Same R' ∧
      L.shape.part (!c) = L'.shape.part (!c) ∧
      R.shape.part (!c) = R'.shape.part (!c) ∧
      1 - ε ≤ W.dens (L'+R') := by
  obtain ⟨S,h,e,d⟩ := g.exists_dens c he
  obtain ⟨L',R',l,r,el,er,le⟩ := Slot.exists_split_ge h e
  have t := g.change h
  exact ⟨_,_,l,r,el,er,d.trans (t.dens_mono t.ind (h.symm.trans (l.add r)) le)⟩

/-- High response on R by changing the chosen kind. -/
theorem exists_response (c : Bool) {ε : ℝ} (he : 0 < ε) :
    ∃ R', R.Same R' ∧ R.shape.part (!c) = R'.shape.part (!c) ∧
      1 - ε ≤ W.response R' L := by
  obtain ⟨L',R',l,r,_,er,d⟩ := g.exists_split_dens c he
  have t := (g.change (l.add r)).bar
  refine ⟨_,r,er,?_⟩
  rw [← t.flip.spectator l.symm]
  exact d.trans t.dens_after

end Runs

theorem Sound.freeze (g : W.Sound (L+R)) (hp : L.shape.Point P) (ha : L.shape.Valid false A) :
    (W.freeze P A).Sound R where
  ind := g.ind.right
  toIsGrid := (g.bar.freeze hp ha).toIsGrid
  full := (g.bar.freeze hp ha).full
  cofinal hm c _ hb pos ε he := by
    have runs : W.Runs (L+R) := ⟨g, by
      rwa [g.bar.mass_freeze hp ha, mul_pos_iff_of_pos_right (hp.cap_pos _)] at hm⟩
    obtain ⟨R',r,rfl⟩ := Slot.exists_change hb pos
    obtain ⟨S,s,e,d⟩ := (runs.change (r.add_left _)).exists_response c he
    have h := r.trans s
    refine ⟨_, h.valid_width, h.shape.cap_empty_pos, congrArg Shape.I e.symm, ?_⟩
    have t := g.bar.freeze hp ha
    rw [← t.dens_ratio_change t.ind h, (g.change (h.add_left _)).bar.flip.dens_freeze hp ha]
    exact d

theorem Runs.freeze (g : W.Runs (L+R)) (hp : L.shape.Point P) (ha : L.shape.Valid false A) :
    (W.freeze P A).Runs R :=
  ⟨g.toSound.freeze hp ha, by
    rw [g.bar.mass_freeze hp ha]
    exact mul_pos g.pos (hp.cap_pos _)⟩

theorem Sound.after (g : W.Sound (L+R)) : (W.after L).Sound R :=
  g.freeze g.ind.left.point L.valid_width

theorem Runs.after (g : W.Runs (L+R)) : (W.after L).Runs R :=
  ⟨g.toSound.after,g.pos⟩

end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
