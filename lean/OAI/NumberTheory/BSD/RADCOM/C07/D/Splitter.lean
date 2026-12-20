module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Actions
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet

/-!
# Motion for packet splitters

To deduce stability of a vertical packet under masks we use the idempotent
onto that packet against a complementary packet in the same axis.
Advance this motion by the same pair of packets.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig
open Sheet Arr

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)
variable {j : ℕ} {A A' : HMat ℕ} {B B' : Box} {u v : ℝ}

section
variable (i : ℕ) (z z' : T.E.dyadic) (b c : ℝ)

private def splitter (j A B u) :=
  (r.arena j A B u).gslot.project ((r.q j).axes A i B u z b)
    ((r.q j).axes A i B u z' c)

private structure Fits (j : ℕ) (A : HMat ℕ) : Prop where
  mem : i ∈ r.y j
  ne : z ≠ z'
  left : 0 ≤ b
  right : 0 ≤ c
  tot : b+c = A.diagonal i

end

private lemma fan (ha : A.DP (r.y j)) (B u) :
    IsFanFam ⊥ (r.arena j A B u).gslot.full (r.y j) A.diagonal
      (fun i => (r.q j).axes A i B u) :=
  (r.packet_full j).fam ha.wallPD.valid ha.pd ha.diag B u

variable {i : ℕ} {z z' : T.E.dyadic} {b c : ℝ}
variable (ha : A.DP (r.y j)) (h : r.Fits i z z' b c j A)


section
include ha h

private lemma pair (B u) :
    FanPair (r.arena j A B u).gslot.full (A.diagonal i) ((r.q j).axes A i B u)
      ((r.q j).axes A i B u z b) ((r.q j).axes A i B u z' c) :=
  ((r.fan ha B u).fan h.mem).pair_two h.ne h.left h.right h.tot

private lemma compl (B u) :
    IsComplOn ⊥ (r.arena j A B u).gslot.full
      ((r.q j).axes A i B u z b) ((r.q j).axes A i B u z' c) :=
  ((r.fan ha B u).fan h.mem).compl (r.pair ha h B u)

private lemma compatible_splitter (B u) :
    r.Compatible j A A B B u u (r.splitter i z z' b c j A B u) :=
  r.compatible_uniform (f := fun b₀ => r.splitter i z z' b c j A b₀ u)
    (fun _ => ⟨by simp [splitter], by simp [splitter]⟩) (fun b₀ =>
      SplitMap.project ⟨r.gres_on .., r.compl ha h B u, r.compl ha h b₀ u,
        (r.packet ha h.mem).map_res .., (r.packet ha h.mem).map_res ..⟩)

open HMat in
private lemma fresh_splitter (B u) {t : Draw} (ht : t.At (r.y j) A) (hne : i ≠ t.y) :
    r.Fresh j A A B B u u (r.splitter i z z' b c j A B u) t where
  packet g d :=
    ((r.compl ha h B u).project_map_le_iff (r.packet_le ha ht.y B u g d)).mpr
      (((r.fan ha B u).stable h.mem ht.y hne g d).splits (r.pair ha h B u))
  rise := by
    have d := r.rise_dp ht
    have h' : r.Fits i z z' b c j (A+t.rise) :=
      { h with
        tot := by
          simpa [Draw.rise, diagonal_add, diagonal_rat_smul, diagonal_diagId, hne] using h.tot }
    refine ⟨r.splitter i z z' b c j (A+t.rise) B u,
      ⟨by simp [splitter], by simp [splitter]⟩, fun a hmem => ?_⟩
    have p := r.gmark_packet ha d (s := a) (by simpa using hmem) h.mem B u
    exact (SplitMap.project ⟨r.gmark_on ha d B u a, r.compl ha h .., r.compl d h' ..,
      p _ _, p _ _⟩).symm

omit ha in
private lemma fits_grow :
    r.Fits i z z' b c (j+1) (r.grow j A) :=
  { h with mem := r.axes_mono j h.mem
           tot := h.tot.trans (r.diagonal_grow h.mem A).symm }

private lemma gfold_splitter (B u) :
    r.gfold j A B u ⊚ r.splitter i z z' b c (j+1) (r.grow j A) B u * (r.gx j).id =
      r.splitter i z z' b c j A B u ⊚ r.gfold j A B u := by
  have p := r.compl ha h B u
  have q := r.compl (r.dp_grow ha) (r.fits_grow h) B u
  have qm : (r.splitter i z z' b c (j+1) (r.grow j A) B u * (r.gx j).id).Proj
      ((r.step j A B u).gslot * r.gx j) := by
    unfold splitter
    exact ⟨by wt, by rwₒ [← comp_mul_id, q.project.idem]⟩
  apply (qm.intertwine_iff p.project.toProj (r.gfold_on ha B u)).mpr
  rw [splitter, im_mul, Ob.im_id, ker_mul_id, q.project.im, q.ker_project, p.project.im,
    p.ker_project, r.gfold_packet ha h.mem, r.gfold_packet ha h.mem]
  exact ⟨le_rfl, le_rfl⟩

end

private lemma motion_splitter (B u i z z' b c) :
    r.Motion B B u u (fun j A A' f =>
      r.Fits i z z' b c j A ∧ A' = A ∧ f = r.splitter i z z' b c j A B u) where
  le := le_rfl
  compatible := by
    rintro j A A' ha _ _ ⟨h,eqn,rfl⟩
    subst A'
    exact r.compatible_splitter ha h ..
  advance := by
    rintro j A A' ha _ _ ⟨h,eqn,rfl⟩
    subst A'
    have ne : i ≠ (r.draw j).y := fun e => r.y_fresh j (e ▸ h.mem)
    exact ⟨_, ⟨r.fits_grow h, rfl, rfl⟩,
      r.fresh_splitter (r.dp_grow ha) (r.fits_grow h) B u (r.draw_at ha) ne,
      r.gfold_splitter ha h B u⟩

variable {r}

public lemma Built.proj_packet [Decoder] (hb : r.Built) (ha : A.DP (r.y j))
    (B u) {M} (hm : MeasurableSet M) (hi : i ∈ r.y j) (z b) :
    (r.proj j A B u M).map ((r.q j).axes A i B u z b) ≤ (r.q j).axes A i B u z b := by
  have F : IsFan _ _ _ ((r.q j).axes A i B u) := (r.fan ha B u).fan hi
  obtain ⟨w,hw⟩ := exists_ne z
  let a := min (max b 0) (A.diagonal i)
  have h : r.Fits i z w a (A.diagonal i-a) j A :=
    ⟨hi, hw.symm, le_min (le_max_right ..) F.pos.le, sub_nonneg.mpr (min_le_right ..),
      add_sub_cancel ..⟩
  have sq := (r.motion_splitter B u ..).proj hb ha ha ⟨h, rfl, rfl⟩ hm
  have p := (r.compl ha h B u).project
  rw [← F.clip z b, ← p.im]
  exact ((p.intertwine_iff p.toProj (r.proj_on ..)).mp sq).1

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
