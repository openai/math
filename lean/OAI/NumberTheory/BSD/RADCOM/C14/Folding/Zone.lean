module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Sector
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction

/-!
# Zone cuts

On a local dual object, `zoneCut` is the image of a sector projector.
We also compute its length on the tape.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Ob Arr Cut

/-- A finite system of pairwise orthogonal projectors has
independent images. -/
theorem _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.supIndep_proj_im {C : Sheet} {A : C.Ob}
    {ι : Type*} [Fintype ι] {P : ι → C.Arr} (h : ∀ i, (P i).Proj A)
    (e : ∀ ⦃i j⦄, i ≠ j → P i ⊚ P j = A.zero A) :
    Finset.univ.SupIndep (fun i => (P i).im) := by
  intro s _ i _ hi
  apply (h i).disjoint.mono_right
  refine Finset.sup_le fun j hj => ?_
  have pi := h i
  have pj := h j
  rwₒ [← comp_eq_zero_iff, e (ne_of_mem_of_not_mem hj hi).symm, pj.src, pi.tgt]

variable (W : Coh) [W.Zonal] {r : RP}
  {A B : W.C.Back.Ob} {S T : Zone r}

def zoneCut (S : Zone r) (A : W.C.Back.Ob) : W.C.Back.Cut :=
  (W.bpjt S A).im

variable [BackAPI]
attribute [local wt] src_bpjt tgt_bpjt

@[wt] theorem zoneCut_le (S : Zone r) (A) : W.zoneCut S A ≤ A.full := by
  unfold zoneCut; wt

theorem comp_bpjt_of_disjoint (a : (W.place r).Local A.front) (d : Disjoint S T) :
    W.bpjt S A ⊚ W.bpjt T A = A.zero A := by
  rw [← W.bpjt_inf a, d.eq_bot, W.bpjt_bot a]

theorem disjoint_zoneCut (a : (W.place r).Local A.front) (d : Disjoint S T) :
    Disjoint (W.zoneCut S A) (W.zoneCut T A) := by
  apply (W.proj_bpjt a S).disjoint.mono_right
  rwₒ [zoneCut, ← comp_eq_zero_iff, W.comp_bpjt_of_disjoint a d, src_bpjt, tgt_bpjt]

theorem direct_zoneCut {ι : Type*} [Fintype ι] (a : (W.place r).Local A.front)
    {Z : ι → Zone r} (orth : Pairwise (Function.onFun Disjoint Z))
    (sup : Finset.univ.sup Z = ⊤) :
    Direct A (fun i => W.zoneCut (Z i) A) := by
  refine ⟨supIndep_proj_im (fun _ => W.proj_bpjt a _)
    (fun _ _ ne => W.comp_bpjt_of_disjoint a (orth ne)), ?_⟩
  have e := W.bpjt_finsetSup_map a Finset.univ Z A.full
  simp only [map_full (W.src_bpjt _ _), sup, W.bpjt_top a, Ob.map_id, inf_idem] at e
  exact e.symm

theorem map_zoneCut_le (S : Zone r) (a : (W.place r).Local A.front)
    (b : (W.place r).Local B.front) {f} (hf : f :ₒ A ⟶ B) :
    f.map (W.zoneCut S A) ≤ W.zoneCut S B := by
  rw [zoneCut, ← W.bpjt_map_im a b S hf]
  exact map_le_im ..

theorem zoneCut_mul_right (S : Zone r) (a : (W.place r).Local A.front) (B) :
    W.zoneCut S (A*B) = W.zoneCut S A ⊛ B.full := by
  have p : (W.place r).Local (A*B).front := by
    rw [Ob.front_mul]; exact a.mul_right _
  rw [zoneCut, zoneCut, W.im_bpjt p, W.im_bpjt a, W.bpjt_left _ a, ker_rmul_full]

theorem zoneCut_mul_left (S : Zone r) (A) (b : (W.place r).Local B.front) :
    W.zoneCut S (A*B) = A.full ⊛ W.zoneCut S B := by
  have p : (W.place r).Local (A*B).front := by
    rw [Ob.front_mul]; exact b.mul_left _
  rw [zoneCut, zoneCut, W.im_bpjt p, W.im_bpjt b, W.bpjt_right _ b, ker_full_rmul]

variable {h s : ℝ}

theorem bmass_zoneCut_tape (S : Zone r) (p : 0 ≤ h) :
    W.bmass (W.zoneCut S ((W.place r).bred h 1)) = S.weight * h := by
  rw [zoneCut, Place.bred, (W.place r).red_one, bpjt_back]
  exact (W.charge.back_arr _).trans (W.charge_project_tape S p)

omit [BackAPI] in
theorem Place.local_bred {W : Coh} [W.Strict] (v : W.Place) (p : 0 ≤ h) (A) :
    v.Local (v.bred h A).front := by
  rw [bred, Ob.front_back]
  exact v.local_red p A

theorem tailPart_zoneCut_le [BackLocal] (S : Zone r) (p : 0 ≤ s) (l : s ≤ h) (A : W.C.Ob) :
    (W.place r).tailPart s h A (W.zoneCut S ((W.place r).bred h A)) ≤
      W.zoneCut S ((W.place r).bred (h-s) A) := by
  have a := (W.place r).local_bred (p.trans l) A
  have b := (W.place r).local_bred (sub_nonneg.mpr l) A
  rwₒ [Place.tailPart_le_iff, Place.tailPre, ← map_le_iff_le_comap,
    ← W.zoneCut_mul_left S _ b]
  exact W.map_zoneCut_le S a (by rw [Ob.front_mul]; exact b.mul_left _) (by wt)

end OAI.NumberTheory.BSD.RADCOM.Coh
