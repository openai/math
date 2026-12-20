module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
variable {u d : HMat ℕ} {s t : T.A}

section Row

variable {X : C.Cut}

lemma LexAt.row_rank (h : F.LexAt u d s t) (hl : ℓ.Local X)
    (hx : X ≤ (F.obj (u+d)).full) :
    ℓ ((F.row u d s t).map ((F.obj (u+d)).box (F.obj (u+d)) X X))
    + ℓ ((F.obj (u+d)).box (F.obj (u+d)) X X ⊓ (F.col u d s t).im) = 2 * ℓ X := by
  rw [h.exact.eq, ℓ.map _ (hl.box hl ..) (by rw [src_row]; exact Ob.box_le_full ..),
    ℓ.box hl hx hl hx, two_mul]

lemma LexAt.row_rank_le (h : F.LexAt u d s t) (hl : ℓ.Local X)
    (hx : X ≤ (F.obj (u+d)).full) (hu : ℓ.Local (F.obj u).full) :
    2 * ℓ X ≤ ℓ ((F.row u d s t).map ((F.obj (u+d)).box (F.obj (u+d)) X X))
    + ℓ.obj (F.obj u) := by
  have hsrc : ℓ.Local (F.col u d s t).src.full := by simpa using hu
  rw [← h.row_rank hl hx, ← F.src_col u d s t, ← ℓ.arr_of_mono h.mono hsrc]
  exact add_le_add le_rfl (ℓ.mono hsrc.im inf_le_right)

lemma LexAt.row_rank_eq (h : F.LexAt u d s t) (hl : ℓ.Local X)
    (hx : X ≤ (F.obj (u+d)).full) (hu : ℓ.Local (F.obj u).full)
    (hs : (F.map u (u+d) s).im ≤ X) (ht : (F.map u (u+d) t).im ≤ X) :
    ℓ ((F.map (u+d) (u+d+d) s).map X ⊔ (F.map (u+d) (u+d+d) t).map X)
    + ℓ.obj (F.obj u) = 2 * ℓ X := by
  have hsrc : ℓ.Local (F.col u d s t).src.full := by simpa using hu
  have hbox : (F.col u d s t).im ≤ (F.obj (u+d)).box (F.obj (u+d)) X X := by
    rw [Arr.im, Arr.map_le_iff_le_comap le_rfl, comap_col_box, src_col]
    apply le_inf
    · simpa using (Arr.map_le_iff_le_comap le_rfl).mp hs
    · simpa using (Arr.map_le_iff_le_comap le_rfl).mp ht
  rw [← h.row_rank hl hx, ← F.src_col u d s t, ← ℓ.arr_of_mono h.mono hsrc,
    map_row_box, inf_eq_right.mpr hbox]
  rfl

end Row

section Amplify

/-- A shifted stable cut containing the two images. -/
private structure Wide (F : Pen T C) (d : HMat ℕ) (s t : T.A)
    (X : HMat ℕ → C.Cut) : Prop where
  on_ : d.On F.supp
  step : d.Step
  pen : T.Pencil d s t
  le {u : HMat ℕ} : u ∈ F.dom → X u ≤ (F.obj (u+d)).full
  left {u : HMat ℕ} : u ∈ F.dom → (F.map u (u+d) s).im ≤ X u
  right {u : HMat ℕ} : u ∈ F.dom → (F.map u (u+d) t).im ≤ X u
  action {u v : HMat ℕ} {w} : u ∈ F.dom → v ∈ F.dom → w ∈ T.H (v-u) →
    (F.map (u+d) (v+d) w).map (X u) ≤ X v

variable {X : HMat ℕ → C.Cut}

private lemma Wide.isLocal (h : Wide F d s t X) (hf : F.Lex) (hl : F.IsLocal ℓ)
    (hu : u ∈ F.dom) : ℓ.Local (X u) :=
  (hl (hf.add_step hu h.on_ h.step)).of_le (h.le hu)

private lemma Wide.mono [Steps] [T.Laws]
    (h : Wide F d s t X) (hf : F.Lex) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ (X u)) F.dom := by
  intro u hu v hv huv
  apply hf.walk (P := fun v => ℓ (X u) ≤ ℓ (X v)) hu hv huv le_rfl
  intro w hw e on_e he ih
  replace hw := hf.add_step hw on_e he
  have hw' := hf.add_step hw on_e he
  obtain ⟨a,b,hp⟩ := T.exists_pencil he
  have hm := hf.toSeparated.expands (hf.add_step hw h.on_ h.step)
    on_e he hp ℓ (h.isLocal hf hl hw) (h.le hw)
  rw [add_right_comm (w+e) d e] at hm
  exact ih.trans (hm.trans (ℓ.mono (h.isLocal hf hl hw') (sup_le
    (h.action hw hw' (hp.left_at _)) (h.action hw hw' (hp.right_at _)))))

private lemma Wide.double [T.BasicLaws]
    (h : Wide F d s t X) (hf : F.Lex) (hl : F.IsLocal ℓ) :
    ∃ Y, Wide F (d+d) (s^2) (t^2) Y ∧ ∀ u ∈ F.dom,
      ℓ (Y u) + ℓ.obj (F.obj u) = 2 * ℓ (X u) := by
  refine ⟨(fun u => (F.map (u+d) (u+d+d) s).map (X u) ⊔
    (F.map (u+d) (u+d+d) t).map (X u)), ⟨h.on_.add h.on_,
    by simpa only [two_smul] using h.step.nsmul 2,
    by simpa only [two_smul] using h.pen.pow 2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu
    rw [← add_assoc]
    exact sup_le (by simpa using (F.map (u+d) (u+d+d) s).map_le_full (X u))
      (by simpa using (F.map (u+d) (u+d+d) t).map_le_full (X u))
  · intro u hu
    have hv := hf.add_step hu h.on_ h.step
    rw [← add_assoc, sq, ← hf.map_comp hu hv (hf.add_step hv h.on_ h.step)
      (h.pen.left_at _) (h.pen.left_at _), Arr.im_comp]
    exact le_sup_of_le_left (Arr.map_mono _ (h.left hu))
  · intro u hu
    have hv := hf.add_step hu h.on_ h.step
    rw [← add_assoc, sq, ← hf.map_comp hu hv (hf.add_step hv h.on_ h.step)
      (h.pen.right_at _) (h.pen.right_at _), Arr.im_comp]
    exact le_sup_of_le_right (Arr.map_mono _ (h.right hu))
  · intro u v w hu hv hw
    rw [← add_assoc, ← add_assoc, Arr.map_sup]
    have hu₁ := hf.add_step hu h.on_ h.step
    have hv₁ := hf.add_step hv h.on_ h.step
    have hu₂ := hf.add_step hu₁ h.on_ h.step
    have hv₂ := hf.add_step hv₁ h.on_ h.step
    have hw₁ : w ∈ T.H (v+d - (u+d)) := by simpa using hw
    have hw₂ : w ∈ T.H (v+d+d - (u+d+d)) := by simpa using hw
    apply sup_le_sup
    · rw [← Arr.map_comp, hf.map_comp hu₁ hu₂ hv₂ (h.pen.left_at _) hw₂, mul_comm,
        ← hf.map_comp hu₁ hv₁ hv₂ hw₁ (h.pen.left_at _), Arr.map_comp]
      exact Arr.map_mono _ (h.action hu hv hw)
    · rw [← Arr.map_comp, hf.map_comp hu₁ hu₂ hv₂ (h.pen.right_at _) hw₂, mul_comm,
        ← hf.map_comp hu₁ hv₁ hv₂ hw₁ (h.pen.right_at _), Arr.map_comp]
      exact Arr.map_mono _ (h.action hu hv hw)
  · intro u hu
    exact (hf.lexAt hu h.on_ h.step h.pen).row_rank_eq
      (h.isLocal hf hl hu) (h.le hu) (hl hu) (h.left hu) (h.right hu)

private lemma Wide.diff_mono [T.Laws] [Steps]
    (h : Wide F d s t X) (hf : F.Lex) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ (X u) - ℓ.obj (F.obj u)) F.dom := by
  intro u hu v hv huv
  have bound (n : ℕ) :
      2 ^ n * ((ℓ (X u) - ℓ.obj (F.obj u)) - (ℓ (X v) - ℓ.obj (F.obj v))) ≤
        ℓ.obj (F.obj v) - ℓ.obj (F.obj u) := by
    induction n generalizing d s t X with
    | zero =>
      have hx : ℓ (X u) ≤ ℓ (X v) := h.mono hf hl hu hv huv
      rw [pow_zero, one_mul]
      linarith only [hx]
    | succ n ih =>
      obtain ⟨Y, hy, hy'⟩ := h.double hf hl
      refine le_trans (le_of_eq ?_) (ih hy)
      rw [pow_succ, mul_assoc]
      congr 1
      linarith only [hy' u hu, hy' v hv]
  by_contra! hh
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((ℓ.obj (F.obj v) - ℓ.obj (F.obj u)) /
      ((ℓ (X u) - ℓ.obj (F.obj u)) - (ℓ (X v) - ℓ.obj (F.obj v)))) one_lt_two
  exact (bound n).not_gt ((div_lt_iff₀ (sub_pos.mpr hh)).mp hn)

end Amplify

lemma Lex.diff_mono [T.Laws] [Steps] (hf : F.Lex) (hl : F.IsLocal ℓ)
    (hon : d.On F.supp) (hd : d.Step) :
    MonotoneOn (fun u => ℓ.obj (F.obj (u+d)) - ℓ.obj (F.obj u)) F.dom := by
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  have hw : Wide F d s t (fun u => (F.obj (u+d)).full) := by
    refine ⟨hon, hd, hp, fun _ => le_rfl, ?_, ?_, ?_⟩
    · intro u _; simpa using (F.map u (u+d) s).im_le_full
    · intro u _; simpa using (F.map u (u+d) t).im_le_full
    · intro u v w _ _ _
      simpa using (F.map (u+d) (v+d) w).map_le_full (F.obj (u+d)).full
  exact hw.diff_mono hf hl

lemma LexCut.diff_mono [C.Reg] [T.Laws] [Steps] {X : HMat ℕ → C.Cut}
    (h : F.LexCut X) (hf : F.Lex) (hl : F.IsLocal ℓ)
    (hon : d.On F.supp) (hd : d.Step) :
    MonotoneOn (fun u => ℓ (X (u+d)) - ℓ (X u)) F.dom := by
  intro u hu v hv huv
  dsimp
  rw [← hl.rank_sub h.toStable hu, ← hl.rank_sub h.toStable hv,
    ← hl.rank_sub h.toStable (hf.add_step hu hon hd),
    ← hl.rank_sub h.toStable (hf.add_step hv hon hd)]
  exact (h.sub hf).diff_mono (hl.sub X) hon hd hu hv huv

/-- For a merely stable cut, the failure of the middle convexity inequality
is bounded in terms of ambient rank at the left endpoint. -/
lemma Stable.twice_le [T.Laws] {X : HMat ℕ → C.Cut}
    (h : F.Stable X) (hf : F.Lex) (hl : F.IsLocal ℓ) (hu : u ∈ F.dom)
    (hon : d.On F.supp) (hd : d.Step) :
    2 * ℓ (X (u+d)) ≤ ℓ (X (u+d+d)) + ℓ.obj (F.obj u) := by
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  have hv := hf.add_step hu hon hd
  have hw := hf.add_step hv hon hd
  exact ((hf.lexAt hu hon hd hp).row_rank_le (hl.cut h hv) (h.le hv) (hl hu)).trans
    (add_le_add (ℓ.mono (hl.cut h hw) (h.map_row hv hw hp)) le_rfl)

namespace HomOn

variable [T.Laws] {G : Pen T C} {a : HMat ℕ → C.Arr}
  (ha : F.HomOn G a F.dom)
  (hD : F.dom = G.dom) (hs : F.supp = G.supp)
  (hf : F.Ex) (hg : G.Lex)
  (hl : F.IsLocal ℓ) (hm : G.IsLocal ℓ)
include ha hD hs hf hg hl hm


variable [Steps] [C.Reg] {v : HMat ℕ}

lemma image_diff_le
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (huv : u ≤ v)
    (hon : d.On F.supp) (hd : d.Step) :
    ℓ.arr (a (u+d)) - ℓ.obj (G.obj u) ≤ ℓ.arr (a (v+d)) - ℓ.arr (a v) := by
  have ha' : F.HomOn G a G.dom := hD ▸ ha
  let Q (d : HMat ℕ) :=
    (ℓ.arr (a (u+d)) - ℓ.obj (G.obj u)) - (ℓ.arr (a (v+d)) - ℓ.arr (a v))
  have bound (n : ℕ) : 2 ^ n * Q d ≤ ℓ.arr (a v) - ℓ.obj (G.obj u) := by
    induction n generalizing d with
    | zero =>
      have hI : ℓ.arr (a (u+d)) ≤ ℓ.arr (a (v+d)) :=
        ha'.stable_im.rank_mono hg.toSeparated hm
          (hD.subset (hf.add_step hu hon hd)) (hD.subset (hf.add_step hv hon hd))
          (add_le_add huv le_rfl)
      rw [pow_zero, one_mul]
      unfold Q
      linarith only [hI]
    | succ n ih =>
      rw [pow_succ, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (ih (hon.add hon) (by simpa only [two_smul] using hd.nsmul 2))
      have h₁ : 2 * ℓ.arr (a (u+d)) ≤ ℓ.arr (a (u+d+d)) + ℓ.obj (G.obj u) :=
        ha'.stable_im.twice_le hg hm (hD.subset hu) (hs ▸ hon) hd
      have h₂ := ha.image_concave hf hg.toSeparated hD.subset hl hv hon hd
      unfold Q
      rw [← add_assoc, ← add_assoc]
      linarith only [h₁,h₂]
  by_contra! hh
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((ℓ.arr (a v) - ℓ.obj (G.obj u)) / Q d) one_lt_two
  exact (bound n).not_gt ((div_lt_iff₀ (sub_pos.mpr hh)).mp hn)

/-- Defect estimate for kernels of natural transformations. We control the second
difference in a step direction by the increase in the source's first difference
upon passing from any lower width, plus target rank there. -/
lemma ker_defect_le
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (huv : u ≤ v)
    (hon : d.On F.supp) (hd : d.Step) :
    ℓ (a v).ker + ℓ (a (v+d+d)).ker - 2 * ℓ (a (v+d)).ker ≤
      (ℓ.obj (F.obj (v+d)) - ℓ.obj (F.obj v)) -
      (ℓ.obj (F.obj (u+d)) - ℓ.obj (F.obj u)) + ℓ.obj (G.obj u) := by
  have hk := (ha.lexCut_ker hg.toSeparated hD.subset).diff_mono
    hf.toLex hl hon hd hu hv huv
  dsimp only at hk
  have hv' := hf.add_step hv hon hd
  have hi := ha.image_diff_le hD hs hf hg hl hm hu hv'
    (huv.trans (le_add_of_nonneg_right hd.nonneg)) hon hd
  rw [ha.image_rank hl (hf.add_step hu hon hd),
    ha.image_rank hl (hf.add_step hv' hon hd), ha.image_rank hl hv'] at hi
  linarith only [hi, hk, hf.rank_affine hl hv hon hd,
    hl.cut_le (ha.lexCut_ker hg.toSeparated hD.subset).toStable hu]

end HomOn
end OAI.NumberTheory.BSD.RADCOM.Pen
