module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Low

/-!
# Restricting operators to answer a demand
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra Grid

namespace Low
variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1) (d : ℝ)

structure Model (a : Aim μ) (q : Base μ) (w : Couple g) : Prop where
  monic (c) {x} : x ∈ g.piece (strip d c) → w false x = 0 → x = 0
  hit (p t i) :
    (w.part i).image (F.box (insert d (p, t))) ≤
      (a.set i).sup (fun j => F.box (insert d ((p + q, t) + a.mark i j)))
  loss (b p e) :
    F.rect.defect e ((w b).image (g.piece (strip d ((p : Base μ).attach e)))) ≤
      d * (vol ((p + q).full (A := A)) - vol (p.full (A := A)))

namespace Model

variable {F d} {a : Aim μ} {q : Base μ} {w : Couple g}

lemma old (h : Answer F (a.map above) 0 w) (d) : Model F d a 0 w where
  monic _ _ _ e := h.inj (e.trans (map_zero _).symm)
  loss b p e := by
    simpa only [add_zero, sub_self, mul_zero] using! h.loss b (p.extend (d, 0)) e
  hit p t i := by
    have m : (a.map above).mark i = above ∘ a.mark i := by cases i <;> rfl
    have s : (a.map above).set i = a.set i := by cases i <;> rfl
    have e := h.hit (p.extend (d, 0)) (raise t) i
    rw [m, s, add_zero] at e
    simp_rw [add_zero, insert, embed_add]
    exact e

variable (h : Model F d a q w)

include h

lemma hit_rein (p t i) :
    (w.part i).image (rein d (box F d (p, t))) ≤
      rein d ((a.set i).sup (fun j => box F d ((p + q, t) + a.mark i j))) := by
  rw [rein_box]
  unfold rein
  rw [rein_fin]
  change _ ≤ (a.set i).sup (fun j => rein d (box F d ((p + q, t) + a.mark i j)))
  simp_rw [rein_box]; exact h.hit ..

lemma mem (b) : w b ∈ g.onActors (strip d) (strip_mono d) := by
  intro c
  let T := (a.set (.pick b)).sup (fun j => box F d ((c.base + q, 0) + a.mark (.pick b) j))
  obtain ⟨p, k⟩ := T.exists_piece
  use p
  have e := h.hit_rein c.base 0 (.pick b)
  rw [Couple.part_pick, rein_box, insert, embed, map_zero, F.empty] at e
  apply Actor.image_piece_le.mp
  refine le_trans ((w b).image_mono (g.piece_mono (strip_mono d c.le_full))) (e.trans ?_)
  rw [← g.rein_piece _ (strip_mono d)]
  exact (g.rein_le ..).mpr k

def apply : Couple (grid g d) :=
  fun b => g.onActor (strip d) (strip_mono d) ⟨_, h.mem b⟩

lemma part (i S) :
    rein d ((h.apply.part i).image S) = (w.part i).image (rein d S) := by
  cases i with
  | all | lhs => exact g.rein_image _ _ _ S
  | rhs =>
    rw [Couple.part, apply, apply, ← map_sub]
    exact g.rein_image _ _ _ S

lemma answer [Finite μ] (hd : 0 ≤ d) : Answer (drop F hd) a q h.apply where
  inj := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply g.reindexSpace_injective (strip d) (strip_mono d)
    rw [map_zero]
    obtain ⟨c, y, rfl⟩ := (grid g d).exists_incl x
    refine h.monic c ⟨y, (g.reindexSpace_incl ..).symm⟩ ?_
    rw [apply] at hx
    exact (g.reindexSpace_onActor _ _ ⟨_, h.mem false⟩ _).symm.trans
      ((congrArg _ hx).trans (map_zero _))
  hit p t i := by
    apply (g.rein_le _ (strip_mono d)).mp
    change rein d _ ≤ _
    rw [h.part]
    exact h.hit_rein p t i
  loss b p e := by
    rw [defect F hd, rein, apply, rein_image, rein_piece]
    exact h.loss b p e

lemma commute {a' q' w'} (k : Model F d a' q' w') {b b'}
    (e : Commute (w b) (w' b')) :
    Commute (h.apply b) (k.apply b') := by
  unfold apply
  apply Commute.map
  exact Subtype.ext e

end Model
end Low
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
