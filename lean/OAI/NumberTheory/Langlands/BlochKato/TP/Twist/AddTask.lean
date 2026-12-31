module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Task

/-!
# Adding an answer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Grid

variable {J : Type}

def addOne {α : Type*} (f : J → α) (y : α) : Option J → α
  | some j => f j
  | none => y

lemma Answers.addOne {F : Frame g mass} {a : J → Aim μ} {w v q y}
    (h : Answers F a q w) (k : Answer F y q v)
    (c : ∀ j b d, Commute (v b) (w j d)) :
    Answers F (addOne a y) q (addOne w v) := by
  refine ⟨?_, ?_⟩
  · rintro (_|j)
    · exact k
    · exact h.1 j
  · rintro (_|j) (_|j') n b d
    · contradiction
    · exact c _ _ _
    · exact (c _ _ _).symm
    · exact h.2 j j' (fun e => n (by rw [e])) _ _

def solo (Y : g.Actor) : Couple g
  | false => Y
  | true => 0

lemma Witness.single [Finite μ] {F : Frame g 1} {Y : g.Actor} {m}
    (h : Witness F m Y) (z : Stamp μ) {q} (hq : 0 ≤ q) (le : m ≤ tag q + mark z) :
    Answer F (.single z) q (solo Y) where
  inj := h.inj
  hit p t i := by
    have r : Y.image (F.box (p, t)) ≤ F.box ((p + q, t) + z) := by
      rw [show (p + q, t) = (p, t) + post q from Prod.ext rfl (add_zero _).symm]
      change Y.image (F.atMark (mark (p, t))) ≤ F.atMark (mark _)
      rw [h.box, map_add, map_add, add_assoc]
      exact F.atMono (add_le_add le_rfl le)
    cases i <;> simp only [Couple.part, solo, Aim.set, Aim.mark, Aim.single,
      Finset.sup_singleton, Finset.sup_empty, sub_zero]
    · exact r
    · refine Actor.image_le_iff.mpr fun _ _ => ?_
      rw [Actor.zero_apply]
      exact Slice.zero_mem _
    · exact r
  loss b p e := by
    refine le_trans (F.rect.defect_nonpos_iff.mpr ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      cases b
      · exact h.keeps e ⟨p, hx⟩
      · rw [solo, Actor.zero_apply]; exact AddSubgroup.zero_mem _
    · rw [one_mul, sub_nonneg]
      exact vol_mono (Base.full_mono (le_add_of_nonneg_right hq))

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
