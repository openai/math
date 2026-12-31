module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Aim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Term
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.SliceMap

/-!
# Rescale a grid and its answers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Grid

variable {D : Ac.{0}} [Abel D] [Measured D]

structure Rescale (C D : Ac.{0}) [Abel C] [Abel D] [Measured C] [Measured D] (mass : ℝ) where
  F : AF C D
  exactF : F.Exact
  pos : 0 < mass
  scale (X) : len D (F X) = mass⁻¹ * len C X

namespace Rescale
variable (r : Rescale C D mass) (B : Frame g mass)

abbrev grid (g : Grid C (Context A μ)) := g.map r.F r.exactF

def frame : Frame (r.grid g) 1 where
  rect := {
    length c := by
      change len D (r.F _) = _
      rw [r.scale, B.rect.length, ← mul_assoc, inv_mul_cancel₀ r.pos.ne']
    inf := by
      intro c d
      have h : (r.grid g).piece (c ⊓ d) = (r.grid g).piece c ⊓ (r.grid g).piece d := by
        unfold grid
        rw [← mapSlice_piece, ← mapSlice_piece, ← mapSlice_piece, B.rect.piece_inf, mapSlice_inf]
      exact AddSubgroup.ext fun x => show x ∈ (r.grid g).piece (c ⊓ d) ↔ _ from by rw [h]; rfl
    }
  box z := g.mapSlice r.F r.exactF (B.box z)
  empty p := by rw [B.empty, mapSlice_piece]
  anchor p t a := by
    unfold grid
    rw [← mapSlice_piece, ← mapSlice_inf, g.mapSlice_rank _ _ _ r.scale, B.anchor, ← mul_assoc,
      inv_mul_cancel₀ r.pos.ne']
  obey h := by
    have e (t : Term μ) :
        t.eval (fun z => g.mapSlice r.F r.exactF (B.box z)) =
          g.mapSlice r.F r.exactF (t.eval B.box) :=
      (Term.eval_hom _ (mapSlice_bot ..) (mapSlice_inf _ _ _) (mapSlice_sup _ _ _) _ (fun _ => rfl)).symm
    rw [e, e]; exact mapSlice_mono _ _ _ (B.obey h)

lemma defect (a S) :
    (r.frame B).rect.defect a (g.mapSlice r.F r.exactF S) = mass⁻¹ * B.rect.defect a S := by
  obtain ⟨p, h⟩ := exists_full S
  have k := g.mapSlice_mono r.F r.exactF h
  rw [mapSlice_piece] at k
  unfold Rect.defect
  rw [B.rect.cut_eq_inf_piece _ h, (r.frame B).rect.cut_eq_inf_piece _ k]
  unfold grid
  rw [← mapSlice_piece, ← mapSlice_inf, g.mapSlice_rank _ _ _ r.scale,
    g.mapSlice_rank _ _ _ r.scale, mul_sub]

variable {B}

def map (w : Couple g) : Couple (r.grid g) :=
  fun b => g.mapActor r.F r.exactF (w b)

lemma map_part (w : Couple g) (i) :
    (r.map w).part i = g.mapActor r.F r.exactF (w.part i) := by
  cases i with
  | all | lhs => rfl
  | rhs => exact (map_sub _ _ _).symm

lemma answer {a q w} (h : Answer B a q w) :
    Answer (r.frame B) a q (r.map w) where
  inj := Actor.inj_rank fun p => by
    unfold map grid
    rw [← mapSlice_piece, ← mapSlice_image, g.mapSlice_rank _ _ _ r.scale,
      g.mapSlice_rank _ _ _ r.scale, Actor.rank_image_eq h.inj]
  hit p t i := by
    have k := g.mapSlice_mono r.F r.exactF (h.hit p t i)
    rw [mapSlice_image, mapSlice_fin] at k
    rw [map_part]; exact k
  loss b p e := by
    have k := mul_le_mul_of_nonneg_left (h.loss b p e) (inv_nonneg.mpr r.pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ r.pos.ne', ← r.defect B, mapSlice_image, mapSlice_piece] at k
    exact k

lemma answers {I : Type} {a : I → Aim μ} {q w} (h : Answers B a q w) :
    Answers (r.frame B) a q (r.map ∘ w) :=
  ⟨fun _ => r.answer (h.1 _), fun i j n b c => (h.2 i j n b c).map _⟩

end Rescale
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
