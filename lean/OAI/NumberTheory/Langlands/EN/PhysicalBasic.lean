module

public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.EN.FinitePiece
public import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Comparing finite readings: refinements and independence

These follow directly from joint readings, without prediction estimates.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open FinLaw (unif)

variable {A B C : Lab finiteKit}

lemma HasRate.nonneg {G : Geo finiteKit} {w : ℝ} (h : HasRate G w) : 0 ≤ w := by
  have hn := rate_nonneg G (.ofFinite Bool)
  rw [h] at hn
  refine nonneg_of_mul_nonneg_left hn (Real.log_pos ?_)
  change (1:ℝ) < Nat.card Bool
  norm_num [Nat.card_eq_fintype_card]

lemma HasRate.dist_tag_zero_sq {G : Geo finiteKit} {w : ℝ} (h : HasRate G w) (p : Piece A B) :
    dist (tag G p) 0 ^ 2 = w * Real.log (Nat.card B) := by
  rw [EN.dist_tag_zero_sq, h]

variable (G : Geo finiteKit) (p : Piece A B) (q : Piece A C)

lemma pairing_tag_of_factor (h : ∀ a b, p a = p b → q a = q b) :
    pairing (tag G p) (tag G q) = rate G C := by
  obtain ⟨r, hr⟩ := p.exists_comp q h
  rw [← tag_congr G (r.comp p) q hr, pairing_comm, pairing_tag_comp]

lemma dist_tag_sq_of_factor (h : ∀ a b, p a = p b → q a = q b) :
    dist (tag G p) (tag G q) ^ 2 = rate G B - rate G C := by
  obtain ⟨r, hr⟩ := p.exists_comp q h
  rw [← tag_congr G (r.comp p) q hr, dist_comm, dist_tag_comp_sq]

lemma pairing_tag_of_indep (h : (unif A).Indep p q) :
    pairing (tag G p) (tag G q) = 0 := by
  let r := p.joint q h
  rw [← tag_congr G ((Piece.fst B C).comp r) p (fun _ => rfl),
    ← tag_congr G ((Piece.snd B C).comp r) q (fun _ => rfl), tag_comp,
    tag_comp, pairing_push, pairing_tens, pairing_zero, add_zero, tag_fst, tag_snd,
    pairing_tens, pairing_zero, zero_pairing, add_zero]

lemma coneAdd_tag_of_indep [IsCone G] (h : (unif A).Indep p q) :
    coneAdd (tag G p) (tag G q) = tag G (p.joint q h) := by
  have e := coneAdd_tag_comp G (p.joint q h) (.fst B C)
  rwa [tag_congr G ((Piece.fst B C).comp (p.joint q h)) p (fun _ => rfl),
    tag_congr G ((Piece.fst B C).compl.comp (p.joint q h)) q (fun _ => rfl)] at e

end OAI.NumberTheory.Langlands.EN
