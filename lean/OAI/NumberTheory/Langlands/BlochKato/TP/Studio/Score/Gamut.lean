module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.Universal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score.Loud

/-!
# Scores from a cofinal supply of marks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score

open Lens

variable {P S B : Type}

/-- A sequence of disjoint pairs. -/
structure Gamut (P : Type) where
  a : ℕ → P
  b : ℕ → P

variable [AddCommGroup P] [AddCommGroup S]

def Gamut.score (z : Gamut P) (f : ℕ → ℕ × ℕ) : Score (Twist P S) where
  l n := mark (f n).1 (z.a (f n).2)
  r n := mark (f n).1 (z.b (f n).2)

variable [Lattice P] [AddCommGroup B] [Lattice B]

def Gamut.Full (z : Gamut P) (t : Bed P S B) : Prop :=
  (∀ i, z.a i ⊓ z.b i = 0) ∧ ∀ b, ∃ k, b ≤ t.pole (z.a k) ∧ b ≤ t.pole (z.b k)

variable [PartialOrder S]
variable {t : Bed P S B}

lemma exists_gamut (ok : t.OK) (f : ℕ → B) (hf : ∀ b, ∃ k, b ≤ f k) :
    ∃ z : Gamut P, z.Full t := by
  have h (k) : ∃ p q : P, p ⊓ q = 0 ∧ f k ≤ t.pole p ∧ f k ≤ t.pole q := by
    obtain ⟨q,hq,_,tq⟩ := ok.fresh 0 (f k ⊔ 0) le_rfl le_sup_right
    obtain ⟨p,_,hpq,tp⟩ := ok.fresh _ _ hq (le_sup_right (a := f k))
    exact ⟨_,_,hpq, tp.symm ▸ le_sup_left, tq.symm ▸ le_sup_left⟩
  choose p q hpq hp hq using h
  refine ⟨⟨p,q⟩,hpq, fun b => ?_⟩
  obtain ⟨k,hk⟩ := hf b
  exact ⟨k,hk.trans (hp k), hk.trans (hq k)⟩

variable [Turn S]

lemma Gamut.Full.loud {z : Gamut P} (hz : z.Full t) {f} (h : Universal f) :
    (z.score f).Loud t where
  recurs i n := by
    obtain ⟨m,hm,hf⟩ := h 1 (fun _ => f i) n
    have : f m = f i := hf 0 (by decide)
    exact ⟨m,hm,by simp [Gamut.score, this]⟩
  labels _ := ⟨_,_,_,hz.1 _,rfl,rfl⟩
  strong i b := by
    obtain ⟨k,hk⟩ := hz.2 b
    obtain ⟨m,_,hf⟩ := h 1 (fun _ => (i,k)) 0
    have : f m = (i,k) := hf 0 (by decide)
    exact ⟨m,by simpa [Gamut.score, this]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score
