module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Book
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Edge.Blend
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Sprig
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Dial

/-!
# Literal dial levels

The dial DSL interpreted in polynomial germs, primal orientation. The
absolute length law asks only for cuts of these expressions (not general
terms in a modular lattice). All levels are approached from the left.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Edge
open scoped Classical

variable {μ : Type}

def tuck (p e : Pin) (t : ℝ) : Pin := p - max t 0 • e

lemma tuck_nonpos {t} (h : t ≤ 0) (p e) : tuck p e t = p := by
  rw [tuck, max_eq_right h, zero_smul, sub_zero]

lemma tuck_anti {e} (he : 0 ≤ e) (p) : Antitone (tuck p e) := by
  intro s t h x
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (max_le_max h le_rfl) (he x)) _

lemma tuck_le {e} (he : 0 ≤ e) (p) (t : ℝ) : tuck p e t ≤ p := by
  intro x
  exact sub_le_self _ (mul_nonneg (le_max_right _ _) (he x))

lemma tuck_through {p e : Pin} {F} (hp : p.Through F) (he : e.Through F) (t : ℝ) :
    (tuck p e t).Through F := hp.sub (he.smul _)

lemma tuck_width (p e : Pin) (t : ℝ) :
    Pin.width (tuck p e t) = Pin.width p - max t 0 * Pin.width e := by
  rw [tuck, map_sub, map_smul, smul_eq_mul]

variable (u : Ultrafilter ℕ) (F : GField) (p : Pin) (a : μ → ℝ)

namespace Dial

/-- Literal levels of a dial at root width pin p. -/
def lit : Dial μ → ℝ → Word μ u
  | .const c => fun t => if t ≤ c then deck u F p a else ⊥
  | .pin e => if 0 < e then fun t => deck u F (tuck p e t) a
              else fun t => if t ≤ 0 then deck u F p a else ⊥
  | .site i x => fun t => deck u F p a ⊓ close (sprig u a i x) t
  | .shift c d => fun t => d.lit (t-c)
  | .scale c d => if 0 < c then fun t => d.lit (t/c)
                  else fun t => if t ≤ 0 then deck u F p a else ⊥
  | .min d e => fun t => d.lit t ⊓ e.lit t
  | .plus d e => blend d.lit e.lit

variable {u F p a}
variable {d e : Dial μ} {q : Pin} {i : μ} {x : Option (AlgClosure ℚ)} {s t c : ℝ}

lemma lit_const :
    (const c).lit u F p a t = if t ≤ c then deck u F p a else ⊥ := rfl

lemma lit_pin (hq : 0 < q) :
    (pin q).lit u F p a t = deck u F (tuck p q t) a := by rw [lit, ite_eq_left hq]

lemma lit_pin_invalid (hq : ¬ 0 < q) :
    (pin q).lit u F p a = (const 0).lit u F p a := by simp only [lit, ite_eq_right hq]

lemma lit_site :
    (site i x).lit u F p a t = deck u F p a ⊓ close (sprig u a i x) t := rfl


lemma lit_shift :
    (shift c d).lit u F p a t = d.lit u F p a (t-c) := rfl

lemma lit_scale (hc : 0 < c) :
    (scale c d).lit u F p a t = d.lit u F p a (t/c) := by rw [lit, ite_eq_left hc]

lemma lit_scale_nonpos (hc : c ≤ 0) :
    (scale c d).lit u F p a = (const 0).lit u F p a := by simp only [lit, ite_eq_right hc.not_gt]

lemma lit_min :
    (min d e).lit u F p a t = d.lit u F p a t ⊓ e.lit u F p a t := rfl

lemma lit_plus :
    (plus d e).lit u F p a = blend (d.lit u F p a) (e.lit u F p a) := rfl

/-- Align two thresholds for cut comparisons. -/
def stack (d : Dial μ) (s : ℝ) (e : Dial μ) (t : ℝ) : Dial μ :=
  min (shift (-s) d) (shift (-t) e)

lemma lit_stack :
    (d.stack s e t).lit u F p a 0 = d.lit u F p a s ⊓ e.lit u F p a t := by
  rw [stack, lit_min, lit_shift, lit_shift, zero_sub, zero_sub, neg_neg, neg_neg]

lemma Over.stack (hd : d.Over F) (he : e.Over F) :
    (d.stack s e t).Over F := ⟨hd, he⟩

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
