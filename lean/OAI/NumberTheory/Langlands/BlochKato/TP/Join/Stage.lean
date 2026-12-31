module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Request
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Placement

/-!
# Reading marker boards in finite stages

In each stage `i`, a cropped band diagram `D` with many twisted charts (`T`) each
at a different placement. For every marker twist request, eventually *all*
placements satisfy it. Averaging placements will allow us to charge the swap
at any smaller fixed pencil intervals, using just a bound at the total box.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open Twist Filter

variable {I : Type}

/-- Move a context to a placement. -/
def here {A : Anch} {μ : Type} {n : ℕ} (k : Placement μ n)
    (c : Context A μ) : Context A μ :=
  (c.1, locate n k c.2)

theorem bandVol_locate {μ : Type} (n) (k : Placement μ n) (b : Band μ) :
    bandVol (locate n k b) = bandVol b := by simp [bandVol]

theorem vol_here {A : Anch} {μ : Type} {n : ℕ} (k : Placement μ n)
    (c : Context A μ) : vol (here k c) = vol c := by
  simp [here, vol, bandVol_locate]

theorem bandVol_total (μ : Type) [Finite μ] (n : ℕ) :
    bandVol (total μ n) = span n ^ Nat.card μ := by
  cases nonempty_fintype μ
  simp [bandVol_prod, total, max_eq_left (span_nonneg n), Nat.card_eq_fintype_card]

theorem bandVol_total_pos (μ : Type) [Finite μ] {n : ℕ} (hn : 0 < n) :
    0 < bandVol (total μ n) :=
  (bandVol_total μ n).symm ▸ pow_pos (span_pos hn) _

variable (U : Filter I) (N : I → ℕ) (μ : Type) (A : Anch)
  {L : I → Type} [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)]
  (rank : ∀ i, L i → ℝ) (w : ∀ i, WPin A → L i)

/-- Conditions with placement wires `c ↦ D i (here k c)`. -/
structure StageOK
    (D : ∀ i, Context A μ → L i)
    (T : ∀ i, Placement μ (N i) → Base μ × Tw μ → L i) : Prop where
  all_eq (p) : ∀ᶠ i in U, D i (p, total μ (N i)) = w i p
  rank_eq (p) : ∀ᶠ i in U, ∀ b, Inside (N i) b →
    rank i (D i (p,b)) = (bandVol (total μ (N i)))⁻¹ * vol (p,b)
  inf (p q) : ∀ᶠ i in U, ∀ b c, Inside (N i) b → Inside (N i) c →
    D i (p ⊓ q, b ⊓ c) = D i (p,b) ⊓ D i (q,c)
  empty (p : Base μ) : ∀ᶠ i in U, ∀ k, T i k (p,0) = D i (here k p.full)
  cost_le (p : Base μ) (t) : ∀ᶠ i in U, ∀ k,
    T i k (p,t) ≤ D i (here k (Base.full (p + cost t)))
  anchor (p : Base μ) (t) (a : A) : ∀ᶠ i in U, ∀ k,
    rank i (T i k (p,t) ⊓ D i (here k (Base.attach (p + cost t) a))) =
      (bandVol (total μ (N i)))⁻¹ * vol (p.attach a)
  obey {s t : Term μ} : Req s t → ∀ᶠ i in U, ∀ k, s.eval (T i k) ≤ t.eval (T i k)

def StageLooks := ∃ D T, StageOK U N μ A rank w D T

variable {U N μ A rank w}

theorem StageLooks.comp {J : Type} {v : Filter J} {f : J → I}
    (h : StageLooks U N μ A rank w) (t : Tendsto f v U) :
    StageLooks (L := fun j => L (f j)) v (N ∘ f) μ A (fun j => rank (f j)) (fun j => w (f j)) := by
  obtain ⟨D,T,e⟩ := h
  exact ⟨fun j => D (f j), fun j => T (f j), {
    all_eq p := t.eventually (e.all_eq p)
    rank_eq p := t.eventually (e.rank_eq p)
    inf p q := t.eventually (e.inf p q)
    empty p := t.eventually (e.empty p)
    cost_le p x := t.eventually (e.cost_le p x)
    anchor p x a := t.eventually (e.anchor p x a)
    obey h := t.eventually (e.obey h)
  }⟩

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
