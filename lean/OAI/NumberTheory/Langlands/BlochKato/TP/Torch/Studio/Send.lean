module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Lit

/-!
# Additive transport of literal dial levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio
open Filter Edge

variable {μ : Type} {u : Ultrafilter ℕ}

def Sends (f : Raw μ u →+ Raw μ u) (X Y : Word μ u) : Prop := ∀ ⦃x⦄, x ∈ X → f x ∈ Y

variable {f : Raw μ u →+ Raw μ u} {X Y X' Y' : Word μ u}
variable {ι : Sort*} {S T : ι → Word μ u}

lemma sends_iff : Sends f X Y ↔ X ≤ Y.comap f := Iff.rfl

lemma sends_bot : Sends f ⊥ ⊥ := sends_iff.mpr bot_le

lemma Sends.inf (h : Sends f X Y) (h' : Sends f X' Y') : Sends f (X ⊓ X') (Y ⊓ Y') :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩

lemma sends_iInf (h : ∀ i, Sends f (S i) (T i)) : Sends f (⨅ i, S i) (⨅ i, T i) :=
  fun _ hx => AddSubgroup.mem_iInf.mpr fun i => h i (AddSubgroup.mem_iInf.mp hx i)

lemma sends_iSup (h : ∀ i, Sends f (S i) (T i)) : Sends f (⨆ i, S i) (⨆ i, T i) :=
  sends_iff.mpr <| iSup_le fun i _ hx => le_iSup T i (h i hx)

variable {d : Dial μ} {p q : Pin} {F E L : GField} {a : μ → ℝ}

/-- Transport on primitive inputs suffices; `L` limits dial field. -/
lemma sends_lit (hp : ∀ b : Pin, b.Through L →
      Sends f (deck u F (p-b) a) (deck u E (q-b) a))
    (hs : ∀ i x t, (Dial.site i x).Over L → Sends f (sprig u a i x t) (sprig u a i x t))
    (hd : d.Over L) (t : ℝ) :
    Sends f (d.lit u F p a t) (d.lit u E q a t) := by
  have h0 : Sends f (deck u F p a) (deck u E q a) := by
    simpa using hp _ Pin.through_zero
  induction d generalizing t with
  | «const» c =>
    rw [Dial.lit_const, Dial.lit_const]; split
    · exact h0
    · exact sends_bot
  | pin e =>
    rw [Dial.lit, Dial.lit]
    by_cases h : 0 < e
    · simp only [h, ↓reduceIte]
      exact hp _ (Pin.Through.smul hd _)
    · simp only [h, ↓reduceIte]
      split
      · exact h0
      · exact sends_bot
  | site i x =>
    exact h0.inf (sends_iInf fun _ => sends_iInf fun _ => hs _ _ _ hd)
  | shift _ _ ih => exact ih hd _
  | scale c _ ih =>
    rcases lt_or_ge 0 c with h|h
    · rw [Dial.lit_scale h, Dial.lit_scale h]
      exact ih hd _
    · rw [Dial.lit_scale_nonpos h, Dial.lit_scale_nonpos h, Dial.lit_const, Dial.lit_const]
      split
      · exact h0
      · exact sends_bot
  | min _ _ h k => exact (h hd.1 _).inf (k hd.2 _)
  | plus _ _ h k =>
    rw [Dial.lit_plus, Dial.lit_plus]
    exact sends_iInf fun _ => sends_iInf fun _ => sends_iSup fun _ =>
      sends_iSup fun _ => (h hd.1 _).inf (k hd.2 _)

end Studio

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
