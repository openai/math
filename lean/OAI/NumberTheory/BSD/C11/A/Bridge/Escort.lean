module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Defs
public import OAI.NumberTheory.BSD.C11.A.Bridge.Full
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree

/-!
# Pressure-preserving embeddings

Embeddings used to pass from split graded bundle lattices to the actual
bundle carriers, including padding by spectators in simultaneous realizations.
-/

@[expose] public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C11

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {D : Degree L} {E : Degree M} {H : Degree N} {f : L → M} {g : M → N}

/-- An embedding of degrees preserving tilted calls (expressed here
using the cut-list pressure convention). -/
structure Escort (f : L → M) (D : Degree L) (E : Degree M) : Prop where
  embed : Embed 1 f
  agree : Matches f D E
  pressure (t p) : E.pressure t (p.push f) = D.pressure t p

lemma Matches.trans (h : Matches f D E) (k : Matches g E H) : Matches (g ∘ f) D H := by
  intro x hx
  obtain ⟨hy,hy'⟩ := h x hx
  exact ⟨(k _ hy).1, (k _ hy).2.trans hy'⟩

lemma Matches.pressure_le (h : Matches f D E) (hf : Embed 1 f) (t p) :
    D.pressure t p ≤ E.pressure t (p.push f) := by
  refine D.pressure_le fun x hx => ?_
  obtain ⟨hy,hy'⟩ := h x hx
  rw [Penalty.cost]
  simpa only [hy', hf.len_eq, one_mul, Penalty.push_cost, hf.gap_eq] using
    E.le_pressure hy t (p.push f)

lemma Matches.shifted (h : Matches f D E) (hf : Embed 1 f) (s : ℝ) :
    Matches f (D.shift s) (E.shift s) := by
  intro x hx
  obtain ⟨hy,hy'⟩ := h x hx
  exact ⟨hy, by rw [D.d_shift hx, E.d_shift hy, hy', hf.len_eq, one_mul]⟩

namespace Escort

lemma trans (h : Escort f D E) (k : Escort g E H) : Escort (g ∘ f) D H where
  embed := by simpa only [one_mul] using k.embed.comp h.embed
  agree := h.agree.trans k.agree
  pressure t p := by
    rw [← h.pressure, ← k.pressure, Penalty.push_push]
    rfl

lemma of_dominance (hf : Embed 1 f) (ha : Matches f D E)
    (hb : ∀ y, E.reg y → ∃ x, D.reg x ∧ len x = len y ∧ E.d y ≤ D.d x ∧
      ∀ u, gap x u ≤ gap y (f u)) : Escort f D E where
  embed := hf
  agree := ha
  pressure t p := by
    refine le_antisymm (E.pressure_le fun y hy => ?_) (ha.pressure_le hf t p)
    obtain ⟨x,hx,hl,hd,hg⟩ := hb y hy
    rw [← hl, Penalty.push_cost]
    refine le_trans (sub_le_sub (add_le_add hd le_rfl) ?_) (D.le_pressure hx t p)
    exact p.sum_mono fun u _ => hg u

lemma shifted (h : Escort f D E) (s : ℝ) :
    Escort f (D.shift s) (E.shift s) where
  embed := h.embed
  agree := h.agree.shifted h.embed s
  pressure _ _ := by rw [D.pressure_shift,E.pressure_shift,h.pressure]

lemma call (h : Escort f D E) : E.call = D.call := by
  ext t
  simpa only [Penalty.zero_push, Degree.pressure_zero, neg_neg] using h.pressure (-t) 0

lemma law (h : Escort f D E) : E.law = D.law :=
  E.law_congr h.call

end Escort

lemma _root_.OAI.NumberTheory.BSD.Degree.FullEmbedding.agree (h : D.FullEmbedding E f) :
    Matches f D E :=
  fun x hx => ⟨(h.reg x).mpr hx, h.d x⟩

lemma _root_.OAI.NumberTheory.BSD.Degree.FullEmbedding.escort (h : D.FullEmbedding E f) :
    Escort f D E := by
  refine Escort.of_dominance h.embed h.agree fun y hy => ?_
  obtain ⟨x,rfl⟩ := h.surj hy
  exact ⟨x, (h.reg x).mp hy, (h.len x).symm, (h.d x).le, fun u => by rw [h.embed.gap_eq, one_mul]⟩

lemma Escort.refl (D : Degree L) : Escort id D D :=
  (Degree.FullEmbedding.refl D).escort

end OAI.NumberTheory.BSD.C11
