module

public import OAI.Geometry.PlaneColoring.PaletteCrossing.Schema
public import Mathlib.Basic.Real.Basic

/-!
# King's path argument

Joint interpolation is used as an intermediate-value principle: between
a right word satisfying any predicate and a later left word falsifying it,
there's a jump from true to false.
-/

public section
namespace OAI.Geometry.PlaneColoring.PaletteCrossing

structure Path (t : ℝ) (w : ℝ → Jump) : Prop where
  exit (P : Word → Prop) {a b} :
    a < b → P (w a true) → ¬ P (w b false) →
    ∃ u, a < u ∧ u < b ∧ P (w u false) ∧ ¬ P (w u true)
  initial : (w t true).first
  stop : ¬ (w (t+1) false).first
  endpoint : (w (t+1) false).last
  wrap (j) : matchPrev (w t) j (w (t+1) false)
  transition {a} : t < a → a < t+1 → Word.transition (w a false) (w a true)

variable {t : ℝ} {w : ℝ → Jump} (h : Path t w)
include h

theorem Path.waves_exist :
    ∃ b a, t < b ∧ b < a ∧ a < t+1 ∧ waves (w b) (w a) := by
  obtain ⟨b, tb, be, bl, br⟩ := h.exit Word.first (lt_add_one _) h.initial h.stop
  have bm := ((h.transition tb be).1 bl).resolve_left br
  -- Exit from "same mid-state, or sunk".
  let P (v : Word) := v.sink ∨ v.mid ∧ (w b true).same v
  have p : P (w b true) := Or.inr ⟨bm, fun _ => Iff.rfl⟩
  have n : ¬ P (w (t+1) false) := by
    rintro (s | ⟨m, _⟩)
    · exact s.2.2 h.endpoint
    · exact m 1 (by decide) h.endpoint.1
  obtain ⟨a, ba, ae, al, ar⟩ := h.exit P be p n
  have jump := h.transition (tb.trans ba) ae
  rcases al with s | ⟨am, same⟩
  · exact (ar (Or.inl (jump.2.2.1 s))).elim
  rcases jump.2.1 am with s | last | ⟨m, same'⟩
  · exact (ar (Or.inl s)).elim
  · exact ⟨b, a, tb, ba, ae, bl, bm, am, last, same⟩
  · exact (ar (Or.inr ⟨m, fun j => (same j).trans (same' j)⟩)).elim

theorem Path.changes {b a} (tb : t < b) (ba : b < a) (ae : a < t+1)
    (hw : waves (w b) (w a)) {j} (c : clash (w t) (w b) (w a) j) :
    (∃ u, t < u ∧ u < b ∧ before (w t) j (w u)) ∧
    (∃ v, a < v ∧ v < t+1 ∧ after (w t) j (w v)) := by
  constructor
  · -- Exit from "first and wrong bit, or past first".
    let P (v : Word) := v.late ∨ v.first ∧ ¬ matchBit (w t) j v
    have p : P (w t true) := Or.inr ⟨h.initial, c.1⟩
    have n : ¬ P (w b false) := by
      rintro (l | ⟨_, g⟩)
      · exact l.1 hw.1.1
      · exact g c.2.1
    obtain ⟨u, tu, ub, ul, ur⟩ := h.exit P tb p n
    have jump := h.transition tu (ub.trans (ba.trans ae))
    rcases ul with l | ⟨f, g⟩
    · exact (ur (Or.inl (jump.2.2.2.2 l))).elim
    rcases jump.1 f with f' | m
    · refine ⟨u, tu, ub, f, f', g, ?_⟩
      by_contra n
      exact ur (Or.inr ⟨f', n⟩)
    · exact (ur (Or.inl ⟨m 2 (by decide), m 5 (by decide)⟩)).elim
  · -- Exit from "last and wrong bit".
    let P (v : Word) := v.last ∧ ¬ matchPrev (w t) j v
    obtain ⟨v, av, ve, ⟨f, g⟩, n⟩ :=
      h.exit P ae ⟨hw.2.2.2.1, c.2.2⟩ (fun k => k.2 (h.wrap _))
    have f' := (h.transition ((tb.trans ba).trans av) ve).2.2.2.1 f
    refine ⟨v, av, ve, f, f', g, ?_⟩
    by_contra k
    exact n ⟨f', k⟩

end OAI.Geometry.PlaneColoring.PaletteCrossing
