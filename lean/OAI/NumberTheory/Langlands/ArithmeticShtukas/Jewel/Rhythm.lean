module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rhyme
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stroke

/-! # Rhythm via drum-stroke amber -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac
open LatticeModifications Supply PIT VHS

private theorem plenty {r : Set ℕ} (h : Galley.Layout.Frequent r) : r.Nonempty :=
  (h 0).imp fun _ a => a.1

theorem rhythmLaw : RhythmLaw where
  exists_here := by
    intro F _ _ g K _ _ G I U c D d m w y t
    obtain ⟨a, hx, e⟩ := Amber.obtain_width (Here.age w.awake t c.fx).decks
      (plenty w.cut.sound.x.rolesSeed) c.ξ w.cut.wide.1.1.supports
    obtain ⟨b, hy, f⟩ := Amber.obtain_width (Here.age w.awake t c.fy).decks
      (plenty w.cut.sound.y.rolesSeed) c.ζ y
    exact ⟨a, b, hx.usage, hx.width, e, hy.usage, hy.width, f⟩
  raise := by
    intro F _ _ g K _ _ G I U c D d e m n a b w s t
    have k := (Here.age w.awake s.src c.fx).decks.kit_le (Here.age w.awake s.tgt c.fx).decks s.deck
    have ha := Amber.enlarge (a := a) ⟨t.xUsage, t.xWidth⟩ k
    have hb := Amber.enlarge (a := b) ⟨t.yUsage, t.yWidth⟩ k
    exact ⟨ha.usage, ha.width, t.x, hb.usage, hb.width, t.y⟩
  echo := by
    intro F _ _ g I J U V c T m a b f p t
    have ha := Amber.read (a := a) ⟨t.xUsage, t.xWidth⟩ p (m.pull f) rfl
    have hb := Amber.read (a := b) ⟨t.yUsage, t.yWidth⟩ p (m.pull f) rfl
    exact ⟨ha.usage, ha.width, t.x, hb.usage, hb.width, t.y⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
