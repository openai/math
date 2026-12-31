module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Mesa
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Swirl
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Embark
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.HullUnary

/-!
# A Mesa suffices to seat a crew
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {g : Gleam p X (tack K)}

namespace Mesa

theorem seated (k : Mesa S ρ D g O.c) (c : O.Cushioned ρ g) (w : O.Crew ρ D) :
    O.Seated ρ D g where
  toCrew := w
  toCushioned := c
  raise_cap x _ _ _ _ s m _ _ q := c.cabin_raise k.counter s (w.raise x s m) q
  light_cap x m _ _ q := c.cabin_light (w.light x m) q
  table := k.table
  move_cap e _ _ i _ hop m q := k.read c e (w.authentic e m) i hop q
  commute e _ _ i m _ j _ jj qx qy _ pin q u _ _ h :=
    k.commute c e (w.authentic e m) i j jj qx qy pin q (u := u) h

theorem fits {c} (k : Mesa S ρ D g c) :
    ∃ (T : Staff X I) (O : Coat S T), O.c = c ∧ O.Seated ρ D g := by
  obtain ⟨T,O,rfl,a,w⟩ := Coat.embark (D := D) k.counter k.budget k.pos (by
    rintro _ _ rfl
    exact k.maneuver)
  exact ⟨T,O,rfl,k.seated a w⟩

end Mesa
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
