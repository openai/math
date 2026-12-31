module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GameWorks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Packs.SeedPacks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed.ClockPath
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings.Matches.MatchesGates

/-! # Stability of the component of the clock seed -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.Packs
open CategoryTheory Context Sites Forms

variable {k : Type} [Field k] {G : Ground} {A : Arena G}
  {g : Game G k} {s : Scores A g.R} [s.Play g.model]
  {C : (g.stage (free G.Z 1)).ClockSeed} (h : g.Packs s C)
  (rules : g.OperatorRules s)
include h rules

variable [HaveComponent k]

theorem stable_row (r : (g.stage _).Rows)
    (h₁ : ∀ p, ∃ n : ℕ, 0 < n ∧ C.clock.r p ∣ (g.stage _).rowMap r (C.clock.r p) ^ n)
    (h₂ : ∀ p, ∃ n : ℕ, 0 < n ∧ (g.stage _).rowMap r (C.clock.r p) ∣ C.clock.r p ^ n) :
    Component.map (CommAlgCat.ofHom ((g.stage _).rowMap r))
      (Clock.component C.clock) = C.clock.component := by
  rw [Clock.map_component]
  exact ((h.works rules).row r h₁ h₂).component.symm

variable {D : Display k} {M : Markings D} {X : D.Test} {c : Context G.Z}

theorem stable_cut {u v : c ⟶ free G.Z 1} (p : g.Plan u) (q : g.Plan v)
    (f : g.Chart c →ₐ[k] X.base.unop) (hf : Function.Surjective f)
    (hp : M.Matches X (fun i => f (g.map p (C.clock.r i))))
    (hq : M.Matches X (fun i => f (g.map q (C.clock.r i)))) :
    Component.map (CommAlgCat.ofHom (f.comp (g.map p))) (Clock.component C.clock) =
      Component.map (CommAlgCat.ofHom (f.comp (g.map q))) (Clock.component C.clock) := by
  rw [Clock.map_component, Clock.map_component]
  apply Clock.Path.component
  exact C.path f.toRingHom (h.compare rules u u) (h.compare rules v v)
    (h.compare rules u v) (h.compare rules v u)
    hf p q (hp.dvd_pow hq) (hq.dvd_pow hp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.Packs
