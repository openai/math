module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funded.Activate
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Briefing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tune
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Producing finales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]

namespace Service

variable {g : FieldSetup F} {p : Nat.Primes} {Q : Service g L p} {q : Fuel}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable [Serre.Available.{0}]
variable {R : Theme I} {x : Years L R} {e : x.Buttons} {A : R.Patch}
variable {β : TempoBand U} {γ : TempoBand (stage V)}
variable {f : Face} {y : ℕ → g.QuakeShape}
variable {b : U.Branch V} {T : J → Terrain Q.scope y} {W : J → ℝ}
variable {k : Shift x (staged b) (Q.film.finalYears W)}
variable {s : I → Schedule g.clock} {r : ℝ}

lemma Funded.finale (h : Q.Funded q)
    (ci : V.CI)
    (time : γ.time (finalTempo V))
    (rolls : ∀ t, β.time t → γ.time (t.roll (staged b)))
    (season : Terrain.Season (stage V) f (T ∘ Sigma.fst))
    (ok : ∀ t, γ.time t → Terrain.Season.In f (T ∘ Sigma.fst) t.regime.lo)
    (width : ∀ᶠ j in V.f, 1 ≤ W j)
    (sun : x.Sunrise β e (fun _ => g.clock.totalDim) A f)
    (scale : A.Fueled U q s)
    (brief : Schedule.Briefing s (staged b) (fun j => (T j.1).sched) f r)
    (ignite : k.Ignited e (fun j => Q.dials (W j.1)))
    (passage : ∀ d, β.Over d f → k.cable.Passage (staged b) d A (Q.film.finalPatch T)) :
    Q.film.Finale β γ e Q.dials (fun _ => g.clock.totalDim) A f T W k (slotScale r) where
  sunrise := sun
  active := h.active sun.nonempty ci time season ok width
  ignited := ignite
  lets := Shift.Lets.of_fuel scale (h.scale season) brief.quotients passage
  rolls {_} := rolls _
  le t := staged_le h.tempo (β.valid t)

lemma Funded.finale_top (h : Q.Funded q)
    (fit : Terrain.Fitting V f T) (width : Tendsto W V.f atTop)
    (sun : x.Dawn U e (fun _ => g.clock.totalDim) A f)
    (scale : A.Fueled U q s)
    (brief : Schedule.Briefing s (staged b) (fun j => (T j.1).sched) f r)
    (ignite : k.Ignited e (fun j => Q.dials (W j.1)))
    (passage : ∀ d : Deck U, d.Under f → k.cable.Passage (staged b) d A (Q.film.finalPatch T)) :
    Q.film.Finale ⊤ ⊤ e Q.dials (fun _ => g.clock.totalDim) A f T W k (slotScale r) := by
  have ci : V.CI := ⟨⟨_, tendsto_nat_ceil_atTop.comp width⟩⟩
  have fit' := fit.reindex (stageStep V).reindex
  exact h.finale ci (finalTempo_valid h.tempo)
    (fun t a => (show t.Valid from a).play _) fit'.season (fun _ _ => fit'.seasonIn _)
    (width.eventually (eventually_ge_atTop _)) (sun.sunrise _) scale brief ignite
    (fun d a => passage d a.toUnder)

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
