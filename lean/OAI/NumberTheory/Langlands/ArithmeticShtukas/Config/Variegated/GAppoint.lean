module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arrival
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ExposureOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Road
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.FreshLag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trip

/-!
# Selecting generic appointments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology
variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {I : Type} {U : UFrame I} {s : Stage g.d.N} {x : Ramp g.clock I}
variable (K) [HasDonors g K]

/-- Select a mission for promotion, with exact folded colors.
Useful both to certify age via Hearth, and to pull nominality via terminal passports. -/
lemma Config.Variegated.appoint (hx : g.Variegated s U x) (S : Finset Nat.Primes) :
    ∃ (J : Type) (V : UFrame J) (b : U.Branch V) (e : Excursion g K s I)
      (k : J → s.Packet → ℤ) (y : Ramp g.clock J),
      e.Exposure S b k x y ∧
      y = (e.hues x).reindex b.base ∧
      ∃ (M : Type) (Z : UFrame M) (c : V.Branch Z), ∃ W z,
        c.Far W ∧ Tendsto e.pre U.f (𝓝 z) ∧
        ∀ l : g.setup.Scope e.d.p,
          let T := g.lagSites l k y ∘ c.base
          Current (b.trans c) x.shape (settlementSchedule 0 x)
            (fun m => (T m).sched) (g.lag s z) ∧
          Terrain.Fitting Z x.shape T := by
  obtain ⟨r, he, _⟩ := Road.picked (K := K) (S := S) hx 1
  let lag : I → Lags s.Packet := fun _ => Classical.ofNonempty
  have hk := Lags.schedule_fresh U lag
  have go := he.exposure (b := Lags.schedule U lag) (Eventually.of_forall hk)
  obtain ⟨z,hz⟩ := he.ok.lim
  refine ⟨_,_,_,_,_,_,go,rfl,_,_,Draw.after _,Draw.width (fun _ => ⟨1,one_pos⟩),z,
    Eventually.of_forall (Draw.tendsto _ _),hz,fun l => ?_⟩
  exact ⟨(go.board (Draw.after _)).lagCurrent hz l,
    (go.fitting l rfl).reindex (Draw.after _).reindex⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
