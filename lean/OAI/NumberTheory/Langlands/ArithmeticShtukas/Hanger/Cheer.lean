module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Grow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Access
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Variegated.GAppoint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Eligible.RAppoint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current.BriefCurrent

/-!
# Growth from passive appointments

To activate Cheers we do not need a prior horizontal sun.
Ingress uses cable passage and schedule comparison at an actual
season through Baked. Here we choose fresh appointments for both
the regular and generic years.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Filter Supply Lander

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

/-- Actual season inputs to Cheer growth through promotion. -/
def Hearth : Prop :=
  ∀ d hd, ∃ p : (W.act d hd).Polished,
    let Q := (W.act d hd).plate p W.shop (W.scope d hd)
    Q.Cafe (W.bg.fuel g.setup) ∧ Q.Warm (W.bg.fuel g.setup)

variable {W}

variable [ScopeAPI W.T]

lemma Seal.grow [HasDonors g W.T.K] [CableKit] (σ : W.Seal) (a : W.Access) (heat : W.Hearth) :
    W.Grow where
  regular {I U c x D} hx un := by
    obtain ⟨d, p, hd, ok⟩ := hx.appoint
    obtain ⟨J, V, b, y, T, w, δ, ar, far, cur, fit⟩ := ok (W.scope d hd) (g.scope_theta W.P d hd)
    obtain ⟨_, cafe, warm⟩ := heat d hd
    exact W.bloom cafe warm (σ.visit d hd far) fit.season (by rfl)
      (far.lim.eventually (eventually_ge_atTop 1)) un (W.rFuel U c x)
      (a.visit d hd ar un) cur.briefing (fit.seasonAfter ..)
  generic {S s I U x D} ss hx un := by
    obtain ⟨J, V, b, e, k, y, exp, -, M, Z, c, w, z, far, -, ok⟩ := hx.appoint W.T.K S
    have hd := fun m => exp.eligible.ok.prime (ss m)
    obtain ⟨cur, fit⟩ := ok (W.scope e.d hd)
    obtain ⟨_, cafe, warm⟩ := heat e.d hd
    have hp := a.probe hd ss (exp.board c) un
    have eq : g.lagSites (W.Q e.d hd).scope (k ∘ c.base) (y.reindex c.base) =
        g.lagSites (W.scope e.d hd) k y ∘ c.base := rfl
    rw [eq] at hp
    exact W.bloom cafe warm (σ.probe _ hd (σ.drive ss exp) far)
      fit.season (by rfl)
      (far.lim.eventually (eventually_ge_atTop 1)) un (W.gFuel U S s x)
      hp cur.briefing (fit.seasonAfter ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
