module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Apex
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Fleet

/-!
# Episode geometry offered to appointment users
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

set_option autoImplicit false
open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Mountain Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}]

variable {R₀ : Theme I} {U : UFrame I} {c : Crew B.N.op R₀}
  {e : Episode l a V} {u : Hut s o l} {g : Tune l a} {D : Daylight S}
  {b : U.Branch (stage V)} {σ : Shift c.years b (u.years e.width)}
  {β : TempoBand U} {A : R₀.Patch}

namespace Episode

abbrev stop (e : Episode l a V) (u : Hut s o l) :=
  u.rush.finalRidge V e.f e.T

abbrev patch (e : Episode l a V) (u : Hut s o l) :=
  u.rush.finalPatch e.T

abbrev finale (e : Episode l a V) (u : Hut s o l) (c : Crew B.N.op R₀)
    (σ : Shift c.years b (u.years e.width))
    (β : TempoBand U) (γ : TempoBand (stage V)) (A : R₀.Patch) (fare : Face → ℝ) :=
  u.rush.Finale β γ c.p u.plate.dials (fun _ => S.clock.totalDim)
    A e.f e.T e.W σ fare

/-- Geometry for an Episode offered to the Era broker. -/
def Era (e : Episode l a V) (u : Hut s o l) (c : Crew B.N.op R₀)
    (σ : Shift c.years b (u.years e.width))
    (β : TempoBand U) (A : R₀.Patch) (g : Tune l a) : Prop :=
  ∃ fare, e.finale u c σ β e.cap A fare ∧
    fare g.pair.fx = 1 ∧ fare g.pair.fy = 1 ∧ fare g.pair.face = 1

abbrev Circuit (e : Episode l a V) (u : Hut s o l) :=
  Mountain.Route e.f (e.stop u)

lemma era (air : e.OnAir D g) {fare : Face → ℝ}
    (f : e.finale u c σ β e.γ A fare)
    (x : fare g.pair.fx = 1) (y : fare g.pair.fy = 1) (z : fare g.pair.face = 1) :
    e.Era u c σ β A g :=
  ⟨_, f.trim (fun _ h => h.1) air.capped (fun _ h => ⟨f.rolls h,f.le h⟩), x,y,z⟩

lemma Era.route [Theme.GrowLaw] [CableKit]
    (h : e.Era u c σ β A g) {p : Pack R₀ U} (ok : p.Ok β A e.f) :
    ∃ r : e.Circuit u, r.Fits b β e.cap A (e.patch u) σ.cable p := by
  obtain ⟨_,f,_⟩ := h
  exact f.exists_route ok

end Episode

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
