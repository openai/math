module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AbsPlan.Still
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service

/-!
# A fixed sightline: terrain and cost
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade
open AbsPlan

/-- Absolute pose, fixed but not necessarily within one chamber.
No dependency on plan, palette or even reference. -/
structure Ray (g : Config F) (d : Donor K) where
  l : Fold g.d.Leg
  r : Fold g.d.Leg
  X : Col → g.clock.Color

namespace Ray

variable (t : Ray g d)

abbrev visit : Visit g K := ⟨d,t.l,t.r⟩

/-- The stationary terrain campaign. -/
abbrev terrain (Q : Service g.setup L d.p) :=
  g.bankVisit Q.scope t.visit t.X

abbrev offset (a : Vista g K) : g.d.Leg → ℝ := a.r - t.l.lag d.p

def cost (a : Vista g K) : ℝ := g.clock.vol (t.offset a)

abbrev copy (c : Face) := mural c t.X

/-- Valid in plan p at the given face. -/
structure Legal (p : AbsPlan g K) (c : Face) : Prop where
  mem : t.visit ∈ p.visits
  wax : p.Wax c t.X

/-- The ray matches the desired palette. -/
structure Here (p : AbsPlan g K) (U : UFrame I) (x : Ramp g.clock I) : Prop where
  mem : t.visit ∈ p.visits
  still : Still x U t.X

variable {t} {p : AbsPlan g K} {c : Face} {x : Ramp g.clock I}

lemma Here.legal (h : t.Here p U x) (e : p.land.Eligible U x) : t.Legal p x.shape :=
  ⟨h.mem,h.still.wax e⟩

lemma Here.below {y} (h : t.Here p U y) (le : Ramp.LE U.f x y) : t.Here p U x :=
  ⟨h.mem,h.still.below le⟩

abbrev Legal.port (h : t.Legal p c) : (p.land (I := I)).Port := .absolute t.visit h.mem

lemma Legal.arrives (h : t.Legal p c)
    (Q : Service g.setup L d.p) {J} {V : UFrame J} (b : U.Branch V) :
    h.port.Arrives d b (t.copy c I) (fun _ => t.terrain Q) where
  eligible := h.wax.eligible U
  donor := rfl
  matches_ae := .of_forall fun _ => rfl

lemma Legal.offset (h : t.Legal p c) (U : UFrame I) :
    Tendsto h.port.offset U.f (𝓝 (t.offset p.vista)) :=
  tendsto_const_nhds

end Ray
end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
