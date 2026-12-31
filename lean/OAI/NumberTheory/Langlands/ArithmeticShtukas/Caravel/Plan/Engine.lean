module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Aurora
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.Stack
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Belay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Shuttle

/-! # Year-level coefficients required on the shifts -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]

open Filter Confluence

namespace Plan

/-- One day for each slot width (days may depend on the slot). -/
abbrev Battery (x : Plan s) := ∀ u : x.M, s.Day (x.width u)

variable {x : Plan s}

namespace Battery

/-- The day aboard the late slot. -/
abbrev day (j : x.Battery) (k : x.tide.Late) := j k.2.1

abbrev Lights (j : x.Battery) := ∀ k : x.tide.Late, Shuttle s.D (j.day k).big

def radiant {j : x.Battery} (w : j.Lights) (k : x.tide.Late) : s.D.bench.Flint (wires s) :=
  fun X Y f g => ∃ a b, (j.day k).Sun X Y f a b ∧ (w k).carry a = g

def Fresh {C : Ac.{0}} {H : AF K C} (b : s.Floor H) {j : x.Battery} (w : j.Lights) : Prop :=
  ∀ (i : x.Y) (X Y : K) (f : Mor (H X) (H Y)), ∀ᶠ k in (x.tide.blade.over i).f,
    s.D.R.active.Commute (b.fixed f) (w k).u.hom

end Battery

namespace Helm

variable (h : x.Helm) (m : x.Records)

abbrev bladeScope :=
  h.blade.calendar.scope m m.late

abbrev replayScope :=
  h.replay.calendar.scope m.slow m.late

abbrev internScope :=
  h.intern.calendar.scope m m.late

variable {C : Ac.{0}} {H : AF K C} {A : Active H}

structure Engine [Brew] (r : s.Repeat) (D : Stored S A) (b : s.Floor H) : Prop where
  chains : h.Chains
  replay (m : x.Records) : ∀ᶠ i in x.tide.slow.f, ∀ p X Y (f : s.Ray X Y) g, Replays r f g →
    ((h.replayScope m).foot i p).WireRel X Y f (g ∘ x.tide.angle)
  intern (m : x.Records) : ∀ᶠ i in x.y.f, ∀ p X Y
      (u : x.tide.Tail → s.Row H (s.root X) (s.root Y)),
    (∀ t z, D.Supports x.seed (u t z)) →
    ∃ f, x.east.bench.s.Supports x.east.regionSeed f ∧
      ((h.internScope m).foot i p).WireRel X Y f (fun k => b.hmat _ _ (u k.2))
  clear : Flash.Clear x.y (fun _ => x.home.lamp.H)
  blade (m : x.Records) (j : x.Battery)
    (laws : ∀ u, (∃ d, (j u).Laws d) ∧ (j u).Horizontal b)
    (w : j.Lights) (fresh : Battery.Fresh b w) :
    (h.bladeScope m).Aurora (Battery.radiant w) (fun _ => berth s x.seed)

end Helm
end Plan
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
