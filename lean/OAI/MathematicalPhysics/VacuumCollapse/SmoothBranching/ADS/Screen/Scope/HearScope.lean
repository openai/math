module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Sync

/-!
# Profiles in families

For the matching solver (ADS qscreen). Besides the motion of
the marks we need to track varying axes, in particular in the
compact part of the inner profile where spatial derivatives
away from the azimuthal direction can be expensive.

The parameter setting `Scope` also incorporates the comparison
of orbits into the regularity predicates; this way we can reason
once to get applicability for

* any particular choice of axes etc.,
* dependence on parameters via joint lifting or along motions, and
* equality on related orbits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear

structure Scope (X : Type) where
  F : Family X
  Q : X → KMat 3 3
  w : ℝ
  T : K
  σ : X → Speed
  sync : X → X → (Phase → Phase → Prop) → Prop

namespace Scope

variable {X RX : Type} [Reps X RX] (S : Scope X)

def range (a : X) : Range := ⟨S.F.k, S.F.plan a, S.Q a, S.w, S.T⟩

def hot (j : ℝ) : Family X := { S.F with plan := fun a => Hear.hot (S.F.plan a) j }

structure Match (a b : X) (r : Phase → Phase → Prop) : Prop where
  left : a ∈ S.F.dom
  right : b ∈ S.F.dom
  strip : (S.F.plan a).s = (S.F.plan b).s
  axes : S.Q a = S.Q b
  rel : Lab.Relation (S.σ a) (S.σ b) r

/-- Admissible settings. -/
structure Valid (j : ℝ) : Prop where
  family : S.F.Valid
  range (a) : a ∈ S.F.dom → (S.range a).Valid j
  axes : S.F.Item 0 S.Q
  speed : S.F.Item 0 S.σ
  sync {a b r} : S.sync a b r → S.Match a b r
  ceiling : S.F.k ≤ (s 488 : ℝ)
  width_lo : (c 130 : ℝ) ≤ S.w
  width_hi : S.w ≤ (c 130 : ℝ) * haze
  buffer : 1 ≤ S.T
  buffer_price : Price (-(s 488 : ℝ)) S.T
  heat : Heat j

section
variable {A B : Type} [Prices A] [Arcs A] [Reps A B]

/-- Family-style single item, with sync. -/
structure Item (v : ℝ) (u : X → A) : Prop where
  item : S.F.Item v u
  agree {a b r} : S.sync a b r → u a = u b

/-- Lab-time item. -/
structure Bell (v : ℝ) (u : X → K → A) : Prop where
  rings : Rings S.F v u
  agree {a b r} : S.sync a b r → u a = u b

end

/-- Knob profile. Argument: inner time. -/
structure Knows (v : ℝ) (u : X → K → Knob) : Prop where
  knows (a) : a ∈ S.F.dom → (S.range a).Knows v (u a)
  joint : LiftsOn (fun p : X × K × KS2 => Knob.point p.2.2 (u p.1 p.2.1)) {p | p.1 ∈ S.F.dom}
  arc {a f} : S.F.paths a f →
    ∀ t n, Arc (fun z => Knob.point n (u (a z) (f z t / ftn)))
  agree {a b r} : S.sync a b r → u a = u b

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

structure Face (v : ℝ) (u : X → WField A) : Prop where
  face : S.F.Face v u
  deck (a) : a ∈ S.F.dom → DeckW (u a)
  agree {a b r} : S.sync a b r → AgreeW r (u a) (u b)

/-- Hot bulk. -/
structure Bulk (j v : ℝ) (u : X → TField A) : Prop where
  bulk : (S.hot j).Bulk v u
  deck (a) : a ∈ S.F.dom → DeckT (u a) kTube
  agree {a b r} : S.sync a b r → AgreeT r (u a) (u b) kTube

variable [Reps A B]

/-- Centered family. Motion is at fixed space point in the
oblique axes, and comoving lab time. -/
structure Mantle (m : K) (j v : ℝ) (u : X → TField A) : Prop where
  mantle (a) : a ∈ S.F.dom → (S.range a).Mantle m j v (u a)
  joint : LiftsOn (fun p => u p.1 0 p.2)
    {p : X × KV 4 | p.1 ∈ S.F.dom ∧ p.2 ∈ (S.range p.1).spot m j}
  arc {a f} : S.F.paths a f →
    ∀ t y, ktx t y ∈ (S.range (a 0)).spot m j →
      Arc (fun z => u (a z) 0 (ktx (f z t) (S.Q (a z) *ᵥ y)))
  agree {a b r} : S.sync a b r → Set.EqOn (u a 0) (u b 0) ((S.range a).spot m j)

/-- Profile in families, on both the spot and the exterior. -/
structure FieldOK (m : K) (j v : ℝ) (u : X → TField A) : Prop where
  mantle : S.Mantle m j v u
  crop : S.Bulk j v (fun a => Hear.crop (S.F.plan a).s j (u a))

abbrev Full (j v : ℝ) (u : X → TField A) : Prop := S.FieldOK ftn j v u
abbrev Front (j v : ℝ) (u : X → TField A) : Prop := S.FieldOK 0 j v u

/-- Inner-face profile in the station coordinates. First argument
is lab time. The second is an inner spacetime point, with
insensitivity to its time coordinate. -/
structure Root (v : ℝ) (u : X → K → KV 4 → A) : Prop where
  ear (a) : a ∈ S.F.dom → ∀ t, Ear S.w (S.F.plan a).p S.T 0 (u a t)
  yaw (a) : a ∈ S.F.dom → ∀ t y, y ∈ extAF S.w →
    Hol (fun φ => u a t (AxK.rot φ y)) (disc (S.F.plan a).p 0)
  bell (y) : y ∈ extAF S.w → S.Bell v (fun a t => u a t y)
  joint : LiftsOn (fun p => u p.1 p.2.1 p.2.2) (S.F.dom ×ˢ (Set.univ ×ˢ extAF S.w))

end Scope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
