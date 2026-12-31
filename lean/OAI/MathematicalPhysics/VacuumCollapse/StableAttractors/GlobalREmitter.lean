module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasConstruct
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Singular emitters and curvature profile

Statement definitions for

* Theorem A(2) (the emitters of A(3)–(4));
* Theorem B(2): one profile for all these emitters in one basin;
* Theorem C: likewise within each collapse region.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Set
open scoped Topology

/-- An emitter is parameterized by affine parameter (proper time in
the timelike case), zero at launch. Its interval is `[0,life)`.
`τ` records interior coordinate time along it. -/
structure Emitter (S : ST) where
  x : ℝ → S
  v : ℝ → X 4
  life : ℝ
  τ : ℝ → ℝ

namespace Emitter

variable {S : ST} (e : Emitter S)

def interval : Set ℝ := Ico 0 e.life

def initial : S.tan := ⟨e.x 0, e.v 0⟩

/-- Every Gram determinant of `n` orthogonal Jacobi fields tends
to zero. This admits fields defined on any open tail (so applies by
restriction to fields on longer intervals). In the null case
restricted to normal vectors, the metric is pulled back from the
screen, so the Gram determinant measures squared screen volume.
Thus for `n = 3` (timelike), `n = 2` (null), this implies in particular
the Tipler condition, which tests a smaller class of fields. -/
def Crushed (n : ℕ) : Prop :=
  ∀ a ∈ e.interval, ∀ J K : Fin n → ℝ → X 4,
    (∀ i, S.Jacobi e.x e.v (J i) (K i) (Ioo a e.life)) →
    (∀ i, ∀ s ∈ Ioo a e.life, (S.g (e.x s)).bil (J i s) (e.v s) = 0) →
    Tendsto (fun s => Mat.det fun i j => (S.g (e.x s)).bil (J i s) (J j s))
      (𝓝[<] e.life) (𝓝 0)

structure Good (P : CollapsePatch S) (base : Set S) (massSq : ℝ) : Prop where
  life : 0 < e.life
  base_mem : e.x 0 ∈ base
  geodesic : S.Geodesic e.x e.v e.interval
  future : ∀ s ∈ e.interval, S.Future (e.x s) (e.v s)
  nonzero : ∀ s ∈ e.interval, e.v s ≠ 0
  norm : ∀ s ∈ e.interval, (S.g (e.x s)).bil (e.v s) (e.v s) = -massSq
  located : ∀ s ∈ e.interval, P.Located (e.x s) (e.τ s)
  mono : StrictMonoOn e.τ e.interval
  late : Tendsto e.τ (𝓝[<] e.life) atTop
  /-- No future endpoint, hence incomplete. -/
  endless : ∀ q ∈ S.pts, ¬Tendsto e.x (𝓝[<] e.life) (𝓝 q)
  high : ∀ C, ∃ᶠ s in 𝓝[<] e.life, C < S.kretsch (e.x s)
  low : ∀ C, ∃ᶠ s in 𝓝[<] e.life, S.kretsch (e.x s) < C
  area : e.Crushed 2
  volume : massSq = 1 → e.Crushed 3

end Emitter

/-- A null emitter and an arc of unit timelike emitters. -/
structure Emitters (S : ST) where
  ray : Emitter S
  arc : ℝ → Emitter S

namespace Emitters

variable {S : ST} (es : Emitters S)

def members : Set (Emitter S) := insert es.ray (es.arc '' Icc 0 1)

def initial : ℝ → S.tan := fun s => (es.arc s).initial

/-- `p` lies on one of the emitters, with interior time `τ`. -/
def Event (p : S) (τ : ℝ) : Prop :=
  ∃ e ∈ es.members, ∃ s ∈ e.interval, e.x s = p ∧ e.τ s = τ

/-- Including that the arc of timelike launches is an injective C¹
immersion into the tangent bundle (an embedding by compactness). -/
structure Good (P : CollapsePatch S) (base : Set S) : Prop where
  ray : es.ray.Good P base 0
  arc : ∀ s ∈ Icc (0 : ℝ) 1, (es.arc s).Good P base 1
  smooth : S.tan.Plot 1 es.initial (Icc 0 1)
  inj : InjOn es.initial (Icc 0 1)
  immersion : ∀ s ∈ Icc 0 1, S.tan.vel (Icc 0 1) es.initial s 1 ≠ 0

end Emitters

/-- Exponent and log-periodic profile. -/
structure Record where
  ν : ℝ
  F : ℝ → ℝ

namespace Record

variable (R : Record)

structure Good : Prop where
  exponent : 2 < R.ν
  periodic : ∃ T > 0, Function.Periodic R.F T
  smooth : ContDiff ℝ 1 R.F
  positive : ∃ t, 0 < R.F t
  negative : ∃ t, R.F t < 0

/-- Along all these emitters,

`kretsch = ρ^(-ν) (A · F(log ρ + B) + O(ρ^ε))`,

where `ρ` is remaining time as read by the emitter's own clock (on
the null emitter, by its affine parameter). -/
def Fits {S : ST} (es : Emitters S) : Prop :=
  ∀ e ∈ es.members, ∃ A > 0, ∃ B : ℝ, ∃ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    |ρ ^ R.ν * S.kretsch (e.x (e.life - ρ)) - A * R.F (Real.log ρ + B)| ≤ C * ρ ^ ε

end Record

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
