module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Pure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Badge
import OAI.Analysis.AsymptoticField.ChangeOfChart


open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

set_option autoImplicit false

namespace PressureFeedback.LayerMatching
open Analysis.AsymptoticField LaunchDepth PressureFeedback MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Estate

variable [a : Params]

/-- Usable for a track hop (and its coupon). The valuation rates
are `h` (horizontal) and `j` (vertical). -/
structure Blue (E : Estate) (c : LaunchDepth.Track) (i : ℕ)
    (G : SupplementaryPaths.Placement) (h j : ℝ) : Prop where
  ok : E.OK
  early : E.U ⊆ Ioo 0.28 0.31
  bound : ∀ x ∈ E.Ω, ‖x‖ ≤ Real.exp (a.B 270)
  size : ∀ x ∈ E.dom, ‖E.S x‖ ≤ 1
  bt : E.bt = a.S 209.5
  g : E.g = a.B 299
  frame : E.Jet (E.bar E.S) (Real.exp (a.S 220))
  pay : a.B 302 ≤ E.p
  time : E.start = c.start i
  gate : EqOn (MovingDomain.freeze E.S E.start) (G i) E.Ω
  ambient : E.H = Function.uncurry (WaveMatch.ambient c i)
  horiz (k) : k ≠ 2 → ‖E.dx k‖ = h
  vert : ‖E.dx 2‖ = j
  lower : E.d ^ 2 ≤ j
  upper : j ≤ E.d ^ 2 * Real.exp (a.B 302)
  xdirs : E.xdirs = WindingPlacement.window h⁻¹ j⁻¹

namespace Blue
variable {E : Estate} {c : LaunchDepth.Track} {i : ℕ} {G : SupplementaryPaths.Placement} {h j : ℝ}
  (b : E.Blue c i G h j)
include b

/-- Poses are hops for Reach comparisons. -/
theorem hop {π u Y} (p : E.Pose π u Y) : SupplementaryPaths.Hop c i E.U E.Ω E.K G π Y := by
  unfold SupplementaryPaths.Hop
  rw [← b.time]
  have e := p.euler
  rw [b.ambient] at e
  refine ⟨b.ok.open_U, b.ok.start, b.ok.open_Ω, b.ok.inset, e, p.close.size, ?_, ?_⟩
  · exact fun x hx => (p.start x hx).trans (b.gate hx)
  · have e' : MovingDomain.fibre E.dom E.start = E.Ω :=
      Set.ext fun _ => and_iff_right b.ok.start
    have l := p.launch
    unfold MovingDomain.Starts at l
    rw [e'] at l
    exact l

theorem dirs :
    E.dirs = {v : 𝓡 | ‖v‖ ≤ Real.exp (-a.S 209.5)} ×ˢ WindingPlacement.window h⁻¹ j⁻¹ := by
  rw [← b.bt, ← b.xdirs]
  rfl

end Blue
end Estate

/-! ## Studios -/

/-- A winding equipped for work on any (sufficiently deep) short
or pair band. -/
structure Studio where
  c : LaunchDepth.Track
  R : ℕ → ℝ
  G : SupplementaryPaths.Placement
  Ω : Set AsymptoticVector3
  S : ℕ → 𝓡 → AsymptoticVector3 → AsymptoticVector3
  j : ℕ → ℝ
  box : Set AsymptoticVector3

namespace Studio

variable (s : Studio)

/-- Permitted cores: margin independent of the leg. -/
structure Core (K : Set AsymptoticVector3) : Prop where
  inset : MovingDomain.Inset s.Ω K
  stable {x y} : x ∈ K → y ∈ s.box → x+y ∈ K

open scoped Pointwise in
/-- Cover a seed to produce a core. -/
def grow (K : Set AsymptoticVector3) := K + s.box

variable [a : Params]

/-- Select time band for solving. -/
def Band (i : ℕ) (U : Set 𝓡) : Prop :=
  (i ≤ s.c.m ∧ U = (Track.shortBand s.c) i) ∨
    (i < s.c.m ∧ U = (Track.pairBand s.c) i)

section
variable {s} {i : ℕ}

theorem Band.short (hi : i ≤ s.c.m) : s.Band i (Track.shortBand s.c i) := .inl ⟨hi, rfl⟩
theorem Band.pair (hi : i < s.c.m) : s.Band i (Track.pairBand s.c i) := .inr ⟨hi, rfl⟩

theorem Band.le {U} (w : s.Band i U) : i ≤ s.c.m :=
  Or.elim w (·.1) (·.1.le)
end

/-- Depth test. Price logarithmic. -/
abbrev Pays (d p : ℝ) := Real.exp (10 ^ 120 * p) < d

omit [Scale] a in
theorem Pays.mono {d p d' p' : ℝ} (b : Pays d p) (dle : d ≤ d') (ple : p' ≤ p) :
    Pays d' p' :=
  lt_of_le_of_lt
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ple (by positivity)))
    (lt_of_lt_of_le b dle)

/-- Make an estate with this studio. This does *not* enlarge K;
can always use `grow` first. -/
def make (K : Set AsymptoticVector3) (h p : ℝ) (i : ℕ) (U : Set 𝓡) : Estate where
  U := U
  start := s.c.start i
  bt := a.S 209.5
  Ω := s.Ω
  K := K
  dx := ![Geo.rod h, Geo.rod h, Geo.rod (s.j i)]
  S := Function.uncurry (s.S i)
  H := Function.uncurry (WaveMatch.ambient s.c i)
  d := s.R i
  g := a.B 299
  p := p

/-- A stage badge with adequate service pricing. -/
structure Price (z : SupplementaryPaths.Badge) : Prop where
  g : z.g = a.B 299
  lower : Real.exp (a.B 303) ≤ z.H
  upper : z.H ≤ Real.exp z.p
  pays : Pays z.d z.p
  inset : MovingDomain.Inset z.S z.K

/-- A core choice supporting a badge through a range of legs. -/
structure Backed (z : SupplementaryPaths.Badge)
    (K : Set AsymptoticVector3) : Prop extends Price z where
  sub : z.S ⊆ s.Ω
  core : s.Core K
  support : z.K ⊆ K

/-- A factory supporting all core choices and sufficiently deep
bands. -/
structure Verified : Prop where
  op : OpenRep s.Ω
  stable {x y} : x ∈ s.Ω → y ∈ s.box → x+y ∈ s.Ω
  subset_grow (K) : K ⊆ s.grow K
  grow {K} : MovingDomain.Inset s.Ω K → s.Core (s.grow K)
  costs {z} : Price z → z.Costs
  blue {K h p i U} :
    s.Core K →
    Real.exp (a.B 303) ≤ h → h ≤ Real.exp p →
    s.Band i U → Pays (s.R i) p →
    (s.make K h p i U).Blue s.c i s.G h (s.j i)

section
variable {s} {z : SupplementaryPaths.Badge}

/-- Back a stage by growing its own support. -/
theorem Verified.backed (v : s.Verified) (f : Price z) (sub : z.S ⊆ s.Ω) :
    s.Backed z (s.grow z.K) :=
  ⟨f, sub, v.grow (f.inset.left sub), v.subset_grow _⟩

variable {K : Set AsymptoticVector3} (r : s.Backed z K) (v : s.Verified)
include r v

theorem Backed.costs : z.Costs := v.costs r.toPrice

/-- Ready for work on a band meeting stage depth. -/
theorem Backed.band {i U} (w : s.Band i U) (d : z.d ≤ s.R i) :
    (s.make K z.H z.p i U).Blue s.c i s.G z.H (s.j i) ∧
    z.Leg (s.make K z.H z.p i U) := by
  have b := v.blue r.core r.lower r.upper w (r.pays.mono d le_rfl)
  have l := pow_le_pow_left₀ (r.costs v).d_pos.le d 2
  have vert := (l.trans b.lower).trans b.vert.ge
  exact ⟨b, r.sub, r.support, b.horiz, vert, d, r.g.symm, rfl⟩

end

/-! ### The two tracks -/

open BufferedCylinder LaunchLabels WindingPlacement Cadence

abbrev ordinary (d : ℝ) := d ^ 2 * Real.exp (a.B 302)
abbrev cushion := Real.exp (-a.B 303)

/-- Buffer directions for workspace cores on T1. -/
def box₁ := window cushion cushion

/-- Buffer directions on T2; vertical cushion smaller
by the total split expansion. -/
def box₂ := window cushion (cushion / Real.exp delta)

variable [Address] [Day] [Hall]

/-- T1, whole disk. -/
def one : Studio where
  c := t1
  R := R₁
  G := gate₁
  Ω := Address.disk
  S := S₁
  j i := ordinary (R₁ i)
  box := box₁

variable [Act] [Encore] [LaunchDepth.Cabinet]

/-- T2, whole disk. -/
def two : Studio where
  c := t2
  R := R₂
  G := gate₂
  Ω := Address.disk
  S := S₂
  j i := ordinary (R₂ i)
  box := box₂

/-- T2, active subregion, sharper vertical price. -/
def focus : Studio :=
  { two with Ω := Address.disk ∩ active, j := reach₂ }

/-- Preparation of all core choices and bands. -/
class Issued : Prop where
  one : one.Verified
  two : two.Verified
  focus : focus.Verified

end Studio
end PressureFeedback.LayerMatching

namespace PressureFeedback.SupplementaryPaths
open Analysis.AsymptoticField LaunchDepth PressureFeedback LaunchLabels WindingPlacement Cadence
open BufferedCylinder

variable [Scale] [Params] [Address] [Day] [Hall] [Act] [Encore] [LaunchDepth.Cabinet]

/-- Both gears ready for matching on their active regions. -/
class Warranty : Prop where
  one : Tested t1 R₁ gate₁ Address.disk
  two : Tested t2 R₂ gate₂ (Address.disk ∩ active)

end PressureFeedback.SupplementaryPaths

end

end OAI.MathematicalPhysics.NavierStokes
