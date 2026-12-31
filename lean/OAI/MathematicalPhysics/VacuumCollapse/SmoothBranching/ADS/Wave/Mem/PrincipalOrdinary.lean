module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Accord

/-!
# Ordinary chamber data for the leading solve

Reflecting proof (ADS §hcell). Assemble the principal system on an
ordinary stationary seat. The frequency mismatch gives the chamber
speed gap throughout the reel tube. At the canonical camp `Reel.tent`
this gap is of order `Reel.k` (on both rulings), with
`Camp.eps = k⁻¹`. The speed data and the state are defined even if
only the field along the equator is given; taking a constant equatorial
canvas recovers the uniform transverse solution.

`Reel.Showcase`: those parts of `Reel.Stage` not involving responses,
and chamber agreement.

`Principal.OrdinaryTheory`: chamber data at a canvas or actual seat;
stages assembly, given results specifically on responses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Pack Hart Classical
open scoped ComplexConjugate FastAdd

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]

namespace Reel
open Principal

def ensemble (b : Bool) : Troupe where
  primary := false
  C := Unit
  any := ()
  cast _ := col
  players := bif b then Finset.univ else active false
  lo := by cases b; exact fun _ h => h; exact Finset.subset_univ _
  hi := Finset.subset_univ _
  inj _ _ e := ⟨rfl, col_injective e⟩
  zero _ {x} _ := (col_injective.eq_iff (a := x) (b := Species.sat))
  R _ := 1
  noise := true
  angle _ _ := 0

variable (p : Reel)

/-- Is the satellite here? -/
def debut := decide (p.ts ≠ 0)

abbrev troupe := ensemble p.debut

theorem player (i) : i ∈ p.troupe.players ↔ p.used i := by
  simp [troupe, ensemble, debut, active, used]
  by_cases h : p.ts = 0 <;> simp [h]

theorem play_active (c) : p.troupe.Play c ↔ p.Active c :=
  ⟨fun ⟨_, i, h, e⟩ => ⟨i, (p.player i).mp h, e⟩, fun ⟨i, h, e⟩ =>
    ⟨(), i, (p.player i).mpr h, e⟩⟩

theorem live_col {i} (hi : activeOrd i) : p.troupe.Live (col i) :=
  p.troupe.live_cast () hi

variable (V : K → K)

/-- Camp over this canvas. We let the casting Boolean vary to define
families, then specialize in `tent` to the actual satellite status. -/
def tentAs (b : Bool) : Camp (ensemble b) where
  pair _ := pair0 p V
  m c := m0 p V ((ensemble b).role c)
  share l := p.share (.main l.2)
  key l r := if l.2 = r.2 then -(3/2) else p.Λ - 1
  eps := p.k⁻¹
  star c := p.σ * (-((ensemble b).role c).σ * p.k)
  rest c ψ := p.σ * minorRate p V (p.roll V) ((ensemble b).role c) ψ
  bonus c := p.σ * (-((ensemble b).role c).σ * p.j * p.Λ / 2)

abbrev tent : Camp p.troupe := p.tentAs V p.debut

section
variable {p} {i : Species} (hi : p.used i)
include hi

theorem role_col : p.troupe.role (col i) = i :=
  p.troupe.role_cast () ((p.player i).mpr hi)

theorem line_col : p.troupe.line (col i) = ((), i.side) :=
  p.troupe.line_cast () ((p.player i).mpr hi)

theorem play_col : p.troupe.Play (col i) :=
  p.troupe.play_cast () ((p.player i).mpr hi)

theorem tent_m : (p.tent V).m (col i) = m0 p V i :=
  congrArg (m0 p V) (role_col hi)

theorem tent_f : (p.tent V).f (col i) = f0 p V i :=
  congrArg (f0 p V) (role_col hi)

theorem tent_u : (p.tent V).u (col i) = u0 p V i :=
  congrArg (u0 p V) (role_col hi)

theorem tent_hop :
    (p.tent V).hop (col i) = p.share (.main (!i.side)) := by
  rw [Camp.hop, line_col hi]; rfl

end

local notation "shifted(" a ")" => p.tent (fun ψ => V (ψ + a))

structure TentOK : Prop where
  std : (p.tent V).Standard
  pace : ∃ D, (p.tent V).Pace D
  total : (p.tent V).total = p.σ
  F {i} : p.used i → (p.tent V).F (col i) = p.freq i
  M {i} : p.used i → (p.tent V).M (col i) = p.mass i / 2
  pair_flat : (∀ x y, V x = V y) → (p.tent V).pair () = p.pair 0
  m (a c ψ) : shifted(a).m c ψ = (p.tent V).m c (ψ + a)
  f (a c ψ) : shifted(a).f c ψ = (p.tent V).f c (ψ + a)
  u (a c ψ) : shifted(a).u c ψ = (p.tent V).u c (ψ + a)
  h (a c ψ) : shifted(a).h c ψ = (p.tent V).h c (ψ + a)
  rel (a c ψ) : shifted(a).relative c ψ = (p.tent V).relative c (ψ + a)

variable (W : KS2 → K) (frm : KS3) (χ : Word)
local notation "s₀" => p.seat W frm χ
local notation "response(" t ")" => Seat.resolvent s₀ false (Seat.strike s₀ t)
local notation "dose" => Seat.resolvent s₀ false (-Seat.jdose s₀)

/-- Stage data before responses. -/
structure Showcase : Prop where
  accord : (p.tent (p.light W)).Accord s₀ p.meter
  head : (s₀).Head p.meter true
  skew : (s₀).Skew false p.r
  wind : (s₀).wind (s₀).base = p.wind
  calm (i) : Calm (s₀).base i 1 (p.size / p.k) (p.meanFreq i)
  spaced : p.reed.Spaced (s₀).board table

/-- Remaining fields for `Stage`. -/
structure Finale : Prop where
  tip : p.Tip ((s₀).resolvent true (-(s₀).tilt))
  probe (t : Tune) : t.Fits (s₀).board → softTune t → p.Probe s₀ t response(t)
  sky (i) : (s₀).Active i →
    p.SkyMatch (p.light W) response(.sky) response(.tap i 0)
  broad : (s₀).Active 0 → p.Broad dose
  spill : (s₀).Active 0 → Spills s₀ → Spill dose

end Reel

namespace Principal
open Reel

class OrdinaryTheory : Prop where
  tent {p : Reel} {V} : p.Reach → Canvas V → p.TentOK V
  joint {p : Reel} : p.Reach → ∀ {P R : Type} [Reps P R] {V : P → K → K},
    Lifts (Function.uncurry V) → (∀ x, Canvas (V x)) →
      Camp.Joint (fun x => p.tent (V x))
  dual {p : Reel} {n} {V : K → K → K} :
    p.Reach → (∀ t ∈ delta, Canvas (V t)) → (∀ ψ, Fog haze n 1 (fun t => V t ψ)) →
      Scene (arcSpot n (KBound.rfl (x := 1))) (fun d => p.tent (V d.time)) ∧
      ∀ {e}, p.k⁻¹ ≲ₖ[haze] e → ∀ he : e ≲ₖ[haze] 1,
        Shade (arcSpot n he) (fun d => p.tent (if d.bit then V d.time else 0))
  showcase {p : Reel} {W} : p.Reach → p.Cloth W → ∀ frm χ, p.Showcase W frm χ
  still {p : Reel} {W} : p.Reach → Canvas (p.light W) → ∀ frm χ,
    let s := p.seat W frm χ
    s.jCore false 0 s.base = 0 ∧ ∀ {i}, s.Active i → ∀ j ψ, s.transverseForce 0 s.base i j ψ = 0
  assemble :
    (∀ {p : Reel} {t}, p.Reach → t ≲ₖ[haze] 1 → p.TapOK t) →
    (∀ {p : Reel} {t}, p.Reach → t ≲ₖ[haze] 1 → ∃ y, p.EchoOK t y) →
    (∀ {p : Reel} {W frm χ}, p.Reach → p.Cloth W → p.Showcase W frm χ →
      p.Finale W frm χ) →
    Stages

end Principal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
