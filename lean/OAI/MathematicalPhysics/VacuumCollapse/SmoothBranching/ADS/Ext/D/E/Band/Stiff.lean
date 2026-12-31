module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Edit

/-!
# Rigidity test

ADS dann axial search, pinning. Our rigidity argument allows a
slack (density slot) which is detected by its own divergence. See
`Stiff.slack`; smaller facts here automate gauge bookkeeping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Engine

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} (o : Office b) (e : Age)

def bay (a : Atlas b) (L α : K) : Set K4 :=
 { x | Fuzzy L (b.ann.level x) ∧ Fuzzy (b.ann.level x) (a.depth (-1)) ∧ b.dial.Admit b.ann α x }

def Tagged (d : Bass) := (o.hearth e).Met d ∧ ∀ a x, (d a x).IsSymm

structure Stiff : Prop where
  slack {L α d g q p} : L ∈ Set.Icc (floor b) (2*floor b) → 550 ≤ α →
    let U := bay o.a L α
    Tagged o e d → Tagged o e g → (o.hearth e).Met q →
    (∃ r, Price r d) → Price p g →
    (∀ a, ∀ x ∈ U, Pin.Normal o.a (d a - g a) x) →
    (∀ a, ∀ x ∈ U, ¬ edge o.a x → d a x = 0) →
    (∀ a x, x ∉ U → q a x = 0) →
    (∀ p', Price p' (fun a => Raw.div (o.oracle.venue a) (q a)) →
      Price (p' - b.f * b.page.v 222.25) q) →
    (∀ a, Raw.PriceOn U p (Raw.L o.oracle.Λ (o.oracle.venue a) (d a) + q a)) →
    Price (p - b.f * b.page.v 222.4) q ∧ ∀ a, Raw.PriceOn U (p - b.f * b.page.v 222.5) (d a)

  normal_add {x d g} : x ∈ fund o.a → HolAt d x → HolAt g x →
    Pin.Normal o.a d x → Pin.Normal o.a g x → Pin.Normal o.a (d + g) x
  normal_sub {x d g} : x ∈ fund o.a → HolAt d x → HolAt g x →
    Pin.Normal o.a d x → Pin.Normal o.a g x → Pin.Normal o.a (d - g) x
  normal_mean {x} {d : K → MF} {w} : x ∈ fund o.a →
    UniformZ w (Function.uncurry d) →
    (∀ t, Pin.Normal o.a (d t) x) →
    Pin.Normal o.a (fun y => fourierCoeffZ (fun t => d t y) 0) x

namespace Pin

omit [E.Size] [Socket]

theorem Normal.congr {a : Atlas b} {x d g} (h : Normal a d x) (k : d =ᶠ[nhdsZ x] g) :
    Normal a g x := by
  have e : (frame a).N d =ᶠ[nhdsZ x] (frame a).N g :=
    (eventually_eventually_nhdsZ k).mono fun _ i => difZ_congr i _
  rwa [Normal, Wedge.N, ← difZ_congr e]

theorem normal_zero (a : Atlas b) (x) : Normal a 0 x := by
  unfold Normal Wedge.N
  simp only [Pi.zero_def, difZ_const]
  exact ⟨Matrix.isSymm_zero, Matrix.zero_mulVec _⟩

end Pin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
