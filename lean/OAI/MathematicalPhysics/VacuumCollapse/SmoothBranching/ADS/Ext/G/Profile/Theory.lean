module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Core

/-!
# Profile calculus

Its algebraic core was given with `Stitch`. Here `Theory` packages
the results which need more analysis; the construction of this
contract will use in particular the arc and Fourier theories.

* `Stitch.physical` realizes profiles at physical resolution.
* `Stitch.diff`: physical derivatives at fixed angles.
* `Stitch.nonlinear`: not arbitrary composition keeps the thin
  spectrum, but it's fine in the perturbative regime.
* Enlarging prisms and erasing a guest wave.
* Integration, angle translations and projections.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastAdd

section
variable [Zoom]

/-- Pins of visitor angles. -/
def visitors : Set Pin := {i | i.layer = .visit}

/-- Projection condition on a set of pins: if it includes
a clock, also include the hands it governs. -/
def Closed (s : Set Pin) : Prop :=
  ∀ p, .clk p ∈ s → ∀ j, .key p j ∈ s ∧ .tag p j ∈ s

namespace Prism

variable {X B : Type}

/-- Disable visitor, with phase zero. -/
def noGuest (a : Prism X) : Prism X :=
  { a with hosting := fun _ => ∅, Ψ := fun _ _ => 0 }

/-- Stripping just the guest. -/
def stripGuest (a : Prism X) (f : Ang → X → B) (θ : Ang) (x : X) : B :=
  f (θ - build 0 0 0 (fun l => a.Ψ l x)) x

/-- Angle shift respects all masks. Automatic if it has no
clock part. Also automatic for masks empty or full. -/
def CanShift (a : Prism X) (δ : Ang) : Prop :=
  ∀ p m t, (t + clk p δ ∈ a.mask p m ↔ t ∈ a.mask p m)

end Prism

end

/-! ### Main calculus -/

local macro "∀rep " A:ident ", " e:term : term =>
  `(∀ {$A R : Type} [Reps $A R], $e)
local macro "∀cart " A:ident ", " e:term : term =>
  `(∀ {$A R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A]
      [Cart $A] [Reps $A R] [AddCommGroup R] [Module ℝ R] [RepsCart $A R], $e)
local macro "∀profile " I:ident X:ident B:ident P:ident M:ident a:ident ", " e:term : term =>
  `(∀ [Zoom], ∀rep $I, ∀cart $X, ∀cart $B,
     ∀ {$P : Pad $I} {$M : Mesh $X} {$a : $I → Prism $X}, $e)

/-- Angular profile calculus. -/
class Theory : Prop where
  /-- Thin spectrum from a single hard mode along each probe. -/
  eigen : ∀ [Zoom], ∀cart B, ∀ [Module KC B] [IsScalarTower K KC B]
      {f : Ang → B},
    (∀ θ v, Probe v →
      ∃ n, StdZ n ∧ ∀ t, f (θ + t • v) = KC.wave (n*t) • f θ) →
    Thin f

  /-- Soft field (angle-independent). -/
  soft : ∀profile I X B P M a, ∀ {p : ℝ} {f : I → X → B},
    Fringe (P.prod M.pad) p (Function.uncurry f) →
    Stitch P M a p (fun i _ => f i)

  bilinearMap : ∀profile I X B P M a, ∀cart C, ∀cart D,
    ∀ {p q r : ℝ} {f : I → Ang → X → B} {g : I → Ang → X → C},
    Stitch P M a p f → Stitch P M a q g →
    ∀ L : B →ₗ[K] C →ₗ[K] D,
    (∀ ⦃v w⦄, Price p v → Price q w → Price r (L v w)) →
    Stitch P M a r (fun i θ x => L (f i θ x) (g i θ x))

  nonlinear : ∀profile I X B P M a, ∀cart C,
    ∀ {p q r : ℝ} {f : I → Ang → X → B},
    Stitch P M a p f → r < p →
    ∀ (g : I → X → B → C),
    Fringe ((P.prod M.pad).prod (Pad.whole (disc r 0))) q
      (fun t => g t.1.1 t.1.2 t.2) →
    Stitch P M a q (fun i θ x => g i x (f i θ x))

  limit : ∀profile I X B P M a, ∀ {p : ℝ} {f : I → Ang → X → B},
    (∀ q, ∃ g, Stitch P M a p g ∧
      ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, Price q (g i θ x - f i θ x)) →
    Stitch P M a p f

  /-- Integration over additional independent parameter,
  all prisms fixed in this parameter. -/
  integrate : ∀profile I X B P M a, ∀rep J, ∀ {μ : MeasureZ J} [μ.Finite]
      {p q : ℝ} {f : I × J → Ang → X → B},
    Stitch (P.prod (Pad.loose μ.set)) M (fun ij => a ij.1) p f →
    Price q μ.mass →
    Stitch P M a (p + q) (fun i θ x => ∫ᶻ j, f (i,j) θ x ∂μ)

  physical : ∀profile I X B P M a, ∀ {p : ℝ} {f : I → Ang → X → B},
    Stitch P M a p f → Sound P M a →
    Fringe (P.prod ((Mesh.disc ΛG Set.univ).pad.prod (Mesh.disc ΛG M.s).pad))
      p (fun t => f t.1 t.2.1 t.2.2)

  /-- Intermediate resolution (stripping just the guest phase). -/
  afterGuest : ∀profile I X B P M a, ∀ {p : ℝ} {f : I → Ang → X → B},
    Stitch P M a p f → Sound P M a →
    Fringe (P.prod ((Mesh.disc 100 Set.univ).pad.prod (Mesh.disc 100 M.s).pad))
      p (fun t => (a t.1).stripGuest (f t.1) t.2.1 t.2.2)

  diff : ∀profile I X B P M a, ∀ {p : ℝ} {f : I → Ang → X → B},
    Stitch P M a p f → Sound P M a →
    ∀ {v : X}, Price 0 v →
    Stitch P M a (p - ΛG) (fun i θ x => difZ (f i θ) x v)

  widen : ∀profile I X B P M a, ∀ {p : ℝ} {f : I → Ang → X → B} {b},
    Stitch P M a p f → Sound P M a → Sound P M b →
    (∀ i ∈ P.s, (a i).Widens (b i) M) →
    Stitch P M b p f

  eraseGuest : ∀profile I X B P M a, ∀ {p : ℝ} {f : I → Ang → X → B},
    Stitch P M a p f → Sound P M a →
    (∀ i ∈ P.s, ∀ x ∈ M.s, Ignores visitors (fun θ => f i θ x)) →
    Stitch P M (fun i => (a i).noGuest) p f

  translate : ∀profile I X B P M a, ∀ {p : ℝ} {f : I → Ang → X → B} {δ},
    Stitch P M a p f → Sound P M a → P.Map air.pad δ →
    (∀ i ∈ P.s, (a i).CanShift (δ i)) →
    Stitch P M a p (fun i θ => f i (θ + δ i))

  project : ∀profile I X B P M a, ∀ {p : ℝ} {f : I → Ang → X → B} {s},
    Stitch P M a p f → Sound P M a → Closed s →
    Stitch P M a p (fun i θ x => proj s (fun ρ => f i ρ x) θ)

namespace Thin
export Theory (eigen)
end Thin

namespace Stitch
export Theory (soft bilinearMap nonlinear limit integrate physical afterGuest
  diff widen eraseGuest translate project)
end Stitch

theorem Signal.closed_tail (s : Signal) : Closed s.tail := by
  intro p hp j
  have d : s p.1 < Layer.hard := lt_trans (show s p.1 < Layer.tick from hp) (by decide)
  exact ⟨d,d⟩

variable [Zoom] [Theory]
  {I I₀ : Type} [Reps I I₀]
  {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {P : Pad I} {M : Mesh X} {a : I → Prism X}
  {p q : ℝ} {f : I → Ang → X → B}

namespace Stitch
open scoped RealArith

theorem sectionOf (h : Stitch P M a p f) (u : Sound P M a) (s) :
    Stitch P M a p (fun i => sectionOf s (f i)) := by
  classical
  induction s using Signal.wf.induction with
  | h s ih =>
    have w : Stitch P M a p (fun i θ x => ∑ t with t < s, Profile.sectionOf t (f i) θ x) :=
      .sum fun t ht => ih t (Finset.mem_filter.mp ht).2
    exact ((h.project u s.closed_tail).sub w).congr
      (fun _ _ _ _ _ => (slice_eq_apply ..).symm)

theorem lift (h : Stitch P M a p f) (u : Sound P M a) :
    LiftsOn (fun t : I × Ang × X => f t.1 t.2.1 t.2.2)
      (P.s ×ˢ Set.univ ×ˢ M.s) :=
  (h.physical u).lift

theorem hol (h : Stitch P M a p f) (u : Sound P M a)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : x ∈ M.s) :
    Hol (f i θ) (disc ΛG x) :=
  (((h.physical u).fixLeft hi).fixLeft (x := θ) trivial).hol
    (Mesh.cozy_disc fun _ hy _ hd =>
      u.cozy.sub hy (u.cozy.disc hy ((mem_disc.mp hd).mono (by rarith [u.cost]))))
    hx

theorem holAt (h : Stitch P M a p f) (u : Sound P M a)
    {i} (hi : i ∈ P.s) (θ) {x} (hx : x ∈ M.s) :
    HolAt (f i θ) x := ⟨_, h.hol u hi θ hx⟩

theorem const {b : B} (hb : Price p b) :
    Stitch P M a p (fun _ _ _ => b) :=
  soft (.const hb)

variable {C C₀ : Type} [Ring C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C C₀] [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀]
  {c d : I → Ang → X → C}

theorem smul [Module C B] [IsScalarTower K C B] [SMulCommClass K C B] [PriceSMul C B]
    (h : Stitch P M a p c) (k : Stitch P M a q f) :
    Stitch P M a (p+q) (fun i θ x => c i θ x • f i θ x) :=
  h.bilinearMap k
    (LinearMap.mk₂ K (· • ·) add_smul smul_assoc smul_add
      (fun _ _ _ => (smul_comm _ _ _).symm))
    (fun _ _ hx hy => hx.smul hy)

variable [IsScalarTower K C C] [SMulCommClass K C C] [PriceMul C]

theorem mul (h : Stitch P M a p c) (k : Stitch P M a q d) :
    Stitch P M a (p+q) (fun i θ x => c i θ x * d i θ x) :=
  h.bilinearMap k (LinearMap.mul K C) fun _ _ hx hy => hx.mul hy

theorem pow [PriceOne C] (h : Stitch P M a p c) (n : ℕ) :
    Stitch P M a (n * p) (fun i θ x => c i θ x ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact .const .one
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul h

end Stitch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
