module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrand

/-!
# Field calculus for pencil cells

The reflecting proof (ADS gend).

`StrandTheory` gives the API for the two cell charts, "space" and
"label". Between those charts there will be two coordinate changes
(inverse and satisfying the optical identity `Aperture.null`) preserving
the through palette. This part addresses the calculus in the *individual* charts
(fields `Strung`, on-domain and through-domain regularity) independent
of pencil construction. Such fields model here e.g. the background and
the characteristics; later they can carry frequency parameters.

`Cell` operations are for use on the cell domains `rect`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens]
variable [Shade]

namespace Cell

variable {A : Type}

/-- Estimate on the working domain. -/
def Due [Prices A] (σ space : Bool) (p : ℝ) (f : Cell A) : Prop :=
  ∀ z, Vol z → ∀ θ x, (θ,x) ∈ rect σ space z → Price p (f z θ x)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Euler primitive in the label chart. -/
def primitive (σ : Bool) (f : Cell A) : Cell A :=
  fun z θ a =>
    ∫ᶻ χ in Pulse.wallAngle..chi a, (K.sin χ)⁻¹ •
      f z θ (pack σ false z (a 0) θ χ (rayUnit a))

end Cell

local macro "∀ᶜ " a:ident ", " t:term : term =>
  `(∀ {$a : Type} [AddCommGroup $a] [Module K $a] [Prices $a] [Arcs $a] [Cart $a], $t)

class StrandTheory : Prop where
  -- Chart inversions.
  chi_pack (σ space z q θ χ n) : χ ∈ Pulse.lane Beacon.pilot.width →
    chi (pack σ space z q θ χ n) = χ
  rayUnit_pack (σ space z q θ χ n) : χ ∈ Pulse.lane Beacon.pilot.width →
    rayUnit (pack σ space z q θ χ n) = n
  off_pack (σ space z q θ χ n) : χ ∈ Pulse.lane Beacon.pilot.width →
    off σ space z θ (pack σ space z q θ χ n) = q
  pack_off (σ space z θ x) : chi x ∈ Pulse.lane Beacon.pilot.width →
    pack σ space z (off σ space z θ x) θ (chi x) (rayUnit x) = x

  -- Cell domains.
  rect_width {σ space z y} : Vol z → y ∈ rect σ space z →
    kBall (s 840) y ⊆ rect σ space z
  rect_eq_rect (σ space) {z z'} : Vol z → Vol z' →
    rect σ space z = rect σ space z'
  rect_twist {σ space z z' θ x φ} : Vol z → Vol z' → Twist φ z z' →
    ((θ,x) ∈ rect σ space z' ↔ (θ+φ,x) ∈ rect σ space z)
  rect_period {σ space z θ x} : Vol z → ∀ k : Phase, k.Label →
    ((θ,x) ∈ rect σ space z ↔ (θ+(2*K.pi) • k,x) ∈ rect σ space z)

  -- Regularity in the underlying cell chart.
  hol : ∀ᶜ A, ∀ {σ space} {f : Cell A}, Strung σ space f →
    ∀ {z y}, Vol z → y ∈ rect σ space z →
    Hol (Function.uncurry (f z)) (kBall (s 840) y)
  lifts_coord : ∀ᶜ A, ∀ {σ space} {f : Cell A}, Strung σ space f →
    ∀ {z}, Vol z → ∀ i, LiftsOn (fun y => Cart.coord (f z y.1 y.2) i) (rect σ space z)
  line : ∀ᶜ A, ∀ {σ space} {f : Cell A}, Strung σ space f →
    ∀ {z θ x}, FullLine z → (θ,x) ∈ rect σ space Dress.z₀ → Arc (fun t => f (z t) θ x)
  twist : ∀ᶜ A, ∀ {σ space} {f : Cell A}, Strung σ space f →
    ∀ {z z' θ x φ}, Vol z → Vol z' → Twist φ z z' → (θ,x) ∈ rect σ space z' →
    f z' θ x = f z (θ+φ) x
  period : ∀ᶜ A, ∀ {σ space} {f : Cell A}, Strung σ space f →
    ∀ {z θ x}, Vol z → (θ,x) ∈ rect σ space z → ∀ k : Phase, k.Label →
    f z (θ+(2*K.pi) • k) x = f z θ x

  -- Calculus.
  const : ∀ᶜ A, ∀ {σ space} (a : A), Strung σ space (fun _ _ _ => a)
  of_coord : ∀ᶜ A, ∀ {σ space} {f : Cell A},
    (∀ i, Strung σ space (fun z θ x => Cart.coord (f z θ x) i)) → Strung σ space f
  pair : ∀ᶜ A, ∀ᶜ B, ∀ {σ space} {f : Cell A} {g : Cell B},
    Strung σ space f → Strung σ space g →
    Strung σ space (fun z θ x => (f z θ x,g z θ x))
  linear : ∀ᶜ A, ∀ᶜ B, ∀ {σ space} {f : Cell A},
    Strung σ space f → ∀ L : A →ₗ[K] B, Strung σ space (fun z θ x => L (f z θ x))
  bilinear : ∀ᶜ A, ∀ᶜ B, ∀ᶜ C, ∀ {σ space} {f : Cell A} {g : Cell B},
    Strung σ space f → Strung σ space g → ∀ L : A →ₗ[K] B →ₗ[K] C,
    Strung σ space (fun z θ x => L (f z θ x) (g z θ x))
  dif : ∀ᶜ A, ∀ {σ space} {f : Cell A},
    Strung σ space f → ∀ v, Strung σ space (fun z θ x => difZ (f z θ) x v)
  limit : ∀ᶜ A, ∀ {σ space} {f : Cell A},
    (∀ p, ∃ g : Cell A, Strung σ space g ∧ Cell.Due σ space p (f - g)) →
    Strung σ space f

  -- Integration.
  primitive : ∀ᶜ A, ∀ {σ} {f : Cell A},
    Strung σ false f → Strung σ false (Cell.primitive σ f)
  primitive_price : ∀ᶜ A, ∀ {σ} {f : Cell A},
    Strung σ false f → ∀ {p}, Cell.Due σ false p f →
    Cell.Due σ false p (Cell.primitive σ f)
  primitive_euler : ∀ᶜ A, ∀ {σ} {f : Cell A}, Strung σ false f →
    ∀ {z θ a}, Vol z → (θ,a) ∈ rect σ false z →
    difZ (Cell.primitive σ f z θ) a (srad a • dr a) = f z θ a

  -- Basic fields.
  event {σ space} : Strung σ space (fun _ _ x => x)
  off_field {σ space} : Strung σ space (off σ space)
  dir {σ space} : Strung σ space (fun _ _ x => (rayUnit x).val)
  angle {σ space} : Strung σ space (fun _ _ x => chi x)
  stamp {σ} : Strung σ true (fun z => Lab.stamp Dress.speed.ν (Dress.g z))

  -- A palette element without dial or stamp dependence when stowed.
  simple : ∀ᶜ A, ∀ {σ space} (h : K → K → KS2 → A) {f : Cell A},
    (∀ z, Vol z → ∀ p, DialTier p z →
      Pulse.Glyph (Shade.plan p) Lens.tri Beacon.pilot.width (way σ) (fun q _ => h q)) →
    (∀ z, Vol z → ∀ q, Price 0 q → ∀ θ, ∀ χ ∈ Pulse.lane Beacon.pilot.width,
      ∀ n, stow σ space z (f z) q θ χ n = h q χ n) →
    Strung σ space f

variable [StrandTheory]

theorem StrandTheory.pack_rect (σ space z q θ χ n) (hq : Price 0 q)
    (hχ : χ ∈ Pulse.lane Beacon.pilot.width) :
    (θ,pack σ space z q θ χ n) ∈ rect σ space z :=
  ⟨by rwa [chi_pack _ _ _ _ _ _ _ hχ], by rwa [off_pack _ _ _ _ _ _ _ hχ]⟩

namespace Strung

alias hol := StrandTheory.hol
alias lifts_coord := StrandTheory.lifts_coord
alias line := StrandTheory.line
alias twist := StrandTheory.twist
alias period := StrandTheory.period
alias const := StrandTheory.const
alias of_coord := StrandTheory.of_coord
alias pair := StrandTheory.pair
alias linear := StrandTheory.linear
alias bilinear := StrandTheory.bilinear
alias dif := StrandTheory.dif
alias limit := StrandTheory.limit
alias primitive := StrandTheory.primitive
alias primitive_price := StrandTheory.primitive_price
alias primitive_euler := StrandTheory.primitive_euler
alias event := StrandTheory.event
alias off_field := StrandTheory.off_field
alias dir := StrandTheory.dir
alias angle := StrandTheory.angle
alias stamp := StrandTheory.stamp
alias simple := StrandTheory.simple

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {σ space : Bool} {f g : Cell A}

omit [StrandTheory] in
theorem glyph (h : Strung σ space f) (z) (hz : Vol z) (p) (hp : DialTier p z) :
    Pulse.Glyph (Shade.plan p) Lens.tri Beacon.pilot.width (way σ) (stow σ space z (f z)) :=
  Strand.glyph h z hz p hp

theorem bound (h : Strung σ space f) :
    ∃ p, Cell.Due σ space p f := by
  obtain ⟨p,hp⟩ := Strand.bound h
  refine ⟨p, fun z hz θ x hx => ?_⟩
  rw [← StrandTheory.pack_off σ space z θ x hx.1]
  exact hp z hz _ hx.2 θ _ hx.1 _

theorem congr (h : Strung σ space f)
    (e : ∀ z, Vol z → ∀ θ x, (θ,x) ∈ rect σ space z → f z θ x = g z θ x) :
    Strung σ space g := by
  refine limit fun p => ⟨f, h, fun z hz θ x hx => ?_⟩
  change Price p (g z θ x - f z θ x)
  rw [e z hz θ x hx, sub_self]; exact .zero

theorem coord (h : Strung σ space f) (i : Cart.Index A) :
    Strung σ space (fun z θ x => Cart.coord (f z θ x) i) :=
  h.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap)

theorem pi {ι : Type} [Finite ι] {k : Cell (ι → A)}
    (h : ∀ i, Strung σ space (fun z θ x => k z θ x i)) :
    Strung σ space k := of_coord fun i => (h i.1).coord i.2

theorem add (h : Strung σ space f) (k : Strung σ space g) :
    Strung σ space (fun z θ x => f z θ x + g z θ x) :=
  (h.pair k).linear (LinearMap.fst K A A + LinearMap.snd K A A)

theorem sub (h : Strung σ space f) (k : Strung σ space g) :
    Strung σ space (fun z θ x => f z θ x - g z θ x) :=
  (h.pair k).linear (LinearMap.fst K A A - LinearMap.snd K A A)

theorem smul {u : Cell K} (h : Strung σ space u) (k : Strung σ space f) :
    Strung σ space (fun z θ x => u z θ x • f z θ x) :=
  h.bilinear k (LinearMap.lsmul K A)

theorem mul {u v : Cell K} (h : Strung σ space u) (k : Strung σ space v) :
    Strung σ space (fun z θ x => u z θ x * v z θ x) := h.smul k

end Strung

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
