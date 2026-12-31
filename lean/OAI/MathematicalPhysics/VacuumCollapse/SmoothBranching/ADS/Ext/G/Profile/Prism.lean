module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Angles

/-!
# Prisms

A `Prism` packages the phases and support rules which characterize
a profile class: the phases give the change from stripped angles to
physical angles, and the permissions restrict the dependence on
these angles at each point.

Here we introduce the formalism as well as the frequency tokens
that we'll use for linear inversions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc
open scoped FastAdd

variable [Zoom]

/-- Angular phase and permission dictionary.

Each plane has its own clock. Within that clock,
the masks indexed by markers `m : K` are disjoint. There are locks
per mask, specifying some extra hand (hard angle) directions in
which profiles are constant. The hand phase `ink` depends on
which slot, and equals a regular interpolant `paint` on the mask.

Each coordinate has an on-set (`lit` for a plane, `hosting` for a
visitor); there's no dependence on this coordinate outside it.

`C` and `Ψ` are the clock and visitor phases respectively.
-/
structure Prism (X : Type) where
  lit : Plane → Set X
  hosting : Bool → Set X
  mask : Plane → K → Set K
  locks : Plane → K → Set Palm
  C : Plane → X → K
  Ψ : Bool → X → K
  ink : Plane → K → X → Palm
  paint : Plane → K → X → Palm

variable {X Y : Type}

/-! ## Stripping and permission -/

namespace Prism

variable (a : Prism X)

def off (x : X) (θ : Ang) : Ang :=
  build (fun p => clk p θ - a.C p x)
    (fun p => key p θ - a.paint p (clk p θ) x)
    (fun p => tagAng p θ)
    (fun l => visitor l θ - a.Ψ l x)

def attach (x : X) (θ : Ang) : Ang :=
  build (fun p => clk p θ + a.C p x)
    (fun p => key p θ + a.paint p (clk p θ + a.C p x) x)
    (fun p => tagAng p θ)
    (fun l => visitor l θ + a.Ψ l x)

@[simp] theorem off_attach (x θ) : a.off x (a.attach x θ) = θ := by
  apply ang_ext <;> simp [off, attach]

@[simp] theorem attach_off (x θ) : a.attach x (a.off x θ) = θ := by
  apply ang_ext <;> simp [off, attach]

theorem off_add (x θ δ) (h : ∀ p, clk p δ = 0) :
    a.off x (θ + δ) = a.off x θ + δ := by
  apply ang_ext <;> simp [off, h, add_sub_right_comm]

theorem attach_add (x θ δ) (h : ∀ p, clk p δ = 0) :
    a.attach x (θ + δ) = a.attach x θ + δ := by
  rw [← a.off_attach x θ, a.attach_off, ← a.off_add _ _ _ h, a.attach_off]

/-- Stripped form of a profile. -/
def strip (f : Ang → X → Y) (θ : Ang) (x : X) : Y :=
  f (a.off x θ) x

def dress (f : Ang → X → Y) (θ : Ang) (x : X) : Y :=
  f (a.attach x θ) x

@[simp] theorem strip_dress (f : Ang → X → Y) : a.strip (a.dress f) = f :=
  funext fun _ => funext fun _ => by simp [strip, dress]

@[simp] theorem dress_strip (f : Ang → X → Y) : a.dress (a.strip f) = f :=
  funext fun _ => funext fun _ => by simp [strip, dress]

def Shut (p : Plane) (m : K) (v : Palm) : Prop :=
  v = 0 ∨ ∃ t : K, ∃ u ∈ a.locks p m, v = t • u

/-- Permission test: angles which must give equal profile
values. For stripped profiles take offset `b = 0`.
For physical angles take `b p = C p x`. -/
structure Match (x : X) (b : Plane → K) (θ ρ : Ang) : Prop where
  clk_eq : ∀ p, x ∈ a.lit p → clk p θ = clk p ρ
  visitor_eq : ∀ l, x ∈ a.hosting l → visitor l θ = visitor l ρ
  lock : ∀ p, x ∈ a.lit p → ∀ m, clk p θ + b p ∈ a.mask p m →
    a.Shut p m (key p (θ - ρ) + m • tagAng p (θ - ρ))

abbrev MatchHere (x : X) (θ ρ : Ang) : Prop :=
  a.Match x (fun p => a.C p x) θ ρ

variable {a}

theorem Match.off {x : X} {θ ρ} (h : a.Match x 0 θ ρ) :
    a.MatchHere x (a.off x θ) (a.off x ρ) where
  clk_eq p hx := by simp [Prism.off, h.clk_eq p hx]
  visitor_eq l hx := by simp [Prism.off, h.visitor_eq l hx]
  lock p hx m hm := by
    have d : clk p θ + (0 : Plane → K) p ∈ a.mask p m := by
      simpa [Prism.off] using hm
    simpa [Prism.off, h.clk_eq p hx] using h.lock p hx m d

theorem Match.attach {x : X} {θ ρ} (h : a.MatchHere x θ ρ) :
    a.Match x 0 (a.attach x θ) (a.attach x ρ) where
  clk_eq p hx := by simp [Prism.attach, h.clk_eq p hx]
  visitor_eq l hx := by simp [Prism.attach, h.visitor_eq l hx]
  lock p hx m hm := by
    have d : clk p θ + a.C p x ∈ a.mask p m := by
      simpa [Prism.attach] using hm
    simpa [Prism.attach, h.clk_eq p hx] using h.lock p hx m d

variable (a)

/-! ## Prism variants -/

def pull (j : Y → X) : Prism Y where
  lit p := j ⁻¹' a.lit p
  hosting l := j ⁻¹' a.hosting l
  mask := a.mask
  locks := a.locks
  C p y := a.C p (j y)
  Ψ l y := a.Ψ l (j y)
  ink p m y := a.ink p m (j y)
  paint p t y := a.paint p t (j y)

def swap : Prism X where
  lit p := a.lit (!p.1,p.2)
  hosting l := a.hosting (!l)
  mask p := a.mask (!p.1,p.2)
  locks p := a.locks (!p.1,p.2)
  C p := a.C (!p.1,p.2)
  Ψ l := a.Ψ (!l)
  ink p := a.ink (!p.1,p.2)
  paint p := a.paint (!p.1,p.2)

/-- Wall prism: phases via wall values, only plus leg active. -/
def wall (w : X → X) : Prism X :=
  { a.pull w with
    lit := fun p => {x | p.1 = true ∧ w x ∈ a.lit p}
    hosting := fun l => {x | l = true ∧ w x ∈ a.hosting l} }

end Prism

/-! ## Hard bandwidth test -/

def StdZ (x : K) : Prop := ∃ n : ℤ, x = n

structure Probe (v : Ang) : Prop where
  std (i) : StdZ (v i)
  held : Held {i | i.fine} v

variable {B : Type} [AddCommGroup B] [Module K B]

/-- Exact standard bandwidth in the hard and guest angles.
Tested along lines. -/
def Thin (f : Ang → B) : Prop :=
  ∀ (θ : Ang) ⦃v⦄, Probe v → ∀ (L : B →ₗ[K] KC) ⦃n : K⦄,
    IntK n → ¬ StdZ n →
    fourierCoeffZ (fun t => L (f (θ + t • v))) n = 0

/-! ## Mode permissions -/

/-- Read off marker from tag frequency. -/
def mark (p : Plane) (k : Ang) : K :=
  (key p k ⬝ᵥ tagAng p k) / (key p k ⬝ᵥ key p k)

/-- Frequency support rules for the hand in one plane. -/
structure Knows (a : Prism X) (p : Plane) (k : Ang) : Prop where
  ne_zero : key p k ≠ 0
  tag_eq : tagAng p k = mark p k • key p k
  mask : (a.mask p (mark p k)).Nonempty
  ortho : ∀ v ∈ a.locks p (mark p k), key p k ⬝ᵥ v = 0

/-- Necessary conditions to see a nonzero Fourier coefficient
at the indicated point; the solver stays inside this permission. -/
structure Hello (s : Signal) (a : Prism X) (k : Ang) (x : X) : Prop where
  int : CartInt k
  grade_eq : grade k = s
  price : Price (-(1/1000)) k
  std : ∀ i, i.fine → StdZ (k i)
  knows : ∀ p, Live p k → Knows a p k
  lit : ∀ p, Active p k → x ∈ a.lit p
  hosting : ∀ l, visitor l k ≠ 0 → x ∈ a.hosting l

/-! ## Twisted frequencies -/

/-- Frequency and dummy frequencies (for mask restoration). -/
abbrev Token := Ang × (Plane → K)

structure Authorized (u : Token) : Prop where
  int : CartInt u.1
  price : Price (-(1/1000)) u.1 → Price (-(1/500)) u.2
  eq : ∀ p, ¬ Live p u.1 → u.2 p = clk p u.1

/-- Fourier phase in cycles, allowing dummy clock frequencies `u.2`.
On the diagonal, i.e., at the true frequency, dressing profiles
just multiplies coefficients by the wave with this phase. -/
def chime (a : Prism X) (u : Token) (x : X) : K :=
  (∑ p, (u.2 p * a.C p x +
    key p u.1 ⬝ᵥ a.ink p (mark p u.1) x)) +
  ∑ l, visitor l u.1 * a.Ψ l x

def trueToken (k : Ang) : Token := (k, fun p => clk p k)

theorem authorized_trueToken {k} (h : CartInt k) : Authorized (trueToken k) where
  int := h
  price hp p := (hp (.clk p)).mono (by rarith)
  eq _ _ := rfl

/-! ## Elementary rules -/

theorem Probe.clk {v} (h : Probe v) (p) : clk p v = 0 :=
  h.held (.clk p) id

theorem Probe.tag {v} (h : Probe v) (p) : tagAng p v = 0 :=
  funext fun i => h.held (.tag p i) id

theorem Probe.rewire {v} (h : Probe v) (σ) : Probe (rewire σ v) where
  std i := h.std (i.useLeg _)
  held i hi := h.held (i.useLeg _) (by cases i <;> exact hi)

namespace Thin

variable {f g : Ang → B}

theorem linearMap {D : Type} [AddCommGroup D] [Module K D]
    (h : Thin f) (G : B →ₗ[K] D) : Thin (fun θ => G (f θ)) :=
  fun θ _ hv L => h θ hv (L.comp G)

theorem zero : Thin (fun _ => (0:B)) := by
  intro θ v _ L n _ _
  simp only [map_zero, fourierCoeffZ_zero]

theorem add (h : Thin f) (i : Thin g) : Thin (fun θ => f θ + g θ) := by
  intro θ v hv L n hn hn'
  simp only [map_add, fourierCoeffZ_add, h θ hv L hn hn', i θ hv L hn hn', add_zero]

theorem translate (h : Thin f) (δ) : Thin (fun θ => f (θ + δ)) := by
  intro θ v hv L n hn hn'
  simp only [add_right_comm θ _ δ]
  exact h _ hv L hn hn'

theorem rewire (h : Thin f) (σ) : Thin (fun θ => f (rewire σ θ)) := by
  intro θ v hv L n hn hn'
  simp only [map_add, map_smul]
  exact h _ (hv.rewire σ) L hn hn'

theorem unchanged (h : Thin f) (e : Ang → Ang)
    (he : ∀ θ δ, (∀ p, clk p δ = 0) → e (θ + δ) = e θ + δ) :
    Thin (fun θ => f (e θ)) := by
  intro θ v hv L n hn hn'
  have a (t : K) := he θ (t • v) (fun _ => by rw [map_smul, hv.clk, smul_zero])
  simp only [a]
  exact h _ hv L hn hn'

theorem off (h : Thin f) (a : Prism X) (x) :
    Thin (fun θ => f (a.off x θ)) :=
  h.unchanged _ (a.off_add x)

theorem attach (h : Thin f) (a : Prism X) (x) :
    Thin (fun θ => f (a.attach x θ)) :=
  h.unchanged _ (a.attach_add x)

end Thin

namespace StdZ

variable {x y : K}

theorem zero : StdZ (0 : K) := ⟨0, (Int.cast_zero).symm⟩

theorem one : StdZ (1 : K) := ⟨1, (Int.cast_one).symm⟩

theorem add : StdZ x → StdZ y → StdZ (x + y) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩
  exact ⟨_, (Int.cast_add m n).symm⟩

theorem neg : StdZ x → StdZ (-x) := by
  rintro ⟨m, rfl⟩
  exact ⟨_, (Int.cast_neg m).symm⟩

theorem sub (h : StdZ x) (i : StdZ y) : StdZ (x - y) :=
  sub_eq_add_neg x y ▸ h.add i.neg

theorem mul : StdZ x → StdZ y → StdZ (x * y) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩
  exact ⟨_, (Int.cast_mul m n).symm⟩

theorem int : StdZ x → IntK x := by
  rintro ⟨m, rfl⟩
  exact .intCast _

theorem price : StdZ x → Price 0 x := by
  rintro ⟨m, rfl⟩
  exact .intCast _

end StdZ

/-! ## Wall symmetry -/

namespace Prism

/-- Symmetries between legs and between wall projection and bulk. -/
structure Mirror (a : Prism X) (D : Set X) (w : X → X) : Prop where
  lit : ∀ x ∈ D, ∀ l l' b, x ∈ a.lit (l,b) ↔ w x ∈ a.lit (l',b)
  hosting : ∀ x ∈ D, ∀ l l', x ∈ a.hosting l ↔ w x ∈ a.hosting l'
  mask : ∀ l l' b, a.mask (l,b) = a.mask (l',b)
  locks : ∀ l l' b, a.locks (l,b) = a.locks (l',b)
  C : ∀ x ∈ D, ∀ l l' b, a.C (l,b) (w x) = a.C (l',b) (w x)
  psi : ∀ x ∈ D, ∀ l l', a.Ψ l (w x) = a.Ψ l' (w x)
  paint : ∀ x ∈ D, ∀ l l' b t, a.paint (l,b) t (w x) = a.paint (l',b) t (w x)

namespace Mirror

variable {a : Prism X} {D : Set X} {w : X → X}

theorem off_double (h : a.Mirror D w) {x} (hx : x ∈ D) (θ) :
    a.off (w x) (double θ) = double ((a.wall w).off x θ) := by
  apply ang_ext
  · rintro ⟨l,b⟩
    simpa [off, wall, pull] using h.C x hx l true b
  · rintro ⟨l,b⟩
    simpa [off, wall, pull] using h.paint x hx l true b (clk (true,b) θ)
  · intro p; rfl
  · intro l
    simpa [off, wall, pull] using h.psi x hx l true

theorem double_match (h : a.Mirror D w) {x} (hx : x ∈ D) {θ ρ}
    (e : (a.wall w).MatchHere x θ ρ) :
    a.MatchHere (w x) (double θ) (double ρ) := by
  have em (l b) (hp : w x ∈ a.lit (l,b)) : x ∈ (a.wall w).lit (true,b) :=
    ⟨rfl, (h.lit x hx true true b).mp <| (h.lit x hx true l b).mpr hp⟩
  constructor
  · rintro ⟨l,b⟩ hp
    exact e.clk_eq _ (em l b hp)
  · intro l hv
    exact e.visitor_eq true ⟨rfl, (h.hosting x hx true true).mp ((h.hosting x hx true l).mpr hv)⟩
  rintro ⟨l,b⟩ hp m hm
  rw [clk_double, h.C x hx l true, h.mask l true] at hm
  rw [Shut, h.locks l true, ← map_sub, key_double, tagAng_double]
  exact e.lock _ (em l b hp) m hm

theorem wall_match (h : a.Mirror D w) {x} (hx : x ∈ D) {θ ρ}
    (e : a.Match x 0 θ ρ) :
    (a.wall w).Match x 0 θ ρ where
  clk_eq p hp := e.clk_eq p ((h.lit x hx p.1 p.1 p.2).mpr hp.2)
  visitor_eq l hv := e.visitor_eq l ((h.hosting x hx l l).mpr hv.2)
  lock p hp := e.lock p ((h.lit x hx p.1 p.1 p.2).mpr hp.2)

end Mirror

end Prism

/-- Actual collapse to the wall, extended constantly along
fibres of the retraction. -/
def collapse (w : X → X) (f : Ang → X → Y) (θ : Ang) (x : X) :=
  f (double θ) (w x)

/-- Wall-profile extension as a plus-leg wave in the bulk.
Copies the stripped form. -/
def Prism.emit (a : Prism X) (w : X → X) (f : Ang → X → Y) : Ang → X → Y :=
  a.dress ((a.wall w).strip f)

theorem Prism.emit_eq (a : Prism X) (w : X → X) (f : Ang → X → Y)
    (θ) {x} (hx : w x = x) : a.emit w f θ x = f θ x := by
  have e (δ) : (a.wall w).off x δ = a.off x δ := by
    simp only [off, wall, pull, hx]
  rw [emit, dress, strip, e, off_attach]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
