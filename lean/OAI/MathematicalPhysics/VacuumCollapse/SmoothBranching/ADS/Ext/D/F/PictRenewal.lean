module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.PictSound

/-!
# Emission renewal: dressed nonlinear operator

We are extending the achieved effective equations by advancing across a band,
using a fresh WKB calculation (ADS demit). This file sets up the work order
`Pict.Slate` and equation. We want to do this twice: once at the last splitting
fan, once to emit.

* Solve for a spacetime metric increment `h` supported in the band.
* Equation (`Slate.Q`): effective density of the issued metric plus `h`,
  **relative** to the issued density tapered off with `1 - hook`. Thus we
  don't need prior achievement ahead of the seam, and the equation will
  itself be supported in the band.
* We use a grading by small parameters. Pure degrees for the "static"
  parameter are excepted from the equation. They'll be accounted for
  separately, because the anchor is itself vacuum. And some stamps
  (program markers) are not in use, by design.
* `Slate.S`: equation with this degree not solved yet. It's a density in
  the same band and will have a price gain.
* The actual degree equations will be tested, and we may also allow
  certain defects, the seals. Here we don't specify which tests, or even
  which gauges etc. We use `Invoice` as the contract for this calculation:
  on qualified increments expect a price and tape theorem on `Q` and
  `S`, causality, and a diagonal rule. Then we can run the calculation
  using linearized Einstein solvers on this same band. We benefit from
  building with the studio solver; for instance replay with additional
  spectral constraints is not needed.

Here and below, the "effective density" refers to the studio effective
vacuum operation; the effective optical equation will be handled separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open scoped Classical ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

abbrev Chance.F75 (k : Chance) : ℝ := k.f * c 75

namespace Pict

/-- Panels indexed by formal degrees; only through the studio cap. -/
abbrev Panel (s : Studio) (σ τ : Type) := MI (s.Tag σ) → Line τ

variable {s : Studio} {σ τ : Type}

def Pair (f g : Line τ) : Prop :=
  ∀ k x i j, conj (f k x i j) = g k x i j

/-- The venue, at every key. -/
def venue (s : Studio) : Line τ := fun k => s.venue (sky k)

/-- The linearized Einstein density at the venue. -/
def lin (s : Studio) (f : Line τ) : Line τ :=
  fun k => Raw.L s.Λ (venue s k) (f k)

/-- Stub: the part of the equation given a free pass on account of prior work. -/
def stub (p : Frame) (f : Line τ) : Line τ :=
  fun k X => (1 - p.hook X) • f k X

/-- Hook ready on tape. -/
def Hook {σ' : Type} (p : Frame) (P : Cloth σ' τ) : Prop :=
  P 0 (fun _ z => (p.hook z.2 : KC))

variable [Finite σ]

def Panel.Real (f : Panel s σ τ) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → Pair (f d) (f (s.flip d))

def Panel.eval (f : Panel s σ τ) : Line τ :=
  ∑ d ∈ MI.cap s.cap, f d

def Panel.truncate (f : Panel s σ τ) (n : ℕ) : Panel s σ τ :=
  fun d => if d.size < n then f d else 0

variable [Finite τ]

/-- Work order. -/
structure Slate (p : Frame) (s : Studio) (σ τ : Type) where
  base : Panel s σ τ
  stat : σ
  cost : MI (s.Tag σ) → ℝ
  tape : Cloth (s.Tag σ) τ

namespace Slate

variable {p : Frame} (q : Slate p s σ τ)

def Stat (d : MI (s.Tag σ)) : Prop :=
  ∀ i, i ≠ .inl q.stat → d i = 0

/-- Degrees on the bill. -/
def Bills (d : MI (s.Tag σ)) : Prop :=
  ¬ q.Stat d ∧ s.count s.marker d = 0

def take (h : Panel s σ τ) (k : Key τ) : s.Take σ where
  sky := sky k
  g := ⟨fun d => q.base d k + h d k⟩
  f := 0

def g (h : Panel s σ τ) : Line τ :=
  fun k => (q.take h k).g0

def eff (h : Panel s σ τ) : Panel s σ τ :=
  fun d k => (q.take h k).eff d

/-- Equation. -/
def Q (h : Panel s σ τ) : Panel s σ τ :=
  fun d => if q.Bills d then q.eff h d - stub p (q.eff 0 d) else 0

/-- Source: equation before linear solve at this degree. -/
def S (h : Panel s σ τ) : Panel s σ τ :=
  fun d => q.Q (h.truncate d.size) d

/-- Positive-degree charges on fresh lines; `b` selects a reserve. -/
structure FreshLine (b w : ℝ) (d : MI (s.Tag σ)) (f : Line τ) : Prop where
  price : Price (q.cost d + b * s.fee) f
  symm : Symm f
  width : Width w f
  sync : Sync p f
  fresh : Fresh p f
  taped : Taped q.tape d f
  null : ¬ q.Bills d → f = 0

structure Paid (b w : ℝ) (f : Panel s σ τ) : Prop where
  line {d} : d.size ≤ s.cap → q.FreshLine b w d (f d)
  real : f.Real

abbrev Increment := q.Paid 1 p.F75
abbrev Source := q.Paid 1.5 s.w

/-- Unconditional qualification of the work order. No ERA earning claims yet. -/
structure Ready : Prop where
  budget : s.Budget q.cost
  deck : s.Deck lens q.tape
  hook : Hook p q.tape
  head : q.base 0 = venue s
  price {d} : d.size ≤ s.cap → d ≠ 0 → Price (q.cost d + 2 * s.fee) (q.base d)
  symm {d} : d.size ≤ s.cap → Symm (q.base d)
  width {d} : d.size ≤ s.cap → Width p.F75 (q.base d)
  sync {d} : d.size ≤ s.cap → Sync p (q.base d)
  taped {d} : d.size ≤ s.cap → Taped q.tape d (q.base d)
  void {d} : d.size ≤ s.cap → 0 < s.count s.marker d → q.base d = 0
  real : q.base.Real

/-- Renewal contract on qualified increments. -/
structure Invoice : Prop where
  start : q.Increment 0
  pay {h} : q.Increment h → q.Paid 0.5 s.w (q.Q h)
  source {h} : q.Increment h → q.Source (q.S h)
  diagonal {h d} : q.Increment h → d.size ≤ s.cap → q.Q h d = lin s (h d) + q.S h d
  causal {h h' d k k'} :
    q.Increment h → q.Increment h' → d.size ≤ s.cap → sky k = sky k' →
    (∀ e ≤ d, q.base e k = q.base e k') → (∀ e < d, h e k = h' e k') →
    q.S h d k = q.S h' d k'
  bare {h d} : q.Increment h → d.size ≤ s.cap → s.count s.wave d = 0 →
    q.eff h d = fun k => (q.take h k).bare d

/-- A single-degree solver (returns a line, so also works with families).
If it uses additional prescribed data, curry those parameters first. -/
abbrev Solver (_q : Slate p s σ τ) := MI (s.Tag σ) → Line τ → Line τ

def Solves (j : q.Solver) (h : Panel s σ τ) : Prop :=
  q.Increment h ∧ ∀ ⦃d⦄, d.size ≤ s.cap → h d = j d (q.S h d)

def Accept (j : q.Solver) : Prop :=
  ∀ ⦃u⦄, q.Source u → q.Increment (fun d => j d (u d))

omit [Finite τ]

/-- Picard iteration solves the whole panel if the single-degree solver takes
qualified sources. -/
theorem solve (ok : q.Invoice) {j : q.Solver} (hj : q.Accept j) :
    ∃ h, q.Solves j h := by
  let F (h : Panel s σ τ) : Panel s σ τ := fun d => j d (q.S h d)
  suffices ∀ n, ∃ h, q.Increment h ∧
      ∀ d, d.size ≤ s.cap → d.size < n → h d = F h d by
    obtain ⟨h, inc, eq⟩ := this (s.cap + 1)
    exact ⟨h, inc, fun d hd => eq d hd (by omega)⟩
  intro n
  induction n with
  | zero => exact ⟨0, ok.start, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨h, inc, eq⟩ := ih
    have inc' : q.Increment (F h) := hj (ok.source inc)
    refine ⟨F h, inc', fun d hd hn => congrArg (j d) ?_⟩
    funext k
    refine ok.causal inc inc' hd rfl (fun _ _ => rfl) ?_
    intro e he
    have : e.size < d.size := MI.size_lt_size he
    rw [eq e (by omega) (by omega)]

theorem solves_unique (ok : q.Invoice) {j j' : q.Solver} {h h' : Panel s σ τ}
    (a : q.Solves j h) (b : q.Solves j' h')
    {d} (hd : d.size ≤ s.cap) (same : ∀ e ≤ d, j e = j' e) :
    h d = h' d := by
  suffices ∀ n, ∀ e ≤ d, e.size < n → h e = h' e from
    this (d.size + 1) d le_rfl (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro e le lt
    have he := (MI.size_mono le).trans hd
    rw [a.2 he, b.2 he, same e le]
    refine congrArg (j' e) ?_
    funext k
    refine ok.causal a.1 b.1 he rfl (fun _ _ => rfl) ?_
    intro f hf
    have sz := MI.size_lt_size hf
    rw [ih f (hf.le.trans le) (by omega)]

end Slate

end Pict

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
