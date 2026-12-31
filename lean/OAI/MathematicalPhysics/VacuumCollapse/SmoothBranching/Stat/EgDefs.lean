module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Propagation (V.D1.3): definitions

We use a real homogeneous Hamiltonian `h`. For the long-time Egorov
argument we will only need bounds on **certain trajectory segments**.
Time may be rescaled: the natural duration between `s` and `t` is
`D * (t - s)`. Constants of bounds may grow within specified budgets.

* `GoodRay` for propagation on an annulus: the flow is controlled
  and the generator has a good symbolic expansion.
* Helpers for constructing transported observables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ} {ι : Type}

/-- Baseline smoothness, periodicity and homogeneity of
the Hamiltonian. No bounds. -/
def HamSmooth (h : Hy (ℝ → PS n → ℝ)) : Prop :=
  ∀ k : ℕ, Ev (HPath univ k 1 h)

/-- Joint jets of displacements along the flow. The two times may
vary at scale `1/D`, position at scale 1, frequency at scale `p`. -/
def FlowJet (b : Budget) (D p : Hy ℝ) (h : Hy (ℝ → PS n → ℝ))
    (s : Hy ℝ) (z : Hy (PS n)) (t : Hy ℝ) : Prop :=
  AllJetAt b 1 (fun w : (ℝ × ℝ) × PS n =>
    dilPhase p⁻¹ (ray h (s + D⁻¹ * w.1.1) (z + dilPhase p w.2)
      (t + D⁻¹ * w.1.2) - (z.1, 0))) 0

section

variable [Fintype ι] [DecidableEq ι]

/-- Jets of a Weyl generator matched to the Hamiltonian at a point.
The principal symbol is `-i h` times the identity; the next term
is a real skew matrix; through a further order there's a purely
imaginary correction. -/
structure Matches (b : Budget) (D p : Hy ℝ) (h : Hy (ℝ → PS n → ℝ))
    (F : Hy (ℝ → MSym n ι ι))
    (t : Hy ℝ) (z : Hy (PS n)) : Prop where
  ham : TGoodAt b D p 1 (D * p) h t z.1 z.2
  re : TGoodAt b D p 1 D
    (fun r y => (F r y).map Complex.re) t z.1 z.2
  sym : TGoodAt b D p 1 (D / p ^ 2)
    (fun r y => ((F r y) + (F r y).transpose).map Complex.re) t z.1 z.2
  im : TGoodAt b D p 1 (D / p)
    (fun r y => (F r y).map Complex.im + h r y • 1) t z.1 z.2

end

/-- The gate is open at every mode within `√p` of `ξ`. -/
def ClearGate (p : Hy ℝ) (S : Hy (Set (Λ n × ι))) (ξ : Hy (V n)) : Prop :=
  Ev (∀ k : Λ n, ‖freq k - ξ‖ ≤ Real.sqrt p → ∀ i, (k, i) ∈ S)

/-- Good control along a trajectory segment. Outer assumptions:
`HamSmooth h`, `High p`, `b ≤ subpow`, `D` nonzero and
the rescaled duration `D * (t - s)` bounded with budget `b`. -/
structure GoodRay [Fintype ι] [DecidableEq ι] (b : Budget) (D p : Hy ℝ)
    (h : Hy (ℝ → PS n → ℝ)) (S : Hy (Set (Λ n × ι))) (F : Hy (ℝ → MSym n ι ι))
    (s : Hy ℝ) (z : Hy (PS n)) (t : Hy ℝ) : Prop where
  freq (u : Hy ℝ) (hu : Ev (u ∈ uIcc s t)) :
    ‖(ray h s z u).2‖ ≐[b] p
  flow (u v : Hy ℝ) (hu : Ev (u ∈ uIcc s t)) (hv : Ev (v ∈ uIcc s t)) :
    FlowJet b D p h u (ray h s z u) v
  symbol (u : Hy ℝ) (hu : Ev (u ∈ uIcc s t)) :
    Matches b D p h F u (ray h s z u)
  clear (u : Hy ℝ) (hu : Ev (u ∈ uIcc s t)) :
    ClearGate p S (ray h s z u).2

/-! ## The annulus generator -/

/-- An annulus-supported gate. -/
def RingGate [Freq] (p : Hy ℝ) (S : Hy (Set (Λ n × ι))) : Prop :=
  ∀ k : Hy (Λ n × ι), Ev (k ∈ S) → ‖freq k.1‖ ≐ₛ p

def boxGen [Fintype ι] (K : ℝ) (S : Set (Λ n × ι)) :
    MSym n ι ι →ₗ[ℂ] FOp n ι ι :=
  sandwich (projOp S) (projOp S) ∘ₗ op K (1 / 2)

/-- Assumptions on the generator at time `t`.
On the finite box the evolution generator is `boxGen capFreq S (F t)`. -/
structure RingGen [Freq] [Fintype ι] (p : Hy ℝ)
    (S : Hy (Set (Λ n × ι))) (F : Hy (ℝ → MSym n ι ι)) (t : Hy ℝ) : Prop where
  gate : RingGate p S
  symbol : TBand p 1 p F t
  energy : Ev (
    Bd 1 1 (boxGen capFreq S (F t) + adj (boxGen capFreq S (F t))) 1)

/-! ## The propagation interval -/

/-- Interval on which we'll require propagation estimates. -/
def propInterval : Set ℝ := Icc (-1/8) (1/8)

/-- Interval on which the Duhamel solver will solve the equation. -/
def propCap : Set ℝ := Icc (-1/9) (1/9)

/-- Solver data for the packet evolution.
`solve S G (u, f)` evolves the spatial data `u` from time zero,
with spacetime source `f`. Projects both data and source in
spatial frequencies to `S`. Uses generator `G`. -/
class Duhamel where
  solve {n : ℕ} {ι : Type} [Fintype ι]
    (S : Set (Λ n × ι)) (G : ℝ → FOp n ι ι) :
    ((V n → ι → ℂ) × (V (n + 1) → ι → ℂ)) →ₗ[ℂ] (V (n + 1) → ι → ℂ)

/-! ## Transport -/

/-- Periodic in position (all frequencies). -/
def XPer {E : Type} (a : PS n → E) : Prop :=
  ∀ ξ, TPer (fun x => a (x, ξ))

/-- Advection by the Hamilton field, initial time `s`.
We set the solution to zero at the zero section. -/
def advect {E : Type} [Zero E] (h : ℝ → PS n → ℝ)
    (s : ℝ) (a : PS n → E) (t : ℝ) (z : PS n) : E :=
  if z.2 = 0 then 0 else a (ray h t z s)

/-- Solution of the forced transport equation with commutator
term `[K,·]` on the right. `a` is the initial data and `b` is
forcing. Again zero at the zero section. -/
def respond [Fintype ι] [DecidableEq ι] (h : ℝ → PS n → ℝ)
    (K : ℝ → MSym n ι ι) (s : ℝ) (a : MSym n ι ι) (b : ℝ → MSym n ι ι)
    (t : ℝ) (z : PS n) : Matrix ι ι ℂ :=
  if z.2 = 0 then 0 else
    raySim h K s a t z + ∫ r in s..t, raySim h K r (b r) t z

attribute [irreducible] respond

/-!
Transport lemmas. Support statements are for **spacetime** support;
this helps to keep track of derivatives all the way up to the
endpoints. The hypotheses will be applied to data vanishing near the
zero section.

In the pointwise results we assume the final frequency is nonzero.
Differentiability and equations also hold trivially where all terms vanish locally.
-/
class TransportAPI : Prop where
  advect_per {n : ℕ} {E : Type} [Zero E] {h : ℝ → PS n → ℝ} {a : PS n → E}
      (hh : HPath univ 4 1 h) (ha : XPer a) (s t : ℝ) :
    XPer (advect h s a t)

  advect_support {n : ℕ} {E : Type} [Zero E] {h : ℝ → PS n → ℝ} {a : PS n → E}
      {s t : ℝ} {z : PS n}
      (hh : HPath univ 4 1 h) (ha : XPer a)
      (ha₀ : ∀ x : V n, (x, 0) ∉ tsupport a)
      (hz : (t, z) ∈ tsupport (Function.uncurry (advect h s a))) :
    z.2 ≠ 0 ∧ ray h t z s ∈ tsupport a

  advect_eq {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {h : ℝ → PS n → ℝ} {a : PS n → E} {s t : ℝ} {z : PS n}
      (hh : HPath univ 4 1 h)
      (hz : z.2 ≠ 0)
      (ha : ContDiffAt ℝ 1 a (ray h t z s)) :
    hTime (advect h s a) t z + hamApply (h t) (advect h s a t) z = 0

  advect_good {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {D p A : Hy ℝ}
      {h : Hy (ℝ → PS n → ℝ)} {a : Hy (PS n → E)} {s t : Hy ℝ} {z : Hy (PS n)}
      (hp : Ev (p ≠ 0)) (hz : Ev (z.2 ≠ 0))
      (hf : FlowJet b D p h t z s)
      (ha : GoodAt b p 1 A a (ray h t z s).1 (ray h t z s).2) :
    TGoodAt b D p 1 A (advect h s a) t z.1 z.2

  respond_initial {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
      (h : ℝ → PS n → ℝ) (K : ℝ → MSym n ι ι) (s : ℝ)
      (a : MSym n ι ι) (b : ℝ → MSym n ι ι) (ha : ∀ x : V n, a (x, 0) = 0) :
    respond h K s a b s = a

  respond_per {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
      {h : ℝ → PS n → ℝ} {K : ℝ → MSym n ι ι}
      {a : MSym n ι ι} {b : ℝ → MSym n ι ι}
      (hh : HPath univ 4 1 h)
      (hK : ∀ r, XPer (K r)) (ha : XPer a) (hb : ∀ r, XPer (b r)) (s t : ℝ) :
    XPer (respond h K s a b t)

  respond_support {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
      {h : ℝ → PS n → ℝ} {K : ℝ → MSym n ι ι}
      {a : MSym n ι ι} {b : ℝ → MSym n ι ι}
      {s t : ℝ} {z : PS n}
      (hh : HPath univ 4 1 h)
      (ha : XPer a) (hb : ∀ r, XPer (b r))
      (ha₀ : ∀ x : V n, (x, 0) ∉ tsupport a)
      (hb₀ : ∀ r ∈ uIcc s t, ∀ x : V n, (r, x, 0) ∉ tsupport (Function.uncurry b))
      (hz : (t, z) ∈ tsupport (Function.uncurry (respond h K s a b))) :
    z.2 ≠ 0 ∧ (ray h t z s ∈ tsupport a ∨
      ∃ r ∈ uIcc s t, (r, ray h t z r) ∈ tsupport (Function.uncurry b))

  respond_eq {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
      {h : ℝ → PS n → ℝ} {K : ℝ → MSym n ι ι}
      {a : MSym n ι ι} {b : ℝ → MSym n ι ι}
      {s t : ℝ} {z : PS n}
      (hh : HPath univ 4 1 h) (hz : z.2 ≠ 0)
      (hK : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 (Function.uncurry K) (r, ray h t z r))
      (ha : ContDiffAt ℝ 1 a (ray h t z s))
      (hb : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 (Function.uncurry b) (r, ray h t z r)) :
    hTime (respond h K s a b) t z + hamApply (h t) (respond h K s a b t) z =
      K t z * respond h K s a b t z - respond h K s a b t z * K t z + b t z

  respond_good {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
      {b : Budget} {D p A : Hy ℝ}
      {h : Hy (ℝ → PS n → ℝ)} {K : Hy (ℝ → MSym n ι ι)}
      {a : Hy (MSym n ι ι)} {c : Hy (ℝ → MSym n ι ι)} {s t : Hy ℝ} {z : Hy (PS n)}
      (hD : Ev (D ≠ 0)) (hp : Ev (p ≠ 0)) (hd : D * (t - s) ≲[b] 1)
      (hh : HamSmooth h) (hz : Ev (z.2 ≠ 0))
      (hf : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) → FlowJet b D p h t z r)
      (hK : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) →
        TGoodAt b D p 1 D K r (ray h t z r).1 (ray h t z r).2)
      (hsk : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) →
        Ev ((K r (ray h t z r))ᴴ = -K r (ray h t z r)))
      (ha : GoodAt b p 1 A a (ray h t z s).1 (ray h t z s).2)
      (hc : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) →
        TGoodAt b D p 1 (D * A) c r (ray h t z r).1 (ray h t z r).2) :
    TGoodAt b D p 1 A (respond h K s a c) t z.1 z.2

export TransportAPI
  (advect_per advect_support advect_eq advect_good
   respond_initial respond_per respond_support respond_eq respond_good)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
