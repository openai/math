module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Hub

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Spaces and predicates at a focus

The mean (outer slow field) is split into a globally regular part and a singular
correction supported near the axis and in a short interval of time. Likewise we
use regular fields for e.g. the slots supplying settings to the equations.

Other fields can be polyhomogeneous on either face (outer, inner). A field of order
`n` has terms of bidegree `(n,j)` (resp. `(j,n)`). These correspond to powers
`(j−n)/4` in radius or in case of inner fields power `(n−j)/4` in inner radius.
Only integer powers are used. The coefficients at one such power are smooth in
time and angle, and may have polynomial logarithms. For matching, change variables
by `dilate`, with the power of the small parameter `a` assigned by order, and identify
the terms as functions.

Two levels: we use bounds in all seminorms at each fixed order, up to
the subpower gauge. At the same time it is convenient to have genuine internal fields
with all orders, e.g. so that rapid outer remainders are internally smooth upon
extension through the axis. Thus several predicates have an `Ev` component
demanding the corresponding ordinary property (with constants allowed to depend on
the particular field).
-/

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι]

/-- Uniform bounds in smooth seminorms. -/
def Evenly (G : Gauge) (s : Set E) (u : ℋ (E → F)) : Prop :=
  ∀ x : ℋ E, Ev (x ∈ s) → G.Sym ⊤ u x (fun _ => 1) 1

/-- Ordinary version; each derivative bounded with its own constant. -/
def AllSmooth (s : Set E) (u : E → F) : Prop := Evenly ordinary s u

/-- Regular field. -/
structure Regular (G : Gauge) (s : Set E) (u : ℋ (E → F)) : Prop where
  estimates : Evenly G s u
  smooth : Ev (AllSmooth s u)

def dilate (s : ℝ) (x : Pt) : Pt := X.cons (x 0) (s • X.tail x)

def hat (x : Pt) : Pt := X.cons (x 0) (dir x)

/-- Which face we are expanding. -/
inductive Face where
  | outer | inner

namespace Face

/-- Domain of singular fields. -/
def zone (f : Face) (h : Hub) : Set Pt := match f with
  | .outer => h.punct
  | .inner => h.cyl

/-- Region for conormal estimates. -/
def rim (f : Face) (h : Hub) : Set Pt := match f with
  | .outer => h.punct
  | .inner => {x ∈ h.cyl | 1 ≤ rad x}

def slope : Face → ℝ
  | .outer => 1/4
  | .inner => -1/4

/-- Power at the j-th term for a field of order `n`. -/
def power (f : Face) (n j : ℕ) : ℝ := f.slope * (j - (n : ℝ))

end Face

namespace Hub

def unit (h : Hub) : Set Pt := {x ∈ h.cyl | rad x = 1}

def cone (h : Hub) : Set Pt := {x ∈ h.cyl | 0 < rad x}

end Hub

open Classical

/-- Chop the function to the region used for terms. -/
def chop (h : Hub) (g : W) : W := h.cone.indicator g

def logMono (h : Hub) (d : ℝ) (k : ℕ) (a : W) : W :=
  chop h fun x => (rad x ^ d * Real.log (rad x) ^ k) • a (hat x)

/-- Finite sums of log monomials of one degree with regular angular coefficients.
We represent homogeneous terms as actual functions on the entire spatial cone
throughout the time interval, extended by zero. -/
inductive Logs (G : Gauge) (h : Hub) (d : ℝ) : (ℋ W) → Prop
  | mono (k : ℕ) (a : ℋ W) (ha : Regular G h.unit a) : Logs G h d (logMono h d k a)
  | add {g₁ g₂ : ℋ W} (h₁ : Logs G h d g₁) (h₂ : Logs G h d g₂) :
      Logs G h d (g₁ + g₂)
  | congr {g₁ g₂ : ℋ W} (h₁ : Logs G h d g₁) (eq : Ev (g₁ = g₂)) : Logs G h d g₂

/-- Admissible term at an order. -/
structure Allowed (G : Gauge) (h : Hub) (f : Face) (n j : ℕ) (g : ℋ W) : Prop where
  logs : Logs G h (f.power n j) g
  parity : n % 4 ≠ j % 4 → Ev (g = 0)

def approx (gs : ℕ → W) (j : ℕ) : W := ∑ k ∈ Finset.range (j+1), gs k

/-- Expansion with estimates for remainders. The remainder through `j`
beats the `j`-th power by one eighth of a power of radius in conormal bounds. -/
structure Expansion (G : Gauge) (h : Hub) (f : Face) (n : ℕ)
    (u : ℋ W) (gs : ℋ (ℕ → W)) : Prop where
  smooth : Ev (COn ⊤ u (f.zone h))
  core : f = .inner → Evenly G {x ∈ h.cyl | rad x ≤ 1} u
  allowed (j : ℕ) : Allowed G h f n j (gs j)
  error (j : ℕ) : CN G (f.rim h) (fun x => rad x ^ (f.power n j + f.slope/2))
    (u - approx gs j)

def StdExpansion (h : Hub) (f : Face) (n : ℕ) (u : W) (gs : ℕ → W) : Prop :=
  Expansion ordinary h f n u gs

/-- Terms of the expansion, indexed by the other order (`j`). -/
def term (h : Hub) (f : Face) (n : ℕ) (u : W) : ℕ → W :=
  Classical.epsilon fun gs => StdExpansion h f n u gs

/-- Polyhomogeneous field, with estimates. -/
structure PH (G : Gauge) (h : Hub) (f : Face) (n : ℕ) (u : ℋ W) : Prop where
  expansion : Expansion G h f n u (term h f n u)
  full : Ev (StdExpansion h f n u (term h f n u))

/-- Matching a pair of coefficient fields at an intersection bidegree. -/
def Cross (h : Hub) (a : ℝ) (n j : ℕ) (u v : W) : Prop :=
  ∀ x, a ^ n • term h .outer n u j (dilate (a^4) x)
       = a ^ j • term h .inner j v n x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
