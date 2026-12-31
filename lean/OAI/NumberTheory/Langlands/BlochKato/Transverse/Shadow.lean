module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Enlarge
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Design
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Bay

/-!
# Tilt energies with variance: a trajectories formulation

Alternate treatment of MS Paper 9
sw-degrees X5–X6, sw-variance B:energy and B:global.

We state the local bound at a prime and phase, and allow noncentred tilts
(with subtraction). No compact-subobject lattices. The tilt on an object
is given by decreasing trajectories, stable under monomial translation.
We do not constrain the form of these except the whole-object loss
asymptotic. A budget hypothesizes polygon witnesses whose translates
are received, modulo lower-order cost. Calls of the displacement law
are also defined directly as limits of gaps comparing trajectories.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


/-- At one prime and pose in phase space. The gap should be `Radar.j`. -/
structure Shadow (F : Fam B.D) where
  M : F.Model
  p : Nat.Primes
  g : Gap F

abbrev shadow (R : Radar F) (M : F.Model) (p : Nat.Primes) (z : PhasePair G p) :
    Shadow F := ⟨M,p,R.j p z⟩

namespace Shadow

variable (o : Shadow F)

abbrev still (s : ℝ) (t : ℝ) : F := F.triangle o.p s t o.M.val

section OneRay
variable (s : ℝ) (Y : ℝ → F)

structure Floats (e : ℝ) : Prop where
  rolls : F.Rolls o.p s Y
  total : Trail s (fun t => o.g o.M.val (Y t)) 1 (-e)

/-- Mean displacement up to a cut: negative of the second asymptotic coefficient. -/
def depth (x : F.Generic) :=
  - second s (rk x) (fun t => o.g (o.M.tip x) (Y t))

variable (C : FlagChain F.Generic n) (i : Fin n)

abbrev fragmentAt (t) := fragment o.M (C.lo i) (C.hi i) (Y t)
abbrev space := o.M.sect (C.lo i) (C.hi i)

def step := o.depth s Y (C.hi i) - o.depth s Y (C.lo i)

def call := buoy o.g o.p (o.space C i) (o.fragmentAt Y C i) s

def excess (a : ℝ) :=
  o.call s Y C i a - max 0 (C.mass i * a + o.step s Y C i)

def variance := 2 * ∫ a, o.excess s Y C i a

def spread := ∑ j, o.variance s Y C j

structure Displacement : Prop where
  prefixes (j) : Trail s (fun t => o.g (o.M.tip (C.cut j)) (Y t))
    (rk (C.cut j)) (-o.depth s Y (C.cut j))
  calls (i a) : Trail s (fun t => o.g (o.fragmentAt Y C i t)
    (F.triangle o.p s (t+a) (o.space C i))) 0 (o.call s Y C i a)
  excess_integrable (i : Fin n) : Integrable (o.excess s Y C i)
  law (i : Fin n) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.real Set.univ = C.mass i ∧
    MemLp (fun d : ℝ => d) 2 μ ∧
    (∀ a, o.call s Y C i a = ∫ d, max 0 (d+a) ∂μ) ∧
    (∫ d, d ∂μ) = o.step s Y C i ∧
    (∫ d, (d - o.step s Y C i / C.mass i)^2 ∂μ) = o.variance s Y C i

end OneRay

section Across
variable (Y : m.Index → ℝ → F)

def profile (x : F.Generic) : Curve m :=
  Curve.valueEquiv.symm fun s => o.depth s.val (Y s) x

def varianceTerm (C : FlagChain F.Generic n) (P : Curve m) :=
  ∑ s : m.Index, P.curv s / P.eval s.val * o.spread s.val (Y s) C

/-- Same mesh trajectory up to o(t)-order gaps. -/
def Near (Z : m.Index → ℝ → F) :=
  ∀ s, Trail s.val (fun t => o.g (o.M.val ⊓ Y s t) (Z s t)) 0 0 ∧
       Trail s.val (fun t => o.g (o.M.val ⊓ Z s t) (Y s t)) 0 0

/-- Trajectory certificate. The chosen witness should enter the trajectories;
o(t) leeway means this can be done just asymptotically. Price convention is
`twice` = twice the error budget. -/
structure Paid (total P : Curve m) (twice : ℝ) : Prop where
  valid (s) : o.Floats s.val (Y s) (total.eval s.val)
  witnesses (ε) : 0 < ε → ∃ᶠ n : ℝ in atTop, ∃ Z : m.Index → ℝ → F,
    (∀ s, F.Rolls o.p s.val (Z s)) ∧
    o.Near Y Z ∧ ∃ k, Reaches o.g k Z (n • P) ∧ Budgeted o.g o.M k (n • P) total (twice+ε)

end Across

/-- The pointwise variance resolution at one flag and phase. -/
structure Award (C : FlagChain F.Generic n) (defect : ℝ) : Prop where
  local_energy (m : Mesh) (Y : m.Index → ℝ → F) (total P : Curve m) (twice : ℝ)
      (pos : ∀ i, 0 < P.curv i) (h : o.Paid Y total P twice) :
    (∀ s, o.Displacement s.val (Y s) C) ∧
    Radar.strain C (o.profile Y) + o.varianceTerm Y C P ≤ 2 * defect + twice
  still (m : Mesh) (P : Curve m) (pos : ∀ i, 0 < P.curv i) :
    o.Paid (fun s => o.still s.val) 0 P 0

end Shadow

def RegularFlag (C : FlagChain F.Generic n) :=
  (∀ i, F.Regular (C.cut i)) ∧ (∀ i, 0 < C.mass i)

def Awards (R : Radar F) (M : F.Model) :=
  ∀ {n} (C : FlagChain F.Generic n), RegularFlag C → ∀ p ∈ B.good,
    ∀ᵐ z ∂legMeasure G p, (shadow R M p z).Award C (R.defect M C p z)
