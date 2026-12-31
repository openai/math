module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevFourier

/-! # Seam data for the whole-face repair

See Al1–2 in the manuscript. On each seam we handle periodic wave data, including auxiliary
extensions used to formulate supported corrections and finite-slab evolution. In particular,
vacuum/gauge constraints need not hold on the whole torus. Validity of the constraints and
matching of the data are measured on radial zones relative to a protected region.

Here we have the data definitions and lemmas followed by three interfaces: `ResetAPI`
(constraint correction at a single seam), `BlockAPI` (evolution on a bounded time interval),
and `IterationAPI` (result of iterating these procedures all the way to the past).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair

@[expose] public section
open scoped Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section

open World PDE PDE.Ein Set Filter Topology
open scoped Matrix.Norms.Elementwise NNReal

/-! ## Wave data -/

/-- Wave pair on a seam (covariant metric components and time derivatives). -/
abbrev Data := (V 3 → Mat 4 4) × (V 3 → Mat 4 4)

/-- Trace of the wave pair at time `t`. -/
def traceData (g : V 4 → Mat 4 4) (t : ℝ) : Data :=
  (slice g t, slice (pd 0 g) t)

def DataSymm (y : Data) : Prop :=
  ∀ x, (y.1 x).IsSymm ∧ (y.2 x).IsSymm

def DataTemporal (y : Data) : Prop :=
  ∀ x, Sliced (y.1 x)

def DataBall (m : ℕ) (y : Data) (ε : ℝ) : Prop :=
  HBall m y.1 ε ∧ HBall (m - 1) y.2 ε

/-- Exact matching through an offset. -/
def Match (b : V 3 → ℝ) (d : ℝ) (y y' : Data) : Prop :=
  ∀ x ∈ zone b d, y.1 x = y'.1 x ∧ y.2 x = y'.2 x

/-- Constraints and gauge through an offset in the physical annulus. -/
def DataValid (Λ : ℝ) (s : V 3 → Settings) (b : V 3 → ℝ) (d : ℝ) (y : Data) : Prop :=
  ∀ x ∈ zone b d, rim < rad x → ConstrainedAtΛ Λ s y.1 y.2 x

/-- Good data relative to reference data `yref`, with tolerance `ε`. Combined
with `DataValid`, this is the variant of admissibility (Al2.1) used here. -/
structure GoodData (m : ℕ) (b : V 3 → ℝ) (yref : Data) (ε : ℝ) (y : Data) : Prop where
  symm : DataSymm y
  temporal : DataTemporal y
  close : DataBall m (y - yref) ε
  agrees : Match b 0 y yref

section
open SmoothBranching.Extensions

variable {b : V 3 → ℝ} {d d' : ℝ} {y y' y'' : Data}

theorem Match.refl (b : V 3 → ℝ) (d : ℝ) (y : Data) : Match b d y y :=
  fun _ _ => ⟨rfl, rfl⟩

theorem Match.symm (h : Match b d y y') : Match b d y' y :=
  fun _ hx => ⟨(h _ hx).1.symm, (h _ hx).2.symm⟩

theorem Match.trans (h : Match b d y y') (h' : Match b d y' y'') : Match b d y y'' :=
  fun _ hx => ⟨(h _ hx).1.trans (h' _ hx).1, (h _ hx).2.trans (h' _ hx).2⟩

theorem Match.mono (h : Match b d y y') (hd : d' ≤ d) : Match b d' y y' :=
  fun _ hx => h _ (lt_of_lt_of_le hx hd)

theorem DataValid.mono {Λ : ℝ} {s : V 3 → Settings} (h : DataValid Λ s b d y) (hd : d' ≤ d) :
    DataValid Λ s b d' y :=
  fun _ hx => h _ (lt_of_lt_of_le hx hd)

variable {m : ℕ} {z : Data} {r s : ℝ} {g g' : V 4 → Mat 4 4} {t : ℝ}

theorem DataBall.mono (h : DataBall m y r) (hrs : r ≤ s) :
    DataBall m y s :=
  ⟨h.1.mono hrs, h.2.mono hrs⟩

theorem DataBall.zero (hr : 0 ≤ r) : DataBall m 0 r :=
  ⟨HBall.zero.mono hr, HBall.zero.mono hr⟩

theorem DataBall.add (hy : DataBall m y r) (hz : DataBall m z s) :
    DataBall m (y + z) (r + s) :=
  ⟨hy.1.add hz.1, hy.2.add hz.2⟩

theorem DataBall.sub (hy : DataBall m y r) (hz : DataBall m z s) :
    DataBall m (y - z) (r + s) :=
  ⟨hy.1.sub hz.1, hy.2.sub hz.2⟩

theorem GoodData.mono (hy : GoodData m b z r y) (hrs : r ≤ s) :
    GoodData m b z s y :=
  { hy with close := hy.close.mono hrs }

theorem DataBall.trace {k : ℕ} {I : Set ℝ} (h : HMixed m k I g r) (hk : 1 ≤ k)
    (ht : t ∈ I) :
    DataBall m (traceData g t) r :=
  ⟨h.ball _ ht, (h.jet 1 hk).ball _ ht⟩

theorem DataSymm.trace (h : ∀ x, ∀ᶠ p in 𝓝 (tx t x), Sliced (g p)) :
    DataSymm (traceData g t) :=
  fun x =>
    let h' := (h x).mono fun _ hp => hp.isSymm
    ⟨h'.self_of_nhds, pd_symm h' 0⟩

theorem traceData_congr (h : ∀ x, g =ᶠ[𝓝 (tx t x)] g') :
    traceData g t = traceData g' t :=
  Prod.ext (funext fun x => (h x).eq_of_nhds)
    (funext fun x => ((h x).pd 0).eq_of_nhds)

theorem traceData_sub (hg : ∀ x, DifferentiableAt ℝ g (tx t x))
    (hg' : ∀ x, DifferentiableAt ℝ g' (tx t x)) :
    traceData (g - g') t = traceData g t - traceData g' t :=
  Prod.ext rfl (funext fun x => pd_sub (hg x) (hg' x))

end

/-!
## Constraint correction at a single reset seam

This is the constraint-solving side of Al1–2. The `ResetAPI` allows
resetting the post constraint-validity width to an absolute positive
width at each seam, preserving the incoming data up to their (possibly
much smaller) validity width. The new width doesn't have to be uniform
along the infinite chain. We use two quantifier orders:

* `regular`: given the reference at one seam (valid to the protected
  edge), given desired output tolerance, fix a positive width and an
  input tolerance;
* `uniform`: to export through a **fixed** margin at the fold, given the
  limiting station deck and a front class (deck valid through a uniform
  post margin whenever used), fix a positive width; for any output
  tolerance, fix an input tolerance.

As in the paper, tolerance control is at the *same* high Sobolev order
for input and output. This is needed to compose arbitrarily many resets
and evolutions. Also included here is a closedness lemma in weaker
topology (for compactness in the iteration).
-/

/-- One-seam correction specification.

Fix settings `S` and reference wave data `y₀`. At this seam, suppose
the incoming data are sufficiently close to the reference (`δ`
tolerance), and valid up to width `w ∈ [0,d]`.
Then we may modify the incoming data, preserving them up to width `w`,
so that validity holds through width `d`. The output is within tolerance
`ε` of the reference. No change of settings is needed.

Validity means constraints solved and gauge zero. Widths are measured
from the protected edge `b` and validity and agreement are asserted
with the strict inequality (`zone`). -/
def CanReset (m : ℕ) (b : V 3 → ℝ) (Λ : ℝ) (S : V 3 → Settings)
    (y₀ : Data) (d δ ε : ℝ) : Prop :=
  ∀ {w : ℝ} {y : Data}, w ∈ Icc 0 d →
    DataBall m (y - y₀) δ →
    DataSymm y → DataTemporal y → DataValid Λ S b w y →
    ∃ z : Data, DataBall m (z - y₀) ε ∧ DataSymm z ∧ DataTemporal z ∧
      DataValid Λ S b d z ∧ Match b w z y

/-- A Lipschitz patch around the reference seam data. -/
structure Patch (m : ℕ) (Λ₀ : ℝ) (y₀ : Data) (r : ℝ) (f : ℝ → Data → Data) : Prop where
  fix : f Λ₀ y₀ = y₀
  maps {Λ y} : |Λ - Λ₀| ≤ r → DataBall m (y - y₀) r → DataSymm y →
    DataSymm (f Λ y) ∧ DataTemporal (f Λ y)
  lip : ∃ K > 0, ∀ {Λ y Λ' y'},
    |Λ - Λ₀| ≤ r → DataBall m (y - y₀) r → DataSymm y →
    |Λ' - Λ₀| ≤ r → DataBall m (y' - y₀) r → DataSymm y' →
    ∀ {a}, |Λ - Λ'| ≤ a → DataBall m (y - y') a → DataBall m (f Λ y - f Λ' y') (K * a)

class ResetAPI : Prop where
  /-- Interior seam reset. -/
  regular {Λ : ℝ} {m : ℕ} {S : V 3 → Settings} {R a : ℝ} {y : Data}
      {lo : ℝ} {L : ℝ≥0} {b : V 3 → ℝ}
      (hm : 10 ≤ m) (hS : HBall m S R) (hy : DataBall m y a)
      (hs : DataSymm y) (ht : DataTemporal y) (hb : Front lo L b)
      (hv : DataValid Λ S b 0 y) {ε : ℝ} (he : 0 < ε) :
      ∃ d > 0, ∃ δ > 0, CanReset m b Λ S y d δ ε
  /-- Terminal, uniform reset. -/
  uniform (Λ : ℝ) {m : ℕ} {S : V 3 → Settings} {R a : ℝ} {y : Data}
      (hm : 10 ≤ m) (hS : HBall m S R) (hy : DataBall m y a)
      (hs : DataSymm y) (ht : DataTemporal y)
      (lo : ℝ) (L : ℝ≥0) {D : ℝ} (hD : 0 < D) :
      ∃ d > 0, ∃ r > 0, ∃ f, Patch m Λ y r f ∧
        ∀ {b}, Front lo L b → DataValid Λ S b D y →
          ∀ {w Λ' z}, w ∈ Icc 0 d → |Λ' - Λ| ≤ r → DataBall m (z - y) r →
            DataSymm z → DataValid Λ' S b w z →
            DataValid Λ' S b d (f Λ' z) ∧ Match b w (f Λ' z) z
  /-- On Sobolev balls validity is closed in pointwise topology
  (within symmetric temporal data). -/
  stableValid {Λ : ℝ} {ι : Type} {l : Filter ι} [NeBot l] {X : ι → Data} {y : Data}
      {m : ℕ} {S : V 3 → Settings} {R K d : ℝ} {b : V 3 → ℝ}
      (hm : 10 ≤ m) (hS : HBall m S R) (hc : Tendsto X l (𝓝 y))
      (hb : ∀ᶠ i in l, DataBall m (X i) K ∧ DataSymm (X i) ∧
        DataTemporal (X i) ∧ DataValid Λ S b d (X i))
      (hs : DataSymm y) (ht : DataTemporal y) : DataValid Λ S b d y

/-!
## One-block evolution in the horizon repair

Interface for repair evolution from one seam to the next
(manuscript Al2.1) and for gluing evolutions across a seam. We
only need a qualitative small-error statement, and continuity
on a bounded ball in the pointwise topology.
-/

namespace Setup

def good (s : Setup) (t ε : ℝ) (y : Data) : Prop :=
  GoodData s.m (s.b t) (traceData s.g t) ε y

def valid (s : Setup) (t d : ℝ) (y : Data) : Prop :=
  DataValid s.lam (slice s.S t) (s.b t) d y

/-- Being a germ of a solution of the *forced* equation used in repair. -/
def Regular (s : Setup) (g : V 4 → Mat 4 4) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p, Sliced (g q) ∧ ContDiffAt ℝ s.k g q ∧
    Ein.FΛ s.lam s.S g q = Ein.FΛ s.lam s.S s.g q

def Vac (s : Setup) (g : V 4 → Mat 4 4) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p, Ein.FΛ s.lam s.S g q = 0 ∧ Ein.C s.S g q = 0

/--
Properties required of a one-block solution operator.

`a` is the input seam time and `b` is the output seam time. We go further
than `b` to have matching spacetime germs for gluing and to continue through
the terminal fold. Taking `s.topTime` as a common endpoint is convenient; no
uniform estimates with respect to `a` are required in this argument.
-/
structure IsBlock (s : Setup) (a b δ ε : ℝ) (f : Data → V 4 → Mat 4 4) : Prop where
  trace {y} : s.good a δ y → traceData (f y) a = y
  regular {y} : s.good a δ y → ∀ {p : V 4}, p 0 ∈ Ico a s.topTime → s.Regular (f y) p
  agrees {y} : s.good a δ y → ∀ {p : V 4}, p 0 ∈ Ico a s.topTime →
    s.depth p ≤ 0 → f y p = s.g p
  good {y} : s.good a δ y → s.good b ε (traceData (f y) b)
  continuousOn : ContinuousOn (fun y => traceData (f y) b) {y | s.good a δ y}
  vac {y d} : s.good a δ y → 0 < d → s.valid a d y →
    ∀ {p : V 4}, p 0 ∈ Ioo a s.topTime → World.rim ≤ rad (sp p) → s.depth p ≤ 0 →
      s.Vac (f y) p
  valid {d} : 0 < d → ∃ d' > 0, ∀ {y}, s.good a δ y → s.valid a d y →
    s.valid b d' (traceData (f y) b)

end Setup

class BlockAPI : Prop where
  aux {s : Setup} (h : s.Protected) {t : ℝ} (ht : t < s.o) :
      let y := traceData s.g t
      s.valid t 0 y ∧ DataSymm y ∧ DataTemporal y ∧
        (∃ b, DataBall s.m y b) ∧ (∃ b, HBall s.m (slice s.S t) b)
  block {s : Setup} (h : s.Protected)
      {a b ε cap : ℝ} (hab : a < b) (hb : b < s.topTime)
      (he : 0 < ε) (hc : 0 < cap) :
      ∃ δ ∈ Ioc 0 cap, ∃ f, s.IsBlock a b δ ε f
  unique {s : Setup} (h : s.Protected)
      {g g'} {p : V 4} (hp : p 0 < s.topTime)
      (hg : s.Regular g p) (hg' : s.Regular g' p)
      (e : ∀ᶠ x in 𝓝 (sp p),
        (traceData g (p 0)).1 x = (traceData g' (p 0)).1 x ∧
        (traceData g (p 0)).2 x = (traceData g' (p 0)).2 x) :
      g =ᶠ[𝓝 p] g'

/-! ## Infinite iteration -/

/-- Whole-face repair iteration (Al2.1–2.3). Given a protected setup and positive tolerance at
the fold `t = 0`, there is a repaired metric and a positive width of validity for its fold data.
The width is allowed to be small and need not be uniform in families; a separate final reset
can be used to prepare data on a larger deck. -/
class IterationAPI : Prop where
  iterate {s : Setup} (hs : s.Protected) {ε : ℝ} (he : 0 < ε) :
    ∃ g', s.Result g' ∧
      GoodData s.m (s.b 0) (traceData s.g 0) ε (traceData g' 0) ∧
      ∃ d > 0, DataValid s.lam (slice s.S 0) (s.b 0) d (traceData g' 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair
