module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Toolkit
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Problem

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
open Set Filter

variable {d : ℕ} {m : Machine d}

local notation "VF" => PC d → PC d

/-- Inward margin and geometry of a read. -/
structure Read.Small (r : Read m) (k : ℕ) (ρ : ℝ) (K : Set (PC d)) : Prop where
  convex : Convex ℝ r.edge.K
  inside : MapsTo r.before K (interior r.edge.K)
  site : r.site ∈ r.edge.K
  bound : ∀ x ∈ K, CBound (k+1) (fun z => r.before z - r.site) x ρ

/-! ### Symbolic replacement

The tests are blind to the actual errors and allow independent polynomial samples at
different sites. When Taylor replacement applies, `Scheme.response` gives, to high
precision, the infinitesimal response of the step.

Only finitely many sites are used; in particular the same site can serve across roles,
whenever the readings are in a packet or otherwise close enough.
-/

/-- Replacement fields indexed by edge and site. The field is evaluated in original
coordinates, not displacements. -/
abbrev Samples (m : Machine d) := m.Edge → PC d → PC d → PC d

def Samples.Valid (Y : Samples m) (k : ℕ) : Prop :=
  ∀ e x, x ∈ e.K → Sample k (Y e x) x

def Read.term (r : Read m) (Y : Samples m) : VF :=
  readField r.before (Y r.edge r.site)

/-- Additive contribution of a list of reads. -/
def tally (Y : Samples m) (l : List (Read m)) : VF :=
  (l.map (fun r => r.term Y)).sum

@[simp]
theorem tally_nil (Y : Samples m) : tally Y [] = 0 := rfl

@[simp]
theorem tally_cons (Y : Samples m) (r : Read m) (l) :
    tally Y (r::l) = r.term Y + tally Y l := rfl

theorem tally_append (Y : Samples m) (l u) :
    tally Y (l ++ u) = tally Y l + tally Y u := by
  simp only [tally, List.map_append, List.sum_append]

/-- Calibration contribution to ratio. -/
def Scheme.charge (s : Scheme m) (Y : Samples m) : ℝ :=
  s.cal.trace (fun e x => Y e x x)

/-- Linear response after accounting for chart changes and scale correction. -/
def Scheme.response (s : Scheme m) (Y : Samples m) (e : m.Edge) : VF :=
  tally Y (s.chart e.src) + tally Y (s.reads e) -
    readField e.G (tally Y (s.chart e.tgt)) -
    s.charge Y • (readField e.G euler - euler)

/-- Specifying which error fields should match, and some special classes
(where we detect the scale). Equivalence is finer than having the same version. -/
structure Sharing (m : Machine d) where
  rel : m.Edge → m.Edge → Prop
  equivalence : Equivalence rel
  version : ∀ {e f}, rel e f → e.toVersion = f.toVersion
  special : m.Edge → Prop
  saturated : ∀ {e f}, rel e f → special e → special f

def Sharing.Shared (a : Sharing m) (Y : Samples m) : Prop :=
  ∀ ⦃e f⦄, a.rel e f → Y e = Y f

def Sharing.Fixed (a : Sharing m) (Y : Samples m) : Prop :=
  ∀ e, a.special e → ∃ c, Y e = (fun _ _ => c)

namespace Scheme
variable (s : Scheme m)

/-- Three symbolic tests for cancellation, with tolerance `ε` in `C^k`:

1. Output matches across shared versions.
2. If inputs already match, output at special versions is constant.
3. If inputs already match and are constant at special versions, output is zero.

Consequently, after three generations the linear response is negligible.
-/
structure Tests (a : Sharing m) (k : ℕ) (ε : ℝ) : Prop where
  first {Y : Samples m} : Y.Valid k → ∀ {e f}, a.rel e f →
    ∀ x ∈ e.K, CBound k (s.response Y e - s.response Y f) x ε
  second {Y : Samples m} : Y.Valid k → a.Shared Y → ∀ e, a.special e →
    ∃ c, ∀ x ∈ e.K, CBound k (fun z => s.response Y e z - c) x ε
  third {Y : Samples m} : Y.Valid k → a.Shared Y → a.Fixed Y →
    ∀ e x, x ∈ e.K → CBound k (s.response Y e) x ε

/-- Finite-engine certificate conditions.

Geometry:
* Global bounds `R` fix a data disk size and control nominal through maps.
* Nominal embeddings have separated images in disk, and tiny derivatives.
* All reads land strictly in the corresponding input patches.
* Through and chart reads have a site and are very small about it, including
  derivatives. For link reads we need no such smallness (they don't feed the step).

Accuracy:
* Symbolic tests up to tolerance `ε`.
-/
structure Certified (p : Problem d) (a : Door d) (k : ℕ) (R N M ε : ℝ) : Prop
    extends s.Planned p.q M p.patch p.holes (a.model M) where
  valid : p.Valid
  door : a ∈ p.doors
  clean (i : m.Phase) : CleanSlot p.q (m.slot i)
  divides : Nat.card m.Phase ∣ s.len
  disk_size : m.radius ≤ R
  bounded (e : m.Edge) : ∀ x ∈ e.K, CBound (k+1) e.G x R
  base_in (p : m.Phase) : MapsTo (s.base p) m.disk (interior m.disk)
  separate (p p' : m.Phase) : p ≠ p' →
    Disjoint (s.base p '' m.disk) (s.base p' '' m.disk)
  shrink (p : m.Phase) : ∀ x ∈ m.disk, ‖fderiv ℝ (s.base p) x‖ ≤ N⁻¹
  through_small (e : m.Edge) : ∀ r ∈ s.reads e, r.Small k N⁻¹ e.K
  chart_small (p : m.Phase) : ∀ r ∈ s.chart p, r.Small k N⁻¹ m.disk
  link_inside (b : Bool) :
    ∀ r ∈ s.links b, MapsTo r.before (a.band M b) (interior r.edge.K)
  link_cost (b : Bool) :
    ∀ r ∈ s.links b, ∀ x ∈ a.band M b, ‖fderiv ℝ r.before x‖ ≤ M^2
  link_convex (b : Bool) : ∀ r ∈ s.links b, Convex ℝ r.edge.K
  convex_q : Convex ℝ s.cal.q.edge.K
  convex_p : Convex ℝ s.cal.p.edge.K
  chart_length (p : m.Phase) : (s.chart p).length ≤ M
  coeff_bound : |s.cal.coeff| ≤ M
  tests : ∃ a, s.Tests a k ε

/-- Base disks approximate after centering and rescaling. -/
def Centered (L : PC d →L[ℝ] PC d) (k : ℕ) (M η : ℝ) : Prop :=
  ∀ j x, x ∈ m.disk →
    CBound k (fun z => M • (s.base j z - s.base j 0) - L z) x η

end Scheme

/-- Sufficient condition to run the analytic contraction argument.
Here `H` is test precision exponent (to be taken well above the ultimate decay
exponent), and `k` the test order (also available derivatives and geometry). -/
def Implementation : Prop :=
  ∃ c : ℕ, 0 < c ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ (p : Problem d), p.Valid →
    ∀ (k H : ℕ), 1 ≤ k →
    ∃ (L : PC d →L[ℝ] PC d) (R : ℝ), Symp.Preserves (std d) (std d) L ∧ 1 ≤ R ∧
    ∀ᶠ n in atTop,
      let M := radix c n
      ∃ (m : Machine d) (s : Scheme m),
        s.Centered L k M (resolution n : ℝ)⁻¹ ∧
        ∀ a ∈ p.doors, ∃ links,
          (s.withLinks links).Certified p a k R (resolution n) M (M^H)⁻¹

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
