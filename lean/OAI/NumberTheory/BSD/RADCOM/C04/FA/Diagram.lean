module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Context
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Unary
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Data
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open OAI.NumberTheory.HeckeWeil.AR QMat
open scoped ENNReal

/-- Cuts on first lattice. -/
structure Diagram (E : Curve) (L : Type*) where
  /-- Index cut. -/
  stem : TI → L
  /-- Bare box cuts at each index. -/
  root : TI → Root E L
  /-- Column cuts at each index and probe. -/
  shoot : TI → QRow ℕ → Shoot E L

variable {E : Curve} {L : Type*}

namespace Diagram

variable (D : Diagram E L)

/-- Additional digit cut, in the interval over an index. -/
def digit (x : TI) (p : Nat.Primes) (r : ℝ) : L :=
  D.stem (x + TI.digit p r)

/-- Additional wall cut, in the interval over an index. Conventionally indexed
on positive-first primitive rows. `wall'` in TI by contrast normalizes. -/
def wall (x : TI) (v : QRow ℕ) (j : ℤ) (t : ℝ) : L :=
  D.stem (x + TI.wall v j t)

/-- Numerical data read at a fixed index. -/
def arena (p : Triple) (h : L → ℝ≥0∞) (δ : Delta L) (x : TI) : Arena L where
  w := p.w x
  ρ := p.ρ x
  base := D.stem x
  digit := D.digit x
  cost := h
  δ := δ

end Diagram

variable [RankLat L]

/-- Pair chart, on one box and color (for two specified labels at two distinct
axes). Besides tracking both families of column cuts, each positive-slope
two-column cone on B is represented by some cut with property `K`. -/
def PairPath (R : Arena L) (U : Root E L) (S₁ S₂ : Shoot E L)
    (a₁ a₂ : ℝ) (k : ℕ) (c : Color E k) (P Q : E.Point KB) (B : Box)
    (K : ℝ → L → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℝ) (C : Prechart L (Age.law B b)) (i j : ι),
    i ≠ j ∧ Backs R U k c C ∧ Tracks S₁ k c P a₁ C i ∧ Tracks S₂ k c Q a₂ C j ∧
    ∀ β : ℝ, 0 < β →
      ∃ y, C.Has {r | r.u + β * r.y i + β * r.y j < B.h} y ∧ K β y

variable [OAI.NumberTheory.ShaFiniteness.FTh L]

/-- Cuts wanted for rank- and join-preserving transfer.
Z flags are themselves paired, so this property permits the transfer. -/
inductive Tagged (Z : OAI.NumberTheory.ShaFiniteness.F L → Prop) : L → Prop
| bot : Tagged Z ⊥
| top : Tagged Z ⊤
| level {f} (hf : Z f) (t : ℝ) : Tagged Z (strictCut f t)
| sup {x y} : Tagged Z x → Tagged Z y → Tagged Z (x ⊔ y)

lemma Tagged.iSup {Z : OAI.NumberTheory.ShaFiniteness.F L → Prop} {ι : Type*} [Finite ι] {f : ι → L}
    (h : ∀ i, Tagged Z (f i)) : Tagged Z (⨆ i, f i) := by
  cases nonempty_fintype ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction .bot (fun _ hx _ hy => .sup hx hy) (fun i _ => h i)

/-- Shrinking cones are levels obtained from specified flags. -/
def Profile (Z : OAI.NumberTheory.ShaFiniteness.F L → Prop) (base : L) (s : Box → L) (B : Box) : Prop :=
  ∃ f, Z f ∧ ∀ z : ℝ, 0 < z →
    base ⊔ strictCut f z = s (B.band.box (B.h - z))

namespace Diagram

variable (D : Diagram E L) (p : Triple)
variable (h : L → ℝ≥0∞) (δ : Delta L) (Z : OAI.NumberTheory.ShaFiniteness.F L → Prop) (T : Tariff E)

structure Here (x : TI) : Prop where
  ua {v} : Probe p.axes v →
    UA T (D.arena p h δ x) (p.span x v) (D.root x) (D.shoot x v)
  tagged_bare (k c) {B} : B.mass ≤ p.w x →
    Tagged Z ((D.root x).bareC k c B)
  tagged_cone {v} (k c) {P β B} : Probe p.axes v →
    B.mass ≤ p.w x → P ∈ fieldLabels E k → 0 < β →
    Tagged Z ((D.shoot x v).coneC k c P β B)
  profile_bare {B} : B.mass ≤ p.w x → 0 < B.h →
    Profile Z (D.stem x) (D.root x).bare B
  profile_cone {v P β B} : Probe p.axes v → B.mass ≤ p.w x →
    P ∈ E.labels → 0 < β → 0 < B.h →
    Profile Z (D.stem x) ((D.shoot x v).cone P β) B
  /-- Diagonal width: joint two-axis chart plus inclusion for sum/difference. -/
  pair {i j : ℕ} (k c) {P Q B} {n : ℤ} :
    (p.A x).Diagonal → i ∈ p.axes → j ∈ p.axes → i ≠ j →
    B.mass ≤ p.w x → P ∈ fieldLabels E k → Q ∈ fieldLabels E k →
    n = 1 ∨ n = -1 →
    PairPath (D.arena p h δ x) (D.root x) (D.shoot x (unitRow i)) (D.shoot x (unitRow j))
      (p.span x (unitRow i)) (p.span x (unitRow j)) k c P Q B
      (fun β y => Tagged Z y ∧
        y ≤ (D.shoot x (unitRow i + n • unitRow j)).cone (P + n • Q) β B)
  /-- At one diagonal width, tagged witness of incidence with several walls. -/
  triangle {i j : ℕ} (k : ℤ) : i ∈ p.axes → j ∈ p.axes → i ≠ j →
    p.A x = HMat.diagId p.axes + (3 : ℝ) • HMat.diagId {i,j} →
    ∃ y, Tagged Z y ∧ D.stem x ≤ y ∧ p.ρ x * p.w x / 32 ≤ len y - len (D.stem x) ∧
      y ≤ D.wall x (unitRow i + unitRow j) 0 1 ∧
      ∀ t, RatReal t → 0 ≤ t → t ≤ 1 →
        y ≤ D.wall x (unitRow i) k t ⊔ D.wall x (unitRow j) (-k) (1-t)
  /-- Mixed disjointness, needed just one wall (label zero) vs. one profile.
  Here convenient to take `TI.wall'` (normalized, so works for both signs). -/
  local_wall {v} {l : Nat.Primes} {F} (s : Sector F (some l)) {P B β t} :
    Probe p.axes v → E.PGood l → B.h * logPrime l ≤ p.w x →
    P ∈ E.labels → 0 < β → RatReal t → 0 < t →
    t + B.h / β < p.span x v →
    (D.arena p h δ x).Apart s
      ((D.shoot x v).cone P β B) (D.stem (x + TI.wall' v 0 t))

/-- Diagram laws. -/
structure Valid : Prop where
  stem_zero : D.stem 0 = ⊥
  stem_tagged {x} : p.Index E x → Tagged Z (D.stem x)
  stem_sup {x y} : p.Index E x → p.Index E y →
    D.stem (x ⊔ y) = D.stem x ⊔ D.stem y
  stem_cost {x} : p.Index E x → h (D.stem x) = 0
  stem_len {x} : p.Index E x →
    len (⊤ : L) - len (D.stem x) = p.ρ x * max (p.w x) 0
  here {x} : p.Live E x → D.Here p h δ Z T x
  bare_le {x y B} : p.Live E x → p.Live E y → x ≤ y → B.mass ≤ p.w y →
    (D.root x).bare B ≤ (D.root y).bare B
  cone_le {x y B v P β} : p.Live E x → p.Live E y → x ≤ y → B.mass ≤ p.w y →
    Probe p.axes v → P ∈ E.labels → 0 < β →
    (D.shoot x v).cone P β B ≤ (D.shoot y v).cone P β B

end Diagram
end OAI.NumberTheory.BSD.RADCOM.C04.FA
