module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Incoming
public import OAI.NumberTheory.BSD.RADCOM.C04.Budget.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

variable {E : Curve}

section Tape

variable {L : Type*} [RankLat L]

/-- Rules for bare box cuts. -/
structure RipeRoot (T : Tariff E) (R : Arena L) (U : Root E L) : Prop where
  le {B} : B.mass ≤ R.w → R.base ≤ U.bare B
  mono {A B} : B.mass ≤ R.w → A ≤ B → U.bare A ≤ U.bare B
  length {B} : B.mass ≤ R.w → R.r (U.bare B) = R.ρ * B.mass
  cost {B} : B.mass ≤ R.w →
    R.AtMost (U.bare B) (R.r (U.bare B) * boxRate T.C 0 B R.w)

/-- Shape rules for one family of cones (one label). -/
structure RipeCone (R : Arena L) (a : ℝ) (U : Root E L)
    (cone : ℝ → Box → L) : Prop where
  le {β B} : B.mass ≤ R.w → 0 < β → R.base ≤ cone β B
  bare {β B} : B.mass ≤ R.w → 0 < β → cone β B ≤ U.bare B
  mono {β A B} : B.mass ≤ R.w → 0 < β → A ≤ B → cone β A ≤ cone β B
  length {β : ℝ} {B X : Box} : B.mass ≤ R.w → X.mass ≤ R.w → 0 < β → X.band = B.band →
    R.r (U.bare B ⊓ cone β X) = R.ρ * B.mass * fraction a B.h β X.h
  compare {β γ : ℝ} {B X Y : Box} :
    B.mass ≤ R.w → X.mass ≤ R.w → Y.mass ≤ R.w →
    0 < β → 0 < γ → X.band = B.band → Y.band = B.band →
    (∀ u, 0 ≤ u → u ≤ B.h → u ≤ X.h → (X.h-u)/β ≤ (Y.h-u)/γ) →
    U.bare B ⊓ cone β X ≤ U.bare B ⊓ cone γ Y
  escape {β γ : ℝ} {B X Y : Box} :
    B.mass ≤ R.w → X.mass ≤ R.w → Y.mass ≤ R.w →
    0 < β → 0 < γ → X.band = B.band → Y.band = B.band →
    (∀ u, B.h ≤ u → u ≤ X.h → (X.h-u)/β ≤ (Y.h-u)/γ) →
    cone β X ≤ U.bare B ⊔ cone γ Y

def Tariff.coneRate (T : Tariff E) (k : ℕ) (B : Box) (w a : ℝ) (P : E.Point KB) (β : ℝ) : ℝ :=
  Fintype.card (Color E k) * T.cap k B a P β w

/-- A probe column with given span. -/
structure RipeShoot (T : Tariff E) (R : Arena L) (a : ℝ)
    (U : Root E L) (S : Shoot E L) : Prop where
  cone {P} : P ∈ E.labels → RipeCone R a U (S.cone P)
  cost (k) {P β B} : B.mass ≤ R.w → P ∈ fieldLabels E k → 0 < β →
    R.AtMost (S.cone P β B) (R.ρ * T.coneRate k B R.w a P β)
  unary (k) {B : Box} {P d β} :
    0 < B.h → P ∈ fieldLabels E k → 0 < d → d < a → 0 < β →
    (roof B β d).mass ≤ R.w → T.Unary k B a P d β R.w →
    let x := U.bare B ⊓ S.cone P β (roof B β d)
    R.AtMost x (R.r x * unaryRate T.C k B R.w a (E.height P))
  loc {p : Nat.Primes} {F : NF} (s : Sector F (some p)) :
    E.PGood p → UnaryLocal R a U S s

/-- Interaction of two probes (and sum or difference probe). -/
structure RipePair (R : Arena L) (a b : ℝ)
    (U : Root E L) (S₁ S₂ S : Shoot E L) (n : ℤ) : Prop where
  add {P Q β} {X Y V : Box} :
    P ∈ E.labels → Q ∈ E.labels → 0 < β → X.band = V.band → Y.band = V.band →
    V.h = X.h + Y.h → V.mass ≤ R.w →
    S₁.cone P β X ⊓ S₂.cone Q β Y ≤ S.cone (P + n • Q) β V
  lower {P Q β} {B X Y : Box} :
    B.mass ≤ R.w → X.mass ≤ R.w → Y.mass ≤ R.w →
    P ∈ E.labels → Q ∈ E.labels → 0 < β → X.band = B.band → Y.band = B.band →
    R.ρ * B.mass * clip01 ((X.h-B.h)/(β*a)) * clip01 ((Y.h-B.h)/(β*b)) ≤
      R.r ((U.bare B ⊓ S₁.cone P β X) ⊓ (U.bare B ⊓ S₂.cone Q β Y))

open Budget

variable {I : Type}

def Arena.gridTerm (R : Arena L) (a : I → ℝ)
    (U : Root E L) (S : I → Shoot E L) (k : ℕ) (B : Box) (β : ℝ) :
    Term I (grid E k) → L :=
  Term.eval R.base (U.bare B)
    (fun i P => U.bare B ⊓ (S i).cone P β (roof B β (pitch k (a i))))

/-- Budget with specified defect bounds. The parameter m is the top rank. -/
structure Grant {J : Type} [Fintype J] (rate deal : ℝ) (margin : I → ℝ)
    (m : ℝ) (r b : Term I J → ℝ) : Prop extends Law b where
  nonneg (t) : 0 ≤ b t
  top : b .top ≤ m * rate
  row (i : I) : defect (fun t => b t - r t * deal) i ≤ m * margin i

/-- Grid pricing. All parameters fixed in this property except the particular
grid and box, slope β. -/
def RipeGrid (T : Tariff E) (R : Arena L) (a : I → ℝ)
    (U : Root E L) (S : I → Shoot E L) : Prop :=
  ∀ (k : ℕ) (B : Box) (β : ℝ), 0 < k → 0 < B.h → 0 < β → B.mass ≤ R.w →
    (∀ i, (roof B β (pitch k (a i))).mass ≤ R.w) →
    (∀ i, T.Grid k B (a i) β R.w) →
    let x := R.gridTerm a U S k B β
    ∃ b, Grant (boxRate T.C k B R.w) (deal B R.w)
      (fun i => margin T.C k B (a i)) (R.ρ * B.mass) (fun t => R.r (x t)) b ∧
      ∀ t, R.AtMost (x t) (b t)

end Tape

namespace Diagram
open QMat

variable {L : Type*} [RankLat L]

/-- Second-side local laws on a tape. -/
structure RipeHere (D : Diagram E L) (p : Triple) (h : L → ℝ≥0∞) (δ : Delta L)
    (T : Tariff E) (x : TI) : Prop where
  root : RipeRoot T (D.arena p h δ x) (D.root x)
  shoot {v} : Probe p.axes v →
    RipeShoot T (D.arena p h δ x) (p.span x v) (D.root x) (D.shoot x v)
  pair {i j : ℕ} {n : ℤ} :
    (p.A x).Diagonal → i ∈ p.axes → j ∈ p.axes → i ≠ j → n = 1 ∨ n = -1 →
    RipePair (D.arena p h δ x)
      (p.span x (unitRow i)) (p.span x (unitRow j)) (D.root x)
      (D.shoot x (unitRow i)) (D.shoot x (unitRow j))
      (D.shoot x (unitRow i + n • unitRow j)) n
  grid {I : Type} [Fintype I] (v : I → QRow ℕ) :
    (∀ i, Probe p.axes (v i)) →
    RipeGrid T (D.arena p h δ x) (fun i => p.span x (v i)) (D.root x)
      (fun i => D.shoot x (v i))

  triangle {i j : ℕ} (k : ℤ) {t} : i ∈ p.axes → j ∈ p.axes → i ≠ j →
    p.A x = HMat.diagId p.axes + (3 : ℝ) • HMat.diagId {i,j} →
    RatReal t → 0 < t → t < 1 →
    D.wall x (unitRow i) k t ⊓ D.wall x (unitRow j) (-k) (1-t) ≤
      D.wall x (unitRow i + unitRow j) 0 1
  local_wall {v} {l : Nat.Primes} {F} (s : Sector F (some l)) {P B β t} :
    Probe p.axes v → E.PGood l → B.h * logPrime l ≤ p.w x →
    P ∈ E.labels → 0 < β → RatReal t → 0 < t →
    t + B.h / β < p.span x v →
    (D.arena p h δ x).Apart s
      ((D.shoot x v).cone P β B) (D.stem (x + TI.wall' v 0 t))

/-- Second-side diagram laws. -/
structure Ripe (D : Diagram E L) (p : Triple) (h : L → ℝ≥0∞) (δ : Delta L)
    (T : Tariff E) : Prop where
  stem_sup {x y} : p.Index E x → p.Index E y →
    D.stem (x ⊔ y) = D.stem x ⊔ D.stem y
  stem_cost {x} : p.Index E x → h (D.stem x) = 0
  stem_len {x} : p.Index E x →
    len (⊤ : L) - len (D.stem x) = p.ρ x * max (p.w x) 0
  here {x} : p.Live E x → D.RipeHere p h δ T x

  bare_le {x y B} : p.Live E x → p.Live E y → x ≤ y → B.mass ≤ p.w y →
    (D.root x).bare B ≤ (D.root y).bare B
  cone_le {x y B v P β} : p.Live E x → p.Live E y → x ≤ y → B.mass ≤ p.w y →
    Probe p.axes v → P ∈ E.labels → 0 < β →
    (D.shoot x v).cone P β B ≤ (D.shoot y v).cone P β B

end Diagram

class Ripen : Prop where
  ripe [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] (B : Bay) {E : Curve} {p : Triple} {T : Tariff E} :
    B.Incoming p T → ∃ D : Diagram E B.L, D.Ripe p B.cost B.δ T

end OAI.NumberTheory.BSD.RADCOM.C04.FA
