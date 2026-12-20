module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Context
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Unary
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Budget.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery

open Filter Sheet QMat FA

/-- Data for one tape family. The cone-cut arguments are column, point
label, slope, box, and scalar width. -/
structure Deck (W : Coh) (E : Curve) where
  fam : W.C.RF
  cone : QRow ℕ → E.Point KB → ℝ → Box → ℝ → W.G.Cut

/-- Independence as quotient kernels in `hi`. -/
def Verdant {L : Type*} [Lattice L] (hi : L) {ι : Type*} (x : ι → L) : Prop :=
  ∀ i, ∃ y, x i ⊔ y = hi ∧ ∀ j, j ≠ i → y ≤ x j

namespace Deck
variable {W : Coh} {E : Curve} (D : Deck W E)

abbrev tape (w : ℝ) : W.G.Ob := W.η.ob (D.fam.T w)
abbrev slot (B : Box) (w : ℝ) : W.G.Ob := W.η.ob (D.fam.S B w)
abbrev rank (B : Box) : ℝ := D.fam.ρ * B.mass

/-- Cone on T restricted by prefix B (same band). -/
def tooth (v : QRow ℕ) (P : E.Point KB) (β : ℝ) (B T : Box) (w : ℝ) : W.G.Cut :=
  D.fam.evalKer B w ⊔ D.cone v P β T w

/-- Degree estimate. -/
def Charge (w : ℝ) (x : W.G.Cut) (u : ℝ) : Prop :=
  W.qdeg (D.fam.T w) x ≤ (D.tape w).codim x * u

variable [W.Zonal]

/-- Specialized cone. -/
def red (p : Nat.Primes) (z : ℝ)
    (v : QRow ℕ) (P : E.Point KB) (β : ℝ) (B : Box) (w : ℝ) : W.C.Cut :=
  (W.place p).spec z (D.fam.T w) (D.cone v P β B w)

/-- Rules at one prime. -/
structure Prime (v : QRow ℕ) (a : ℝ) (p : Nat.Primes) : Prop where
  free {ι : Type} [Fintype ι] {P : ι → E.Point KB} {B : ι → Box} {I : Band} {β z : ℝ} :
    (∀ i, P i ∈ E.labels) → Pairwise (fun i j => Separate E p (P i) (P j)) →
    (∀ i, (B i).band = I) → 0 < β → ∑ i, (B i).h / β ≤ a → 0 < z →
    ∀ᶠ w in atTop, Verdant ((W.place p).red z (D.fam.T w)).full
      (fun i => D.red p z v (P i) β (B i) w)
  cross {F : NF} (s : Sector F (some p)) {n : ℤ} {B T : Box} {P Q β z} :
    n ≠ 0 → B.band.translate (n * logPrime p) = T.band →
    P ∈ E.dyadic → Q ∈ E.dyadic → Recolor s n P Q → 0 < β →
    0 < z → z = factor p B.band T.band * (T.h - B.h) →
    ∀ᶠ w in atTop,
      W.part s.zone ((W.place p).red z (D.fam.T w)) (D.red p z v Q β T w)
        ≤ D.red p z v P β B w
  contact {F : NF} (s : Sector F (some p)) {B T : Box} {P Q l z} :
    B.band = T.band → P ∈ E.labels → Q ∈ E.labels → 0 < l →
    (∀ v, v.restr F = s → E.contact v (P-Q) = l) →
    0 < z → z = T.nuLo * l * (T.h - B.h) →
    ∀ᶠ w in atTop,
      W.part s.zone ((W.place p).red z (D.fam.T w)) (D.red p z v Q 1 T w)
        ≤ D.red p z v P 1 B w

/-- Shape rules. In the comparison rules `T` is the source in dual
orientation (larger kernel), `U` the target. -/
structure Profile (v : QRow ℕ) (a : ℝ) (P : E.Point KB) : Prop where
  reg {β : ℝ} (T : Box) : 0 < β →
    ∀ᶠ w in atTop, W.Reg (D.fam.T w) (D.cone v P β T w)
  ker {β : ℝ} (T : Box) : 0 < β →
    ∀ᶠ w in atTop, D.fam.evalKer T w ≤ D.cone v P β T w
  shrink {β : ℝ} {T U : Box} : 0 < β → T ≤ U →
    ∀ᶠ w in atTop, D.cone v P β U w ≤ D.cone v P β T w
  length {β : ℝ} {B T : Box} : 0 < β → T.band = B.band →
    ∀ᶠ w in atTop, (D.tape w).codim (D.tooth v P β B T w) =
      D.rank B * fraction a B.h β T.h
  compare {β γ : ℝ} {B T U : Box} :
    0 < β → 0 < γ → T.band = B.band → U.band = B.band →
    (∀ u, 0 ≤ u → u ≤ B.h → u ≤ T.h → (T.h-u)/β ≤ (U.h-u)/γ) →
    ∀ᶠ w in atTop, D.tooth v P γ B U w ≤ D.tooth v P β B T w
  escape {β γ : ℝ} {B T U : Box} :
    0 < β → 0 < γ → T.band = B.band → U.band = B.band →
    (∀ u, B.h ≤ u → u ≤ T.h → (T.h-u)/β ≤ (U.h-u)/γ) →
    ∀ᶠ w in atTop, D.fam.evalKer B w ⊓ D.cone v P γ U w ≤ D.cone v P β T w

/-- Complete input for a single column (except wall and grid rules). -/
structure Ordinary (Ps : GoodSet) (C : ℝ) (v : QRow ℕ) (a : ℝ) : Prop where
  rf : D.fam.IsRF Ps
  pos : 0 < a
  profile {P} : P ∈ E.labels → D.Profile v a P
  rad {P β} (T : Box) : P ∈ E.labels → 0 < β →
    ∀ᶠ w in atTop, ∀ p ∈ Ps, ∀ w', w ≤ w' →
      (W.η.arr (D.fam.tape.rad p w w')).map (D.cone v P β T w) ≤ D.cone v P β T w'
  prime {p} : p ∈ Ps → D.Prime v a p
  price (k : ℕ) {B : Box} {P d} :
    0 < B.h → P ∈ fieldLabels E k → 0 < d → d < a →
    ∀ᶠ β in atTop, ∀ᶠ w in atTop,
      D.Charge w (D.tooth v P β B (roof B β d) w) (unaryRate C k B w a (E.height P))

/-- Arrow compatibility, for the tape arrows of a morphism. -/
def Along (v : QRow ℕ) (D' : Deck W E) (f : ℝ → W.C.Arr) : Prop :=
  ∀ ⦃P β⦄ (T : Box), P ∈ E.labels → 0 < β →
    ∀ᶠ w in atTop, (W.η.arr (f w)).map (D.cone v P β T w) ≤ D'.cone v P β T w

/-- Local transverse to selected wall image (Wall(v,0,t), positive t). -/
def Clear (Ps : GoodSet) (v : QRow ℕ) (a t : ℝ) (f : ℝ → W.C.Arr) : Prop :=
  ∀ ⦃p⦄, p ∈ Ps → ∀ ⦃P β T⦄, P ∈ E.labels → 0 < β → t + T.h/β < a → ∀ z > 0,
  ∀ᶠ w in atTop, D.red p z v P β T w ⊔ ((W.place p).redArr z (f w)).im
    = ((W.place p).red z (D.fam.T w)).full

/-- Interaction on two axes, with spans a and b. -/
structure Paired (v v' : QRow ℕ) (a b : ℝ) : Prop where
  add {P Q β} {T U V : Box} {n : ℤ} :
    P ∈ E.labels → Q ∈ E.labels → 0 < β → T.band = V.band → U.band = V.band →
    V.h = T.h + U.h → n = 1 ∨ n = -1 →
    ∀ᶠ w in atTop, D.cone (v + n • v') (P + n • Q) β V w ≤
      D.cone v P β T w ⊔ D.cone v' Q β U w
  lower {P Q β} {B T U : Box} :
    P ∈ E.labels → Q ∈ E.labels → 0 < β → T.band = B.band → U.band = B.band →
    ∀ᶠ w in atTop,
      D.rank B * clip01 ((T.h-B.h)/(β*a)) * clip01 ((U.h-B.h)/(β*b)) ≤
      (D.tape w).codim (D.tooth v P β B T w ⊔ D.tooth v' Q β B U w)

open Budget

variable {I : Type}

/-- Grid term evaluated on outer approximants. -/
def gridTerm (v : I → QRow ℕ) (a : I → ℝ) (k : ℕ) (B : Box) (β w : ℝ) :
    Term I (grid E k) → W.G.Cut :=
  Term.evalK (D.fam.evalKer B w) (D.tape w).full
    (fun i P => D.tooth (v i) P β B (roof B β (pitch k (a i))) w)

/-- Grid budget existence. -/
def Grid (C : ℝ) (v : I → QRow ℕ) (a : I → ℝ) : Prop :=
  ∀ k, 0 < k → ∀ B : Box, 0 < B.h →
  ∀ᶠ β in atTop, ∀ᶠ w in atTop,
    let x := D.gridTerm v a k B β w
    ∃ b : Term I (grid E k) → ℝ,
      Law b ∧ (∀ t, W.qdeg (D.fam.T w) (x t) ≤ b t)
      ∧ b .top ≤ D.rank B * boxRate C k B w
      ∧ ∀ i, defect (fun t => b t - (D.tape w).codim (x t) * deal B w) i
          ≤ D.rank B * margin C k B (a i)

/-- Rules at one positive-definite width. -/
structure Basis (Ps : GoodSet) (C : ℝ) (s : Finset ℕ) (A : HMat ℕ) : Prop where
  ordinary {v} : Probe s v → D.Ordinary Ps C v (A.span s v)
  pair {i j} : A.Diagonal → i ∈ s → j ∈ s → i ≠ j →
    D.Paired (unitRow i) (unitRow j) (A.span s (unitRow i)) (A.span s (unitRow j))
  grid {I : Type} [Fintype I] (v : I → QRow ℕ) :
    (∀ i, Probe s (v i)) → D.Grid C v (fun i => A.span s (v i))

end Deck
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery
