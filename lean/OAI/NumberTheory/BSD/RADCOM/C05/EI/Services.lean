module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy
universe u

variable {B : Blocks} {v : Dims B}

namespace Deg
variable {L : Type*} [RankLat L] (d : Deg L (Form v)) (e : Euler v)

/-- Probe optimizer bound with integral probes, in a single block of κ = 1.
Charges on indicators are themselves balanced (rank-one coefficient matrix),
with integral offset `r`. -/
def IntegralBound (i : B) : Prop :=
  ∀ (x : v i → ℤ) {J : Type} [Fintype J] {A : J → L}, (∀ j, d.Reg (A j)) →
    ∀ {a : J → ℝ}, (∀ j, 0 ≤ a j) →
    let X := Form.sq v i (fun k => x k)
    ∃ P, d.Adm P ∧ ((d.test X).charges (fun j => indic (A j)) a).IsOpt P ∧
      ∀ (y : v i → ℤ) (r : J → ℤ),
        let Y := Form.sq v i (fun k => y k)
        e X Y +
          (∑ j, a j * (Form.sq v i (fun k => ((y k + r j * x k : ℤ) : ℝ))).dot (d.deg (A j))) +
          (∑ j, ∑ k, a j * a k * ((r j : ℝ) - r k)^2 * len (A j ⊓ A k)) / 2 ≤
        Y.dot (d.fd P) + ∑ j, a j * (r j : ℝ)^2 * pair (indic (A j)) P

def ThresholdBound : Prop :=
  ∀ (p : Probe v) {ε : ℝ}, 0 < ε →
    let X := p.sq + ε • 1
    ∀ {x₀}, d.FinReg x₀ → ∀ δ : ℝ, 0 < δ →
      ∃ x : F L, ∃ M : Form v, dist x x₀ < δ ∧ dist M (d.fd x₀) < δ ∧
        let P := ((d.test X).charge x 1).opt
        ∀ q : Probe v, ∃ T : Set ℝ, Dense T ∧
          ∀ c : FChain L, (∀ i, c.hi i = ⊤ ∨ ∃ t ∈ T, c.hi i = cut P t) →
            q.sq.dot M + e X q.sq +
              p.k q * (∑ i, c.mass i * ((p.xy q).dot (d.means c i))^2) ≤
            q.sq.dot (d.fd P)

/-- Probe criterion restricted to indicator charges. -/
def IndicatorBound : Prop :=
  ∀ {ι : Type} [Fintype ι] {A : ι → L}, (∀ i, d.Reg (A i)) →
    let f := fun i => indic (A i)
    ∀ (p q : Probe v) {a b z : ι → ℝ}, Coeff a b z →
      ∃ u : F L, d.Adm u ∧ (d.side f (p.sq, a)).IsOpt u ∧
        d.adjust e f (p.sq, a) (q.sq, b) (p.xy q, z) (p.k q) ≤
          (d.side f (q.sq, b)).fd u

end Deg

/-- Sufficient criteria for EI. -/
class Energy.AdvancedEI : Prop where
  threshold {B : Blocks} {v : Dims B} {L : Type u} [RankLat L]
    {d : Deg L (Form v)} {e : Euler v} :
    d.ESystem → e.IsSymm → d.ThresholdBound e → d.EIGood e
  indicator {B : Blocks} {v : Dims B} {L : Type u} [RankLat L]
    {d : Deg L (Form v)} {e : Euler v} :
    d.ESystem → e.IsSymm → d.IndicatorBound e → d.EIGood e
  integral {B : Blocks} [Subsingleton B] {v : Dims B} {L : Type u} [RankLat L]
    {d : Deg L (Form v)} {e : Euler v} {i : B} :
    d.ESystem → e.IsSymm → B.κ i = 1 → d.IntegralBound e i → d.EIGood e

namespace Deg

section Single
variable {L : Type*} [RankLat L] (d : Deg L (Form v))

/-- Euler increment for adding rank times h. In particular if
`h = -d.avg` the new Euler form subtracts `Q` of the average times
total rank. -/
def shiftIncrement (h : Form v) : Euler v :=
  total L • ((d.avg + h).Q (d.avg + h) - d.avg.Q d.avg)

/-- Optimizer bound with bonus b, on a list of charges indexed in Type. -/
def HasBonus (e b : Euler v) : Prop :=
  ∀ {ι : Type} [Fintype ι] {f : ι → F L}, (∀ i, d.Adm (f i)) →
    ∀ {a : ι → ℝ}, 0 ≤ a →
      ∀ {X Y : Form v}, 0 ≤ X → 0 ≤ Y →
        e X Y + b X Y + ∑ i, a i * Y.dot (d.fd (f i)) ≤
          Y.dot (d.fd (d.side f (X, a)).opt)

end Single

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
variable (w : ι → {r : ℝ // 0 < r}) (d : ∀ i, Deg (L i) (Form v))

/-- Euler form after central shift in a product of degrees. -/
def shiftEuler (e : Euler v) (h : ι → Form v) : Euler v :=
  e + ∑ i, (w i).1 • (d i).shiftIncrement (h i)

/-- The bonus from central pieces in a product of degrees. -/
def bonusEuler : Euler v :=
  ∑ i, (w i).1 • total (L i) • (d i).avg.bonus (d i).avg

end Deg

/-- EI rules using graded products. Here product index in Type. -/
class Energy.GradedEI : Prop where
  /-- The inequality itself survives grading, even before checking
  finiteness/growth on the new lattice. Combined with finiteness at
  one PD test this will give EI there. -/
  grade {B : Blocks} {v : Dims B} {L : Type u} [RankLat L]
    {d : Deg L (Form v)} {e : Euler v} {c : FChain L} :
    d.EBase → d.Ineq e → d.ChainReg c → (d.grade c).Ineq e
  /-- Central shift in a product, preserving EI even without
  closedness; requires `EI` including growth before shifting. -/
  shift {B : Blocks} {v : Dims B}
    {ι : Type} [Fintype ι] {L : ι → Type u} [∀ i, RankLat (L i)]
    {w : ι → {r : ℝ // 0 < r}} {d : ∀ i, Deg (L i) (Form v)} {e : Euler v} :
    (∀ i, (d i).EBase) → (Deg.wprod w d).EI e →
    ∀ h : ι → Form v,
      (Deg.wprod w (fun i => (d i).charge (indic ⊤) (h i))).EI (Deg.shiftEuler w d e h)
  /-- Bonus bound on arbitrary products. -/
  bonus {B : Blocks} {v : Dims B}
    {ι : Type} [Fintype ι] {L : ι → Type u} [∀ i, RankLat (L i)]
    {w : ι → {r : ℝ // 0 < r}} {d : ∀ i, Deg (L i) (Form v)} {e : Euler v} :
    (∀ i, (d i).EBase) → (Deg.wprod w d).EIGood e →
    (Deg.wprod w d).HasBonus e (Deg.bonusEuler w d)
  /-- Weighted product of EI systems. -/
  wprod {B : Blocks} {v : Dims B}
    {ι : Type} [Fintype ι] {L : ι → Type u} [∀ i, RankLat (L i)]
    (w : ι → {r : ℝ // 0 < r}) {d : ∀ i, Deg (L i) (Form v)} {e : ι → Euler v} :
    (∀ i, (d i).EI (e i)) →
    (Deg.wprod w d).EI (∑ i, (w i).1 • e i)

end OAI.NumberTheory.BSD.RADCOM
