module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.UnaryAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Rows
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Curve
variable (E : Curve)

/-- Jet prefix matrix using global rows at P over F, prescribed
to be well-adapted at good primes in S. -/
def jetMat (F : NF) (S : Finset Nat.Primes) (w : ℝ) (P : E.Point KB) (b : ℝ) :
    (Mold.unary w).Mat (.unary b) :=
  fun _ => cutRows _ (E.jetRows F P S _)

def jetCostC : ℝ := 2 * E.jetC + 1

theorem jetCostC_pos : 0 < E.jetCostC :=
  add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two E.jetC_nonneg) zero_lt_one

/-- For 0<b≤w. -/
def jetCost (w : ℝ) (P : E.Point KB) (b : ℝ) : ℝ :=
  w * E.height P + E.jetCostC * b * Real.log (2 * w / b)

end Curve

open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Literal unary packet laws on any system with coordinates. -/
class JetLaw : Prop where
  jetMat_global (E : Curve) (F : NF) (S : Finset Nat.Primes) (w b : ℝ)
    {P : E.Point KB} (hp : P ∈ E.rational F) : (E.jetMat F S w P b).Global ⊤
  jet_eq (W : Coh) [W.Coords] (E : Curve) (t : ℝ) {w b : ℝ}
    (hb : b ≤ w) (F : NF) (S : Finset Nat.Primes)
    {P : E.Point KB} (hp : P ∈ E.rational F) :
    W.jet E t w P b =
      (W.η.arr (W.unaryIn t w)).map (W.lit.map (E.jetMat F S w P b)).ker

  reg_jet (W : Coh) [W.Coords] (E : Curve) (t w : ℝ) (P : E.Point KB) (b : ℝ) :
    W.Reg (W.unary t w) (W.jet E t w P b)
  jet_antitone (W : Coh) [W.Coords] (E : Curve) (t w : ℝ) (P : E.Point KB) :
    Antitone (W.jet E t w P)
  jet_bot (W : Coh) [W.Coords] (E : Curve) (t : ℝ) (P : E.Point KB)
    {w b : ℝ} (hb : w ≤ b) :
    W.jet E t w P b = ⊥
  jet_full (W : Coh) [W.Coords] (E : Curve) (t w : ℝ) (P : E.Point KB)
    {b : ℝ} (hb : b ≤ 0) :
    W.jet E t w P b = (W.η.ob (W.unary t w)).full
  len_jet (W : Coh) [W.Coords] (E : Curve) (t w : ℝ) (P : E.Point KB) (b : ℝ) :
    len (W.jet E t w P b) = max (w - max b 0) 0

  negative_deg_jet (W : Coh) [W.Coords] (E : Curve) (t : ℝ) (P : E.Point KB)
    {w b : ℝ} (hb : 0 < b) (hw : b ≤ w) :
    -W.deg (W.unary t w) (W.jet E t w P b) ≤ b * E.jetCost w P b
  arrow_jet (W : Coh) [W.Coords] (E : Curve) (t : ℝ) (P : E.Point KB)
    {w b : ℝ} (hb : 0 < b) (hw : b ≤ w) :
    let c := E.jetCost w P b
    let Y := (W.place none).shift c (W.unary t b)
    W.Semi Y c ∧ ∃ f : W.C.Arr, (f :ₒ W.unary t w ⟶ Y) ∧
      (W.η.arr f).Epi ∧ (W.η.arr f).ker = W.jet E t w P b

  map_jet {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
    (E : Curve) (t w : ℝ) (P : E.Point KB) (b : ℝ) :
    F.g.cut (W.jet E t w P b) = V.jet E t w P b
  unaryTag_jet (W : Coh) [W.Coords] (E : Curve) (t t' w : ℝ) (P : E.Point KB) (b : ℝ) :
    (W.η.arr (W.unaryTag t t' w)).map (W.jet E t w P b) = W.jet E t' w P b

  len_meets_jet (W : Coh) [W.Coords] (E : Curve) (t w : ℝ)
    {ι : Type} [Fintype ι] {P : ι → E.Point KB}
    (hi : Function.Injective P) (b : ι → ℝ) :
    len (meets (W.η.ob (W.unary t w)).full (fun i => W.jet E t w (P i) (b i))) =
      max (w - ∑ i, max (b i) 0) 0
  charge_meets_spec_jet (W : Coh) [W.Coords] (E : Curve) (t w : ℝ)
    {p : Nat.Primes} (hp : E.Good p) {d : ℝ} (hd : 0 ≤ d)
    {ι : Type} [Fintype ι] {P : ι → E.Point KB}
    (hi : Function.Injective P) (hP : ∀ i, P i ∈ E.dyadic) (b : ι → ℝ) :
    let v := W.place p
    let A := W.unary t w
    W.charge (meets (v.red d A).full (fun i => v.spec d A (W.jet E t w (P i) (b i)))) =
      d * max (w - ∑ i, max (b i) 0) 0

  contact_jet (W : Coh) [W.Coords] (E : Curve) (t w : ℝ)
    {p : Nat.Primes} (hp : E.Good p) {F : NF} (s : Sector F p)
    {P Q : E.Point KB} (hP : P ∈ E.rational F) (hQ : Q ∈ E.rational F)
    (b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    let d := c * E.contact s.lift (P-Q)
    let v := W.place p
    let A := W.unary t w
    W.part s.zone (v.red d A) (v.spec d A (W.jet E t w Q (b+c))) ≤
      v.spec d A (W.jet E t w P b)

  interpolation_jet (W : Coh) [W.Coords] (E : Curve) (t w : ℝ)
    {p : Nat.Primes} (hp : E.Good p) {F : NF} (s : Sector F p)
    {Q : E.Point KB} {k : ℕ} {P : Fin k → E.Point KB}
    (hP : ∀ i, P i ∈ E.rational F) (hQ : Q ∈ E.rational F)
    {l : ℝ} (hl : 0 < l)
    (hc : ∀ i j, i ≠ j → E.contact s.lift (P i - P j) = l)
    (hc' : ∀ i, E.contact s.lift (Q - P i) = l)
    {z d e : ℝ} (hz : 0 < z) (hzd : z < d) (hd : d < k * e) :
    let v := W.place p
    let A := W.unary t w
    let X := v.red (d*l) A
    ∀ {U}, U ≤ X.full →
      (∀ i, U ≤ v.spec (d*l) A (W.jet E t w (P i) e)) →
      W.part s.zone X U ≤
        v.power ((d-z)*l) X ⊔ v.spec (d*l) A (W.jet E t w Q z)

namespace Coh

export JetLaw (jet_eq reg_jet jet_antitone jet_bot jet_full len_jet
  negative_deg_jet arrow_jet unaryTag_jet len_meets_jet charge_meets_spec_jet
  contact_jet interpolation_jet)

namespace Map
export JetLaw (map_jet)
end Map
end Coh

namespace Curve
export JetLaw (jetMat_global)
end Curve

end OAI.NumberTheory.BSD.RADCOM
