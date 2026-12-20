module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Reached

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

/-- Gap profile against a cut (ranks of images modulo each term target). -/
structure GapProfile {L : Type*} [SemilatticeSup L] [OrderTop L]
    (rank : L → ℝ) where
  g : L → ℝ
  top : g ⊤ = 0
  sub_le (U V : L) : g U - g V ≤ rank (U ⊔ V) - rank U

def GapProfile.payoff {L : Type*} [SemilatticeSup L] [OrderTop L] [OrderBot L]
    {rank : L → ℝ} (g : GapProfile rank) {ι : Type*} [Fintype ι]
    (p : Pens ι L) (t : ℝ) : ℝ :=
  t * g.g ⊥ - ∑ i, p.w i * g.g (p.tgt i)

namespace Kit

class StarLaw (s : Kit) : Prop where
  rk_star {I I' : Type} [Fintype I] [Fintype I'] {P : Pins I} {P' : Pins I'}
      {Y : s.N.Ob} {ι : Type} [Fintype ι]
      {X' : HMat I'} (hx : P'.Legal X') {e : PinEmb P P'} {v : Ind I'} (hf : e.Fresh v.ask)
      (p : Pens ι (Term s P Y)) {t : ℝ} (hb : v.b = s.M X' v.col + t)
      {lo : ι → ℝ} (fit : Fits lo p.w v.h) (k : ℕ) :
    (s.star v k (p.map (·.lift e)) lo).rk X' =
      s.W (X'.select e.anc) (QMat.select e.anc * (X'.mat * v.col)) p t
  W_scale {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob} {ι : Type} [Fintype ι]
      {X} (hx : P.Legal X) (z) {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) {c : ℝ} (hc : 0 < c) :
    s.W X (c • z) (p.scale (c ^ 2)) (c ^ 2 * t) = c ^ 2 * s.W X z p t
  W_lift {I I' : Type} [Fintype I] [Fintype I'] {P : Pins I} {P' : Pins I'}
      {Y : s.N.Ob} {ι : Type} [Fintype ι]
      {X' : HMat I'} (hx : P'.Legal X') (z') {e : PinEmb P P'} (he : e.Free)
      {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    s.W X' z' (p.map (·.lift e)) t = s.W (X'.select e.anc) (QMat.select e.anc * z') p t
  W_amp {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob} {ι : Type} [Fintype ι]
      {X} (hx : P.Legal X) (z) {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) (Z : s.N.Ob) :
    s.W X z (p.map (·.amp Z)) t = s.W X z p t * Z.rk
  W_map {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob} {ι : Type} [Fintype ι]
      {X} (hx : P.Legal X) (z) {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t)
      {Z} {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (hiso : f.Iso) :
    s.W X z (p.map (·.map Z f)) t = s.W X z p t
  locallyLipschitzOn_W {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob} {ι : Type} [Fintype ι]
      {p : Pens ι (Term s P Y)} (hp : p.Nonneg) :
    LocallyLipschitzOn {v : HMat I × QCol I × ℝ | P.Legal v.1}
      (fun v => s.W v.1 v.2.1 p v.2.2)
  opt_W {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob} {ι : Type} [Fintype ι]
      {X} (hx : P.Legal X) (z) {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    ∃ (g : GapProfile (fun U : Term s P Y => U.rk X)) (d : ℝ), d ≤ 0 ∧
      s.W X z p t = d + g.payoff p t ∧
      ∀ {κ : Type} [Fintype κ] {q : Pens κ (Term s P Y)}, q.Nonneg →
        ∀ r : ℝ, d + g.payoff q r ≤ s.W X z q r
  W_nonneg {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob} {ι : Type} [Fintype ι]
      {X} (hx : P.Legal X) (z) {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    0 ≤ s.W X z p t
  le_W_top {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob} {ι : Type} [Fintype ι]
      {X} (hx : P.Legal X) (z) {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    t * Y.rk - ∑ i, p.w i * (Y.rk - (p.tgt i).rk X) ≤ s.W X z p t
  F_submod {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob}
      {X} (hx : P.Legal X) (z) (U V : Term s P Y) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (U ⊓ V).F X z t r + (U ⊔ V).F X z t r ≤ U.F X z t r + V.F X z t r
  F_le_of_BReached {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob}
      {X} (hx : P.Legal X) {z d} {U : Term s P Y} (hd : U.BReached X z d)
      {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    U.F X z t r ≤ -d
  /-- Stronger single-target bound allowing a comparison term that sees
  even the query anchors. -/
  F_le_star {I I' : Type} [Fintype I] [Fintype I'] {P : Pins I} {P' : Pins I'}
      {Y : s.N.Ob}
      {X' : HMat I'} (hx : P'.Legal X') {e : PinEmb P P'} {v : Ind I'} (hf : e.Fresh v.ask)
      (U : Term s P Y) (V : Term s P' Y)
      {τ t r : ℝ} (hb : v.b = s.M X' v.col + t) (h : t + r ≤ v.h)
      (hτ : 0 ≤ τ) (ht : τ ≤ t) (hr : τ ≤ r) (k : ℕ) :
    U.F (X'.select e.anc) (QMat.select e.anc * (X'.mat * v.col)) τ τ -
        τ * Term.rdist X' V (U.lift e) ≤
      t * V.rk X' - (s.star v k (.single (t + r) V) 0).rk X'

export StarLaw (rk_star W_scale W_lift W_amp W_map locallyLipschitzOn_W
  opt_W W_nonneg le_W_top F_le_star)

end Kit

namespace Term
export Kit.StarLaw (F_submod F_le_of_BReached)
end Term
end OAI.NumberTheory.BSD.RADCOM.C10
