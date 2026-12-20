module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Cone
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Unary
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules

/-!
# Specialization laws per component for unary profiles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR C04.FA

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Chosen absolute value extending that of a place. -/
abbrev absOf {K : NF} (v : FinPlace K) : Abs (some v.1) :=
  (Emb.av (K := K) (r := some v.1) v.2).lift

namespace Page

variable [AngleAPI.{1,0}]

/-- Unary specialization laws on one page (at an unramified good prime). -/
structure Local (p : Page T E ι) (w : ℝ) (v : T.Place) (i : ι) : Prop where
  cross {I : Band} {B : Box} {n : ℤ} {P Q β z} :
    I.translate (n * logPrime v.1) = B.band →
    B.h * logPrime v.1 ≤ w →
    P ∈ E.rational T.K → Q ∈ E.rational T.K →
    E.gal ((absOf v).frob ^ (-n)) P = Q → 0 < β → 0 < z →
    (p.A w).red v z (p.cone w i univ P β (I.box (B.h - z / factor v.1 I B.band))) ≤
      (p.A w).red v z (p.cone w i univ Q β B)
  contact {B : Box} {P Q l z} :
    B.h * logPrime v.1 ≤ w →
    P ∈ E.rational T.K → Q ∈ E.rational T.K →
    0 < l → E.contact (absOf v) (P-Q) = l → 0 < z →
    (p.A w).red v z (p.cone w i univ P 1 (B.band.box (B.h - z / (B.nuLo*l)))) ≤
      (p.A w).red v z (p.cone w i univ Q 1 B)
  free {κ : Type} [Fintype κ] {P : κ → E.Point KB} {B : κ → Box} {I : Band} {β : ℝ} :
    (∀ j, P j ∈ E.rational T.K) →
    Pairwise (fun j k => Separate E v.1 (P j) (P k)) →
    (∀ j, (B j).band = I) → (∀ j, (B j).h * logPrime v.1 ≤ w) →
    0 < β → ∑ j, (B j).h / β ≤ p.span i →
    ∀ j z, Disjoint
      ((p.A w).red v z (p.cone w i univ (P j) β (B j)))
      ((p.A w).red v z (⨆ k, ⨆ (_ : k ≠ j), p.cone w i univ (P k) β (B k)))
  mixed {κ : Type} [Fintype κ] {P} {Q : κ → E.Point KB} {A B : Box} {β d : ℝ} :
    P ∈ E.rational T.K → (∀ j, Q j ∈ E.rational T.K) →
    Pairwise (fun j k => Separate E v.1 (Q j) (Q k)) →
    (∀ (σ : Gal(KB/ℚ)) j, Separate E v.1 (E.gal σ P) (Q j)) →
    A ≤ B → B.h * logPrime v.1 ≤ w →
    0 < β → 0 ≤ d → A.h / β + Fintype.card κ * d ≤ p.span i →
    ∀ z, Disjoint
      ((p.A w).red v z (p.cone w i univ P β A))
      ((p.A w).red v z (⨆ j, p.front w B univ i (fun _ => Q j) d))

end Page

class LocalAPI : Prop where
  laws [AngleAPI.{1,0}]
      {T : First} [T.Valid] {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
      {p : Page T E ι} (hp : p.Valid) (w : ℝ) (v : T.Place)
      (hg : E.PGood v.1) (hu : Unram T.K v.1) (i) : p.Local w v i

end OAI.NumberTheory.BSD.RADCOM.Jet
