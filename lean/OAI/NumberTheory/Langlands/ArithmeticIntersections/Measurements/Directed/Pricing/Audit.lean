module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.DeskBasic

/-!
# Audit certificates for player offers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I X : Type} {K L S T : Label I}

/-- Desk sites meet predicate. -/
def Desk.On (D : Desk X K) (W : X → Prop) := ∀ j, W (D.site j)

/-- Audit layout and query. S the old slack set. -/
structure Audit (X : Type) (S : Label I) where
  K : Label I
  query : S.Arr K
  desk : Desk X K

namespace Audit

structure Valid (t : Timer I) (W : X → Prop) (A : Audit X S) : Prop where
  modest : Modest t A.K
  onSites : A.desk.On W
  sep {i k u} (h : ∀ j, (A.desk.see j i).r k u) : k = u

lemma Valid.mono {t W V} {A : Audit X S} (h : A.Valid t W) (incl : ∀ x, W x → V x) :
    A.Valid t V :=
  ⟨h.modest,fun j => incl _ (h.onSites j),h.sep⟩

abbrev one : Audit X S :=
  ⟨.one,fun _ _ => (),.one⟩

lemma valid_one (t W) : Valid t W (one : Audit X S) :=
  ⟨(small_one t).modest,fun j => (nomatch j),fun _ => rfl⟩

abbrev leaf (x : X) : Audit X S :=
  ⟨S,fun _ => id,.leaf x ⊥⟩

lemma valid_leaf {t} {W : X → Prop} (m : Modest t S) {x} (wx : W x) :
    Valid t W (leaf x : Audit X S) :=
  ⟨m,fun _ => wx,fun h => h ()⟩

abbrev pair (A B : Audit X S) : Audit X S :=
  ⟨A.K ×ₗ B.K,fun i s => (A.query i s,B.query i s),
    (A.desk.pull fun _ => Prod.fst).pair (B.desk.pull fun _ => Prod.snd)⟩

lemma Valid.pair {t W} {A B : Audit X S} (a : A.Valid t W) (b : B.Valid t W) :
    (A.pair B).Valid t W := by
  refine ⟨a.modest.prod b.modest,?_,fun h =>
    Prod.ext (a.sep fun j => h (.inl j)) (b.sep fun j => h (.inr j))⟩
  rintro (j|j)
  · exact a.onSites j
  · exact b.onSites j

end Audit

variable {C : Ac.{0}} [Tensor C] {H : Type}

namespace Offer

/-- Contract expanded offer x against audit desk offer y along the audit label. -/
abbrev against (x : Offer C H (K ×ₗ L)) (y : Offer C H (T ×ₗ K)) :
    Offer C H (T ×ₗ L) :=
  ((x.pull (K := (T ×ₗ L) ×ₗ K) (fun _ l => (l.2,l.1.2))).pair
    (y.pull (fun _ l => (l.1.1,l.2)))).sum

lemma Legal.against {t k} {x : Offer C H (K ×ₗ L)} {y : Offer C H (T ×ₗ K)}
    (hx : x.Legal t k) (hy : y.Legal t k) :
    (x.against y).Legal t k :=
  ((hx.pull _).pair (hy.pull _)).sum

end Offer

namespace Player

variable [QLinear C] [Zero H] {w : World I C H}

/-- Slack can be explained by audits. Each offer can be expanded, replacing
its slack label by the query response label. That new label is like a small
leg: upon attaching agents reading their portion of it and summing it out,
the result is simulated by a genuine offer (with just the slack used in the
attached agents). -/
def Audited (P : Player w L) (W : H × ℝ → Prop) : Prop :=
  ∀ ⦃S⦄ (_ : Modest w.t S) (d : Offer C H (S ×ₗ L)), P.permits d →
    ∃ (A : Audit (H × ℝ) S) (x : Offer C H (A.K ×ₗ L)),
      A.Valid w.t W ∧
      x.Legal w.t w.k ∧
      d = x.pull (K := S ×ₗ L) (fun i l => (A.query i l.1,l.2)) ∧
      ∀ ⦃T⦄ (y : Offer C H (T ×ₗ A.K)), (A.desk.play w).permits y →
        ∃ z, P.permits z ∧ (x.against y).Twin w z

lemma Audited.mono {W V} {P : Player w L} (h : P.Audited W) (incl : ∀ x, W x → V x) :
    P.Audited V := by
  intro _ m d pd
  obtain ⟨_,_,a,u⟩ := h m d pd
  exact ⟨_,_,a.mono incl,u⟩

lemma audit_desk (A B : Audit (H × ℝ) S) :
    (A.pair B).desk.play w = (A.desk.play w).par (B.desk.play w) := by
  unfold par
  rw [Desk.play_pull,Desk.play_pull]

end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
