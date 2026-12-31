module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Lamps

/-!
# K pricing of states: averages at scale settings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter _root_.NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

open PF PF.Charts PF.Wide _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith _root_.MeasureTheory Horiz
open scoped Ac PrimeCentral

variable [VerticalSystem] {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {N : Type} [Nontrivial N] {X : Roster B N}
  {S : Station X} {M : PF.Market S.samples} [M.Law]
  {a : Apt N} {t : Nonempty (Fin 3 ↪ N)} {F : Set GField}
  {C L : Type} [Finite L] (p : Nat.Primes)

private abbrev Checks (x : Pad (venue S M a t F) L) :=
  Net (X := X) (p := p) (L := L) (x.pack p)


private lemma checks_record (b : Book N) (c : Code L) :
    Checks p (record (V := venue S M a t F) b c) :=
  (regular_score S b c.read 0).net


set_option backward.isDefEq.respectTransparency.types false in
private lemma checks_bot : Checks p (⊥ : Pad (venue S M a t F) L) := by
  simpa using checks_record (S := S) (M := M) (a := a) (t := t) (F := F)
    p 0 (⊥ : Code L)

private lemma checks_sup {x y : Pad (venue S M a t F) L}
    (h : Checks p x) (k : Checks p y) : Checks p (x ⊔ y) :=
  h.mul k

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  [SaveAPI] [TestNet]

private lemma checks_raw (r : Ordinary.Tent (venue S M a t F) L) (z) :
    Checks p (r.raw z) := by
  have hd : IsDepth (fun v => z⁺ * r.band.tent r.pole v) :=
    .of_continuous (by fun_prop)
  let g i := Reading.arith (r.P.emb S.samples p i) 1 r.value
  show Net (fun i => (((S.samples.loc p i).test r.ap 0 (g i) _).pull r.anchor).val)
  refine net_of_local fun i => ?_
  have hv : (g i).Valid := Reading.valid_branch ..
  refine ⟨_, (TestNet.test S r.ap 0 hv hd).pull r.anchor, ?_⟩
  filter_upwards [palette_constant S p r.P i] with j hj
  simp only [g,hj]
  rfl


private lemma checks_board (q : Quiver (venue S M a t F) C L) (σ) :
    Checks p (q.board σ) := by
  induction q using Multiset.induction with
  | empty => exact checks_bot p
  | cons r _ ih =>
    rw [Quiver.board_cons,Rod.board]
    refine checks_sup p (checks_sup p (checks_record p _ _) ?_) ih
    induction r.flags with
    | nil => exact checks_bot p
    | cons s _ ih =>
      rw [← Multiset.cons_coe, Multiset.map_cons, Multiset.sup_cons]
      exact checks_sup p ((checks_raw p _ _).vert _) ih

theorem Quiver.Separates.average [Nonempty L] {q : Quiver (venue S M a t F) C L}
    (h : q.Separates) (σ) :
    (q.board σ).Nice ∧
    Integrable ((q.board σ).heat p) (X.world p).law ∧
    (q.board σ).avg p = ∫ i, (q.board σ).heat p i ∂(X.world p).law := by
  have n := h.nice σ
  have m : Measurable (α := X.world p) ((q.board σ).heat p) :=
    (checks_board p q σ).lsc.measurable.ereal_toReal
  refine ⟨n, ?_, X.extendsLaw p _ (n.bounded p) m.aemeasurable⟩
  obtain ⟨c,_,b⟩ := (n.bounded p).exists_pos_norm_le
  exact (integrable_const (μ := (X.world p).law) c).mono' m.aestronglyMeasurable (.of_forall b)



end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
