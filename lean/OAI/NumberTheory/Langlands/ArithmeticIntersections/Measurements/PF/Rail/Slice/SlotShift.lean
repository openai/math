module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Grey
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Boost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Stencil

/-!
# Shifted lattice interpretation of W literal readings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open OC _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Clips
open scoped Ac NNReal Classical

variable {s : Scale} {C : Ac.{0}} [Tensor C]
variable {F : Type} [CommRing F] {p : Literal.Budget s F} {I : Incarnation s C F}
open Literal (Reader Scores Pattern Entries Valid arrayTag cutout sticker)

structure Slice (s : Scale) extends Slots s where
  scores : ∀ i, Scores (wire.lab i)

namespace Slice

variable (A B : Slice s)

abbrev plain := Literal.Bundle.ofSlots A.toSlots
abbrev scored := A.plain.rescore A.scores

variable (x : Pattern A.scored) (y : Pattern B.scored)

abbrev leaves : Leaves A.wire where
  tag i := (x i).Color
  finite i := (x i).finite
  slit i := (x i).color

abbrev fee : (A.leaves x).bank.Weights := fun i => (x i).fee

lemma score_fee {N : Type} (j) :
    (A.leaves x).bank.score (A.fee x) j = (x.tag N).score j :=
  (finsum_eq_sum_of_fintype (α := A.wire.pos) _).symm

lemma score_neg {N : Type} (j) :
    -(A.leaves x).bank.score (-A.fee x) j = (x.tag N).score j := by
  rw [← score_fee A]
  simp [Bank.score]

variable {N L : Type} {T : Literal.Tag N}
variable {f : Entries F L A.scored B.scored T}

lemma bleach (hf : Valid p A.scored B.scored T f) : Valid p A.plain B.plain T f :=
  ⟨hf.grade, fun l t => (hf.runs l t).rescore _ _⟩

lemma matrix (hf : Valid p A.scored B.scored T f) (l t) :
    p.Matrix (X := A.wire.space) (Y := B.wire.space) (f l t) := by
  have h := ((A.bleach B hf).runs l t).allowed

  exact ⟨by simpa only [plain, Literal.Bundle.grade_ofSlots] using h.grade, h.adm⟩

abbrev incarnate (I : Incarnation s C F) (T : Literal.Tag N)
    (f : Entries F L A.scored B.scored T) :=
  fun l t => I.map A.wire B.wire (f l t)

lemma stamp (h : I.Law p.Matrix) (hf : Valid p A.scored B.scored T f) (l j t k) :
    cutout I (A := A.toSlots) (B := B.toSlots) (c := A.scores) (d := B.scores) x y T f l ((j,t),k)
     = Clips.stamp ((A.leaves x).piles h).base ((B.leaves y).piles h).base
       (A.incarnate B I T f l) (j,t,k) := by
  refine Eq.trans ?_ ((A.leaves x).layer_project (B.leaves y) h j k (A.matrix B hf l t))
  apply congrArg (I.map A.wire B.wire)
  apply Mat.ext; intro n b a
  unfold sticker
  erw [eq_comm (a := j), eq_comm (a := k)]
  erw [Leaves.layer, Matrix.of_apply]
  split
  · next h => erw [ite_eq_left h]
  · next h => erw [ite_eq_right h]

variable {g : C → Prop} {q : Scene C (RayStar N) g} {r : Reader s F N q.data}
variable (hk : Literal.Compatible q.toPrice g p I)
  (hc : q.toPrice.Colorless g) (hr : Literal.Bridge q p I r)

abbrev piles := (A.leaves x).piles hk.incarnation

include hr in
lemma plain_legal (hf : Valid p A.scored B.scored T f) :
    Legal g ((A.piles x hk).ports A.time) ((B.piles y hk).ports B.time) T.fmt T.score
      (A.incarnate B I T f) :=
  legal_recolor (hr.legal _ _ (A.bleach B hf)) _ _

variable [Finite L]

include hr hc in
/-- Probe comparison for any shifted sums. For literal use of shifted
lattices, see also `Lamps`. -/
theorem price_shift (hf : Valid p A.scored B.scored T f)
    {ε : ℝ} (hx : x.Fine ε) (hy : y.Fine ε)
    {P : Piles (A.leaves x).bank ((A.leaves x).cells I)}
    {Q : Piles (B.leaves y).bank ((B.leaves y).cells I)}
    (hp : P.Fitting q.toPrice g (A.fee x)) (hq : Q.Fitting q.toPrice g (-B.fee y)) :
    let read := r.read A.scored B.scored T f
    let f' := fun l => switch (A.piles x hk) (B.piles y hk) P Q (A.incarnate B I T f l)
    let tk := q.token (P.ports A.time) (Q.ports B.time) T.fmt T.score f'
    let δ := (Nat.card A.wire.pos + (Nat.card B.wire.pos : ℝ)) * ε
    Legal g (P.ports A.time) (Q.ports B.time) T.fmt T.score f' ∧
      tk ≤ read.shift δ ∧ read ≤ tk.shift δ := by
  obtain ⟨a,e⟩ := boosted_token q _ _ _ _ ((A.leaves x).fitting hc hk)
    ((B.leaves y).fitting hc hk) hp hq
    (A.plain_legal B x y hk hr hf)
  obtain ⟨b,d⟩ := hr.cutout A.toSlots B.toSlots A.scores B.scores hf x y hx hy
  intro read f' tk δ
  have t : tk = q.token (A.ports I.atom) (B.ports I.atom)
      (arrayTag x y T).fmt (arrayTag x y T).score
      (cutout I (A := A.toSlots) (B := B.toSlots) (c := A.scores) (d := B.scores) x y T f) := by
    rw [recolor q hc b 1 1]
    refine e.symm.trans (q.token_reindex (legal_recolor b 1 1) (Equiv.prodAssoc ..) ?_ ?_ ?_)
    · intros; exact and_assoc.symm
    · rintro ⟨⟨j,t⟩,k⟩
      change (A.leaves x).bank.score _ j + (T.score t + -(B.leaves y).bank.score _ k) =
        (x.tag N).score j + T.score t + (y.tag N).score k
      rw [A.score_fee (N := N), B.score_neg (N := N), add_assoc]
    · rintro l ⟨⟨j,t⟩,k⟩; exact (A.stamp B x y hk.incarnation hf l j t k).symm
  rw [t]
  exact ⟨a,d⟩

end Slice
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
