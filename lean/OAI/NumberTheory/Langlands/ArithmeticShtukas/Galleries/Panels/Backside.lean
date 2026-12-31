module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Verso
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Panels.Band
import OAI.NumberTheory.Langlands.OpExact

/-!
# Reading backwards: band category opposite

On the opposite side, too, this is literally the Serre quotient
recipe (componentwise opposite window-wire-subquotients, divided by
vanishing length).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Panels

open scoped Ac

lemma subq_op {A : Ac} [Abel A] (X Y : A) :
    Subq X.op Y.op ↔ Subq X Y := by
  constructor
  · rintro ⟨_,m,e,a,b⟩
    exact subq_iff.mpr ⟨(Sq.epi _ (m.epic_unop.mpr a)).seq (.mono _ (e.monic_unop.mpr b))⟩
  · rintro ⟨_,m,e,a,b⟩
    exact subq_iff.mpr ⟨(Sq.epi _ (m.epic_op.mpr a)).seq (.mono _ (e.monic_op.mpr b))⟩

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  {P : ULPlan U C} {N : Ac.{0}} (p : Panels P N)

/-- Opposite object prescription for `p.band.Seq.op`. -/
theorem band_ok_op (x : ∀ i, C i) :
    p.band.ok x ↔ ∃ X : N, ∀ i, Subq (p.glass i X).op (x i).op := by
  simp_rw [subq_op]
  rfl

variable [Serre.Available.{0}]

/-- Witness that `p.band.cat.op` exhibits the quotient of
`p.band.Seq.op` by the sequences of lengths tending to zero.
Definitions: `(verso p.band.negligible).null` is
`p.band.negligible.null`, i.e., limit length zero;
`p.backside.cat` is `p.band.cat.op` (including the Abel model);
functor `p.band.q.op`. -/
abbrev backside : (verso p.band.negligible).Quo := versoQuo p.band.quo

theorem op_push :
    p.push.op.Exact ∧ p.push.op.Full ∧ p.push.op.Faithful ∧
      ∀ x, (∃ y, Nonempty (IsoA (p.push.op y) x)) ↔
        ∃ X, Subq (p.glassObj X).op x := by
  have t := p.transparent
  refine ⟨p.push.exact_op.mpr t.exact, p.push.full_op.mpr t.full,
    p.push.faithful_op.mpr t.faithful, fun x => ?_⟩
  constructor
  · rintro ⟨y, ⟨e⟩⟩
    obtain ⟨X,s⟩ := (t.image x.unop).mp ⟨y.unop, ⟨e.unop.symm⟩⟩
    exact ⟨X, (subq_op _ x.unop).mpr s⟩
  · rintro ⟨X,s⟩
    obtain ⟨y, ⟨e⟩⟩ := (t.image x.unop).mpr ⟨X, (subq_op _ x.unop).mp s⟩
    exact ⟨_, ⟨e.op.symm⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Panels
