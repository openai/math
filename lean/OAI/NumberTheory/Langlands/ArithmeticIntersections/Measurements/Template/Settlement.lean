module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Round
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Round.Board
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PrimeMatch
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.OC.MatBasic
import OAI.NumberTheory.Langlands.OC.SmallBasic
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-!
# Settlement by recovery

Proves the settlement criterion, by applying the linear extractors
to the recovery equation and realizing the resulting identity in
the category.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

namespace Round

variable (t : Tuned I R) {a : Round I R} {P : ℝ}

abbrev Before (a : Round I R) :=
  a.L → a.sign.Val → Mat a.enter.wire.space a.exit.wire.space (QpBar p)

/-- Matrices before final post-composition (center and rotors). -/
def center (a : Round I R) : a.Before :=
  fun l j => (a.stock j.2).tensor ((Mat.id (wheel s)).tensor (a.seed l j.1))

def Rotor.before (e : a.Rotor) : a.Before :=
  fun l j => (e.tiles l j).seq ((e.offer.stock j.2).tensor (.id a.tail.wire.space))

lemma Rotor.before_entry (e : a.Rotor) (l) (j : a.sign.Val) (i y x h k t' s' v u) :
    e.before l j i (y, h, t', v) (x, k, s', u) =
      a.cap.get l j.1.1 i t' s' (e.spun j.1.2 j.2 i y x h k v u) := by
  classical
  rw [before, Mat.seq_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Mat.tensor_apply, Mat.id_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    spun, map_sum, map_smul, smul_eq_mul]
  rfl

lemma after_extraction {J : Type} [Fintype J] {e : J → a.Rotor} (h : Recovers e)
    (l) (j : a.sign.Val) :
    ∀ᶠ i in s.U, a.center l j i = (∑ b, (e b).before l j) i := by
  filter_upwards [h] with i eq
  rw [Finset.sum_apply]
  refine Matrix.ext ?_
  rintro ⟨y, k', t', v⟩ ⟨x, k, s', u⟩
  rw [Matrix.sum_apply]
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun b _ => ((e b).before_entry
    l j i y x k' k t' s' v u).symm))
  rw [← map_sum, ← eq, map_smul, smul_eq_mul, mul_assoc]
  rfl

include t in
lemma realize_sum {A B : Wire s} {J : Type} [Fintype J]
    {X : Mat A.space B.space (QpBar p)} (h : X.Small)
    {M : J → Mat A.space B.space (QpBar p)} (k : ∀ j, (M j).Small)
    (eq : ∀ᶠ i in s.U, X i = (∑ j, M j) i) :
    I.map A B X = ∑ j, I.map A B (M j) := by
  rw [t.inc.congr h eq]
  suffices ∀ v : Finset J, (∑ j ∈ v, M j).Small ∧
      I.map A B (∑ j ∈ v, M j) = ∑ j ∈ v, I.map A B (M j) from (this _).2
  have adm := Mat.small_admission (s := s) p
  classical
  intro v
  induction v using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have z := adm.zero h.grade
    refine ⟨z, add_left_cancel (a := I.map A B 0) ?_⟩
    rw [← t.inc.add z z, add_zero, add_zero]
  | @insert i v hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨adm.add (k i) ih.1, by rw [t.inc.add (k i) ih.1, ih.2]⟩

variable [Helpers]

lemma valid_small {A B : Slots s} {L : Type} {T : Tag N}
    {X : L → T.Val → Mat A.wire.space B.wire.space (QpBar p)}
    (h : Literal.Valid (localBudget f p) (.ofSlots A) (.ofSlots B) T X) (l j) :
    (X l j).Small := by
  have g := h.grade
  rw [Bundle.grade_ofSlots, Bundle.grade_ofSlots] at g
  exact (localBudget_matrix_iff f).mp ⟨g, (Helpers.allowed (h.runs _ _)).adm⟩

def finish (a : Round I R) (l) (X : Mat a.enter.wire.space a.exit.wire.space (QpBar p)) :=
  I.map a.enter.wire a.exit.wire X ≫ₐ (a.post l ⊗ₐ aid (I.obj a.tail.wire))

include t

lemma Valid.center (h : a.Valid) (l j) (match_ : a.ctrl l = (j : a.sign.Val).2) :
    (a.center l j).Small ∧ a.start l j = a.finish l (a.center l j) := by
  have seed := valid_small (X := a.seed) h.played l j.1
  have adm := Mat.small_admission (s := s) p
  have mid := adm.tensor (adm.id (wheel s)) seed
  refine ⟨adm.tensor (h.small _) mid, ?_⟩
  classical
  rw [Round.start, spot_def, ite_eq_left match_, run, match_]
  -- Rewrite RHS as tensor product of mapped matrices.
  rw [finish, Round.center, t.inc.tensor (A := a.Y.wire) (B := a.Y.wire)
      (A' := a.pre.wire) (B' := a.tail.wire) (h.small _) mid,
    t.inc.tensor (A := (reg s).wire) (B := (reg s).wire) (A' := a.input.wire)
      (B' := a.output.wire) (adm.id (wheel s)) seed,
    t.inc.id, tMap_seq_tMap, Mor.seq_aid]

lemma Rotor.Within.before {e : a.Rotor} (k : e.Within P)
    (l j) (match_ : a.ctrl l = (j : a.sign.Val).2) :
    (e.before l j).Small ∧ e.endgame l j = a.finish l (e.before l j) := by
  have seed := valid_small (X := e.tiles) (k.tiles t).1 l j
  have adm := Mat.small_admission (s := s) p
  have pad := adm.id a.tail.wire.space
  have mid := adm.tensor (k.valid.small j.2) pad
  refine ⟨adm.seq seed mid, ?_⟩
  classical
  rw [Rotor.endgame, spot_def, ite_eq_left match_, run, match_, finish, Rotor.before,
    t.inc.seq (B := a.exit.wire) seed mid,
    t.inc.tensor (A := a.Y.wire) (B := a.Y.wire) (A' := a.tail.wire) (B' := a.tail.wire)
      (k.valid.small _) pad, t.inc.id, Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid]

lemma after_post {J : Type} [Fintype J] {e : J → a.Rotor} (h : a.Valid)
    (k : ∀ b, (e b).Within P) (hr : Recovers e) (l j) :
    a.start l j = ∑ b, (e b).endgame l j := by
  classical
  by_cases m : a.ctrl l = j.2
  · obtain ⟨hs, eq⟩ := h.center t l j m
    simp_rw [eq, fun b => ((k b).before t l j m).2, finish]
    rw [realize_sum t hs (fun b => ((k b).before t l j m).1) (after_extraction hr _ _),
      Mor.sum_seq]
  · simp only [start, Rotor.endgame, spot_def, m, ↓reduceIte, Finset.sum_const_zero]

end Round
open Round

public theorem settlement [Helpers] : Settlement where
  bound {p} _ {s C} _ {good N q I f r R a w J} _ {e P} t h cov k recovers := by
    obtain ⟨play, eq⟩ := h.start t
    have z (A : Slots s) (ht : ∀ i, A.time i = 0) : (A.ports I.atom).On w := by
      intro i
      change (0, A.time i) ∈ w
      rw [ht]
      exact cov.zero
    have regOn := z (reg s) (fun _ => rfl)
    have gOn := z a.g.slots h.legal.time
    rw [← eq]
    exact bill_sum q a.cash play (fun b => ((k b).endgame t h).1)
      (after_post t h k recovers)
      (ports_pair (z a.Y h.now) (ports_pair regOn (ports_pair cov.input gOn)))
      (ports_pair cov.target (ports_pair regOn (ports_pair cov.output gOn)))
      ((cov.tag.prod (Tensor.Format.on_single cov.zero)).prod (Tensor.Format.on_single cov.zero))
      cov.cashIn cov.cashOut cov.cashTag (fun b => ((k b).endgame t h).2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
