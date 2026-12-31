module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Slit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Choir
public import OAI.NumberTheory.Langlands.OC.Small
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PrimeMatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudgetScalable
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Absorbing a bounded literal basis score on a spectator wire

The score can be absorbed by a single change of standard.
So when testing robustness by all pure spectators we are also testing
against spectators with all literal bounded basis scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PlaceSupplement
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open OC Arith Folio Clips PF.Rail
open Classical

variable {s : Scale} {f : Oscillator.Frame s} {X : Space s}
  {p : ℕ} [Fact p.Prime]
  {R : Arith} {W : Set R.Place} [∀ v : W, v.val.Central]
  {v : W}

private theorem sum_bound {A B : v.val.L} {J : Type} (s : Finset J) {t}
    {d : J → Mor A B} (h : ∀ j, v.val.HasBound (d j) t) :
    v.val.HasBound (∑ j ∈ s, d j) t := by
  induction s using Finset.induction_on with
  | empty => simpa using v.val.hasBound_zero A B t
  | @insert j s e ih => rw [Finset.sum_insert e]; exact (h j).add ih

private theorem carry_eq {J : Type} [Fintype J] {A : J → v.val.L} (P Q : BiproData A) :
    (carry P Q).hom = ∑ j, P.proj j ≫ₐ Q.incl j := by
  conv => lhs; rw [← Mor.aid_seq (carry P Q).hom, ← P.total, Mor.sum_seq]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ ≫ₐ P.iso.hom ≫ₐ Q.iso.inv = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc (P.incl j), P.incl_iso_hom, Q.incl_iso_inv]

private theorem fee {J : Type} [Finite J] {A : J → v.val.L} (P Q : BiproData A)
    {s' : J → ℝ} {m ε : ℝ}
    (h : Lit v P (fun j => s' j / m))
    (d : IsoA Q.obj Q.obj)
    (a : ∀ j, v.val.HasBound (Q.incl j ≫ₐ d.hom) ((ε - s' j) / m))
    (b : ∀ j, v.val.HasBound (d.inv ≫ₐ Q.proj j) ((ε + s' j) / m)) :
    let e := (carry P Q).trans d
    v.val.HasBound e.hom (ε / m) ∧ v.val.HasBound e.inv (ε / m) := by
  let := Fintype.ofFinite J
  change v.val.HasBound ((carry P Q).hom ≫ₐ d.hom) _ ∧
    v.val.HasBound (d.inv ≫ₐ (carry Q P).hom) _
  rw [carry_eq, carry_eq, Mor.sum_seq, Mor.seq_sum]
  constructor <;> refine sum_bound _ fun j => ?_
  · rw [Mor.seq_assoc, show ε / m = s' j / m + (ε - s' j) / m by ring]
    exact (h.proj j).seq (a j)
  · rw [← Mor.seq_assoc, show ε / m = (ε + s' j) / m + -(s' j / m) by ring]
    exact (b j).seq (h.incl j)

variable [SlopeTensor R] {I : Incarnation s v.val.L (QpBar p)}

local notation "ok" => Literal.Budget.Matrix (localBudget f p)

private def diagonal (d : ∀ i, X.basis i → QpBar p) : Mat X X (QpBar p) :=
  fun i => Matrix.diagonal (d i)

private theorem ok_diag {d : ∀ i, X.basis i → QpBar p} {c : Literal.Scores X}
    (h : (localBudget f p).Realize c d) :
    ok (diagonal d) := by
  refine ⟨rfl, (localBudget f p).adm_mono
    ((localBudget f p).adm_union h.1 (localBudget f p).adm_bool)
    (.of_forall ?_)⟩
  rintro i _ ⟨a, b, rfl⟩
  simp only [diagonal, Matrix.diagonal_apply]
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Set.mem_insert ..)

private theorem small_seq {Y Z : Space s} {A : Mat X Y (QpBar p)} {B : Mat Y Z (QpBar p)}
    (h : ok A) (k : ok B) : (A.seq B).Small :=
  (Mat.small_admission p).seq ((localBudget_matrix_iff f).mp h) ((localBudget_matrix_iff f).mp k)

variable (hi : I.Law (localBudget f p).Matrix)
include hi

private theorem diag_inv
    {d d' : ∀ i, X.basis i → QpBar p}
    (hd : ok (diagonal d)) (hd' : ok (diagonal d'))
    (hh : ∀ᶠ i in s.U, ∀ a, d i a * d' i a = 1) :
    leafMap I (diagonal d') ≫ₐ leafMap I (diagonal d) = aid _ := by
  refine ((hi.seq (A := .leaf _) (B := .leaf _) (D := .leaf _) hd' hd).symm.trans
    ((hi.congr ?_ ?_).trans (hi.id _)))
  · exact (localBudget_matrix_iff f).mpr (small_seq hd' hd)
  · filter_upwards [hh] with i hi
    ext a b
    simp [Mat.seq_apply, diagonal, Mat.id, Mat.ofFn_apply,
      Matrix.diagonal_apply]
    rw [eq_comm (a := b)]
    split
    · subst b; exact hi a
    · rfl

variable (bound : ∀ (X Y : Space s) (M : Mat X Y (QpBar p)),
    M.Small → ∀ r : ℝ, M.AtMost r → v.val.HasBound (leafMap I M) r)

include bound

private theorem leaf_comp {Y Z : Space s} {A : Mat X Y (QpBar p)} {B : Mat Y Z (QpBar p)}
    (h : ok A) (k : ok B) (r : ℝ)
    (e : ∀ d > r, ∀ᶠ i in s.U, ∀ y x, (localBudget f p).le i ((A.seq B) i y x) d) :
    v.val.HasBound (leafMap I A ≫ₐ leafMap I B) (r / f.m) := by
  unfold leafMap
  rw [← hi.seq h k]
  refine bound _ _ _ (small_seq h k) _ ?_
  intro b hb
  filter_upwards [e _ ((div_lt_iff₀ (Nat.cast_pos.mpr f.m_pos)).mp hb), f.mul_k]
    with i hi hi' y x
  specialize hi y x
  change Grade _ _ at hi
  rwa [Grade, neg_mul, neg_neg, mul_assoc, ← Nat.cast_mul, hi'] at hi

/-- Absorb a literal port score. Take s₀ high for input positive scores or output negative
scores (in price units). Then d identifies the object with these lattice shifts to the old.
For any finite binning and corresponding actual lattice, use d via carrying to the
unshifted lattice; it and its inverse satisfy the bin error bound. -/
theorem absorb_score (s₀ : Literal.Scores X) :
    ∃ d : IsoA (I.atom X) (I.atom X),
      ∀ {J : Type} [Finite J] (b : Slit X J) (s' : J → ℝ) (ε : ℝ),
        (∀ᶠ i in s.U, ∀ a, |s₀.val i a - s' (b i a)| ≤ ε) →
      ∀ P : BiproData (fun j => I.atom (b.sub j)), Lit v P (fun j => s' j / f.m) →
        let e := (carry P (b.sheet hi)).trans d
        v.val.HasBound e.hom (ε / f.m) ∧ v.val.HasBound e.inv (ε / f.m) := by
  obtain ⟨d', hd', d, hd, hw⟩ := localBudget_scalable f p X s₀
  have k := ok_diag hd
  have k' := ok_diag hd'
  have hw' : ∀ᶠ i in s.U, ∀ a, d i a * d' i a = 1 :=
    hw.mono fun i hh a => (mul_comm ..).trans (hh a)
  refine ⟨⟨_, _, diag_inv hi k' k hw, diag_inv hi k k' hw'⟩, ?_⟩
  intro J _ b s' ε he P hP
  refine fee P (b.sheet hi) hP _ (fun j => ?_) (fun j => ?_)
  · refine leaf_comp hi bound (A := b.incl j) (bool_matrix _ (by rfl) (b.in_bool _ j)) k _ ?_
    intro r hr
    filter_upwards [hd.2 _ (sub_pos.mpr hr), he] with i hd he y x
    erw [Mat.seq_apply, diagonal, Matrix.diagonal_mul, Slit.incl, Mat.ofFn_apply]
    split
    · subst y
      rw [mul_one]
      apply (localBudget f p).le_mono (hd x.val)
      change -s₀.val i x.val + _ ≤ r
      specialize he x.val
      rw [abs_le, x.property] at he
      linarith only [he]
    · rw [mul_zero]
      exact (localBudget f p).le_zero ..
  · refine leaf_comp hi bound (B := b.proj j) k' (bool_matrix _ (by rfl) (b.out_bool _ j)) _ ?_
    intro r hr
    filter_upwards [hd'.2 _ (sub_pos.mpr hr), he] with i hd he y x
    erw [Mat.seq_apply, diagonal, Matrix.mul_diagonal, Slit.proj, Mat.transpose,
      Matrix.transpose_apply, Slit.incl, Mat.ofFn_apply]
    split
    · subst x
      rw [one_mul]
      apply (localBudget f p).le_mono (hd y.val)
      specialize he y.val
      rw [abs_le, y.property] at he
      linarith only [he]
    · rw [zero_mul]
      exact (localBudget f p).le_zero ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PlaceSupplement
