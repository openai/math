module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Power
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Octave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitCutData.BasicProfile

/-!
# Copying by radix coding

Single integer coordinate, side `p^m * B`; given destination
already has residues mod `p^m`, the gap is bounded by `rate p B` times
the full-depth-loss integral on one octave (`W:radix`).
An independent-replica purchase per manuscript; here for simplicity
charge the `m` digit overhead too before passing to rates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open Filter MeasureTheory Reading
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type}
variable {w : Window p N} {L : Type} [Finite L] [Nonempty L] {s : w.State L} {x : L → X}
variable {a : Apt N} {t : ℝ} {v : Plane}
local notation "R" => AinfC p

def packed (n B : ℕ) (y : X → ℤ) (x : Fin n → X) := pack B (y ∘ x)

variable [Nontrivial N] [VerticalSystem]
variable [TestAPI] [DigitLaws]

lemma packed_depth (hx : w.Held s (0,t) x) (a n B) (y : X → ℤ) {q} (hq : q ≠ 0) :
    (w.spectrum s).full a t x y q ≤
    (w.spectrum (replica n s)).full a t (times n x) (packed n B y) q := by
  let S := w.spectrum (replica n s)
  let z := times n x
  have hz := replica_held hx n
  let y' (j : X) : R := y j
  let proj (i : Fin n) (z : Fin n → X) := z i
  unfold Spectrum.full
  apply iInf_mono
  intro k
  have each (i : Fin n) :
      (w.spectrum s).profile a t x (digit k y') q ≤
      S.digitProfile a k (S.evalDigit t z (y' ∘ proj i)) q := by
    rw [← S.evalDigit_comp hz, ← S.profile_digit]
    exact w.profile_le hx _ (replica_proj s i) _ (valid_digit ..) hq
  have eq : (fun i => (packed n B y i : R)) =
      ∑ i, ((B : R)^i.val) • (y' ∘ proj i) := by
    funext; simp [packed, pack, Finset.sum_apply,y',proj]
  rw [S.profile_digit, eq, map_sum]
  refine (S.cutData t a).le_digitProfile_sum _ fun i _ => ?_
  rw [map_smul]
  exact (each i).trans ((S.cutData t a).digitProfile_smul ..)

def Boxed (M : ℕ) (y : X → ℤ) := ∃ c : ℤ, ∀ i, y i ∈ Set.Ico c (c + M)

omit [Finite X] [VerticalSystem] [TestAPI] [DigitLaws] in
lemma Boxed.abs {M} {y : X → ℤ} (hy : Boxed M y) (i j) :
    |y i - y j| < M := by
  obtain ⟨c,h⟩ := hy
  obtain ⟨_,_⟩ := h i
  obtain ⟨_,_⟩ := h j
  rw [abs_lt]; omega

variable {m B : ℕ} {Y : Type} [Finite Y]

omit [Finite X] [Nonempty L] [Nontrivial N] [VerticalSystem] [TestAPI] [DigitLaws] in
private lemma decode {n l : ℕ} (hb : B ≠ 0) (hl : B^n ≤ p^l)
    {y : X → ℤ} (hy : Boxed (p^m*B) y)
    (z : L → Y) (hz : ∀ i j, y (x i) = y (x j) → z i = z j)
    {r : Book N} (hr : w.Held s r (residueVal p m y ∘ x)) :
    n * w.gap s (w.record r z) ≤ w.gap (replica n s)
      (w.record r (residueVal p (m+l) (packed n B y) ∘ times n x)) := by
  let z' := residueVal p (m+l) (packed n B y) ∘ times n x
  let t := replica n s ⊔ w.record r z'
  have ht : w.Held t r (times n z) := by
    have hp : w.Held t r z' := w.held_iff.mpr (.of_le le_sup_right)
    refine (Window.held_prod.mpr ⟨(replica_held hr n).mono (.of_le le_sup_left),hp⟩).of ?_
    intro i j h
    obtain ⟨hr',hp'⟩ := Prod.mk.inj h
    funext k
    refine hz _ _ (unpack hb hl (y ∘ x ∘ i) (y ∘ x ∘ j) ?_
      (fun a => congrFun hr' a) hp' k)
    intro a
    simpa using hy.abs (x (i a)) (x (j a))
  rw [w.held_iff,replica_record] at ht
  exact (replica_gap ..).trans ((ht.gapLim_right _).trans_eq (State.gapLim_sup ..))

theorem radix (o : Octave p) (hx : w.Held s (0,t) x) (hb : B ≠ 0)
    {y : X → ℤ} (hy : Boxed (p^m*B) y)
    (hr : w.Held s (a.atTime t v) (residueVal p m y ∘ x))
    (z : L → Y) (hz : ∀ i j, y (x i) = y (x j) → z i = z j) :
    w.gap s (w.record (a.atTime t v) z) ≤
      ENNReal.ofReal (rate p B) * loss o v ((w.spectrum s).full a t x y) := by
  refine rate_bound hb m (loss_finite _ _ _) fun n l hl => ?_
  refine (decode hb hl hy z hz hr).trans
    ((residue_cost o (replica_held hx n) a v _ _).trans ?_)
  rw [Nat.cast_add]
  exact mul_le_mul' le_rfl (loss_anti o fun _ hq => packed_depth hx _ _ _ _ (o.ne hq))

theorem radix_zero (o : Octave p) (hx : w.Held s (0,t) x) (a v) (hb : B ≠ 0)
    {y : X → ℤ} (hy : Boxed B y)
    (z : L → Y) (hz : ∀ i j, y (x i) = y (x j) → z i = z j) :
    w.gap s (w.record (a.atTime t v) z) ≤
      ENNReal.ofReal (rate p B) * loss o v ((w.spectrum s).full a t x y) := by
  refine radix (m:=0) o hx hb (by simpa) ?_ z hz
  unfold residueVal; rw [pow_zero, show (fun i => (y i : ZMod 1)) = fun _ => 0 from Subsingleton.elim ..]
  rw [w.held_iff]
  apply State.Free.of_le; intro; simp [Window.record,Function.comp_def]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
