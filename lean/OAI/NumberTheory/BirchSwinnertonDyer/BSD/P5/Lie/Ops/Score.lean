module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Eliminate.Eliminate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Flake

/-!
# Determinant elimination to trial criterion

Complete the approximation criterion **on one auxiliary support** (assembled
from axes pulling in separate directions). Combine one column from each
axis into a determinant and its partner; these integral sequences have both
the required error profile and exact left generation by multipliers at p.
Cut down to precision n at the end.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open Filter
open scoped ENNReal

variable {p : Nat.Primes}
variable {x y : Type} [Fintype x] [Fintype y]

open Eliminate

variable {O : Ops p}

section

variable [O.Background]

/-- Sequences used to check real costs of determinant polynomials. -/
def words (w : Subalgebra ℚ O.A) : Subring (ℕ → O.A) where
  carrier := {f | O.Fair w (fun n => cell (f n))}
  zero_mem' := Fair.zero
  one_mem' := Fair.const (fun _ _ => w.one_mem)
  add_mem' h g := Fair.add h g
  neg_mem' := Fair.neg
  mul_mem' {f g} hf hg := by
    simp only [_root_.Set.mem_ofPred_eq, Pi.mul_apply, cell_mul] at *
    exact hf.mul hg

lemma mem_words {w : Subalgebra ℚ O.A} {f : ℕ → O.A} :
    f ∈ words w ↔ O.Fair w (fun n => cell (f n)) := Iff.rfl

variable [DecidableEq y]

theorem Fair.cofactors {w : Subalgebra ℚ O.A}
    {A : ℕ → Matrix y y O.A} (h : O.Fair w A) :
    O.Fair w (fun n => cell (det (A n))) ∧ O.Fair w (fun n => adj (A n)) := by
  let U : Matrix y y (ℕ → O.A) := Matrix.of fun i j n => A n i j
  have mU : Entries (words w) U :=
    fun i j => (mem_words (f := U i j)).mpr (Fair.cells.mp h i j)
  let φ (n : ℕ) := Pi.evalRingHom (fun _ => O.A) n
  have lift n : A n = U.map (φ n) := rfl
  have f n : det (A n) = det U n := by
    rw [lift, ← map_det]
    rfl
  have g n i j : adj (A n) i j = adj U i j n := by
    rw [lift, ← map_adj]
    rfl
  constructor
  · simp_rw [f]
    exact mem_words.mp (det_mem mU)
  · refine cells.mpr fun i j => ?_
    simp_rw [g]
    exact mem_words.mp (adj_mem mU i j)

end

/-! ## Determinant pairs -/

variable (E : Matrix x x O.A) (cp : Matrix y x O.F) (cr : Matrix y x O.R)
variable (s w : Subalgebra ℚ O.A)

/-- A game consisting of a scalar trial. -/
structure Chord (X : ℕ → Matrix x y O.A) (f : ℕ → O.A) : Prop where
  aiX (n) : O.AI (X n)
  aif (n) : f n ∈ O.ai
  fair : O.Fair w (fun n => cell (f n))
  game : O.Game E cr s w X (fun n => parcel y (f n))
  badge : O.Badge id (fun n => cp * O.Fm (X n) - O.Fm (parcel y (f n)))

variable {E cp cr s w}

section

variable [O.Background]

lemma Chord.zero : Chord E cp cr s w (fun _ => 0) (fun _ => 0) := by
  classical
  refine ⟨fun _ => Entries.zero, fun _ => O.ai.zero_mem, Fair.zero, ?_, ?_⟩
  · simp only [parcel_eq_scalar, map_zero]
    exact Game.zero
  · simp only [parcel_eq_scalar,map_zero,Matrix.mul_zero,sub_zero]
    exact Badge.zero

lemma determinant [DecidableEq y] (le : w ≤ s)
    {X : ℕ → Matrix x y O.A} {A : ℕ → Matrix y y O.A}
    (cross : ∀ n, Cross (A n)) (ix : ∀ n, O.AI (X n)) (ia : ∀ n, O.AI (A n))
    (g : O.Game E cr s w X A)
    (badge : O.Badge id (fun n => cp * O.Fm (X n) - O.Fm (A n))) :
    ∃ B, Chord E cp cr s w B (fun n => det (A n)) := by
  have e n : parcel y (det (A n)) = A n * adj (A n) := by
    ext i j; rw [parcel_apply, mul_adj (cross n)]
  obtain ⟨fd,fa⟩ := g.fairY.cofactors
  refine ⟨_, fun n => (ix n).mul (adj_mem (ia n)), fun n => det_mem (ia n), fd, ?_, ?_⟩
  · simp_rw [e]
    exact g.mul le fa
  · simp only [e,Fm_mul,← Matrix.mul_assoc,← Matrix.sub_mul]
    exact badge.mul (fun n => AI.finite (adj_mem (ia n)))

structure Frame (E : Matrix x x O.A) (cp : Matrix y x O.F)
    (w : Subalgebra ℚ O.A) : Prop where
  p (r : O.A) (h : r ∈ w) : cp * parcel x (O.af r) = parcel y (O.af r) * cp
  comm (r : O.A) (h : r ∈ w) : Commute (parcel x (O.af r)) (O.Fm E)

variable {X : ℕ → Matrix x y O.A} {f : ℕ → O.A}

omit [O.Background] in
lemma Chord.mem (h : Chord E cp cr s w X f) (n) : f n ∈ w :=
  h.fair.support n () ()

lemma Chord.parcels (h : Chord E cp cr s w X f) (t : Type) [Fintype t] :
    O.Cheap id (fun n => O.Rm (parcel t (f n))) := by
  classical
  refine Cheap.cells.mpr fun i j => ?_
  simp only [Rm_apply,parcel_apply]
  by_cases e : i = j
  · simp only [_root_.ite_eq_left e]
    exact h.fair.cheap
  · simp only [_root_.ite_eq_right e,map_zero,cell_zero]
    exact .zero

private lemma grows {a b i : Type} [Finite a] [Finite b] [Finite i]
    {A : i → ℕ → Matrix a b O.A}
    (h : ∀ j, O.Cheap id (fun n => O.Rm (A j n))) :
    ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ j, O.cost (O.Rm (A j n)) (polylog d n) ≤ flake n := by
  simp only [eventually_all]
  exact fun j => (h j).flake_bound

variable {u : Subalgebra ℚ O.F}

lemma Badge.flake_bound {X : ℕ → Matrix y y O.F} (h : O.Badge id X) :
    ∀ᶠ n in atTop, O.FI (X n) ∧ O.len (X n) n ≤ flake n := by
  filter_upwards [h.small.flake] with n hn
  exact ⟨h.fi n,(Laws.len_mono (h.fi n) (show n ≤ n ^ 2 by nlinarith)).trans hn⟩

lemma from_chords (g : Frame E cp w)
    {t : Type} [Fintype t] [Nonempty t]
    (X : t → ℕ → Matrix x y O.A) (f : t → ℕ → O.A)
    (h : ∀ i, Chord E cp cr s w (X i) (f i)) {k : ℕ}
    (left : ∀ᶠ n in atTop, ∃ L : t → O.F,
      (∀ i, L i ∈ O.fi) ∧ (∀ i, L i ∈ u) ∧
      ∑ i, L i * O.af (f i n) = (p.val : O.F) ^ k) :
    O.Score E cp cr s w u := by
  let e := (Fintype.equivFin t).symm
  obtain ⟨d,gb,gx,gy,gs⟩ := ((grows (fun i => (h i).game.fairX.cheap)).and
    ((grows (fun i => (h i).parcels x)).and
    ((grows (fun i => (h i).parcels y)).and
     (grows (fun i => (h i).parcels Unit))))).exists
  refine ⟨k,d,Fintype.card t,Fintype.card_pos,?_⟩
  filter_upwards [left,gb,gx,gy,gs,
    eventually_all.mpr (fun i => (h i).game.tiny.flake_bound),
    eventually_all.mpr (fun i => (h i).badge.flake_bound)]
    with n l gb gx gy gs ht hp
  obtain ⟨L,hl,hl',left⟩ := l
  exact ⟨{
    X i := X (e i) n
    f i := f (e i) n
    L i := L (e i)
    aiX i := (h (e i)).aiX n
    aif i := (h (e i)).aif n
    fiL i := hl (e i)
    proj i := (h (e i)).game.proj n
    approx i := by rw [← Fm_parcel]; exact hp (e i)
    centralE i := g.comm _ ((h (e i)).mem n)
    central i := g.p _ ((h (e i)).mem n)
    growX i := gb (e i)
    growx i := gx (e i)
    growy i := gy (e i)
    growUnit i := gs (e i)
    close i := ht (e i)
    sum_L := (e.sum_comp (fun i => L i * O.af (f i n))).trans left
  }, fun i => (h (e i)).game.fairX.support n, fun i => (h (e i)).mem n, fun i => hl' (e i)⟩

lemma from_list (g : Frame E cp w)
    {t : Type} [Fintype t] (f : t → ℕ → O.A)
    (h : ∀ i, ∃ X, Chord E cp cr s w X (f i)) {k : ℕ}
    (left : ∀ᶠ n in atTop, ∃ L : t → O.F,
      (∀ i, L i ∈ O.fi) ∧ (∀ i, L i ∈ u) ∧
      ∑ i, L i * O.af (f i n) = (p.val : O.F) ^ k) :
    O.Score E cp cr s w u := by
  choose X h using h
  cases isEmpty_or_nonempty t
  · -- Empty list; provide a dummy pair.
    refine from_chords g _ _ (fun _ : Unit => .zero) (k := k) ?_
    filter_upwards [left] with n l
    obtain ⟨_,_,_,e⟩ := l
    refine ⟨fun _ => 0, fun _ => O.fi.zero_mem, fun _ => u.zero_mem, ?_⟩
    rw [← e]; simp
  · exact from_chords g X f h left

end

/-! ## Take one column from each squad -/

variable [DecidableEq y] {u : Subalgebra ℚ O.F}

section

variable {w' : y → Subalgebra ℚ O.A} {u' : y → Subalgebra ℚ O.F}
variable (Q : ∀ j, O.Squad E cp cr s (w' j) (u' j))
variable (wu : ∀ j r, r ∈ w' j → O.af r ∈ u' j)
variable (cm : ∀ j k, j ≠ k → ∀ r ∈ u' j, ∀ r' ∈ u' k, Commute r r')

def picked (c : ∀ j, (Q j).t) (n : ℕ) : Matrix y y O.A :=
  Matrix.of fun i j => (Q j).Y n i (c j)

def note (c : ∀ j, (Q j).t) (n : ℕ) : O.A := det (picked Q c n)

include wu cm

lemma picked_chord [O.Background] (ws : w ≤ s) (ww : ∀ j, w' j ≤ w)
    (c : ∀ j, (Q j).t) :
    ∃ B, Chord E cp cr s w B (note Q c) := by
  let X n : Matrix x y O.A := Matrix.of fun i j => (Q j).X n i (c j)
  refine determinant (X := X) ws (fun n i j k l ne => ?_)
    (fun n i j => (Q j).aiX n i (c j))
    (fun n i j => (Q j).aiY n i (c j)) (.columns ?_) ?_
  · apply Laws.af_inj
    rw [map_mul, map_mul]
    exact cm _ _ ne _ (wu k _ ((Q k).game.fairY.support n i (c k)))
      _ (wu l _ ((Q l).game.fairY.support n j (c l)))
  · intro j
    exact ((Q j).game.restrict (fun _ : Unit => c j)).mono Set.Subset.rfl (ww j)
  · exact Badge.cells.mpr (fun i j => Badge.cells.mp (Q j).badge i (c j))

lemma picked_left (uu : ∀ j, u' j ≤ u) :
    ∀ᶠ n in atTop, ∃ L : (∀ j, (Q j).t) → O.F,
      (∀ c, L c ∈ O.fi) ∧ (∀ c, L c ∈ u) ∧
      ∑ c, L c * O.af (note Q c n) =
        (p.val : O.F) ^ (order.map (fun j => (Q j).k)).sum := by
  filter_upwards [eventually_all.mpr (fun j => (Q j).left)] with n h
  choose L li lu l using h
  refine ⟨fun c => chain (fun j => L j j (c j)),
    fun c => chain_mem (fun j => li j j (c j)),
    fun c => chain_mem (s := u.toSubring) (fun j => uu j (lu j j (c j))), ?_⟩
  let A j := O.Fm ((Q j).Y n)
  have d c : O.af (note Q c n) = det (Matrix.of (fun i j => A j i (c j))) := by
    rw [note,map_det]
    congr 1
  simp_rw [d]
  rw [← chain_pow, ← det_diagonal]
  refine (det_combine A (fun j => L j j) ?_ ?_).symm
  · exact fun j k ne i a b =>
      cm _ _ ne _ (wu j _ ((Q j).game.fairY.support n i a)) _ (lu k k b)
  · intro i j
    change (_ * (O.Fm ((Q j).Y n)).transpose : Matrix y y O.F) j i = _
    rw [l, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases e : i = j
    · subst i; simp [nsmul_eq_mul]
    · simp [e, Ne.symm e]

end

/-- Put the axes together. The second-member supports w' are contained in w
(the support of the trial scalars), likewise u' in u for the multipliers.
u' needed stable axis by axis for the geometric correction. -/
public theorem score_of_axes [O.Background]
    (mc : ∀ r ∈ w, ∀ i j, Commute (cp i j) (O.af r))
    (mE : ∀ r ∈ w, ∀ i j, Commute ((O.Fm E) i j) (O.af r))
    (ws : w ≤ s)
    (w' : y → Subalgebra ℚ O.A) (u' : y → Subalgebra ℚ O.F)
    (ww : ∀ j, w' j ≤ w) (uu : ∀ j, u' j ≤ u)
    (wu : ∀ j r, r ∈ w' j → O.af r ∈ u' j)
    (cm : ∀ j k, j ≠ k → ∀ r ∈ u' j, ∀ r' ∈ u' k, Commute r r')
    (st : ∀ j, O.Stable (u' j))
    (axes : ∀ j, O.LeftAxis E cp cr s (w' j) (u' j)) :
    O.Score E cp cr s w u := by
  let Q j := ((axes j).squad (wu j) (st j)).some
  refine from_list ⟨?_,?_⟩ (note Q)
    (picked_chord Q wu cm ws ww) (picked_left Q wu cm uu)
  · intro r hr
    ext i j
    rw [mul_parcel,parcel_mul]
    exact mc r hr i j
  · intro r hr
    show _ * _ = _ * _
    ext i j
    rw [parcel_mul,mul_parcel]
    exact (mE r hr i j).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
