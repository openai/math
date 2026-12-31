module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Selector
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Prepare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Heave
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Sidelit criterion by Grid

Estimate for masks in the raw fabric: integer arrays, with one bound
function applying uniformly to all cells, preserve gauges if doing the
same with the bound function would preserve gauges in a unary context
(on all batches). Uses Grid's double-grid estimate (uniformity in finite
partitions).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open DC Filter Studio Scale
open scoped ENNReal

namespace Clasp

variable {P : Type} [AddCommGroup P] [Lattice P] (a : Clasp P)

/-- Finset for feeding a partition to Grid. -/
def marks : Finset P := Finset.univ.map ⟨a.piece, a.inj⟩

lemma mem_marks {p : P} : p ∈ a.marks ↔ ∃ j, a.piece j = p := by
  simp [marks]

lemma marks_apart : Grid.Apart a.marks := by
  refine ⟨?_, ?_⟩
  · intro p hp; obtain ⟨j, rfl⟩ := a.mem_marks.mp hp
    exact a.nonneg j
  intro p hp q hq ne
  obtain ⟨i, rfl⟩ := a.mem_marks.mp hp
  obtain ⟨j, rfl⟩ := a.mem_marks.mp hq
  exact a.apart (ne ∘ congrArg a.piece)

lemma whole_marks : Grid.whole a.marks = a.total := by
  simp [Grid.whole, total, marks]

lemma price_marks {S : Type} [AddCommGroup S] (s : Grid.Space P S) :
    s.price a.marks = s.bed.pole a.total := by
  simp [Grid.Space.price, total, marks]

def extend {C : Type} [Zero C] (f : a.J → C) : P → C :=
  Function.extend a.piece f 0

lemma extend_piece {C : Type} [Zero C] (f : a.J → C) (j) :
    a.extend f (a.piece j) = f j :=
  a.inj.extend_apply ..

end Clasp

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {β : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  (U : Raw P β T) (I : ℕ → Type)
variable {U I} {a b : Knot I K}

/-- All-color bound. -/
def Asleep (k : Color a b) (L : ℕ → ℤ → Prop) : Prop :=
  ∀ᶠ n in uf.f, ∀ i j j', L n (k n i j j')

private def mask (k : Color a b) (n) (i : I n) : Grid.Mask (Pole K) where
  hor := (a.rl n i).marks
  ver := (b.rl n i).marks
  coeff := (a.rl n i).extend fun j => (b.rl n i).extend (k n i j)

private lemma coeff (k : Color a b) (n i j j') :
    (mask k n i).coeff ((a.rl n i).piece j) ((b.rl n i).piece j') = k n i j j' := by
  simp [mask, Clasp.extend_piece]

private lemma Knot.price_le {t : HD I K} (h : (P.hbar I β).High (t - a.cut)) :
    ∀ᶠ n in uf.f, ∀ i,
      (P.space β).price (a.rl n i).marks ≤ (P.space β).bed.w (reps t n i) a.axis := by
  filter_upwards [((((draw t).sub a.draw_cut).high P β).mp h)] with n h i
  rw [Clasp.price_marks]
  apply sub_nonneg.mp
  have w : 0 ≤ (P.space β).bed.w (reps t n i - a.cut' n i) a.axis := (h i).2 _
  simpa [Knot.cut', Bed.w_sub] using w

theorem sidelit [Grid.Theory] (clear : U.Clear I) (ab : a.axis ≠ b.axis)
    {k : Color a b} {g h : Grid.Gauge U.system} (hg : g.RectRule) (hh : h.RectRule)
    {L : ℕ → ℤ → Prop} (zero : ∀ n, L n 0) (few : Asleep k L)
    (mult : g.lift.Mult h.lift L) :
    Sidelit U k g h := by
  intro t ht ha hb x hx
  have m : ∀ᶠ n in uf.f, ∀ i, (P.space β).MaskOK a.axis b.axis
      (reps t n i) (L n) (mask k n i) := by
    filter_upwards [Knot.price_le ha, Knot.price_le hb, few] with n ha hb few i
    refine ⟨Clasp.marks_apart _, Clasp.marks_apart _, ha i, hb i, ?_⟩
    intro p hp q hq
    obtain ⟨j, rfl⟩ := (a.rl n i).mem_marks.mp hp
    obtain ⟨j', rfl⟩ := (b.rl n i).mem_marks.mp hq
    rw [coeff]
    exact few i j j'
  obtain ⟨y, hy, z⟩ := (Grid.Theory.results _).masks clear.system
    ((Grid.Theory.results _).sound clear.system hg).rule
    ((Grid.Theory.results _).sound clear.system hh).rule
    zero mult (clear.good ht) ab (mask k) m x hx
  refine ⟨y, hy, ?_⟩
  filter_upwards [z] with ω z i j j'
  rw [← coeff k _ i j j']
  exact z i _ ((a.rl _ i).mem_marks.mpr ⟨j, rfl⟩) _ ((b.rl _ i).mem_marks.mpr ⟨j', rfl⟩)

/-- Uniform cell bound from testing every selector.
Here we need only finite rows and no bound on their cardinality. -/
lemma uniform {J : ℕ → Type} [∀ n, Finite (J n)] (z : ∀ n, J n → ℤ)
    (r s : HR) (hz : ∀ p : Selector J, QP ((p.eval z).intReal * r / s)) :
    ∃ k : ℕ → ℤ, (∀ n, 0 ≤ k n) ∧ QP (uf.cls (fun n => (k n : ℝ)) * r / s) ∧
      ∀ᶠ n in uf.f, ∀ j, |z n j| ≤ k n := by
  let u := {n | Nonempty (J n)}
  by_cases hu : ∀ᶠ n in uf.f, n ∈ u
  · have mx (n) (hn : n ∈ u) : ∃ j, ∀ i, |z n i| ≤ |z n j| := by
      have : Nonempty (J n) := hn
      exact Finite.exists_max (fun i => |z n i|)
    choose j hj using mx
    let p : Selector J := ⟨u, hu, j⟩
    refine ⟨fun n => |p.fn z n|, fun _ => abs_nonneg _, ?_, ?_⟩
    · apply (hz p).abs.of_abs_le
      rw [p.eval_def]
      ultra with n
      simp [abs_div, abs_mul]
    · filter_upwards [p.large] with n hn i
      rw [p.fn_eq hn]
      exact hj n hn i
  · refine ⟨0, fun _ => le_rfl, ?_, ?_⟩
    · have e : uf.cls (fun _ => (0 : ℝ)) = 0 := by ultra with n; rfl
      simpa [e] using qp_zero
    ultra [hu] with n h
    exact fun j => (h ⟨j⟩).elim

theorem sidelit_scaled [Grid.Theory] (clear : U.Clear I)
    {v : HR → Grid.Gauge U.system} (hv : U.Velvet v) (he : Grid.Heave v)
    (ab : a.axis ≠ b.axis) (k : Color a b)
    {r s' : HR} (hr : 1 ≤ r) (hs : 1 ≤ s')
    {l : ℕ → ℤ} (ln : ∀ n, 0 ≤ l n)
    (lq : QP (uf.cls (fun n => (l n : ℝ)) * r / s'))
    (le : Asleep k (fun n z => |z| ≤ l n)) :
    Sidelit U k (v r) (v s') :=
  sidelit clear ab (hv.rect _) (hv.rect _) (L := fun n z => |z| ≤ l n)
    (fun n => by simpa using ln n) le (he.mult_lift clear.system hv.rect hr hs l lq)

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
