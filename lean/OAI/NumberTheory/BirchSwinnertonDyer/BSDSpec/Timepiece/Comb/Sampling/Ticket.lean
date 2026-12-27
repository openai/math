module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Axes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Halving.Halving
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Measure

/-!
The event law of an orthant cylinder for binary rail data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open _root_.OAI.NumberTheory.BirchSwinnertonDyer Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

namespace Sampling
open scoped RankMetric ENNReal
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

abbrev Tape (I : Type) := I × ℝ → Bool

def bit (i : I) (a : ℝ) : Set (Tape I) := {w | w (i,a) = true}

lemma measurable_bit (i : I) (a : ℝ) : MeasurableSet (bit i a) :=
  measurableSet_eq_fun (measurable_pi_apply _) measurable_const

/-- Joint bits for the coordinate projections on one cell. -/
structure Ticket (I : Type) (X : C) where
  m : Cell I
  r : I → Rail (End X)
  bin : ∀ i, ∃ R : Subring (End X), (r i).Binary R ∧
      ∀ j, i ≠ j → ∀ x ∈ R, ∀ a, Commute x ((r j).high (m j) a)
  E : Events (Tape I) (End X)
  ica : E.IsCountablyAdditive
  axis (i a) : E (bit i a) = (r i).high (m i) a

namespace Ticket
variable (T : Ticket I X)

def c (i : I) : ℝ := (T.r i).scale
lemma pos (i) : 0 < T.c i := (T.r i).pos
def lo (i : I) : ℝ := T.m i * T.c i
def hi (i : I) : ℝ := ((T.m i : ℝ) + 1) * T.c i

lemma mass {s} (hs : MeasurableSet s) :
    T.E.measure.real s = rk (T.E s).coeHom :=
  T.ica.measureReal_apply hs

private lemma cyc (x y : End X) (p : IsIdempotentElem (x*y)) (q : IsIdempotentElem (y*x)) :
    rk (x*y).coeHom = rk (y*x).coeHom := by
  have le (x y : End X) (p : IsIdempotentElem (x*y)) :
      rk (x*y).coeHom ≤ rk (y*x).coeHom := by
    calc
      _ = rk (x*(y*x)*y).coeHom := by rw [← mul_assoc, mul_assoc (x*y), p]
      _ ≤ rk (x*(y*x)).coeHom := rk_comp_le_right _ _
      _ ≤ _ := rk_comp_le_left _ _
  exact le_antisymm (le x y p) (le y x q)

private lemma diff (i) {s} (hs : MeasurableSet s) {a b} (hab : a ≤ b) :
    let p := (T.r i).part (T.m i) a b * T.E s
    T.E.measure.real (bit i a ∩ s) - T.E.measure.real (bit i b ∩ s) = rk p.coeHom ∧
      IsIdempotentElem p := by
  let u := bit i a ∩ s
  let v := (bit i a ∩ bit i b) ∩ s
  have hu := measurable_bit i a
  have hb := measurable_bit i b
  have hv : MeasurableSet v := (hu.inter hb).inter hs
  have k : v ⊆ u := fun _ h => ⟨h.1.1, h.2⟩
  have ev : T.E v = T.E (bit i b ∩ s) := by
    rw [T.E.inter (hu.inter hb) hs, T.E.inter hu hb, T.E.inter hb hs,
      T.axis, T.axis, Rail.high_mul, max_eq_right hab]
  dsimp only
  have ed : T.E (u \ v) = (T.r i).part (T.m i) a b * T.E s := by
    rw [T.E.sdiff_of_subset hv (hu.inter hs) k, ev, T.E.inter hb hs,
      T.E.inter hu hs, T.axis, T.axis, Rail.part_of_le _ hab, sub_mul]
  rw [← ed, ← T.mass ((hu.inter hs).diff hv), measureReal_sdiff k hv,
    T.mass hv, ev, T.mass (hb.inter hs)]
  exact ⟨rfl, T.E.idempotent _⟩

private lemma marginal (i) {s} (hs : MeasurableSet s) (R : Subring (End X))
    (bin : (T.r i).Binary R) (comm : ∀ x ∈ R, Commute x (T.E s))
    (a : ℝ) :
    T.E.measure.real (bit i a ∩ s) =
      T.E.measure.real s * (max (T.hi i - max a (T.lo i)) 0 / T.c i) := by
  apply Halving.interpolate (m := T.m i) (fun a => T.E.measure.real (bit i a ∩ s))
    _ (T.pos i) measureReal_nonneg
  · intro x hx
    rw [T.mass hs, T.mass ((measurable_bit i x).inter hs),
      T.E.inter (measurable_bit i x) hs, T.axis, (T.r i).high_of_le hx, one_mul]
  · intro x hx
    rw [T.mass ((measurable_bit i x).inter hs),
      T.E.inter (measurable_bit i x) hs, T.axis, (T.r i).high_of_ge hx, zero_mul]
    simp
  · intro k j hj a b
    have h : a ≤ b := Halving.pair (T.pos i).le k j
    obtain ⟨l, p⟩ := T.diff i hs (show a ≤ (a+b)/2 by linarith)
    obtain ⟨r, q⟩ := T.diff i hs (show (a+b)/2 ≤ b by linarith)
    obtain ⟨x, hx, y, -, hxy, hyx⟩ := bin (T.m i) k j hj
    have bb : b = (T.r i).scale * (T.m i + ((j:ℝ)+1) / 2^k) := by
      simp [b, Halving.node, c]
    rw [← bb] at hxy hyx
    change x * y = (T.r i).part (T.m i) a ((a+b)/2) at hxy
    change y * x = (T.r i).part (T.m i) ((a+b)/2) b at hyx
    rw [l,r]
    rw [← hxy, mul_assoc] at p ⊢
    rw [← hyx, mul_assoc, (comm x hx).eq, ← mul_assoc y] at q ⊢
    exact cyc _ _ p q
  · intro a b hab
    apply sub_nonneg.mp
    rw [(T.diff i hs hab).1]
    exact rk_nonneg _

/-- Orthant on specified axes. -/
def test (S : Finset I) (a : I → ℝ) : Set (Tape I) :=
  {w | ∀ i ∈ S, w ∈ bit i (a i)}

lemma test_empty (a : I → ℝ) : test ∅ a = Set.univ := by ext; simp [test]

lemma test_insert (i : I) (S) (a) : test (insert i S) a = bit i (a i) ∩ test S a := by
  ext
  simp [test]

lemma measurable_test (S : Finset I) (a) : MeasurableSet (test S a) := by
  induction S using Finset.induction with
  | empty => rw [test_empty]; exact .univ
  | @insert i S _ ih => rw [test_insert]; exact (measurable_bit ..).inter ih

private lemma commute_test (x : End X) (S : Finset I) (a : I → ℝ)
    (h : ∀ i ∈ S, Commute x ((T.r i).high (T.m i) (a i))) :
    Commute x (T.E (test S a)) := by
  induction S using Finset.induction with
  | empty => rw [test_empty, T.E.univ]; exact Commute.one_right x
  | @insert i S _ ih =>
    rw [test_insert, T.E.inter (measurable_bit ..) (measurable_test ..), T.axis]
    exact (h _ (Finset.mem_insert_self ..)).mul_right (ih (fun _ hi =>
      h _ (Finset.mem_insert_of_mem hi)))

lemma measure_test (S : Finset I) (a) :
    T.E.measure.real (test S a) =
      len X * ∏ i ∈ S, (max (T.hi i - max (a i) (T.lo i)) 0 / T.c i) := by
  induction S using Finset.induction with
  | empty =>
    rw [test_empty, T.mass .univ, T.E.univ]
    simp
  | @insert i S hi ih =>
    obtain ⟨R, bin, comm⟩ := T.bin i
    rw [test_insert, T.marginal i (measurable_test ..) R bin, ih, Finset.prod_insert hi]
    · ring
    · intro x hx
      exact T.commute_test x _ _ (fun j hj => comm j (Ne.symm (ne_of_mem_of_not_mem hj hi)) x hx _)

end Ticket
end Sampling
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
