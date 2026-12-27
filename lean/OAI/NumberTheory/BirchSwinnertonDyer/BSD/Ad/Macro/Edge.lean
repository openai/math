module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.SM
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Heat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full

/-!
# Operations on edges

Closure of edges under conjugation/reversal, simultaneous dilations,
clipping, and comparator (both outputs).
Also the weaker property "quiet with weight 1" rather than quiet
with weight k; any diagonal of a node has this property.
Includes lemmas on test band lenses.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Macro.Roll

open World.Pad _root_.Filter Filter

variable {ι : Type} {e : Macro ι} {I J : Span}
variable {x y z w : e.Roll I (Fin 2)} {C D : ℝ}

/-! ## Node and conjugation -/

lemma Node.bar (hx : x.Node) : x.bar.Node := fun i => (hx i).bar

lemma Node.clip (hx : x.Node) (hj : J ≤ I) : (x.clip hj).Node := fun i => (hx i).clip hj

lemma Node.dilate (hx : x.Node) (t : ι → ℝ) : (x.dilate t).Node := fun i => (hx i).dilate _

lemma Node.low (hx : x.Node) (hy : y.Node) : (x.low y).Node :=
  fun i => (hx i).low (hy i)

lemma Node.high (hx : x.Node) (hy : y.Node) : (x.high y).Node :=
  fun i => (hx i).high (hy i)

lemma Node.spd (hx : x.Node) (i : ι) : (x.p i).SPD (x.p i) 2 :=
  (hx i).spd (x.loc i)

section
variable (x y)

@[simp] lemma bar_bar : x.bar.bar = x := ext fun i => (x.p i).bar_bar

lemma low_bar : x.bar.low y.bar = (x.low y).bar :=
  ext fun i => (x.p i).low_bar (y.p i)

lemma high_bar : x.bar.high y.bar = (x.high y).bar :=
  ext fun i => (x.p i).high_bar (y.p i)

lemma bar_dilate (t : ι → ℝ) : x.bar.dilate t = (x.dilate t).bar :=
  ext fun i => (x.p i).bar_dilate _

lemma bar_clip (hj : J ≤ I) : x.bar.clip hj = (x.clip hj).bar :=
  ext fun i => (x.p i).bar_clip hj

@[simp] lemma d2_bar : x.bar.full.d2 y.bar.full = x.full.d2 y.full := d2_act ..

@[simp] lemma bar_full_le : x.bar.full ≤ y.bar.full ↔ x.full ≤ y.full := act_full_le ..

@[simp] lemma bar_full_eq : x.bar.full = y.bar.full ↔ x.full = y.full := act_full_eq ..

end

/-! ## Tame -/

lemma Tame.mono (h : x.Tame y C) (hCD : C ≤ D) : x.Tame y D :=
  Eventually.mono h fun _i hi => hi.mono (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hCD (Nat.cast_nonneg _)))

lemma Tame.symm (h : x.Tame y C) : y.Tame x C :=
  Eventually.mono h fun _i hi => hi.symm

lemma Tame.clip (h : x.Tame y C) (hj : J ≤ I) :
    (x.clip hj).Tame (y.clip hj) C :=
  Eventually.mono h fun _i hi => hi.clip hj

lemma Tame.bar (h : x.Tame y C) : x.bar.Tame y.bar C :=
  Eventually.mono h fun _i hi => hi.bar

lemma Tame.dilate (h : x.Tame y C) (t : ι → ℝ) :
    (x.dilate t).Tame (y.dilate t) C :=
  Eventually.mono h fun i hi => hi.dilate (t i)

lemma Tame.from_low (h : x.Tame y C) (g : z.Tame y C) (hCD : C < D) :
    (x.low z).Tame y D := by
  filter_upwards [h, g, e.boost_rate 2 hCD] with i hi gi ci
  exact (hi.from_low gi).mono (by rwa [← two_mul])

lemma Tame.from_high (h : x.Tame y C) (g : z.Tame y C) (hCD : C < D) :
    (x.high z).Tame y D := by
  filter_upwards [h, g, e.boost_rate 2 hCD] with i hi gi ci
  exact (hi.from_high gi).mono (by rwa [← two_mul])

lemma Tame.low (h : x.Tame y C) (g : z.Tame w C) (hCD : C < D) :
    (x.low z).Tame (y.low w) D := by
  filter_upwards [h, g, e.boost_rate 2 hCD] with i hi gi ci
  exact (hi.low gi).mono (by rwa [← two_mul])

lemma Tame.high (h : x.Tame y C) (g : z.Tame w C) (hCD : C < D) :
    (x.high z).Tame (y.high w) D := by
  filter_upwards [h, g, e.boost_rate 2 hCD] with i hi gi ci
  exact (hi.high gi).mono (by rwa [← two_mul])

lemma Node.tame (hx : x.Node) (h : 0 < C) : x.Tame x C := by
  filter_upwards [e.boost_rate 2 h] with i hi
  exact (hx.spd i).pair.mono (by simpa using hi)

lemma Tame.easy (h : x.Tame y C) (hx : x.Node) (hy : y.Node) :
    ∀ᶠ i in e.filter, Easy (x.p i, y.p i) :=
  Eventually.mono h fun i hi => (hx i).easy (hy i) (x.loc _) (y.loc _) hi

/-! ## Tiny -/

lemma Tiny.mono (h : x.Tiny y C) (hCD : C ≤ D) : x.Tiny y D :=
  (x.dilate_le_dilate (.of_forall fun i =>
    mul_le_mul_of_nonneg_right hCD (Nat.cast_nonneg (e.s i).k))).trans h

lemma Tiny.from_low (h : x.Tiny y C) (z : e.Roll I (Fin 2)) : (x.low z).Tiny y C := by
  rw [Tiny, dilate_low, full_low]
  exact inf_le_left.trans h

lemma Tiny.from_high (h : x.Tiny y C) (g : z.Tiny y C) : (x.high z).Tiny y C := by
  rw [Tiny, dilate_high, full_high]
  exact sup_le h g

lemma Tiny.to_high (h : x.Tiny y C) (z : e.Roll I (Fin 2)) : x.Tiny (y.high z) C := by
  rw [Tiny, full_high]
  exact le_trans h le_sup_left

lemma Tiny.to_low (h : x.Tiny y C) (g : x.Tiny z C) : x.Tiny (y.low z) C := by
  rw [Tiny, full_low]
  exact le_inf h g

/-! ## Energy -/

/-- Low-energy pair, with a weight. `Edge` uses k itself. -/
structure Quiet (x y : e.Roll I (Fin 2)) (n : ι → ℕ) : Prop where
  left : x.Node
  right : y.Node
  tame : ∃ C > (0:ℝ), x.Tame y C
  energy : e.dense (fun i => H (x.p i, y.p i) * n i) = 0

variable {n : ι → ℕ}

lemma Quiet.easy (h : x.Quiet y n) : ∀ᶠ i in e.filter, Easy (x.p i, y.p i) :=
  let ⟨_,_,g⟩ := h.tame
  g.easy h.left h.right

lemma Edge.quiet (h : x.Edge y) : x.Quiet y (fun i => (e.s i).k) :=
  ⟨h.left, h.right, h.tame, e.dense_eq_zero.mpr h.low⟩

lemma Quiet.edge (h : x.Quiet y (fun i => (e.s i).k)) : x.Edge y :=
  ⟨h.left, h.right, h.tame, e.dense_eq_zero.mp h.energy⟩

private lemma hn (x y : e.Roll I (Fin 2)) (n : ι → ℕ) :
    0 ≤ e.dense (fun i => H (x.p i, y.p i) * n i) :=
  e.dense_nonneg (.of_forall fun _ => mul_nonneg (H_nonneg _) (Nat.cast_nonneg _))

lemma Quiet.clip (h : x.Quiet y n) (hj : J ≤ I) :
    (x.clip hj).Quiet (y.clip hj) n := by
  obtain ⟨C, hC, g⟩ := h.tame
  refine ⟨h.left.clip hj, h.right.clip hj, ⟨C, hC, g.clip hj⟩, le_antisymm ?_ (hn ..)⟩
  rw [← h.energy]
  exact e.dense_mono (h.easy.mono fun i hi =>
    mul_le_mul_of_nonneg_right (hi.clip hj).2 (Nat.cast_nonneg _))

lemma Quiet.reverse (h : x.Quiet y n) :
    y.bar.Quiet x.bar n := by
  obtain ⟨C, hC, g⟩ := h.tame
  refine ⟨h.right.bar, h.left.bar, ⟨C, hC, g.symm.bar⟩, ?_⟩
  rw [← h.energy]
  exact e.dense_congr (h.easy.mono fun i hi =>
    congrArg (· * (n i : ℝ)) hi.reverse.2)

lemma Quiet.dilate (h : x.Quiet y n) (t : ι → ℝ) :
    (x.dilate t).Quiet (y.dilate t) n := by
  obtain ⟨C, hC, g⟩ := h.tame
  refine ⟨h.left.dilate t, h.right.dilate t, ⟨C, hC, g.dilate t⟩, ?_⟩
  rw [← h.energy]
  exact e.dense_congr (h.easy.mono fun i hi =>
    congrArg (· * (n i : ℝ)) (hi.dilate (t i)).2)

lemma Quiet.compare (h : x.Quiet y n) (g : z.Quiet w n) :
    (x.low z).Quiet (y.low w) n ∧ (x.high z).Quiet (y.high w) n := by
  obtain ⟨C, hC, a⟩ := h.tame
  obtain ⟨D, hD, b⟩ := g.tame
  replace a := a.mono (le_max_left _ D)
  replace b := b.mono (le_max_right C _)
  have pos : 0 < max C D + 1 := (hC.trans_le (le_max_left _ _)).trans (lt_add_one _)
  refine ⟨⟨h.left.low g.left, h.right.low g.right, ⟨_, pos, a.low b (lt_add_one _)⟩,
      le_antisymm ?_ (hn ..)⟩,
    ⟨h.left.high g.left, h.right.high g.right, ⟨_, pos, a.high b (lt_add_one _)⟩,
      le_antisymm ?_ (hn ..)⟩⟩
  all_goals
    apply le_trans _ ((add_le_add h.energy.le g.energy.le).trans_eq (add_zero _))
    ddense
    filter_upwards [h.easy, g.easy] with i hi gi
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  · exact (hi.low gi).2
  · exact (hi.high gi).2

lemma Quiet.low (h : x.Quiet y n) (g : z.Quiet w n) :
    (x.low z).Quiet (y.low w) n := (h.compare g).1

lemma Quiet.high (h : x.Quiet y n) (g : z.Quiet w n) :
    (x.high z).Quiet (y.high w) n := (h.compare g).2

lemma Node.quiet (h : x.Node) : x.Quiet x 1 := by
  refine ⟨h, h, ⟨1, zero_lt_one, h.tame zero_lt_one⟩, le_antisymm ?_ (hn ..)⟩
  simp only [Pi.one_apply, Nat.cast_one, mul_one]
  rw [← e.dense_const (2*2^2)]
  exact e.dense_mono (.of_forall fun i =>
    ((h i).diagonal ((h i).speed (x.loc _))).2)

lemma Edge.quiet_one (h : x.Edge y) : x.Quiet y 1 := by
  refine ⟨h.left, h.right, h.tame, le_antisymm ?_ (hn ..)⟩
  rw [← h.quiet.energy]
  exact e.dense_mono (.of_forall fun i =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (e.s i).hk) (H_nonneg _))

lemma Quiet.energy_one (h : x.Quiet y 1) :
    e.dense (fun i => H (x.p i, y.p i)) = 0 := by
  simpa using h.energy

lemma Edge.easy (h : x.Edge y) :
    ∀ᶠ i in e.filter, Easy (x.p i, y.p i) := h.quiet.easy

lemma Edge.clip (h : x.Edge y) (hj : J ≤ I) : (x.clip hj).Edge (y.clip hj) :=
  (h.quiet.clip hj).edge

lemma Edge.reverse (h : x.Edge y) : y.bar.Edge x.bar := h.quiet.reverse.edge

lemma Edge.dilate (h : x.Edge y) (t : ι → ℝ) : (x.dilate t).Edge (y.dilate t) :=
  (h.quiet.dilate t).edge

lemma Edge.low_pair (h : x.Edge y) (g : z.Edge w) :
    (x.low z).Edge (y.low w) := (h.quiet.low g.quiet).edge

lemma Edge.high_pair (h : x.Edge y) (g : z.Edge w) :
    (x.high z).Edge (y.high w) := (h.quiet.high g.quiet).edge

end BSD.Ad.Macro.Roll


namespace BSD.Ad.Macro

open Obj

variable {ι : Type} (e : Macro ι) {m n : ℕ}

/-! ## Test bands -/

lemma fits_test (h : m ≤ n) : e.Fits (e.test m) (e.test n) := by
  apply Filter.Eventually.of_forall; intro i j
  have k := Nat.mul_le_mul_right (Nat.log 2 (e.s i).k) h
  unfold test testBand
  constructor
  · rw [Band.symm_lo, Band.symm_lo, neg_le_neg_iff]
    exact_mod_cast k
  · rw [Band.symm_hi, Band.symm_hi]
    exact_mod_cast k

lemma span_test (n : ℕ) :
    e.span (e.test n).L = ↑(4 * (n : ℝ)) := by
  rw [e.span_strip]
  unfold test
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h :
      e.scale (fun i => (((e.testBand n i).hi : ℝ) - (e.testBand n i).lo) * Real.log 2)
        = (2 * (n : ℝ)) • (1 : Dim e.u) := by
    rw [← e.scale_log_two_steps]
    dscale
    apply Filter.Eventually.of_forall; intro i
    rw [testBand, Band.symm_hi, Band.symm_lo]
    push_cast; ring
  rw [h]; dlinarith []

lemma span_test_outer (n : ℕ) :
    e.full.span (e.test n).outer.L = ↑(4 * (n : ℝ)) :=
  e.full.span_test n

lemma full_test (n : ℕ) :
    Lens (fun x : e.full.Obj (film ι (Fin 2)).L => x.digits (e.test n).outer) :=
  digits_lens (e.fits_film _)

variable {e}

lemma sharp_test (h : m ≤ n) {x y : e.full.Obj (film ι (Fin 2)).L}
    (s : Sharp (·.digits (e.test m).outer) x y) :
    Sharp (·.digits (e.test n).outer) x y :=
  sharp_digits_of_smaller (e.fits_film _) (e.fits_test h).outer s

lemma facet_test (h : m ≤ n) {a b c d : e.full.Obj (film ι (Fin 2)).L}
    {T : ℝ} (s : Facet T (·.digits (e.test m).outer) a b c d) :
    Facet T (·.digits (e.test n).outer) a b c d :=
  s.change (sharp_test h s.sharp)

lemma d2_small_test (x y : e.full.Obj (e.test n).outer.L) :
    (x.d2 y).Small :=
  d2_small x y (by rw [e.span_test_outer]; exact Dim.small_ofReal _)

end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
