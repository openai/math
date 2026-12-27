module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Patch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Charts on rectangles, interface

Allow two distinct paints on each axis (and one age on the arithmetic
axis). For the purpose of lattice calculations this is modeled on an
ordinary product box. The correspondence is a relation `Chart.R`
between cuts and measurable (mod null sets) events, respecting
lattice operations including countable unions and nonempty countable
intersections.

Coordinates are normalized:
* `p.1`: band coordinate
* `p.2 ⊥`: arithmetic age
* `p.2 i`: age on positive axis `i`, measured with the first paint `P`

See `Chart` file for the theorem justifying the correspondence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter
open scoped Classical

namespace BSD.P2.Primary

open SharedCat

variable {ι : Type}

variable [Fintype ι] {I : Ink ι}
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]

structure Chart (g : Layout I X) (W : ℝ) (tint : Finset I.Color) (B : FreqBox) where
  good : g.Good W
  usable : B.μ ≤ W
  P : I.Pattern
  Q : I.Pattern
  sep : ∀ c ∈ tint, ∀ i, P i c ≠ Q i c

namespace Chart

variable {g : Layout I X} {W : ℝ} {tint : Finset I.Color} {B : FreqBox}

/-- Use only one paint. -/
def plain (hg : g.Good W) (hu : B.μ ≤ W) (tint : Finset I.Color) (P : I.Pattern) :
    Chart g W tint B where
  good := hg
  usable := hu
  P := P
  Q i c := (exists_ne (P i c)).choose
  sep c _ i := (exists_ne (P i c)).choose_spec.symm

abbrev Ω (ι : Type) := ℝ × (Axis ι → ℝ)

def μ : Measure (Ω ι) :=
  (volume.restrict (Ico 0 1)).prod (volume.restrict (Icc 0 1))

instance : IsProbabilityMeasure (μ (ι := ι)) := by
  constructor
  rw [μ, ← univ_prod_univ, Measure.prod_prod]
  simp [Real.volume_Icc_pi]

lemma ae_box : ∀ᵐ p : Ω ι ∂μ, p.1 ∈ Ico 0 1 ∧ Cube p.2 := by
  unfold μ
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Icc)

/-- Band coordinate in physical units. -/
def band (B : FreqBox) (p : Ω ι) : ℝ := B.x + B.len * p.1

lemma ae_band (B : FreqBox) : ∀ᵐ p : Ω ι ∂μ, band B p ∈ B.band := by
  filter_upwards [ae_box] with p hp
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg B.len_pos.le hp.1.1)
  · have h := mul_lt_of_lt_one_right B.len_pos hp.1.2
    unfold band; unfold FreqBox.len at *; linarith

/-- Normalized ages relative to a subrectangle `A`, measuring
along `P` (`false`) or `Q` (`true`). -/
def ages (B A : FreqBox) (d : ι → Bool) (p : Ω ι) : Axis ι → ℝ :=
  WithBot.recBotCoe (B.h * p.2 ⊥ / A.h)
    (fun i ↦ bif d i then 1 - p.2 i else p.2 i)

omit [Fintype ι] in
@[fun_prop] lemma continuous_band (B : FreqBox) : Continuous (band (ι := ι) B) := by
  unfold band; fun_prop


section
omit [Fintype ι]

@[simp] lemma ages_bot (B A : FreqBox) (d : ι → Bool) (p : Ω ι) :
    ages B A d p ⊥ = B.h * p.2 ⊥ / A.h := rfl

@[simp] lemma ages_coe (B A : FreqBox) (d : ι → Bool) (p : Ω ι) (i : ι) :
    ages B A d p i = bif d i then 1 - p.2 i else p.2 i := rfl

@[simp] lemma ages_same (B : FreqBox) (p : Ω ι) :
    ages B B (fun _ ↦ false) p = p.2 := by
  ext i; induction i using WithBot.recBotCoe <;> simp [B.pos.ne']

@[fun_prop] lemma continuous_ages (B A : FreqBox) (d : ι → Bool) :
    Continuous (ages B A d) := by
  apply continuous_pi; intro i
  induction i using WithBot.recBotCoe
  · simp only [ages_bot]; fun_prop
  · rename_i i
    cases h : d i <;> simp [h] <;> fun_prop

end

lemma ae_ages (B A : FreqBox) (d : ι → Bool) :
    ∀ᵐ p ∂μ, 0 ≤ ages B A d p ∧ ∀ i : ι, ages B A d p i ≤ 1 := by
  filter_upwards [ae_box] with p hp
  constructor
  · intro i
    induction i using WithBot.recBotCoe
    · exact div_nonneg (mul_nonneg B.pos.le (hp.2.1 _)) A.pos.le
    · rename_i i
      rw [ages_coe]
      cases d i
      · exact hp.2.1 _
      · exact sub_nonneg.mpr (hp.2.2 _)
  · intro i; rw [ages_coe]
    cases d i
    · exact hp.2.2 _
    · exact sub_le_self _ (hp.2.1 _)


variable (C : Chart g W tint B)

def paint (d : ι → Bool) : I.Pattern :=
  fun i ↦ bif d i then C.Q i else C.P i

@[simp] lemma paint_false : C.paint (fun _ ↦ false) = C.P := rfl

/-- Correspondence. Events are modulo null sets (`μ`). -/
inductive R (C : Chart g W tint B) : X → Set (Ω ι) → Prop
  | bot : R C ⊥ ∅
  | jacket {A : FreqBox} (h : A ≤ B) (d : ι → Bool) {y} (hy : Cube y) :
      R C (g.jacket tint A (C.paint d) y)
        {p | band B p ∈ A.band ∧ ages B A d p ≤ y}
  | iSup {J : Type} [Countable J] {x : J → X} {s : J → Set (Ω ι)}
      (h : ∀ i, R C (x i) (s i)) : R C (⨆ i, x i) (⋃ i, s i)
  | iInf {J : Type} [Countable J] [Nonempty J] {x : J → X} {s : J → Set (Ω ι)}
      (h : ∀ i, R C (x i) (s i)) : R C (⨅ i, x i) (⋂ i, s i)
  | congr {x s t} (h : R C x s) (e : s =ᵐ[μ] t) : R C x t


lemma R_jacket {A : FreqBox} (h : A ≤ B) (d : ι → Bool) {y} (hy : Cube y) :
    C.R (g.jacket tint A (C.paint d) y)
      {p | band B p ∈ A.band ∧ ages B A d p ≤ y} :=
  .jacket h d hy

lemma R_here {y} (hy : Cube y) :
    C.R (g.jacket tint B C.P y) {p | p.2 ≤ y} := by
  apply (C.R_jacket le_rfl (fun _ ↦ false) hy).congr
  filter_upwards [ae_band B] with p hp
  simp [hp]

lemma R_pad : C.R (g.pad tint B) univ := by
  rw [← C.good.jacket_one tint C.usable C.P]
  apply (C.R_here cube_one).congr
  filter_upwards [ae_box] with p hp
  change (_ ≤ _) = True
  simp [hp.2.2]

variable {C} {x y : X} {s t : Set (Ω ι)}

lemma R.sup (h : C.R x s) (k : C.R y t) : C.R (x ⊔ y) (s ∪ t) := by
  change C.R _ (s ⊔ t)
  rw [_root_.sup_eq_iSup, _root_.sup_eq_iSup]
  apply R.iSup
  rintro (_|_)
  · exact k
  · exact h

lemma R.inf (h : C.R x s) (k : C.R y t) : C.R (x ⊓ y) (s ∩ t) := by
  change C.R _ (s ⊓ t)
  rw [_root_.inf_eq_iInf, _root_.inf_eq_iInf]
  apply R.iInf
  rintro (_|_)
  · exact k
  · exact h


lemma measurable_jacket (A : FreqBox) (d : ι → Bool) (y : Axis ι → ℝ) :
    MeasurableSet {p | band B p ∈ A.band ∧ ages B A d p ≤ y} :=
  (measurableSet_Ico.preimage (continuous_band B).measurable).inter
    ((isClosed_le (continuous_ages ..) continuous_const).measurableSet)

lemma R.nullMeas (h : C.R x s) : NullMeasurableSet s μ := by
  induction h with
  | bot => exact MeasurableSet.empty.nullMeasurableSet
  | jacket => exact (measurable_jacket ..).nullMeasurableSet
  | iSup _ ih => exact .iUnion ih
  | iInf _ ih => exact .iInter ih
  | congr _ e ih => exact ih.congr e

lemma R.le_pad (h : C.R x s) : x ≤ g.pad tint B := by
  induction h with
  | bot => exact bot_le
  | jacket h d hy =>
      exact (C.good.jacket_le_pad tint ((FreqBox.μ_mono h).trans C.usable) _ hy).trans
        (C.good.pad_le (by rfl) h C.usable)
  | iSup _ ih => exact iSup_le ih
  | iInf _ ih => exact iInf_le_of_le _ (ih Classical.ofNonempty)
  | congr _ _ ih => exact ih

lemma R.ae (h : C.R x s) (e : ∀ᵐ p ∂μ, p ∈ s ↔ p ∈ t) : C.R x t :=
  h.congr (e.mono fun _ hp ↦ propext hp)

end Chart


/-! ## Simplex levels -/

open Finset (sum_le_sum)
open scoped Topology

def simplexValue (k : ι → ℝ) (y : Axis ι → ℝ) : ℝ :=
  1 - y ⊥ - ∑ i, k i * y i

def simplexVol (k : ι → ℝ) (t : ℝ) : ℝ :=
  volume.real {y | Cube y ∧ t < simplexValue k y}

@[fun_prop] lemma continuous_simplexValue (k : ι → ℝ) : Continuous (simplexValue k) := by
  unfold simplexValue; fun_prop

lemma antitone_simplexValue {k : ι → ℝ} (hk : 0 ≤ k) : Antitone (simplexValue k) :=
  fun _ _ h ↦ sub_le_sub (sub_le_sub_left (h _) _)
    (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h _) (hk i))

namespace Steps

abbrev vec (y : Axis ι → ℚ) : Axis ι → ℝ := fun i ↦ y i

abbrev Index (k : ι → ℝ) (t : ℝ) :=
  {y : Axis ι → ℚ // Cube (vec y) ∧ t < simplexValue k (vec y)}

abbrev pt {k : ι → ℝ} {t : ℝ} (y : Index k t) := vec y.val


lemma cofinal {k : ι → ℝ} {t : ℝ} {y} (hy : Cube y) (h : t < simplexValue k y) :
    ∃ z : Index k t, y ≤ pt z := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const (continuous_simplexValue k)).mem_nhds h)
  have aux (i : Axis ι) : ∃ q : ℚ, y i ≤ q ∧ (q : ℝ) ≤ 1 ∧ dist (q : ℝ) (y i) < ε := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right (y i) hε)
    refine ⟨min q 1, ?_⟩; push_cast
    have l := le_min hq.le (show y i ≤ 1 from hy.2 i)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr l)]
    exact ⟨l, min_le_right .., by linarith [min_le_left (q : ℝ) 1]⟩
  choose z hz hz' hd using aux
  exact ⟨⟨z,⟨fun i ↦ (hy.1 i).trans (hz i),hz'⟩,
    hb ((dist_pi_lt_iff hε).mpr hd)⟩,hz⟩

end Steps

variable {g : Layout I X} {W : ℝ} {a : Blob I}

omit [MetricSpace X] [LengthLattice X] in
lemma Layout.jacket_le_level (g : Layout I X) (ha : a.OK W) {y} (hy : Cube y) :
    g.jacket a.tint a.B a.paint y ≤ (g.simplex a).level (simplexValue a.k y) := by
  rw [Layout.jacket]
  split
  case isFalse => exact bot_le
  case isTrue h =>
    apply iSup₂_le; intro c hc
    let p : a.Piece :=
      ⟨c,a.B.resize _ (mul_pos a.B.pos h),fun i ↦ y i,hc,
        (a.B.resize_le_self _).mpr (mul_le_of_le_one_right a.B.pos.le (hy.2 _)),
        fun _ ↦ hy.1 _,fun _ ↦ hy.2 _⟩
    apply g.piece_le ha p
    simp [p, simplexValue, Blob.Piece.val, Blob.value, a.B.pos.ne']

lemma Layout.Good.strict_eq (hg : g.Good W) (ha : a.OK W) {t : ℝ} (ht : 0 ≤ t) :
    (g.simplex a).strict t =
      ⨆ z : Steps.Index a.k t, g.jacket a.tint a.B a.paint (Steps.pt z) := by
  apply le_antisymm _ (iSup_le fun z ↦
    (g.jacket_le_level ha z.property.1).trans ((g.simplex a).level_le_strict z.property.2))
  rw [g.simplex_strict ha ht]
  apply iSup₂_le; intro p hp
  let y : Axis ι → ℝ := WithBot.recBotCoe (p.B.h / a.B.h) p.y
  have h : 0 < y ⊥ := div_pos p.B.pos a.B.pos
  have hy : Cube y := by
    constructor
    · intro i; induction i using WithBot.recBotCoe; exact h.le; exact p.cube.1 _
    · intro i; induction i using WithBot.recBotCoe
      · exact (div_le_one a.B.pos).mpr p.sub.2
      · exact p.cube.2 _
  obtain ⟨z,hz⟩ := Steps.cofinal hy (show t < simplexValue a.k y from hp)
  refine le_iSup_of_le z (le_trans ?_
    (hg.jacket_le (show a.tint ⊆ a.tint by rfl) le_rfl ha.usable hy.1 hz z.property.1.2
      (P := a.paint) (by simp)))
  rw [g.jacket_of_pos _ _ _ h]
  apply le_iSup₂_of_le p.c p.mem
  have eq : a.B.h * y ⊥ = p.B.h := mul_div_cancel₀ _ a.B.pos.ne'
  refine hg.rect_le p.c ?_ ?_ p.cube.1 le_rfl p.cube.2 (fun _ _ ↦ rfl)
  · exact ⟨p.sub.1,eq.ge⟩
  exact (FreqBox.μ_mono ((a.B.resize_le_self _).mpr (eq.le.trans p.sub.2))).trans ha.usable

namespace Chart

variable {tint : Finset I.Color} {B : FreqBox} (C : Chart g W tint B)

/-- Simplex score event (using a subrectangle). -/
def score (B A : FreqBox) (d : ι → Bool) (k : ι → ℝ) (p : Ω ι) : ℝ :=
  if band B p ∈ A.band then max 0 (simplexValue k (ages B A d p)) else 0

@[fun_prop] lemma measurable_score (B A : FreqBox) (d : ι → Bool) (k : ι → ℝ) :
    Measurable (score B A d k) :=
  Measurable.ite (measurableSet_Ico.preimage (continuous_band _).measurable)
    (measurable_const.max
      ((continuous_simplexValue _).comp (continuous_ages ..)).measurable) measurable_const

lemma R_strict (hk : 0 ≤ a.k) (hb : a.B ≤ B) (he : a.tint = tint)
    (d : ι → Bool) (hp : a.paint = C.paint d) {t : ℝ} (ht : 0 ≤ t) :
    C.R ((g.simplex a).strict t) {p | t < score B a.B d a.k p} := by
  have ha : a.OK W := ⟨(FreqBox.μ_mono hb).trans C.usable, hk⟩
  rw [C.good.strict_eq ha ht, he, hp]
  apply (R.iSup (fun z : Steps.Index a.k t ↦ C.R_jacket hb d z.property.1)).ae
  filter_upwards [ae_ages B a.B d] with p h
  let y := ages B a.B d p
  simp only [mem_iUnion,_root_.Set.mem_ofPred_eq,score]
  constructor
  · rintro ⟨z,hb',hle⟩
    rw [_root_.ite_eq_left hb']
    exact z.property.2.trans_le ((antitone_simplexValue hk hle).trans (le_max_right ..))
  · intro hs
    split at hs
    case isFalse => exact (hs.not_ge ht).elim
    case isTrue h' =>
      have ht' : t < simplexValue a.k y := (lt_max_iff.mp hs).resolve_left (not_lt.mpr ht)
      have hy : y ≤ 1 := by
        intro i; induction i using WithBot.recBotCoe
        · have : 0 ≤ 1 - y ⊥ := (ht.trans ht'.le).trans
            (sub_le_self _ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i) (h.1 _)))
          exact sub_nonneg.mp this
        · exact h.2 _
      obtain ⟨z,hz⟩ := Steps.cofinal ⟨h.1,hy⟩ ht'
      exact ⟨z,h',hz⟩

lemma R_level (hk : 0 ≤ a.k) (hb : a.B ≤ B) (he : a.tint = tint)
    (d : ι → Bool) (hp : a.paint = C.paint d) {t : ℝ} (ht : 0 < t) :
    C.R ((g.simplex a).level t) {p | t ≤ score B a.B d a.k p} := by
  let J := {q : ℚ // (q : ℝ) ∈ Ico 0 t}
  have : Nonempty J := ⟨0, by simpa using ht⟩
  have eq : (g.simplex a).level t = ⨅ q : J, (g.simplex a).strict q.val := by
    apply le_antisymm (le_iInf fun q ↦ (g.simplex a).level_le_strict q.property.2)
    rw [(g.simplex a).left t]
    apply le_iInf₂; intro s hs
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hs ht)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
    apply iInf_le_of_le (⟨q,h₂.le,hq'⟩ : J)
    exact iSup₂_le fun u hu ↦ (g.simplex a).antitone (h₁.le.trans hu.le)
  rw [eq]
  apply (R.iInf (fun q : J ↦ C.R_strict hk hb he d hp q.property.1)).ae
  apply Eventually.of_forall; intro p
  simp only [mem_iInter, _root_.Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h q ↦ q.property.2.trans_le h⟩
  by_contra! h'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt h' ht)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  exact h₁.not_gt (h ⟨q,h₂.le,hq'⟩)

lemma R_here_strict (hk : 0 ≤ a.k) (hb : a.B = B) (he : a.tint = tint)
    (hp : a.paint = C.P) {t : ℝ} (ht : 0 ≤ t) :
    C.R ((g.simplex a).strict t) {p | t < simplexValue a.k p.2} := by
  apply (C.R_strict hk hb.le he (fun _ ↦ false) hp ht).ae
  filter_upwards [ae_band B] with p hp
  simp [score,hb,hp,not_lt.mpr ht]

end Chart
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
