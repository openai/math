module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Bake
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Fresh
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Length price of a small pin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

open DC
open scoped ENNReal

variable {b : Boom K} {E : Point} {A : Fabric E.R (Paint K)}

abbrev weight (E : Point) (A : Fabric E.R (Paint K)) (J d i) :=
  E.length ((A.slot J d).H i)

lemma weight_add {J m}
    (pos : A.Pos) (n : A.Monic J m)
    (h : (A.slot J (d-m)).Van 1) :
    weight E A J d 0 = weight E A J (d-m) 0 + weight E A (insert m J) d 0 := by
  have s := n.short d
  exact E.length_exact _ _
    (inj_of_van (s.exact_δ_H (-1) 0 rfl) ((pos.slot _ _).atLeast _ (by decide)))
    (by ext z; exact (s.exact_H 0 z).symm) (epi_short s h)

lemma weight_waive {J m} (w : A.Waive J m) (d i) :
    weight E A J (d+m) i = weight E A J d i := by
  have le : d ≤ d+m := le_add_of_nonneg_right w.monic.nonneg
  have bij := Hom.quasi_of_bijective _ (w.bij_of le le_rfl) i
  exact (E.length_equiv (.ofBijective _ bij)).symm

/-- Rectangular, nonexceptional axes warm. -/
structure Lit (q : Floor K) (c : ℕ → ℝ) (y : ℕ) (d : Paint K) : Prop where
  rect : d.2 = 0
  hot (i) : i ≠ y → c i ≤ q.w d i

lemma Lit.slide (h : Lit q c y d) (Y) : Lit q c y (d + mark y Y) where
  rect := by simp [h.rect]
  hot i n := by simpa [n] using h.hot i n

lemma Lit.sub (h : Lit q c y d) (Y) : Lit q c y (d - mark y Y) := by
  simpa [sub_eq_add_neg] using h.slide (-Y)

lemma Lit.bake (h : Lit q c y d) (le : c y ≤ q.w d y) : Bake q c d := by
  refine ⟨_,.rect q h.rect,fun i => ?_⟩
  rcases eq_or_ne i y with rfl|n
  · simpa
  simpa using h.hot i n

lemma Lit.slice (h : Lit q c y d) (le : q.w d y ≤ -c y) :
    Bake.Slice q c y d where
  hot I n := (Floor.Tax.rect q h.rect).hot fun i hi => by
    simpa using h.hot i (by rintro rfl; contradiction)
  cold := (Floor.Tax.rect q h.rect).cold (by
    rintro _ rfl
    simpa using (show _ ≤ _ from by linarith))

namespace Woven

variable (w : Woven q c A) {Y Z U V : Pole K}
include w

lemma weight_slice (h : Lit q c y d) (n : 0 ≤ Y)
    (le : c y + Pole.width Y ≤ q.w d y) :
    weight E A ∅ d 0 =
      weight E A ∅ (d-mark y Y) 0 + weight E A {mark y Y} d 0 := by
  have u := (h.sub Y).bake (by simp; linarith)
  simpa using weight_add w.pos (A.monic_empty (mark_nonneg.mpr n))
    (u.pure w _ (by decide))

private lemma compare_here (h : Lit q c y d) (p : 0 ≤ Y) (r : 0 ≤ Z)
    (lo : c y + Pole.width Y ≤ q.w d y)
    (hi : q.w d y ≤ -c y + Pole.width Z) :
    weight E A {mark y Y} d 0 ≤ weight E A {mark y Z} d 0 := by
  have l := w.weight_slice h p lo
  have v := (h.sub Z).slice (by simp; linarith)
  refine (le_add_self.trans l.ge).trans ?_
  rw [show ({mark y Z} : Set (Paint K)) = insert (mark y Z) ∅ by simp]
  exact E.length_le_of_injective _ (mono_short ((A.monic_empty
    (mark_nonneg.mpr r)).short d) (v.pure w _ (by decide)))

lemma weight_slide (uv : U ⊓ Y = 0) (vv : V ⊓ Y = 0) (d i) :
    weight E A {mark y Y} (d + mark y (U-V)) i = weight E A {mark y Y} d i := by
  rw [← weight_waive (w.covered y vv).waive,
    add_assoc,← map_add, sub_add_cancel]
  exact weight_waive (w.covered y uv).waive ..

lemma weight_compare (h : Lit q c y d) (p : 0 ≤ Y) (r : 0 ≤ Z)
    (le : 2*c y + Pole.width Y ≤ Pole.width Z) :
    weight E A {mark y Y} d 0 ≤ weight E A {mark y Z} d 0 := by
  let t := c y + Pole.width Y - q.w d y
  obtain ⟨U,-,wu,uy,uz⟩ := fresh p r (posPart_nonneg t)
  obtain ⟨V,-,wv,vy,vz⟩ := fresh p r (negPart_nonneg t)
  rw [← w.weight_slide uy vy, ← w.weight_slide uz vz]
  apply w.compare_here (h.slide _) p r
  all_goals rw [q.w_mark,Finsupp.single_eq_same,map_sub,wu,wv,posPart_sub_negPart]
  all_goals unfold t; linarith

private lemma weight_coin (h : Lit q c y d) (p : 0 ≤ Y) (U)
    {t : ℝ} (n : 0 ≤ t) (le : 2*c y + Pole.width Y ≤ t) :
    ∃ Z, 0 ≤ Z ∧ Pole.width Z = t ∧
      weight E A {mark y Y} (d + mark y U) 0 ≤ weight E A {mark y Z} d 0 := by
  obtain ⟨Z,r,wz,zu,zv⟩ := fresh (posPart_nonneg U) (negPart_nonneg U) n
  rw [inf_comm] at zu zv
  refine ⟨Z,r,wz,?_⟩
  rw [← w.weight_slide zu zv, posPart_sub_negPart]
  exact w.weight_compare (h.slide _) p r (by rwa [wz])

lemma weight_multiple (h : Lit q c y d) (p : 0 ≤ Y) (U) {t : ℝ} (n : 0 ≤ t)
    (le : 2*c y + Pole.width Y ≤ t) (k : ℕ) (budget : c y + k*t ≤ q.w d y) :
    k • weight E A {mark y Y} (d + mark y U) 0 ≤ weight E A ∅ d 0 := by
  induction k generalizing d U with
  | zero => simp
  | succ k ih =>
    push_cast at budget
    obtain ⟨Z,r,wz,coin⟩ := w.weight_coin h p U n le
    have v := ih (h.sub Z) (Z+U) (by simp [wz]; linarith)
    rw [map_add, ← add_assoc, sub_add_cancel] at v
    rw [succ_nsmul, w.weight_slice h r (by rw [wz]; linarith [show (0:ℝ) ≤ k*t by positivity])]
    exact add_le_add v coin

end Woven

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
