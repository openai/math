module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Penny
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tableau
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tack

/-!
# Geometry of a critical perch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura

open Horizontal
open Y Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]
variable {A : Aura K}
variable {I : ℕ → Type}
variable {x : ℕ} {v : Place ℚ}
variable {h : HB I} {u : RowSeq I ℝ}

variable (A)

private lemma base (j) : 0 ≤ (A.hbar I).bed.b j :=
  (draw_zero.le (HB.draw_const _)).mpr (Eventually.of_forall fun _ _ => (A.D.pos j).le)

lemma perch_zero : (A.hbar I).High 0 :=
  ⟨Bar.null_zero _,fun j => by rw [Bed.w_zero]; exact base A j⟩

private lemma shift (j) :
    (A.hbar I).bed.shift (pun x v h) j = if x = j then h else 0 := by
  rw [pun,Bed.shift_mark,Finsupp.single_apply]
  simp [hbar]

lemma perch_high (hh : 1 ≤ h) : (A.hbar I).High (perch x berth v h) := by
  refine ⟨Bar.null_mark _ _ _,fun j => add_nonneg (base A j) ?_⟩
  rw [perch, shift]
  split
  · exact sub_nonneg.mpr hh
  · exact le_rfl

lemma perch_width (bx : A.b x = 1) (j k : HB I) :
    (A.hbar I).bed.w (perch x berth v j - pun x v k) x = j-k := by
  rw [Bed.w,perch,map_sub,Finsupp.sub_apply,shift,shift]
  simp [hbar,bx]
  abel

lemma perch_high_gap (bx : A.b x = 1) {j k : HB I} (jk : k ≤ j) :
    (A.hbar I).High (perch x berth v j - pun x v k) := by
  refine ⟨Bar.Null.sub (Bar.null_mark _ _ _) (Bar.null_mark _ _ _),fun i => ?_⟩
  by_cases e : x = i
  · rw [← e,perch_width A bx]; exact sub_nonneg.mpr jk
  · simpa [Bed.w,perch,shift,e] using base A i

abbrev pennon (x : ℕ) (v : Place ℚ) (u : RowSeq I ℝ) : RowSeq I (Paint K) :=
  fun n i => rect (u n i • tack K x v).1

lemma pun_draw (hu : Draw h u) : Draw (pun x v h : HD I K) (pennon x v u) := by
  have e := (hu.tag (K := K) (fun _ _ => v)).mark x
  unfold pennon
  simp_rw [map_smul] at e
  simp_rw [← poi_badge]
  exact e

abbrev banner (x : ℕ) (v : Place ℚ) (u : RowSeq I ℝ) : RowSeq I (Paint K) :=
  pennon x (berth v) (fun n i => u n i - 1)

lemma perch_draw (hu : Draw h u) :
    Draw (perch x berth v h : HD I K) (banner x v u) :=
  pun_draw (hu.sub HB.draw_one)

lemma perch_table (hh : 1 ≤ h) (hu : Draw h u) :
    A.Tableau (perch x berth v h) (banner x v u) :=
  ⟨rfl,A.perch_high hh,perch_draw hu⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
