module
public import OAI.NumberTheory.BSD.C03.Slope.RectHN
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
import OAI.NumberTheory.BSD.C03.Slope.Staircase
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Tail
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Convolution from strict box inclusion

This direction needs no degree formula on the grid except on the whole
rectangle (and there, only the upper bound).

We show the length of the strict staircase is given by convolution
as expected. This companion to `StairValue` uses the same elementary
staircase induction, but without degrees and with compact approximation.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set Filter

namespace OAI.NumberTheory.BSD.Rect
variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  (R : Rect L M P) {D : Degree L} {E : Degree M} {F : Degree P}

private theorem open_limit {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (μ : Measure Ω) [μ.Regular] [IsFiniteMeasure μ]
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {s : ι → Set Ω} (ho : ∀ i, IsOpen (s i)) (hm : Monotone s) :
    Tendsto (fun i => μ.real (s i)) atTop (nhds (μ.real (⋃ i, s i))) := by
  refine (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ?_
  have e : μ (⋃ i, s i) = ⨆ i, μ (s i) := by
    apply le_antisymm _ (iSup_le fun i => measure_mono (subset_iUnion s i))
    rw [(isOpen_iUnion ho).measure_eq_iSup_isCompact]
    refine iSup_le fun K => iSup_le fun h => iSup_le fun k => ?_
    obtain ⟨i, hi⟩ := k.elim_directed_cover s ho h hm.directed_le
    exact (measure_mono hi).trans (le_iSup (fun i => μ (s i)) i)
  rw [e]
  exact tendsto_atTop_iSup (fun _ _ h => measure_mono (hm h))

public theorem len_stair (d : D.Closed) (e : E.Closed) (t : ℝ) :
    len (⨆ s, R.box (D.strict s) (E.strict (t - s))) = (D.law * E.law).tail t := by
  let μ := D.law.μ.prod E.law.μ
  let a (s : ℝ) : P × Set (ℝ × ℝ) := (R.left (D.strict s), Prod.fst ⁻¹' Ioi s)
  let b (s : ℝ) : P × Set (ℝ × ℝ) := (R.right (E.strict (t - s)), Prod.snd ⁻¹' Ioi (t - s))
  let Q (x : P × Set (ℝ × ℝ)) := IsOpen x.2 ∧ len x.1 = μ.real x.2
  have ha : Antitone a := fun _ _ h =>
    ⟨R.left_mono (d.antitone_strict h), preimage_mono (Ioi_subset_Ioi h)⟩
  have hb : Monotone b := fun _ _ h =>
    ⟨R.right_mono (e.antitone_strict (sub_le_sub le_rfl h)),
      preimage_mono (Ioi_subset_Ioi (sub_le_sub le_rfl h))⟩
  have one (s u) : Q (a s ⊓ b u) := by
    refine ⟨isOpen_Ioi.prod isOpen_Ioi, ?_⟩
    change len (R.left (D.strict s) ⊓ R.right (E.strict (t - u))) =
      (D.law.μ.prod E.law.μ).real (Ioi s ×ˢ Ioi (t - u))
    rw [← box_eq_inf, len_box, ← d.tail_law, ← e.tail_law,
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have h : Q (⨆ s, a s ⊓ b s) := by
    refine Staircase.iSup Q Q ha hb ⟨isOpen_empty, show len (⊥:P) = μ.real ∅ by simp⟩
      (fun s => one s s) (fun s u _ => one s u) ?_ ?_
    · intro x y hx hy hi
      refine ⟨hx.1.union hy.1, ?_⟩
      change len (x.1 ⊔ y.1) = μ.real (x.2 ∪ y.2)
      have hh : len (x.1 ⊓ y.1) = μ.real (x.2 ∩ y.2) := hi.2
      cash only [hx.2, hy.2, hh, len_val x.1 y.1,
        measureReal_union_add_inter (μ := μ) (s := x.2) hy.1.measurableSet]
    · intro x hm hx
      have hf : Monotone (fun i => (x i).1) := fun _ _ h => (hm h).1
      have ho := fun i => (hx i).1
      dsimp only [Q]
      rw [Prod.fst_iSup, Prod.snd_iSup]
      exact ⟨isOpen_iUnion ho, tendsto_nhds_unique_of_eventuallyEq
        (tendsto_atTop_iSup hf).len (open_limit μ ho (fun _ _ h => (hm h).2))
        (.of_forall fun i => (hx i).2)⟩
  let f (z : ℝ × ℝ) := z.1 + z.2
  have union : f ⁻¹' Ioi t = ⋃ s, (a s ⊓ b s).2 := by
    ext ⟨x,y⟩
    rw [mem_iUnion]
    change t < x + y ↔ ∃ s, s < x ∧ t - s < y
    simp only [sub_lt_comm (a := t) (c := y)]
    exact sub_lt_iff_lt_add.symm.trans
      ⟨fun h => (exists_between h).imp fun _ h => h.symm, fun ⟨_,h⟩ => h.2.trans h.1⟩
  change _ = (μ.map f (Ioi t)).toReal
  have mf : Measurable f := measurable_fst.add measurable_snd
  rw [Measure.map_apply mf measurableSet_Ioi, union]
  obtain ⟨_, he⟩ := h
  rw [Prod.fst_iSup, Prod.snd_iSup] at he
  simp only [box_eq_inf]
  exact he

variable (d : D.Closed) (e : E.Closed) (f : F.Closed)
  (top : F.d ⊤ ≤ D.d ⊤ * total M + total L * E.d ⊤)
  (box : ∀ s t, R.box (D.strict s) (E.strict t) ≤ F.strict (s + t))

include box in
private theorem stair_le (t : ℝ) :
    (⨆ s, R.box (D.strict s) (E.strict (t - s))) ≤ F.strict t :=
  iSup_le fun s => by simpa using box s (t - s)

include d e f top box

public theorem conv_of_box_strict : F.law = D.law * E.law := by
  symm
  refine Law.eq_of_tail_le (fun t => ?_) ?_ ?_
  · rw [← R.len_stair d e, f.tail_law]
    exact len_mono (R.stair_le box t)
  · rw [Law.mass_mul, d.mass_law, e.mass_law, f.mass_law]
    exact R.len_top.symm
  · rwa [f.mean_law, Law.mean_mul, d.mean_law, e.mass_law, d.mass_law, e.mean_law]

public theorem hn_of_box_strict : R.HN D E F := by
  refine ⟨d, e, f, fun t => (eq_of_len_eq (R.stair_le box t) ?_).symm⟩
  rw [R.len_stair d e, ← R.conv_of_box_strict d e f top box, f.tail_law]

end OAI.NumberTheory.BSD.Rect
