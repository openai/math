module

public import OAI.NumberTheory.Langlands.Degree.PotentialBridge
public import OAI.NumberTheory.Langlands.Concave.Moreau
public import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Moreau envelopes on score space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

variable (hD : D.hn.L2)

include hD

private theorem potentialMoreau {t : ℝ≥0} (ht : 0 < t) (X : Score2 L) :
    D.potential.prox t X = (t • D + X.degree).hn2 ∧
      2 * t * D.potential.M t X =
        (t • D + X.degree).energy.toReal - dist X 0 ^ 2 := by
  have ht' : 0 < (t : ℝ) := ht
  let E := t • D + X.degree
  have d := D.hn_l2_smul hD t
  have hE : E.hn.L2 := tilt_l2 _ d X
  have dom : E.potential.dom = D.potential.dom :=
    (potential_tilt_dom _ d X).trans (D.potential_smul_dom hD ht)
  have eq (Y) (hy : Y ∈ D.potential.dom) :
      2 * t * (D.potential Y - dist X Y ^ 2 / (2*t)) =
        2 * E.potential Y - dist Y 0 ^ 2 - dist X 0 ^ 2 := by
    have m : Y ∈ (t • D).potential.dom := by rwa [D.potential_smul_dom hD ht]
    unfold E
    rw [potential_tilt _ d X m,D.potential_smul hD,pairing]
    field_simp; ring
  obtain ⟨m,v⟩ := E.potential_hn hE
  rw [dom] at m
  have atH := eq E.hn2 m
  rw [v,← E.energy_toReal_dist hE] at atH
  have win : D.potential.prox t X = E.hn2 := by
    refine D.potential.prox_eq_of_best ht' X m fun Y hy => ?_
    rw [← mul_le_mul_iff_right₀ (show 0 < 2 * (t:ℝ) by positivity), eq Y hy, atH]
    rw [← dom] at hy
    have p := E.potential_le_pairing hE hy
    rw [pairing,← E.energy_toReal_dist hE] at p
    linarith [sq_nonneg (dist E.hn2 Y)]
  refine ⟨win, ?_⟩
  rw [(D.potential.prox_spec ht' X).2,win,atH]
  unfold E
  ring

theorem potentialFacts : D.PotentialFacts where
  mem_dom := D.mem_potential hD
  val := D.potential_eq hD
  lovasz_eq := D.lovasz_potential hD
  add_l2 := D.hn_l2_add hD
  smul_l2 := D.hn_l2_smul hD
  plus_dom := D.potential_sum_dom hD
  plus_val h := D.potential_sum hD h
  scale ha := ⟨D.potential_smul_dom hD ha, fun X _ => D.potential_smul hD _ X⟩
  pair_mix h := D.potential_mix hD h
  ind_mem x := by simp [D.mem_potential hD]
  ind_val x := by simp [D.potential_eq hD]
  addConst_mem X s := by
    rw [D.mem_potential hD,D.mem_potential hD,Score2.toScore_addConst,
      D.lovasz_addConst (D.admissible_of_l2 hD X.l2)]
    generalize s * D.total = z
    simp
  addConst_val {X} h s := by
    rw [D.potential_eq hD, Score2.toScore_addConst,
      D.lovasz_addConst (D.admissible_of_l2 hD X.l2),D.lovasz_potential hD h,
      ← EReal.coe_add,EReal.toReal_coe]
  dilate_mem := D.potential_dilate_dom hD
  dilate_val := D.potential_dilate hD
  major hx := (D.potential_le_pairing hD hx).trans_eq (Score2.pairing_eq ..)
  hn_mem := (D.potential_hn hD).1
  hn_val := (D.potential_hn hD).2
  tilt_l2 := D.tilt_l2 hD
  tilt_dom := D.potential_tilt_dom hD
  tilt_val X {_} h := by rw [D.potential_tilt hD X h,X.pairing_eq]
  prox ht X := (D.potentialMoreau hD ht X).1
  moreau ht X := (D.potentialMoreau hD ht X).2

omit hD

variable {x y : L} (X : Score2 L)

theorem tilt_finite (x : L) : (D + X.degree) x ≠ ⊥ ↔ D x ≠ ⊥ := by
  simp [Score.degree_apply X.l2.l1]

private theorem slice_pair_ind (h : x ≤ y) (z : RankIcc h) :
    (X.slice h).pair (.ind z) = X.pair (.ind z.val) - X.pair (.ind x) := by
  rw [← Score.mean_slice X.l2.l1 z.lower,Score.pair_ind]
  have e : (X.slice h).cutLaw z = (X.slice z.lower).law := by
    apply Score.cutLaw_eq
    intro t
    rw [Score.law_real_Ici,Score.ge_slice,Score.ge_slice,RankIcc.rk_eq,RankIcc.rk_eq,
      RankIcc.val_cut,RankIcc.val_inf,RankIcc.val_cut,sup_comm _ x,sup_comm _ x,
      sup_inf_assoc_of_le _ z.lower,inf_assoc,inf_eq_right.mpr z.upper]
  rw [e]
  rfl

theorem slice_add_score (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) :
    (D + X.degree).slice' h = D.slice' h + (X.slice h).degree := by
  ext z
  rw [slice'_apply _ ((D.tilt_finite X _).mpr hx) ((D.tilt_finite X _).mpr hy),
    add_apply,add_apply,add_apply,slice'_apply _ hx hy,Score.degree_apply X.l2.l1,
    Score.degree_apply X.l2.l1,Score.degree_apply (X.l2.l1.slice _),slice_pair_ind,
    ← D.coe_of_ne_bot hx,← EReal.coe_add]
  simp only [sub_eq_add_neg,add_assoc,← EReal.coe_neg,← EReal.coe_add]
  congr 2
  ring

theorem l2_tilt_iff : (D + X.degree).hn.L2 ↔ D.hn.L2 :=
  ⟨D.hn_l2_of_tilt X, fun h => D.tilt_l2 h X⟩

theorem finite_energy_tilt (h : x ≤ y) :
    (D + X.degree).sliceEnergy h < ⊤ ↔ D.sliceEnergy h < ⊤ := by
  rw [sliceEnergy_lt_top,sliceEnergy_lt_top,D.tilt_finite,D.tilt_finite]
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  rw [D.slice_add_score _ _ hx hy]
  exact l2_tilt_iff _ (X.slice2 _)

theorem regular_score (a : L) : (D + X.degree).Regular a ↔ D.Regular a := by
  rw [regular_iff,regular_iff,finite_energy_tilt,finite_energy_tilt]

end Degree

end OAI.NumberTheory.Langlands
