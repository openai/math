module
public import OAI.NumberTheory.HeckeWeil.G.Latitude
public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import Mathlib.Probability.Independence.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Filter Web MeasureTheory ProbabilityTheory Set
open scoped ENNReal

lemma indep_of_Ici {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ a b, μ.real ({ω | a ≤ f ω} ∩ {ω | b ≤ g ω}) =
      μ.real {ω | a ≤ f ω} * μ.real {ω | b ≤ g ω}) :
    f ⟂ᵢ[μ] g := by
  rw [IndepFun_iff_Indep]
  apply IndepSets.indep hf.comap_le hg.comap_le
    (isPiSystem_Ici.comap f) (isPiSystem_Ici.comap g)
  · rw [Real.measurableSpace, borel_eq_generateFrom_Ici]; exact MeasurableSpace.comap_generateFrom
  · rw [Real.measurableSpace, borel_eq_generateFrom_Ici]; exact MeasurableSpace.comap_generateFrom
  rw [IndepSets_iff]
  rintro _ _ ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨_, ⟨b, rfl⟩, rfl⟩
  have w := congrArg ENNReal.ofReal (h a b)
  rw [ENNReal.ofReal_mul measureReal_nonneg] at w
  simpa using! w

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

lemma call_ten (x z : W A) (y : W B) (s) :
    call (x ⊗ᵍ y) (z ⊗ᵍ y) s = call x z s := by
  simp [call, ← Lat.shift_ten, gap, ← Lat.inf_ten]

lemma call_ten' (x : W A) (y w : W B) (s) :
    call (x ⊗ᵍ y) (x ⊗ᵍ w) s = call y w s := by
  simp [call, ← ten_shift, gap, ← ten_inf]

section
variable [StrikeAPI] [DisplAPI.{1}]

lemma displ_ten_left (x z : W A) (y : W B) :
    displ (x ⊗ᵍ y) (z ⊗ᵍ y) = displ x z :=
  displ_unique (displ_int ..) (fun _ => by rw [call_ten, displ_call])

lemma displ_ten_right (x : W A) (y w : W B) :
    displ (x ⊗ᵍ y) (x ⊗ᵍ w) = displ y w :=
  displ_unique (displ_int ..) (fun _ => by rw [call_ten', displ_call])

end

variable [Conic W] [AllTight W]
variable [RecognitionAPI.{1}] [CutAPI.{1}]
attribute [local instance] recognized

lemma ind_cut_ten_zero (x : W A) (a : ℝ) :
    ind (cut (x ⊗ᵍ W.o B) a) = ind (cut x a) ⊗ᵍ W.o B := by
  apply tendsto_nhds_unique (tendsto_clip_cut _ _)
  convert (tendsto_clip_cut x a).gten (tendsto_const_nhds (x := W.o B)) using 1
  ext
  simp [o, clip, anchor, ← ten_dil, Lat.shift_ten, Lat.inf_ten, Lat.sup_ten]

lemma ind_cut_zero_ten (y : W B) (a : ℝ) :
    ind (cut (W.o A ⊗ᵍ y) a) = W.o A ⊗ᵍ ind (cut y a) := by
  apply tendsto_nhds_unique (tendsto_clip_cut _ _)
  convert (tendsto_const_nhds (x := W.o A)).gten (tendsto_clip_cut y a) using 1
  ext
  simp [o, clip, anchor, ← ten_dil, ten_shift, ten_inf, ten_sup]

variable [TrivialCenter W]

lemma len_inf_cut_ten (x : W A) (y : W B) (a b : ℝ) :
    len (cut (x ⊗ᵍ W.o B) a ⊓ cut (W.o A ⊗ᵍ y) b) =
      len (cut (x ⊗ᵍ W.o B) a) * len (cut (W.o A ⊗ᵍ y) b) := by
  rw [← pair_ind, ← len_ind, ← len_ind (cut _ b),
    ind_cut_ten_zero, ind_cut_zero_ten, pair_ten_left_dev (center_dev _) (center_dev _)]
  simp [o]

lemma indep_score_ten {x : W A} {y : W B} {s}
    (hs : MaxFlat s) {μ} (h : ScoreLaw s μ)
    (hx : x ⊗ᵍ W.o B ∈ s) (hy : W.o A ⊗ᵍ y ∈ s) :
    IndepFun (fun ω => ω (x ⊗ᵍ W.o B)) (fun ω => ω (W.o A ⊗ᵍ y)) μ := by
  have := h.finite
  have : IsProbabilityMeasure μ := ⟨by
    simpa [Lat.rate_one] using congrArg ENNReal.ofReal h.mass⟩
  apply indep_of_Ici (by fun_prop) (by fun_prop)
  intro a b
  have xu := hs.cut_mem hx a
  have yv := hs.cut_mem hy b
  have w : ind (cut (x ⊗ᵍ W.o B) a ⊓ cut (W.o A ⊗ᵍ y) b) ∈ s := by
    rw [ind_inf]
    exact hs.inf_mem xu yv
  rw [← measureReal_congr (ae_eq_set_inter (h.seen_cut hx a) (h.seen_cut hy b)),
    ← measureReal_congr (h.seen_inf xu yv),
    ← measureReal_congr (h.seen_cut hx a), ← measureReal_congr (h.seen_cut hy b),
    h.measure_seen w, h.measure_seen xu, h.measure_seen yv, len_inf_cut_ten]
  ring

open scoped MeasureTheory

variable [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma displ_ten (x : W A) (y : W B) :
    displ 0 (x ⊗ᵍ y) = (displ 0 x).conv (displ 0 y) := by
  obtain ⟨s, hs, hx, hy⟩ := exists_maxFlat_pair (x ⊗ᵍ W.o B) (W.o A ⊗ᵍ y)
  obtain ⟨μ, h⟩ := hs.scores
  have := h.finite
  have w {z} (hz : z ∈ s) : μ.map (fun ω => ω z) = displ 0 z := by
    simp [h.map_eval hz]
  have k : cadd (x ⊗ᵍ W.o B) (W.o A ⊗ᵍ y) = x ⊗ᵍ y := by
    simp [← ten_cadd, o]
  rw [← k, ← w (hs.flat.cadd_mem hx hy), Measure.map_congr (h.ae_cadd hx hy)]
  exact ((indep_score_ten hs h hx hy).map_add_eq_map_conv_map (by fun_prop)
      (by fun_prop)).trans (by
    rw [w hx, w hy, ← ten_zero, displ_ten_left, displ_ten_right])

end OAI.NumberTheory.HeckeWeil.G
