module

public import OAI.NumberTheory.Langlands.BlochKato.Ordinary
public import Mathlib.MeasureTheory.Function.L2Space
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunFlag
import OAI.NumberTheory.Langlands.BlochKato.Float
import OAI.NumberTheory.Langlands.BlochKato.Weighs

/-!
# Cut readings as responses in a phase measure

Here fields need only be defined a.e.; voices identify
scalar responses found by testing against bounded phase functions.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open _root_.Filter _root_.MeasureTheory Topology

variable {D : DivSys} {F : Fam D}

namespace Response

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {d d' : F.Generic → H} {w w' : Score2 F.Generic → H}

lemma rewrite (h : F.Response d w)
    (e : ∀ {x}, F.Regular x → d x = d' x) (b : ∀ x, w x = w' x) :
    F.Response d' w' :=
  funext b ▸ h.congr e

lemma add (h : F.Response d w) (h' : F.Response d' w') :
    F.Response (d + d') (w + w') where
  point C hc _ hs := by
    simp only [Pi.add_apply,h.point C hc hs,h'.point C hc hs,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [add_sub_add_comm,smul_add]
  tendsto e := (h.tendsto e).add (h'.tendsto e)

lemma scale (h : F.Response d w) (s : ℝ) :
    F.Response (fun y => s • d y) (fun x => s • w x) where
  point C hc _ hs := by
    rw [h.point C hc hs, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [smul_comm,smul_sub]
  tendsto e := (h.tendsto e).const_smul s

lemma sum {I : Type*} {s : Finset I}
    {d : I → F.Generic → H} {w : I → Score2 F.Generic → H}
    (h : ∀ i ∈ s, F.Response (d i) (w i)) :
    F.Response (fun x => ∑ i ∈ s, d i x) (fun x => ∑ i ∈ s, w i x) where
  point C hc _ hs := by
    simp only [← Finset.sum_sub_distrib,Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => (h i hi).point C hc hs
  tendsto e := tendsto_finsetSum _ fun i hi => (h i hi).tendsto e

end Response

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure Voice (F : Fam D) (μ : Measure Ω)
    (d : F.Generic → Ω → ℝ) (f : Score2 F.Generic → Ω → ℝ) : Prop where
  pre {x} (hx : F.Regular x) : Integrable (d x) μ
  post x : Integrable (f x) μ
  response {w} (hw : MemLp w ⊤ μ) :
    F.Response (fun y => ∫ z, d y z * w z ∂μ) (fun x => ∫ z, f x z * w z ∂μ)

namespace Voice

variable {d d' : F.Generic → Ω → ℝ} {f f' : Score2 F.Generic → Ω → ℝ}

lemma add (h : F.Voice μ d f) (k : F.Voice μ d' f') : F.Voice μ (d+d') (f+f') where
  pre hx := (h.pre hx).add (k.pre hx)
  post x := (h.post x).add (k.post x)
  response hw := by
    simp only [Pi.add_apply,add_mul]
    exact ((h.response hw).add (k.response hw)).rewrite
      (fun hx => (integral_add (int_mul_top (h.pre hx) hw) (int_mul_top (k.pre hx) hw)).symm)
      (fun x => (integral_add (int_mul_top (h.post x) hw) (int_mul_top (k.post x) hw)).symm)

lemma sub (h : F.Voice μ d f) (k : F.Voice μ d' f') : F.Voice μ (d-d') (f-f') where
  pre hx := (h.pre hx).sub (k.pre hx)
  post x := (h.post x).sub (k.post x)
  response hw := by
    simp only [Pi.sub_apply,sub_mul]
    exact ((h.response hw).sub (k.response hw)).rewrite
      (fun hx => (integral_sub (int_mul_top (h.pre hx) hw) (int_mul_top (k.pre hx) hw)).symm)
      (fun x => (integral_sub (int_mul_top (h.post x) hw) (int_mul_top (k.post x) hw)).symm)

lemma congr (h : F.Voice μ d f) (e : ∀ {x}, F.Regular x → d x =ᵐ[μ] d' x)
    (b : ∀ x, f x =ᵐ[μ] f' x) : F.Voice μ d' f' where
  pre hx := (h.pre hx).congr (e hx)
  post x := (h.post x).congr (b x)
  response hw := (h.response hw).rewrite
    (fun hx => integral_congr_ae ((e hx).mul .rfl))
    (fun x => integral_congr_ae ((b x).mul .rfl))

end Voice

variable [IsFiniteMeasure μ]

lemma Response.voice {d : F.Generic → Lp ℝ 2 μ} {f : Score2 F.Generic → Lp ℝ 2 μ}
    (h : F.Response d f) :
    F.Voice μ (fun y => d y) (fun x => f x) where
  pre _ := (Lp.memLp _).integrable (by norm_num)
  post _ := (Lp.memLp _).integrable (by norm_num)
  response {w} hw := by
    have h2 := hw.mono_exponent (p := 2) le_top
    have e (a : Lp ℝ 2 μ) : inner ℝ a (h2.toLp w) = ∫ z, a z * w z ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h2.coeFn_toLp] with z hz
      rw [hz, Real.inner_apply]
    exact (h.inner_const _).rewrite (fun _ => e _) (fun _ => e _)

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
end

/-!
# Voices from scopes

The $J$ reading against bounded targets tests Lipschitz-continuously.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Voice

open _root_.MeasureTheory _root_.Filter

variable {D : DivSys} {F : Fam D}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {d : F.Generic → Ω → ℝ} {f : Score2 F.Generic → Ω → ℝ}

lemma mul (h : F.Voice μ d f) {q : Ω → ℝ} (hq : MemLp q ⊤ μ) :
    F.Voice μ (fun x z => q z * d x z) (fun x z => q z * f x z) where
  pre hx := by simp_rw [mul_comm (q _)]; exact int_mul_top (h.pre hx) hq
  post x := by simp_rw [mul_comm (q _)]; exact int_mul_top (h.post x) hq
  response {w} hw := by
    simp only [mul_assoc,mul_left_comm (q _)]
    exact h.response (hq.mul hw)

lemma sum {I : Type*} {s : Finset I} {d : I → _} {f : I → _}
    (h : ∀ i ∈ s, F.Voice μ (d i) (f i)) :
    F.Voice μ (fun x z => ∑ i ∈ s, d i x z) (fun x z => ∑ i ∈ s, f i x z) where
  pre hx := integrable_finsetSum _ fun i hi => (h i hi).pre hx
  post x := integrable_finsetSum _ fun i hi => (h i hi).post x
  response hw := by
    simp only [Finset.sum_mul]
    exact (Response.sum (fun i hi => (h i hi).response hw)).rewrite
      (fun hx => (integral_finsetSum _ (fun i hi => int_mul_top ((h i hi).pre hx) hw)).symm)
      (fun x => (integral_finsetSum _ (fun i hi => int_mul_top ((h i hi).post x) hw)).symm)

variable [IsFiniteMeasure μ]

lemma set_response (h : F.Voice μ d f) {t} (ht : MeasurableSet t) :
    F.Response (fun y => ∫ z in t, d y z ∂μ) (fun x => ∫ z in t, f x z ∂μ) := by
  simpa only [← Set.indicator_mul_right, mul_one, integral_indicator ht]
    using h.response ((memLp_const (1 : ℝ)).indicator ht)

variable [Scope.SunAPI] [Scope.RoomAPI]

lemma of_scope {W : Type} [Lattice W]
    {R : Ω → Scope F.Generic W} (h : ∀ z, (R z).Valid)
    {q : ∀ z, (R z).Room} {K : ℝ} (hb : ∀ᵐ z ∂μ, dist (q z) 0 ≤ K)
    (hm : ∀ x, AEMeasurable (fun z => (R z).J x (q z)) μ) :
    F.Voice μ (fun y z => (R z).J (.ind y) (q z)) (fun x z => (R z).J x (q z)) := by
  have hi x : Integrable (fun z => (R z).J x (q z)) μ :=
    (integrable_const (dist x 0 * K)).mono' (hm x).aestronglyMeasurable
      (hb.mono fun z hz => ((h z).sf.abs_J ..).trans (mul_le_mul_of_nonneg_left hz dist_nonneg))
  refine ⟨fun _ => hi _,hi,fun {w} hw => ?_⟩
  have g x := int_mul_top (hi x) hw
  refine ⟨fun C _ s hs => ?_,fun e => ?_⟩
  · simp only [smul_eq_mul]
    simp_rw [(h _).J_point C hs,Finset.sum_mul,mul_assoc,sub_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [integral_const_mul,integral_sub (g _) (g _)]
    · exact fun _ _ => ((g _).sub (g _)).const_mul _
  · refine ((lip_integral_of_dist_bound g ((hw.integrable le_top).abs.const_mul K)
      (fun x y => ?_)).continuous.tendsto _).comp e.lim
    filter_upwards [hb] with z hz
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right (((h z).sf.abs_J_left ..).trans
      (mul_le_mul_of_nonneg_left hz dist_nonneg)) (abs_nonneg _)).trans_eq (by ring)

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Voice
