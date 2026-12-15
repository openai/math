module
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Profile.RasterLaws

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

/-- Profile in physical frequencies. -/
abbrev phys (i : Z.I) (f : ℝ → ℝ) (r : ℝ) : ℝ := f (Z.b i * r)

lemma radial (hf : Radial a f) (i : Z.I) : Radial a (phys Z i f) :=
  hf.dilate (Z.b_pos i)

/-- The inner stage. -/
abbrev frame (i : Z.I) (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    (Z.lab i).Screen I S :=
  (Z.lab i).raster I S a (phys Z i f)

lemma win :
    Z.win I S a f = Probe.pack Z.u (fun i => frame Z i I S a f) :=
  Z.win_def ..

lemma view {D : Cut} :
    Z.view D S a f =
      Probe.pack Z.u (fun i => (Z.lab i).layer D S a (phys Z i f)) := by
  rw [ScaledModel.view, win, ← Probe.pack_focus _ _ _ D.le]

abbrev ν (i : Z.I) (I : Sector) (S : Shape) : Measure ℝ :=
  (Z.lab i).μShape I S (Z.b i)

variable [Bose]

lemma ae_ν (i : Z.I) {p : ℝ → Prop} (h : ∀ᵐ r ∂logHaar, p r) :
    ∀ᵐ r ∂ν Z i I S, p r :=
  Measure.ae_sum_iff.mpr fun _ => ae_mono ((Z.lab i).bose.μ_le_logHaar _ _) h

lemma map (i : Z.I) :
    Measure.map (fun r => Z.b i * r) ((Z.lab i).μShape I S 1) = ν Z i I S := by
  unfold ν μShape
  rw [Measure.map_sum (by fun_prop)]
  congr 1; ext1
  rw [←(Z.lab i).bose.μ_mul _ _ (Z.b_pos i), div_mul_eq_mul_div, one_mul]

lemma integral_phys (i : Z.I) (f : ℝ → ℝ) :
    (∫ r, phys Z i f r ∂(Z.lab i).μShape I S 1) = ∫ r, f r ∂ν Z i I S := by
  rw [← map, (mul_me (Z.b_pos i)).integral_map]

lemma defect (i : Z.I) (hf : Radial a f) (hg : Radial a g) :
    (frame Z i I S a f).defect (frame Z i I S a g) =
      Asymptotic.const _ (cost (ν Z i I S) f g) := by
  unfold frame
  rw [raster_defect (radial Z hf i) (radial Z hg i)]
  exact congrArg _ (integral_phys Z i (fun r => max (f r - g r) 0))

lemma integrable_ν (hf : Integrable f logHaar) (i : Z.I) :
    Integrable f (ν Z i I S) := by
  unfold ν μShape
  let := Fintype.ofFinite S.D
  rw [Measure.sum_fintype]
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    hf.mono_measure ((Z.lab i).bose.μ_le_logHaar _ _)

lemma tendsto_ν (I : Sector) (S : Shape) (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ r, f r ∂ν Z i I S) Z.u
      (𝓝 (Nat.card S.D * I.mass * ∫ r, f r ∂logHaar)) := by
  unfold ν μShape
  let := Fintype.ofFinite S.D
  simp_rw [Measure.sum_fintype, integral_finsetSum_measure
    (fun _ _ => hf.mono_measure ((Z.lab _).bose.μ_le_logHaar _ _))]
  rw [mul_assoc, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine tendsto_finsetSum _ fun d _ => ?_
  exact Bose.tends_μ _ _ (Z.tendsto_b.atTop_div_const (by exact_mod_cast S.pos d)) hf

lemma win_const : Z.win I S a (fun _ => a) = Probe.tap (up a) := by
  rw [win]
  simp only [frame, raster_const, Probe.pack_tap]

lemma win_mono_ae (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S b g := by
  rw [win, win]
  refine Probe.pack_mono (.of_forall fun i => raster_mono_ae (radial Z hf i) (radial Z hg i) hab ?_)
  have hi := ae_ν (I := I) (S := S) Z i h
  rw [← map] at hi
  exact ae_of_ae_map (by fun_prop) hi

lemma win_sup (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊔ Z.win I S a g = Z.win I S a (fun r => max (f r) (g r)) := by
  rw [win, win, win, ← Probe.pack_sup]
  exact Probe.pack_congr (.of_forall fun i => raster_sup (radial Z hf i) (radial Z hg i))

lemma win_inf (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊓ Z.win I S a g = Z.win I S a (fun r => min (f r) (g r)) := by
  rw [win, win, win, ← Probe.pack_inf]
  exact Probe.pack_congr (.of_forall fun i => raster_inf (radial Z hf i) (radial Z hg i))

lemma win_raise (hf : Radial a f) (hab : a ≤ b) :
    Z.win I S a f ⊔ Probe.tap (up b) = Z.win I S b (fun r => max b (f r)) := by
  rw [← win_const Z, win, win, win, ← Probe.pack_sup]
  refine Probe.pack_congr (.of_forall fun i => ?_)
  unfold frame
  rw [raster_const, raster_raise (radial Z hf i) hab]

lemma win_res (hf : Radial a f) (h : J ≤ I) :
    (Z.win I S a f).res J = Z.win J S a f := by
  rw [win, win, ← Probe.pack_res _ _ h]
  exact Probe.pack_congr (.of_forall fun i => (Z.lab i).raster_laws.res (radial Z hf i) h)

lemma win_shift (hf : Radial a f) (t : ℝ) :
    (Z.win I S a f).shift (up t) = Z.win I S (a + t) (fun r => f r + t) := by
  rw [win, win, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => (Z.lab i).raster_laws.shift (radial Z hf i) _)

lemma tap_le_win (hf : Radial a f) : Probe.tap (up a) ≤ Z.win I S a f := by
  rw [← win_const Z]
  exact win_mono_ae Z (.const _) hf le_rfl (logHaar_ae_pos.mono fun _ hr => hf.le hr)

lemma view_shift {D : Cut} (hf : Radial a f) (t : ℝ) :
    (Z.view D S a f).shift (up t) = Z.view D S (a + t) (fun r => f r + t) := by
  rw [view, view, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => layer_shift (radial Z hf i) _)

lemma win_cap_μ (hf : Radial a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.mk Z.U (fun j => ∫ r, f r - a ∂ν Z j.1 I S) := by
  rw [← Probe.defect_tap_right (tap_le_win Z hf), ← win_const Z, win, win, Probe.defect_pack]
  simp_rw [defect Z _ hf (Radial.const _), cost_base _ hf, ← Asymptotic.mk_const]
  rw [Asymptotic.pack_mk]

lemma win_len_sub (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
    (Z.win I S a f).len - (Z.win I S a g).len =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - g r ∂logHaar) := by
  have eq : (Z.win I S a f).cap (up a) - (Z.win I S a g).cap (up a) =
      (Z.win I S a f).len - (Z.win I S a g).len := sub_sub_sub_cancel_right ..
  rw [← eq, win_cap_μ Z hf, win_cap_μ Z hg, ← Asymptotic.mk_sub, Asymptotic.mk_eq_const]
  apply ((tendsto_ν Z I S hi).comp Z.tendsto_fst).congr
  intro j
  rw [Function.comp_apply, ← integral_sub (integrable_base _ hf) (integrable_base _ hg)]
  simp

lemma win_hinge {s : ℝ} (hs : 0 < s) :
    Z.win I S a (fun r => max a (b - s / r)) =
      Probe.pack Z.u (fun i => (Z.lab i).query I S (up a) (up b) (s / Z.b i)) := by
  simp_rw [Z.win_def, ← div_div]
  exact Probe.pack_congr (.of_forall fun i => raster_line (div_pos hs (Z.b_pos i)))

end OAI.NumberTheory.Beal.ScaledModel.Zooming
