module

public import OAI.Analysis.Langlands.Age.Atoms
public import OAI.Analysis.Langlands.Age.Jump
import OAI.NumberTheory.Langlands.EnergyLimit

/-!
# Fixed-level spectral finiteness

Extend jump continuity to arbitrary profiles via spectral lower semicontinuity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Real ENNReal Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Complexified signal. -/
def song (f : Age G) : TimeGroup G → ℂ := fun z => f.sig z

theorem int_song (f : Age G) : Integrable f.song (kappa G) :=
  f.regular.integrable.ofReal

@[simp] theorem song_zero : (0 : Age G).song = 0 := by ext; simp [song]

@[simp] theorem song_add (f g : Age G) : (f + g).song = f.song + g.song := by ext; simp [song]
@[simp] theorem song_sub (f g : Age G) : (f - g).song = f.song - g.song := by ext; simp [song]

theorem song_smul (c : ℝ) (f : Age G) : (c • f).song = (c:ℂ) • f.song := by ext; simp [song]

variable (μ : UDual G → Measure ℝ)

/-- Extended spectral energy. -/
def cost (f : Age G) : ℝ≥0∞ := spectralEnergy μ f.song

/-- Normalized frequency mass measure (corresponding to `modeZ`). -/
def mass (ρ : UDual G) : Measure ℝ :=
  ENNReal.ofReal (ρ.dim / (2 * π)) • μ ρ

/-- Realizes spectral energy. -/
def Score.Hears (M : Score G) : Prop :=
  ∀ f : Age G, cost μ f = ENNReal.ofReal (M.Q f)

/-- Regularity hypothesis for the spectrum (derived here). -/
structure Mild : Prop where
  finite (f : Age G) : cost μ f ≠ ∞
  fades (f : ℕ → Age G) : Fades f → Tendsto (fun i => cost μ (f i)) atTop (𝓝 0)

theorem cost_le_liminf_trunc (f : Age G) :
    cost μ f ≤ liminf (fun i : ℕ => cost μ (f.trunc i)) atTop := by
  apply spectralEnergy_lsc μ (fun i : ℕ => (f.trunc i).int_song) f.int_song
  simpa only [sig_sub, Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs, song, ← Complex.ofReal_sub] using (fades_trunc f).tendsto_sig

@[simp] theorem cost_zero : cost μ 0 = 0 := by simp [cost]

theorem cost_smul (c : ℝ) (f : Age G) :
    cost μ (c • f) = ENNReal.ofReal (c^2) * cost μ f := by
  rw [cost, song_smul, spectralEnergy_smul, cost,
    ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs]

theorem cost_sub_le (f g : Age G) :
    cost μ (f - g) ≤ 2 * (cost μ f + cost μ g) := by
  unfold cost
  rw [song_sub, ← spectralEnergy_parallelogram μ f.int_song g.int_song]
  exact le_add_self

theorem mild_of_jump {Ω : Measure (TimeGroup G)} (ht : LogTail Ω)
    (hj : HasJumpFormula (fun F => spectralEnergy μ (fun z => F z)) Ω) :
    Mild μ := by
  have tpos (f : ℕ → Age G) (h : Fades f) (hf : ∀ i, 0 ≤ f i) :
      Tendsto (fun i => cost μ (f i)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => False.elim ((not_lt_of_ge bot_le) ha), fun b hb => ?_⟩
    obtain ⟨c,hc,l⟩ := exists_between hb
    have step i : ∃ n : ℕ, cost μ ((f i).trunc n) < c → cost μ (f i) < b := by
      by_cases p : cost μ (f i) < b
      · exact ⟨0,fun _ => p⟩
      obtain ⟨n,hn⟩ := (eventually_lt_of_lt_liminf
        ((l.trans_le (le_of_not_gt p)).trans_le (cost_le_liminf_trunc μ (f i)))).exists
      exact ⟨n,fun k => False.elim (k.asymm hn)⟩
    choose n hn using step
    have t : Tendsto (fun i => cost μ ((f i).trunc (n i))) atTop (𝓝 0) :=
      Fades.energy_compact_nonneg (f := fun i => (f i).trunc (n i)) (h.cut _)
        (fun i => (f i).compact_trunc _) (fun i => cut_nonneg _ (hf i)) ht hj
    exact (t.eventually (gt_mem_nhds hc)).mono hn
  have t (f : ℕ → Age G) (h : Fades f) :
      Tendsto (fun i => cost μ (f i)) atTop (𝓝 0) := by
    have tp := tpos _ h.pos (fun _ => le_sup_right)
    have tn := tpos _ h.neg.pos (fun _ => le_sup_right)
    have l := ENNReal.Tendsto.const_mul (a := 2) (tp.add tn) (Or.inr (by simp))
    rw [add_zero, mul_zero] at l
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => bot_le) (fun i => ?_)
    exact (congrArg (cost μ) (posPart_sub_negPart (f i)).symm).le.trans (cost_sub_le μ _ _)
  refine ⟨fun f hf => ?_,t⟩
  have tc : Tendsto (fun i : ℕ => (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  obtain ⟨i,hi,hl⟩ := ((eventually_gt_atTop 0).and
    ((t _ (fades_line tc f)).eventually (gt_mem_nhds ENNReal.zero_lt_top))).exists
  rw [cost_smul, hf, ENNReal.mul_top (by positivity)] at hl
  exact hl.false


theorem cost_congr {f g : Age G} (h : ⇑f =ᵐ[kappa G] ⇑g) : cost μ f = cost μ g := by
  apply spectralEnergy_congr
  filter_upwards [h] with z hz
  simp [song, sig_apply, hz]

@[simp] theorem cost_check (f : Age G) : cost μ f.check = cost μ f := by
  have h := spectralEnergy_conj_inv μ f.int_song
  unfold cost song
  unfold song at h
  simpa using h

@[simp] theorem cost_left (f : Age G) (x) : cost μ (f.left x) = cost μ f := by
  have h := spectralEnergy_mul_left μ f.int_song x⁻¹
  unfold cost song
  unfold song at h
  simpa using h

@[simp] theorem cost_right (f : Age G) (x) : cost μ (f.right x) = cost μ f := by
  have h := spectralEnergy_mul_right μ f.int_song x⁻¹
  unfold cost song
  unfold song at h
  simpa using h

namespace Score.Hears

variable {μ} {M : Score G}

theorem Q_eq (h : M.Hears μ) (f : Age G) : M.Q f = (cost μ f).toReal := by
  rw [h f, ENNReal.toReal_ofReal (M.Q_nonneg _)]

theorem Q_check (h : M.Hears μ) (f : Age G) : M.Q f.check = M.Q f := by simp [h.Q_eq]
theorem Q_left (h : M.Hears μ) (f : Age G) (x) : M.Q (f.left x) = M.Q f := by simp [h.Q_eq]
theorem Q_right (h : M.Hears μ) (f : Age G) (x) : M.Q (f.right x) = M.Q f := by simp [h.Q_eq]

theorem congr_ae (h : M.Hears μ) {f g : Age G} (e : ⇑f =ᵐ[kappa G] ⇑g) :
    M.vec f = M.vec g := by
  rw [← sub_eq_zero, ← map_sub, ← Null, ← Q_eq_zero, h.Q_eq,
    cost_congr μ (g := 0) (by filter_upwards [e] with z hz; simp [hz])]
  simp

theorem vec_zero (h : M.Hears μ) (hm : Mild μ) {f : ℕ → Age G} (hf : Fades f) :
    Tendsto (fun i => M.vec (f i)) atTop (𝓝 0) := by
  have t := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hm.fades f hf)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, ← h.Q_eq, Q, div_mul_cancel₀ _ (two_ne_zero' ℝ),
    ENNReal.toReal_zero, zero_mul, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (t.mul_const 2).sqrt

theorem vec (h : M.Hears μ) (hm : Mild μ) {f : ℕ → Age G} {g}
    (hf : Fades (fun i => f i - g)) :
    Tendsto (fun i => M.vec (f i)) atTop (𝓝 (M.vec g)) := by
  simpa using (h.vec_zero hm hf).add_const (M.vec g)

theorem converges (h : M.Hears μ) (hm : Mild μ) {f : ℕ → Age G} {g}
    (hf : Fades (fun i => f i - g)) : M.Converges f g where
  bounded := by simpa using (hf.toSteady.add (steady_const g)).bounded
  horiz := hf.tendsto_H
  vert := hf.tendsto_V
  vec := h.vec hm hf

theorem converges_of_H (h : M.Hears μ) (hm : Mild μ) {f : ℕ → Age G} {g}
    (hf : Steady f) (ht : Tendsto (fun i => H (|f i - g|)) atTop (𝓝 0)) :
    M.Converges f g := by
  have step p (hp : Tendsto p atTop atTop) :=
    ((hf.sub (steady_const g)).comp p).subseq_fades (ht.comp hp)
  refine ⟨hf.bounded, ht, tendsto_of_subseq_tendsto ?_, tendsto_of_subseq_tendsto ?_⟩
  · intro p hp
    obtain ⟨q,-,hq⟩ := step p hp
    exact ⟨q,hq.tendsto_V⟩
  · intro p hp
    obtain ⟨q,-,hq⟩ := step p hp
    exact ⟨q,h.vec hm hq⟩


theorem continuous_left (h : M.Hears μ) (hm : Mild μ) (f : Age G) :
    Continuous (fun x => M.vec (f.left x)) := by
  refine continuous_iff_seqContinuous.mpr fun {x l} hx => h.vec hm ?_
  obtain ⟨R,hR⟩ := (show Tendsto (fun i => (x i).1.toAdd) atTop (𝓝 l.1.toAdd)
    from (continuous_fst.tendsto l).comp hx).abs.bddAbove_range
  refine ⟨((steady_const f).left (fun i => hR (mem_range_self i))).sub (steady_const _), ?_⟩
  filter_upwards [(measurePreserving_mul_left _ l⁻¹).quasiMeasurePreserving.ae f.ae_cont] with z hz
  have t : Tendsto (fun i => f ((x i)⁻¹ * z)) atTop (𝓝 (f (l⁻¹ * z))) :=
    hz.tendsto.comp (hx.inv.mul_const z)
  simpa [left_apply] using
    ((((continuous_rt.tendsto _).comp hx).inv₀ (rt_pos _).ne').mul t).sub_const
      ((rt l)⁻¹ * f (l⁻¹ * z))

theorem continuous_right (h : M.Hears μ) (hm : Mild μ) (f : Age G) :
    Continuous (fun x => M.vec (f.right x)) := by
  refine continuous_iff_seqContinuous.mpr fun {x l} hx => h.vec hm ?_
  obtain ⟨R,hR⟩ := (show Tendsto (fun i => (x i).1.toAdd) atTop (𝓝 l.1.toAdd)
    from (continuous_fst.tendsto l).comp hx).abs.bddAbove_range
  refine ⟨((steady_const f).right (fun i => hR (mem_range_self i))).sub (steady_const _), ?_⟩
  filter_upwards [(measurePreserving_mul_right _ l⁻¹).quasiMeasurePreserving.ae f.ae_cont] with z hz
  have t : Tendsto (fun i => f (z * (x i)⁻¹)) atTop (𝓝 (f (z * l⁻¹))) :=
    hz.tendsto.comp (hx.inv.const_mul z)
  simpa [right_apply] using
    ((((continuous_rt.tendsto _).comp hx).inv₀ (rt_pos _).ne').mul t).sub_const
      ((rt l)⁻¹ * f (z * l⁻¹))

end Score.Hears

end OAI.Analysis.Langlands.Age
