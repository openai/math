module

public import OAI.NumberTheory.BSD.C07.Profile.Law
public import OAI.NumberTheory.BSD.C07.Separator.Weights

/-! # Profile of the signal level event -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Separator
open Trial Set
open scoped Quaternion RealInnerProductSpace

variable {d : Dial} {B : Box} {m e r : ℝ}

private lemma threshold {t x : ℝ} (hell : 0 < d.ell) (hr : 0 < r)
    (hc : 0 < coeff d t x) (u : ℝ) :
    u < (e - r * (64*d.c) / coeff d t x) / d.ell ↔ r < signal d e t u x := by
  rw [signal, lt_div_iff₀ (mul_pos (by norm_num) d.c_pos), ← div_lt_iff₀ hc, lt_max_iff]
  have := d.c_pos
  rw [or_iff_left (not_lt.mpr (by positivity)), lt_div_iff₀ hell, mul_comm d.ell u]
  exact lt_sub_comm

public theorem shape (G : PhaseGroup) {v : ℍ} (hv : ‖v‖ ≤ 1)
    (hd : Tuned m B d) (he : low m B < e) (hr : r ∈ Ioo (base d e) (base d e + gap m)) :
    ∃ P : Profile G, P.Lsc ∧ P ≤ B.profile G ∧
      (∀ z : Z G, 100000000 ≤ m * ⟪v, (z.g : ℍ)⟫ → P z = B.profile G z) ∧
      (∀ z : Z G, m * ⟪v, (z.g : ℍ)⟫ ≤ -100000000 → P z = 0) ∧
      ∀ z u, (z,u) ∈ B.region G →
        (u < P z ↔ r < signal d e z.t u ⟪v, (z.g : ℍ)⟫) := by
  let c (z : Z G) := coeff d z.t ⟪v, (z.g : ℍ)⟫
  have hc z : 0 < c z := coeff_pos _ _ (abs_le.mp (dot_range hv (by simp))).1
  have he0 := hd.low_pos.trans he
  have hr0 := (base_pos d he0).trans hr.1
  let f z := (e - r * (64*d.c) / c z) / d.ell
  have hf : Continuous f := by
    refine (continuous_const.sub (continuous_const.div ?_ (fun z => (hc z).ne'))).div_const _
    unfold c
    fun_prop
  have hlevel z u : u < f z ↔ r < signal d e z.t u ⟪v, (z.g : ℍ)⟫ :=
    threshold hd.ell_pos hr0 (hc z) u
  let g z := min (B.profile G z) (max (f z) 0)
  have hl : LowerSemicontinuous g := LowerSemicontinuous.inf (B.profile_lsc G)
    (hf.max continuous_const).lowerSemicontinuous
  have hg z : 0 ≤ g z := le_min ((B.profile G).nonneg _) (le_max_right ..)
  have hg' z : g z ≤ B.profile G z := min_le_left ..
  refine ⟨(B.profile G).ofLE g hl.measurable hg hg', hl, hg', ?_, ?_, ?_⟩
  · intro z h
    change g z = _
    refine (hg' z).antisymm ?_
    by_cases hz : z ∈ B.band.zone G
    · refine le_min le_rfl (le_max_of_le_left ?_)
      rw [B.profile_of_mem hz]
      exact ((hlevel _ _).mpr (hr.2.trans (hd.signal_high he.le hz le_rfl h))).le
    · rw [B.profile_of_notMem hz]
      exact hg z
  · intro z h
    change g z = _
    refine le_antisymm ?_ (hg z)
    by_cases hz : z ∈ B.band.zone G
    · refine min_le_of_right_le (max_le ?_ le_rfl)
      rw [← not_lt, hlevel]
      exact ((hd.signal_low he0 hz le_rfl h).trans hr.1).not_gt
    · exact (hg' z).trans_eq (B.profile_of_notMem hz)
  · intro z u hz
    change _ < min _ _ ↔ _
    rw [B.profile_of_mem hz.1, lt_min_iff, and_iff_right hz.2.2,
      lt_max_iff, or_iff_left hz.2.1.not_gt, hlevel]

end OAI.NumberTheory.BSD.C07.Separator
