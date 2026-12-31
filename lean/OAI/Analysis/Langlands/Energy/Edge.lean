module

public import OAI.Analysis.Langlands.Energy.Clean

/-! Edit boundaries of piecewise slots. -/

public section
namespace OAI.Analysis.Langlands.Energy

open NumberTheory.Langlands

noncomputable section
open scoped Topology
open _root_.MeasureTheory TimeGroup Real Set Filter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {α : Type*}

def edge (label : TimeGroup G → α) (u : ℝ) (s : Set (TimeGroup G))
    (t : Finset ℝ) (x ℓ : ℝ) : Set (TimeGroup G) :=
  {w | w ∈ band x 1 ∧ ∃ z ∈ s, label (w*z) ≠ label w} ∪
  ⋃ r ∈ insert x (insert (x+ℓ) t), band (r - exp (-u)) (2 * exp (-u))

variable {label : TimeGroup G → α} {u : ℝ} {s : Set (TimeGroup G)}

lemma Tidy.edge_le (h : Tidy label u s) (t : Finset ℝ) (x ℓ : ℝ) :
    kappa G (edge label u s t x ℓ) ≤ ENNReal.ofReal ((2*t.card + 5) * exp (-u)) := by
  let R := insert x (insert (x+ℓ) t)
  unfold edge
  refine (measure_union_le ..).trans ?_
  refine (add_le_add (h.stable _) (measure_biUnion_finset_le ..)).trans ?_
  simp only [kappa_band, Finset.sum_const, nsmul_eq_mul]
  have hR : R.card ≤ t.card + 2 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) 1)
  rw [show (2*t.card + 5) * exp (-u) = exp (-u) + (t.card+2 : ℕ) * (2 * exp (-u)) by
      push_cast; ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.mpr hR) _)

lemma Tidy.edge_step (h : Tidy label u s) {t x ℓ a f} (hf : Piece label t x ℓ a f)
    (hℓ : ℓ ≤ 1) {w} (hw : w ∉ edge label u s t x ℓ) {z} (hz : z ∈ s) :
    f w = f (w*z) ∨ f w * exp w.1.toAdd = f (w*z) * exp (w*z).1.toAdd := by
  have ht := abs_le.mp (h.short z hz)
  have he : (w*z).1.toAdd = w.1.toAdd + z.1.toAdd := rfl
  have side (r) (hr : r ∈ insert x (insert (x+ℓ) t)) :
      w.1.toAdd < r ∧ (w*z).1.toAdd < r ∨ r < w.1.toAdd ∧ r < (w*z).1.toAdd := by
    have hbad : w.1.toAdd ∉ Icc (r-exp (-u)) (r-exp (-u) + 2 * exp (-u)) :=
      fun hx ↦ hw (Or.inr (mem_iUnion₂.mpr ⟨r,hr,hx⟩))
    by_cases hj : r-exp (-u) ≤ w.1.toAdd
    · have := lt_of_not_ge (fun hl ↦ hbad ⟨hj,hl⟩)
      right; constructor <;> linarith
    · left; constructor <;> linarith
  rcases side x (by simp) with h₁|h₁
  · left
    exact (not_ne_iff.mp (fun h ↦ h₁.1.not_ge (hf.band.2 _ h).1)).trans
      (not_ne_iff.mp (fun h ↦ h₁.2.not_ge (hf.band.2 _ h).1)).symm
  rcases (side (x+ℓ) (by simp)).symm with h₂|h₂
  · left
    exact (not_ne_iff.mp (fun h ↦ h₂.1.not_ge (hf.band.2 _ h).2)).trans
      (not_ne_iff.mp (fun h ↦ h₂.2.not_ge (hf.band.2 _ h).2)).symm
  have hb : w ∈ band x 1 := ⟨h₁.1.le, h₂.1.le.trans (by linarith)⟩
  have hl : label (w*z) = label w :=
    of_not_not fun hn ↦ hw (Or.inl ⟨hb,z,hz,hn⟩)
  rcases le_total w.1.toAdd (w*z).1.toAdd with ht|ht
  · refine hf.step _ _ hl.symm h₁.1 ht h₂.2 fun r hr hr' ↦ ?_
    exact (side r (by simp [hr])).elim (fun h ↦ h.2.not_ge hr'.2) (fun h ↦ h.1.not_ge hr'.1)
  · refine (hf.step _ _ hl h₁.2 ht h₂.1 ?_).imp Eq.symm Eq.symm
    exact fun r hr hr' ↦
      (side r (by simp [hr])).elim (fun h ↦ h.1.not_ge hr'.2) (fun h ↦ h.2.not_ge hr'.1)

lemma Tidy.continuousAt (h : Tidy label u s) {t x ℓ a f} (hf : Piece label t x ℓ a f)
    (hℓ : ℓ ≤ 1) {w} (hw : w ∉ edge label u s t x ℓ) :
    ContinuousAt f w := by
  let g := fun v : TimeGroup G ↦ f w * exp w.1.toAdd / exp v.1.toAdd
  have hg : Tendsto g (𝓝 w) (𝓝 (f w)) := by
    rw [show f w = g w by dsimp [g]; field_simp]
    exact (show Continuous g from continuous_const.div (by fun_prop) (fun _ ↦ exp_ne_zero _)).continuousAt
  have hq : Tendsto (fun v ↦ w⁻¹ * v) (𝓝 w) (𝓝 1) := by
    simpa using (show Continuous (fun v ↦ w⁻¹ * v) by fun_prop).tendsto w
  intro U hU
  change ∀ᶠ v in 𝓝 w, f v ∈ U
  filter_upwards [hg hU, hq h.nhds] with v hv hv'
  have := h.edge_step hf hℓ hw hv'
  rw [mul_inv_cancel_left] at this
  rcases this with hh|hh
  · rw [← hh]
    exact mem_of_mem_nhds hU
  · rw [show f v = g v from (eq_div_iff (exp_ne_zero _)).mpr hh.symm]
    exact hv

lemma Clean.jordan {Ω A L} (h : Clean Ω label A L)
    {t x ℓ a f} (hf : Piece label t x ℓ a f) (hℓ : ℓ ≤ 1) :
    f.Jordan := by
  rw [Profile.Jordan, ae_iff]
  have hl : Tendsto (fun u ↦ ENNReal.ofReal ((2*t.card + 5) * exp (-u))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_exp_neg_atTop_nhds_zero.const_mul (2*(t.card : ℝ) + 5))
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto hl ?_)
  filter_upwards [eventually_ge_atTop 1] with u hu
  obtain ⟨s,hs,-⟩ := h.tidy u hu
  refine le_trans (measure_mono ?_) (hs.edge_le t x ℓ)
  exact fun _ hz ↦ by_contra fun h' ↦ hz (hs.continuousAt hf hℓ h')

end
end OAI.Analysis.Langlands.Energy
