module

public import OAI.Analysis.Langlands.Age.Support
public import OAI.NumberTheory.Langlands.Profile.Zoom

/-!
# Compact age as a profile
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands

open Set TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {f g : Age G}

theorem Compact.hasCompactSupport (h : f.Compact) : HasCompactSupport (⇑f) := by
  obtain ⟨r, hr⟩ := h
  have hclosed : IsClosed {z : TimeGroup G | z.1.toAdd ∈ Icc (-r) r} :=
    isClosed_Icc.preimage (by fun_prop)
  have hcpt : IsCompact {z : TimeGroup G | z.1.toAdd ∈ Icc (-r) r} := by
    change IsCompact (Prod.fst ⁻¹' Icc (-r) r : Set (ℝ × G))
    simpa [prod_univ] using
      (isCompact_Icc (a := -r) (b := r)).prod
        (isCompact_univ (X := G))
  refine hcpt.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun z hz => ?_) hclosed
  exact of_not_not (fun hm => hz (hr z hm))

theorem Compact.profile_signal (h : f.Compact) : IsSignal (⇑f) where
  hasCompactSupport := h.hasCompactSupport
  measurable := f.measurable
  bdd := by simpa using f.bounded

open scoped Classical in
/-- Positive part as profile on compact support, zero by convention otherwise. -/
def toProfile (f : Age G) : Profile G :=
  if h : f.Compact then
    ⟨(f ⊔ 0 : Age G), (h.sup Compact.zero).profile_signal,
      fun _ => le_max_right _ _⟩ else 0

theorem coe_toProfile (hf : f.Compact) :
    (f.toProfile : TimeGroup G → ℝ) = ⇑(f ⊔ 0 : Age G) := by
  rw [toProfile, dite_eq_left hf]

theorem toProfile_apply (hf : f.Compact) (z) : f.toProfile z = max (f z) 0 := by
  rw [coe_toProfile hf]; rfl

theorem coe_toProfile_of_nonneg (hf : f.Compact) (hf0 : 0 ≤ f) :
    (f.toProfile : TimeGroup G → ℝ) = f := by
  rw [coe_toProfile hf, sup_eq_left.mpr hf0]

theorem toProfile_apply_of_nonneg (hf : f.Compact) (hf0 : 0 ≤ f) (z) : f.toProfile z = f z := by
  rw [coe_toProfile_of_nonneg hf hf0]

theorem jordan_toProfile (f : Age G) : f.toProfile.Jordan := by
  rw [Profile.Jordan]
  by_cases hf : f.Compact
  · rw [coe_toProfile hf]
    exact ae_cont _
  · rw [toProfile, dite_eq_right hf]
    exact Filter.Eventually.of_forall fun _ => continuousAt_const

theorem mass_toProfile (hf : f.Compact) (hf0 : 0 ≤ f) : f.toProfile.mass = H f := by
  rw [Profile.mass, coe_toProfile_of_nonneg hf hf0]; rfl

theorem moment_toProfile (hf : f.Compact) (hf0 : 0 ≤ f) : f.toProfile.moment = V f := by
  rw [Profile.moment, coe_toProfile_of_nonneg hf hf0]; rfl

theorem signal_toProfile_apply (hf : f.Compact) (hf0 : 0 ≤ f) (z) :
    f.toProfile.signal z = f.sig z := by
  rw [Profile.signal, Profile.weight_apply, coe_toProfile_of_nonneg hf hf0, sig_apply, rt]
  congr 2
  ring

theorem toProfile_mono (hf : f.Compact) (hg : g.Compact) (h : f ≤ g) :
    f.toProfile ≤ g.toProfile :=
  fun z => by
    rw [toProfile_apply hf, toProfile_apply hg]
    exact max_le_max (Age.le_iff.mp h z) le_rfl

@[simp] theorem toProfile_zero : (0 : Age G).toProfile = 0 := by
  ext z; rw [toProfile_apply_of_nonneg Compact.zero le_rfl]; rfl

theorem toProfile_add (hf : f.Compact) (hg : g.Compact)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) :
    (f + g).toProfile = f.toProfile + g.toProfile := by
  ext z
  rw [toProfile_apply_of_nonneg (hf.add hg) (add_nonneg hf0 hg0),
    Profile.add_apply, toProfile_apply_of_nonneg hf hf0, toProfile_apply_of_nonneg hg hg0]
  rfl

theorem toProfile_smul (hf : f.Compact) (c : NNReal) :
    ((c:ℝ) • f).toProfile = c • f.toProfile := by
  ext z
  rw [toProfile_apply (hf.smul _), Profile.smul_apply, smul_apply, toProfile_apply hf,
    mul_max_of_nonneg _ _ c.coe_nonneg, mul_zero]

theorem toProfile_sup (hf : f.Compact) (hg : g.Compact) :
    (f ⊔ g).toProfile = f.toProfile ⊔ g.toProfile := by
  ext z
  rw [toProfile_apply (hf.sup hg), sup_apply, Profile.sup_apply, toProfile_apply hf,
    toProfile_apply hg]
  simpa using (sup_sup_sup_comm (f z) (g z) 0 0)

theorem toProfile_inf (hf : f.Compact) (hg : g.Compact) :
    (f ⊓ g).toProfile = f.toProfile ⊓ g.toProfile := by
  ext z
  rw [toProfile_apply (hf.inf hg), inf_apply, Profile.inf_apply, toProfile_apply hf,
    toProfile_apply hg]
  exact sup_inf_right ..

@[simp] theorem toProfile_check (f : Age G) :
    f.check.toProfile = f.toProfile.dual := by
  by_cases hf : f.Compact
  · ext z
    rw [toProfile_apply hf.check, check_apply, Profile.dual_apply, toProfile_apply hf,
      div_eq_inv_mul, ← scale_inv, mul_max_of_nonneg _ _ (scale_pos _).le, mul_zero]
    rfl
  · have hg : ¬ f.check.Compact := fun h => hf (by simpa using h.check)
    rw [toProfile, dite_eq_right hg, toProfile, dite_eq_right hf]
    ext z
    simp

end OAI.Analysis.Langlands.Age
