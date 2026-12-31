module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Logarithmic measure

A cheap integral estimate for an integrand bounded against dt/t. For
instance our Bessel kernels have cancellations to be continuous at t=0,
but to estimate their integrals we may discard one power of decay there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

public section
noncomputable section

open scoped RealArith

open ZoomCalc

variable [Zoom] [GenericTheory] [IntegrationTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

include R in
private theorem price_logMeasure_sorted {a b : K} (ha : 0 ≤ a) (hab : a ≤ b)
    {p : ℝ} {f : K → A}
    (hl : LiftsOn f (Set.Icc a b)) (h : ∀ t ∈ Set.Icc a b, Price p (t • f t)) :
    Price p (∫ᶻ t in a..b, f t) := by
  have compact : CompactZ (Set.Icc a b) := by
    rw [← Set.uIcc_of_le hab, ← boxZ_set_k]
    exact (boxZ a b).compact_set
  obtain ⟨m, hm⟩ := compact.exists_price_image hl
  have res {s : Set K} (hs : s ⊆ Set.Icc a b) : LiftsOn f s := by
    obtain ⟨g, hg⟩ := hl
    exact ⟨g, fun _ hx => hg (hs hx)⟩
  -- ordinary dt estimate on subintervals
  have est {x y : K} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
      {p q : ℝ} (py : Price p y) (pf : ∀ t ∈ Set.Icc x y, Price q (f t)) :
      Price (p + q) (∫ᶻ t in x..y, f t) := by
    apply price_integralZ_finite
    · rw [boxZ_mass_k]
      exact py.sub (py.of_le (ha.trans hax) hxy)
    · apply res
      rw [boxZ_set_k, Set.uIcc_of_le hxy]
      exact Set.Icc_subset_Icc hax hyb
    · rw [boxZ_set_k, Set.uIcc_of_le hxy]
      exact pf
  -- Split geometrically with ratio of arbitrarily small positive price.
  apply Price.close
  intro q hq
  suffices aux : ∀ (n : ℕ) (d : ℝ), q - m - d ≤ n • (p-q) →
      ∀ y ∈ Set.Icc a b, Price d y → Price q (∫ᶻ t in a..y, f t) by
    obtain ⟨d, hd⟩ := exists_price b
    obtain ⟨n, hn⟩ := Archimedean.arch (q - m - d) (sub_pos.mpr hq)
    exact aux n d hn b ⟨hab, le_rfl⟩ hd
  intro n
  induction n with
  | zero =>
    intro d hd y hy py
    rw [zero_smul] at hd
    have sub := Set.Icc_subset_Icc (show a ≤ a from le_rfl) hy.2
    exact (est le_rfl hy.1 hy.2 py fun t ht => hm t (sub ht)).mono (by rarith [hd])
  | succ n ih =>
    intro d hd y hy py
    let e := d + (p-q)
    have small := ih e (by rw [succ_nsmul] at hd; unfold e; rarith [hd])
    rcases le_total y (mon e) with hye | hey
    · exact small y hy ((Price.mon e).of_le (ha.trans hy.1) hye)
    have large {x} (hax : a ≤ x) (hxy : x ≤ y) (hex : mon e ≤ x) :
        Price q (∫ᶻ t in x..y, f t) := by
      rw [show q = d + (-e + p) by unfold e; ring]
      apply est hax hxy hy.2 py
      intro t ht
      have lt : Low e t := (ExactPrice.mon e).low.of_abs_le (by
        rw [abs_of_pos (mon_pos e)]
        exact (hex.trans ht.1).trans (le_abs_self t))
      rw [← inv_smul_smul₀ lt.ne_zero (f t)]
      exact lt.inv.smul (h t (Set.Icc_subset_Icc hax hy.2 ht))
    rcases le_total (mon e) a with hea | hae
    · exact large le_rfl hy.1 hea
    rw [← boxZ_add_k (b := mon e)]
    · exact (small _ ⟨hae, hey.trans hy.2⟩ (Price.mon _)).add (large hae hey le_rfl)
    · apply res
      rw [Set.uIcc_of_le hae, Set.uIcc_of_le hey]
      exact Set.union_subset (Set.Icc_subset_Icc le_rfl (hey.trans hy.2))
        (Set.Icc_subset_Icc hae hy.2)

/-- Price integral estimate as for integration with logarithmic measure. -/
theorem price_logMeasure {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℝ} {f : K → A}
    (hl : LiftsOn f (Set.uIcc a b)) (h : ∀ t ∈ Set.uIcc a b, Price p (t • f t)) :
    Price p (∫ᶻ t in a..b, f t) := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hl h
    exact price_logMeasure_sorted ha hab hl h
  · rw [Set.uIcc_comm] at hl h
    rw [boxZ_symm_k hl]
    rw [Set.uIcc_of_le hba] at hl h
    exact (price_logMeasure_sorted hb hba hl h).neg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
