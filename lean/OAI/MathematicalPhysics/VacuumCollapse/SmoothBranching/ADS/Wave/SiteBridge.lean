module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# More on site sums

Build the `SiteTheory` and record reindexing and positivity results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open Ultra ZoomCalc

theorem makeSiteTheory [GenericTheory] : SiteTheory where
  siteZ_samples := Site.rule_valid.samples
  read h := Site.rule_valid.samples.reads h
  price hm hf hp := by
    let : siteZ.Finite := Site.rule_valid.finite Site.compact
    rw [add_comm]
    exact price_integralZ_finite hm hf (fun i _ => hp i)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.makeSiteTheory

variable [Request] [Design] [Block] [Loom] [SiteTheory]

theorem lifts_site_symm {e : Site ≃ Site} (he : Lifts e) : Lifts e.symm := by
  obtain ⟨g, hg⟩ := he
  refine ⟨fun x => ∑ n ∈ Finset.range (Site.stop + 1),
    (if round (g n) = round x then (n : ℝ) else 0), fun i _ x hx => ?_⟩
  have h : Site.Ticks (fun j => if e j = i then (j : K) else 0)
      (fun n => if round (g n) = round x then (n : ℝ) else 0) :=
    fun j => reads_ite (Site.eq_ev (hg (Set.mem_univ _) j.reads_tick) hx) j.reads_tick .zero
  have hr := h.reads_siteZ
  rw [siteZ_single (e.symm i), ite_eq_left (e.apply_symm_apply i)] at hr
  · exact hr
  · exact fun j hj => ite_eq_right (fun h => hj (e.eq_symm_apply.mpr h))

variable [GenericTheory]

instance : siteZ.Pos := pos_of_mass_nonneg siteZ_mass_pos.le

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem integral_siteZ_reindex (f : Site → A) (e : Site ≃ Site) (hf : Lifts f) (he : Lifts e) :
    ∫ᶻ i, f (e i) ∂siteZ = integralZ siteZ f := by
  let g (i j : Site) := if e i = j then f j else 0
  calc
    _ = ∫ᶻ i, (∫ᶻ j, g i j ∂siteZ) ∂siteZ := integralZ_congr fun i _ => by
      rw [siteZ_single (e i) (fun _ h => ite_eq_right (Ne.symm h))]
      exact (ite_eq_left rfl).symm
    _ = ∫ᶻ j, (∫ᶻ i, g i j ∂siteZ) ∂siteZ := by
      obtain ⟨r, hr⟩ := hf
      obtain ⟨s, hs⟩ := he
      apply integralZ_swap_finite
      exact ⟨fun x => if round (s x.1) = round x.2 then r x.2 else 0,
        fun _ _ _ hx => reads_ite (Site.eq_ev (hs (Set.mem_univ _) hx.fst) hx.snd)
          (hr (Set.mem_univ _) hx.snd) .zero⟩
    _ = _ := integralZ_congr fun j _ => by
      simp_rw [g, ← e.eq_symm_apply]
      exact siteZ_spike _ _

end

section
variable {f g : Site → K}

theorem siteZ_mono (hf : Lifts f) (hg : Lifts g) (h : ∀ i, f i ≤ g i) :
    integralZ siteZ f ≤ integralZ siteZ g :=
  integralZ_mono_finite siteZ_mass_pos.le hf hg (fun i _ => h i)

theorem siteZ_nonneg (hf : Lifts f) (h : ∀ i, 0 ≤ f i) :
    0 ≤ integralZ siteZ f :=
  integralZ_nonneg (hf.integrableZ _) (fun i _ => h i)

theorem le_siteZ (hf : Lifts f) (h : ∀ i, 0 ≤ f i) (i : Site) :
    f i ≤ integralZ siteZ f := by
  rw [← siteZ_spike i (f i)]
  refine siteZ_mono ?_ hf (fun j => ?_)
  · exact ⟨fun x => if round x = round (rep i) then rep (f i) else 0,
      fun _ _ _ hx => reads_ite (Site.eq_ev hx (.rep i)) (.rep _) .zero⟩
  · split
    · subst j; exact le_rfl
    · exact h j

theorem siteZ_zero_iff (hf : Lifts f) (h : ∀ i, 0 ≤ f i) :
    integralZ siteZ f = 0 ↔ ∀ i, f i = 0 := by
  refine ⟨fun h0 i => ((le_siteZ hf h i).trans h0.le).antisymm (h i), fun h0 => ?_⟩
  rw [funext h0, integralZ_zero]

theorem siteZ_pos_iff (hf : Lifts f) (h : ∀ i, 0 ≤ f i) :
    0 < integralZ siteZ f ↔ ∃ i, 0 < f i := by
  rw [(siteZ_nonneg hf h).lt_iff_ne', Ne, siteZ_zero_iff hf h, not_forall]
  exact exists_congr (fun i => (h i).lt_iff_ne'.symm)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
