module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSignal
public import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalArrivals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI

/-!
# Light and causal arrival

The endpoint statement for geodesics implies the reception
statement for arbitrary causal paths in the attached region, via
achronality up to first face contact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
public section

open Set Filter Topology

namespace SmoothBranching.Lor

/-- Choose affine parameter on a future-endless causal path which
admits no timelike shortcut. -/
lemma Regular.null_param_endless [GeoAPI] [NormalAPI]
    {M : Mfd 4} {g : Lor M} {U : Set M} (hg : g.Regular 2 U)
    {I : Set ℝ} {a : ℝ} {γ : ℝ → M}
    (hI : I.OrdConnected) (ha : IsLeast I a)
    (hc : g.CausalOn γ I) (hm : MapsTo γ I U)
    (hnc : ∀ t ∈ I, ¬ g.Chron U (γ a) (γ t))
    (he : ∀ x ∈ U, ¬ Tendsto γ (upperEnd I) (𝓝 x)) :
    ∃ (p : Tangent M) (s : ℝ → ℝ), p.base = γ a ∧
      p.vec ≠ 0 ∧ g.IsCausal p ∧ g.normSq p = 0 ∧
      s a = 0 ∧ ContinuousOn s I ∧ MonotoneOn s I ∧
      EqOn (g.pos U p ∘ s) γ I ∧ s '' I = g.life U p ∩ Ici 0 ∧
      map s (upperEnd I) = upperEnd (g.life U p) := by
  have hne : ∃ t ∈ I, γ a ≠ γ t := by
    by_contra! h
    exact he _ (hm ha.1) (tendsto_const_nhds.congr' ((upperEnd_mem I).mono h))
  obtain ⟨p, s, hp, hv, hca, hz, hsa, hsc, hsm, hs⟩ := hg.null_param hI ha hc hm hnc hne
  have heq : EqOn (g.pos U p ∘ s) γ I := fun t ht => (hs t ht).2
  have h0 : 0 ∈ s '' I := ⟨_, ha.1, hsa⟩
  have sub : s '' I ⊆ g.life U p ∩ Ici 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hs t ht).1, hsa.ge.trans (hsm ha.1 ht (ha.2 ht))⟩
  have full : s '' I = g.life U p ∩ Ici 0 := by
    refine sub.antisymm ?_
    rintro t ⟨ht, ht0⟩
    by_contra miss
    have bd : t ∈ upperBounds (s '' I) := fun _ hx => le_of_not_gt fun h =>
      miss ((hI.isPreconnected.image s hsc).ordConnected.out h0 hx ⟨ht0, h.le⟩)
    have lub := isLUB_csSup ⟨_, h0⟩ ⟨_, bd⟩
    have hl : g.Lives U p (sSup (s '' I)) :=
      (g.life_ordConnected U p).out (sub h0).1 ht ⟨lub.1 h0, lub.2 bd⟩
    apply he _ hl.pos_mem
    have hs' : Tendsto s (upperEnd I) (𝓝 (sSup (s '' I))) := by
      refine tendsto_order.mpr ⟨?_, ?_⟩
      · intro _ hb
        obtain ⟨_, ⟨r, hr, rfl⟩, hr'⟩ := lub.exists_between hb
        filter_upwards [upperEnd_mem I, upperEnd_ge hr] with _ hx hx'
        exact hr'.1.trans_le (hsm hr hx hx')
      · exact fun _ hb => (upperEnd_mem I).mono fun _ hx =>
          lt_of_le_of_lt (lub.1 (mem_image_of_mem _ hx)) hb
    exact ((hl.continuousAt_path hg).tendsto.comp hs').congr' ((upperEnd_mem I).mono heq)
  refine ⟨p, s, hp, hv, hca, hz, hsa, hsc, hsm, heq, full, ?_⟩
  rw [← upperEnd_image hsm, full, upperEnd_inter_Ici (sub h0).1]

end SmoothBranching.Lor

namespace BlackHoleFormation
open SmoothBranching

open SmoothBranching.Lor SmoothBranching.Cau.Plus

lemma Reception.of_arrivals [GeoAPI] [NormalAPI]
    {N : Mfd 4} {c : Collar N}
    (h : c.Good) (up : c.h.PushUp c.D) (arrivals : c.Arrivals) : Reception c := by
  have aux {x y : N} (hx : x ∈ c.P) (hy : y ∈ c.D \ c.P)
      (hxy : c.h.Causal c.D x y) (hn : ¬ c.h.Chron c.D x y) :
      ∃ p : Tangent N, p.base = x ∧ c.g.IsCausal p ∧
        Tendsto (c.g.pos c.P p) (upperEnd (c.g.life c.P p)) (𝓝 y) := by
    obtain ⟨γ, hc, hm, rfl, rfl⟩ := hxy
    obtain ⟨b, hb, hf, hm'⟩ := firstExit hc.continuousOn zero_le_one h.regular.isOpen hx hy.2
    have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hb.1.le, hb.2⟩
    have hy' : γ b ∈ c.D \ c.P := ⟨hm hb', (h.regular.isOpen.frontier_eq ▸ hf).2⟩
    have hsub := Ico_subset_Icc_self.trans (Icc_subset_Icc (le_refl (0:ℝ)) hb.2)
    have ht : Tendsto γ (upperEnd (Ico 0 b)) (𝓝 (γ b)) := by
      rw [upperEnd_Ico hb.1]
      exact (hc.continuousOn b hb').mono_of_mem_nhdsWithin
        (mem_of_superset (Ico_mem_nhdsLT hb.1) hsub)
    have tail (t) (ht' : t ∈ Icc (0:ℝ) 1) : c.h.Causal c.D (γ t) (γ 1) :=
      hc.causal_of_le hm ht'.2 (Icc_subset_Icc ht'.1 le_rfl)
    have hnc : ∀ t ∈ Ico 0 b, ¬ c.g.Chron c.P (γ 0) (γ t) := by
      rw [h.same.chron]
      exact fun t ht' hγ => hn (up.left (hγ.mono h.subset) (tail t (hsub ht')))
    have := upperEnd_neBot (nonempty_Ico.mpr hb.1)
    obtain ⟨p, s, hp, _, hca, _, _, _, _, heq, _, hmap⟩ :=
      h.regular.null_param_endless ordConnected_Ico
        ⟨⟨le_rfl, hb.1⟩, fun _ hr => hr.1⟩ (h.same.causalOn.symm ▸ hc.mono hsub)
        hm' hnc (fun _ hz k => hy'.2 (tendsto_nhds_unique k ht ▸ hz))
    have ht' : Tendsto (c.g.pos c.P p) (upperEnd (c.g.life c.P p)) (𝓝 (γ b)) := by
      rw [← hmap, tendsto_map'_iff]
      exact ht.congr' ((upperEnd_mem _).mono fun _ hz => (heq hz).symm)
    have lasteq : γ b = γ 1 := by
      have push := (arrivals p (hp.symm ▸ hx) hca _ hy' ht').2.2 _ (tail b hb')
      rw [hp] at push
      exact by_contra (mt push hn)
    rw [lasteq] at ht'
    exact ⟨p, hp, hca, ht'⟩
  constructor
  · intro x y y' hx hy hne hxy hyy
    by_cases k : c.h.Chron c.D x y
    · exact up.left k hyy
    obtain ⟨p, rfl, hc, ht⟩ := aux hx hy hxy k
    exact (arrivals p hx hc _ hy ht).2.2 _ hyy hne
  · intro x y hx hy hxy hn
    obtain ⟨p, rfl, hc, ht⟩ := aux hx hy hxy hn
    obtain ⟨hl, hu, _⟩ := arrivals p hx hc _ hy ht
    refine ⟨p, rfl, hl, hu, ?_⟩
    have eq := upperEnd_inter_Ici (hu (show 0 ∈ Ici (0:ℝ) from self_mem_Ici))
    rwa [← eq, inter_eq_right.mpr hu, upperEnd_Ici] at ht

lemma Reception.of_sound [ArrivalsAPI] [GeoAPI] [NormalAPI]
    {N : Mfd 4} {c : Collar N} (h : c.Sound) (up : c.h.PushUp c.D) : Reception c :=
  .of_arrivals h.toGood up (ArrivalsAPI.arrivals h)

end BlackHoleFormation

end

end OAI.MathematicalPhysics.VacuumCollapse
