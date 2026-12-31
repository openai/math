module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoEnd
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCauchy -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalEndpoints -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular

-- internal

/-!
# More on the Cauchy split

Complements to `Cauchy`: crossing through the Cauchy set between ordered
points on opposite sides, and reaching the appropriate side on endless curves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.Cauchy

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {S : ST} {p q : S} {A : Set S} {I : Set ℝ} {x : ℝ → S}

lemma backward (h : S.Cauchy A) (hs : S.Regular 1) (ho : S.Open) (hc : S.SC)
    (hx : S.Causal x I) (hi : I.OrdConnected) (hne : I.Nonempty)
    (ht : ¬ S.Ends x (botOf I)) :
    ∃ t ∈ I, x t ∈ S.rev.J A := /-impl-/ by
  by_contra! hn
  have hm : MapsTo x I (S.J A) := by
    intro t ht
    have : x t ∈ S.J A ∪ S.rev.J A := by rw [h.union hs ho hc]; exact hx.maps ht
    exact this.resolve_right (hn t ht)
  have hr := hs.sub (h.thickSub_J hs ho hc)
  obtain ⟨p, hp, hlim⟩ := (h.based hs ho hc).ends_botOf ((sub_causal hs hr).mpr ⟨hx, hm⟩) hi hne
  exact ht ⟨p, hp.1, hlim⟩

lemma forward (h : S.Cauchy A) (hs : S.Regular 1) (ho : S.Open) (hc : S.SC)
    (hx : S.Causal x I) (hi : I.OrdConnected) (hne : I.Nonempty)
    (ht : ¬ S.Ends x (topOf I)) :
    ∃ t ∈ I, x t ∈ S.J A := /-impl-/ by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, cf, mf, rf, -, -, htop⟩ := exists_reparam hi ha
  have mem (t) : f t ∈ I := rf ▸ mem_range_self t
  have hr : S.rev.Causal (fun t => x (f (-t))) univ :=
    hx.comp_rev hs (cf.comp continuous_neg).continuousOn (fun _ _ => mem _)
      (fun _ _ _ _ h => mf (neg_le_neg h))
  have hn : ¬ S.rev.Ends (fun t => x (f (-t))) (botOf univ) := by
    rw [botOf_univ]
    rintro ⟨p, hp, hy⟩
    apply ht
    refine ⟨p, hp, ?_⟩
    rw [← htop, tendsto_map'_iff]
    simpa only [Function.comp_def, neg_neg] using! hy.comp tendsto_neg_atTop_atBot
  obtain ⟨t, -, hy⟩ := (h.rev hs).backward hs.rev ho hc hr ordConnected_univ univ_nonempty hn
  rw [J_rev_rev] at hy
  exact ⟨f (-t), mem _, hy⟩

lemma cross (h : S.Cauchy A) (hs : S.Regular 1) (ho : S.Open) (hc : S.SC)
    (hpq : S.Le p q) (hp : p ∈ S.rev.J A) (hq : q ∈ S.J A) :
    ∃ r ∈ A, S.Le p r ∧ S.Le r q := /-impl-/ by
  exact h.cross_aux hs ho hc hpq hp hq

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.Cauchy
