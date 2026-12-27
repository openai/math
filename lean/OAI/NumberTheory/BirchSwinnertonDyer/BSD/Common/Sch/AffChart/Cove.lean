module
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Meromorphicity along analytic families

On a connected domain in ℂ, an analytic family hitting a chart
is in it generically and chart coordinates pull back to meromorphic functions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffChart

open Set Filter Metric
open scoped Topology

variable {R : Type} [CommRing R] {X : Sch R} {f : R →+* ℂ}
variable (c d : X.AffChart) {x : X.pt f}

/-- Transition denominator. -/
lemma overlap (hc : c.contains x) (hd : d.contains x) :
    ∃ s, d.coord s x ≠ 0 ∧
      (∀ y : X.pt f, d.contains y → d.coord s y ≠ 0 → c.contains y) ∧
      ∀ a, ∃ b, ∃ n : ℕ, ∀ y : X.pt f, d.contains y → d.coord s y ≠ 0 →
        c.coord a y = d.coord b y / d.coord s y ^ n := by
  obtain ⟨s,hs,he⟩ := d.exists_away_le hd ((c.contains_iff _).mp hc)
  have le : d.away s ≤ c := he
  have away (y : X.pt f) (hy : d.contains y) (hne : d.coord s y ≠ 0) :
      (d.away s).contains y := by
    rw [d.coord_of_contains hy] at hne
    exact (d.contains_away_iff s hy).mpr (isUnit_iff_ne_zero.mpr hne)
  refine ⟨s, by rw [d.coord_of_contains hd]; exact hs.ne_zero,
    fun y hy hne => contains_mono le (away y hy hne), fun a => ?_⟩
  obtain ⟨n,b,h⟩ := IsLocalization.Away.surj (S := Localization.Away s) s (res le a)
  refine ⟨b,n, fun y hy hne => ?_⟩
  have hw := away y hy hne
  rw [eq_div_iff (pow_ne_zero _ hne), c.coord_of_contains (contains_mono le hw),
    d.coord_of_contains hy, d.coord_of_contains hy, lift_mono le hw,
    lift_mono (d.away_le s) hw]
  simp only [RingHom.comp_apply, ← map_pow, ← map_mul]
  apply congrArg
  rw [map_pow, res_away]
  exact h

variable {U : Set ℂ} {p : ℂ → X.pt f} {a : ℂ}

lemma meromorphicAt
    (h : ∀ᶠ z in 𝓝 a, X.AnalyticPtAt p z)
    (hc : ∃ᶠ z in 𝓝 a, c.contains (p z)) :
    (∀ᶠ z in 𝓝[≠] a, c.contains (p z)) ∧
      ∀ s, MeromorphicAt (fun z => c.coord s (p z)) a := by
  obtain ⟨d,hd⟩ := X.exists_affChart_contains (p a)
  have hboth := h.and (((d.analyticPtAt_iff hd).mp h.self_of_nhds).1)
  obtain ⟨r,hr,hb⟩ := nhds_basis_ball.eventually_iff.mp hboth
  have ha := mem_ball_self (x:=a) hr
  obtain ⟨b,hcb,hbr⟩ := (hc.and_eventually (ball_mem_nhds a hr)).exists
  obtain ⟨t,ht,he,hf⟩ := c.overlap d hcb (hb hbr).2
  have an (s) : AnalyticOnNhd ℂ (fun z => d.coord s (p z)) (ball a r) :=
    fun _ hz => (hb hz).1.coord d (hb hz).2 s
  have nz := ((an t a ha).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun hz =>
    ht ((an t).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected ha hz hbr)
  have ok := nz.and (hboth.filter_mono nhdsWithin_le_nhds)
  refine ⟨ok.mono fun z h => he _ h.2.2 h.1, fun s => ?_⟩
  obtain ⟨b,n,en⟩ := hf s
  exact (((an b a ha).meromorphicAt).div ((an t a ha).pow n).meromorphicAt).congr
    (ok.mono fun z h => (en _ h.2.2 h.1).symm)

lemma meromorphicOn (ho : IsOpen U) (hU : IsPreconnected U)
    (h : ∀ z ∈ U, X.AnalyticPtAt p z)
    (ha : a ∈ U) (hc : c.contains (p a)) :
    (∀ᶠ z in codiscreteWithin U, c.contains (p z)) ∧
      ∀ s, MeromorphicOn (fun z => c.coord s (p z)) U := by
  let S := {z | c.contains (p z)}
  have loc (z) (hz : z ∈ U) (hs : z ∈ closure S) :=
    c.meromorphicAt (p:=p)
      (eventually_of_mem (ho.mem_nhds hz) fun x hx => h x hx)
      (mem_closure_iff_frequently.mp hs)
  have near (z) (hz : z ∈ U) (hs : z ∈ closure S) :
      z ∈ interior (closure S) := by
    rw [mem_interior_iff_mem_nhds, ← nhdsNE_sup_pure, mem_sup]
    exact ⟨mem_of_superset (loc z hz hs).1 subset_closure, hs⟩
  have all : U ⊆ closure S := by
    refine subset_trans (hU.subset_of_closure_inter_subset isOpen_interior
      ⟨a,ha,near a ha (subset_closure hc)⟩ ?_) interior_subset
    rintro z ⟨hz,hzu⟩
    exact near z hzu (closure_minimal interior_subset isClosed_closure hz)
  refine ⟨?_, fun s z hz => (loc z hz (all hz)).2 s⟩
  exact mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr fun z hz =>
    mem_of_superset (loc z hz (all hz)).1 subset_union_left

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffChart
