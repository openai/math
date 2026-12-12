module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AffinePeriodChart

/-!
# Uniqueness of germs by singleton-special values
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG Analytic Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s : System}

lemma QuotientComponent.germ {Y : Type} [Var Y] (p : QuotientComponent s Y) {y}
    (c : p.Special {y}) {f : Y → ℂ} (a : HolAt f y)
    (h : ∀ᶠ z in 𝓝 y, p.Special {z} → f z = 0) :
    ∀ᶠ z in 𝓝 y, f z = 0 := by
  obtain ⟨x,rfl⟩ := p.surj y
  rw [← p.quo.map_nhds_eq,eventually_map] at h ⊢
  exact PointedDomain.germ_toric ((p.cm x).mp c) (a.comp (p.hol x))
    (h.mono fun _ hy t => hy ((p.cm _).mpr t))

lemma AffinePeriodChart.germ {i} (l : AffinePeriodChart s i) {y} (c : l.Special {y})
    (f : (i → ℂ) → ℂ) (a : AnalyticAt ℂ f y)
    (h : ∀ᶠ z in 𝓝 y, l.Special {z} → f z = 0) :
    ∀ᶠ z in 𝓝[l.base] y, f z = 0 := by
  obtain ⟨x,rfl⟩ := c.sub (mem_singleton _)
  have := l.nonempty
  let u := Function.invFun l.e
  have w := l.emb.isOpenEmbedding.map_nhds_eq x
  have b : Function.LeftInverse u l.e := Function.leftInverse_invFun l.emb.imm.injective
  have r : HolAt u (l.e x) :=
    l.emb.imm.regAt_comp_iff.mp (regAt_id.congr (by
      rw [← w,Filter.EventuallyEq,eventually_map]
      exact .of_forall (fun z => congrArg l.e (b z).symm)))
  have s : HolAt (f ∘ l.j) (u (l.e x)) := by
    rw [b]
    exact (holAt_of_analyticAt a).comp (l.closed.morph.holAt _)
  have k : ∀ᶠ z in 𝓝 (l.e x), f (l.j (u z)) = 0 := by
    refine l.p.germ ((l.singleton _).mp c) (s.comp r) ?_
    rw [← w,eventually_map]
    filter_upwards [(l.closed.morph.continuous.tendsto x).eventually h] with z hz v
    rw [b]
    exact hz ((l.singleton _).mpr v)
  rw [← w,eventually_map] at k
  rw [AffinePeriodChart.base, ← l.closed.imm.isEmbedding.isInducing.map_nhds_eq,eventually_map]
  simpa only [b _] using k
