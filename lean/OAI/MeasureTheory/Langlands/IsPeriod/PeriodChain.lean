module

public import OAI.MeasureTheory.Langlands.PeriodicIntegration

/-!
# Period integration in a tower

If a group is the product of two subgroups, one normal, period integration
factors by first integrating along the normal subgroup.
-/

@[expose] public section

namespace OAI.MeasureTheory.Langlands.IsPeriod

open _root_.MeasureTheory MeasureTheory.Measure TopologicalSpace Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} {μ : Measure G}
variable {H : Type*} [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [BorelSpace H] {Δ : Subgroup H} {ν : Measure H}

theorem map (hν : IsPeriod Δ ν)
    (i : H →* G) (hi : Continuous i) (hs : Function.Surjective i)
    (hm : Δ ≤ Γ.comap i) :
    IsPeriod Γ (ν.map i) where
  prob := by
    have := hν.prob
    exact (isProbabilityMeasure_map_iff hi.measurable.aemeasurable).mpr inferInstance
  reps := by
    obtain ⟨K,hK,h⟩ := hν.reps
    refine ⟨i '' K, hK.image hi, fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨γ,hγ,hx⟩ := h x
    exact ⟨i γ, hm hγ, γ*x, hx, map_mul i γ x⟩
  invariant {f} hf hp y := by
    obtain ⟨z,rfl⟩ := hs y
    have hp' : LeftPeriodic Δ (fun x => f (i x)) := by
      intro γ hγ x
      dsimp only
      rw [map_mul, hp _ (hm hγ)]
    have hfc : Continuous (fun x => f (x * i z)) :=
      hf.comp (continuous_id.mul continuous_const)
    rw [integral_map hi.measurable.aemeasurable hfc.aestronglyMeasurable,
      integral_map hi.measurable.aemeasurable hf.aestronglyMeasurable]
    simpa only [Function.comp_apply, map_mul] using hν.invariant (hf.comp hi) hp' z

variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]

theorem of_surjective (hμ : IsPeriod Γ μ) (hν : IsPeriod Δ ν)
    (i : H →* G) (hi : Continuous i) (hs : Function.Surjective i)
    (hm : Δ ≤ Γ.comap i)
    {f : G → ℂ} (hf : Continuous f) (hp : LeftPeriodic Γ f) :
    ∫ x, f x ∂μ = ∫ y, f (i y) ∂ν := by
  rw [hμ.unique (hν.map i hi hs hm) hf hp,
    integral_map hi.measurable.aemeasurable hf.aestronglyMeasurable]

/-- Averaging along a closed normal subgroup preserves periodicity. -/
theorem periodic_normal
    (hν : IsPeriod Δ ν)
    (i : H →* G) (hi : Continuous i) (hm : Δ ≤ Γ.comap i)
    (hc : IsClosed (i.range : Set G)) (hn : i.range.Normal)
    {f : G → ℂ} (hf : Continuous f) (hp : LeftPeriodic Γ f) :
    LeftPeriodic Γ (fun x => ∫ y, f (i y * x) ∂ν) := by
  intro γ hγ x
  have := hc.locallyCompactSpace
  have : LocallyCompactSpace i.range := this
  have : SecondCountableTopology i.range :=
    inferInstanceAs (SecondCountableTopology (i.range : Set G))
  let Γ' := Γ.comap i.range.subtype
  let k := i.rangeRestrict
  have hk : Continuous k := hi.subtype_mk _
  have p : IsPeriod Γ' (ν.map k) :=
    hν.map k hk i.rangeRestrict_surjective hm
  let j : H →* i.range :=
    ((MulAut.conj γ⁻¹).toMonoidHom.comp i).codRestrict _ fun y =>
      hn.conj_mem _ ⟨y,rfl⟩ _
  have val (y) : (j y).1 = γ⁻¹ * i y * γ := by
    change γ⁻¹ * i y * γ⁻¹⁻¹ = _
    rw [inv_inv]
  have hj : Continuous j := ((continuous_const.mul hi).mul continuous_const).subtype_mk _
  have hs : Function.Surjective j := by
    intro w
    obtain ⟨y,hy⟩ := hn.conj_mem w.1 w.2 γ
    refine ⟨y,Subtype.ext ?_⟩
    rw [val, hy]
    simp [mul_assoc]
  have hjm : Δ ≤ Γ'.comap j := by
    intro d hd
    change (j d).1 ∈ Γ
    rw [val]
    exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) (hm hd)) hγ
  let φ (u : i.range) := f (u.1 * x)
  have hφ : Continuous φ := hf.comp (continuous_subtype_val.mul continuous_const)
  have hφ' : LeftPeriodic Γ' φ := by
    intro u hu v
    change f (u.val * v.val * x) = _
    rw [mul_assoc, hp u.1 hu]
  calc
    (∫ y, f (i y * (γ * x)) ∂ν) = ∫ y, φ (j y) ∂ν := by
      congr 1
      funext y
      simp only [φ, val, mul_assoc, hp _ (Γ.inv_mem hγ)]
    _ = ∫ u, φ u ∂(ν.map k) :=
      (p.of_surjective hν j hj hs hjm hφ hφ').symm
    _ = ∫ y, f (i y * x) ∂ν :=
      integral_map hk.measurable.aemeasurable hφ.aestronglyMeasurable

variable {K : Type*} [Group K] [TopologicalSpace K]
  [MeasurableSpace K] [BorelSpace K] {Λ : Subgroup K} {κ : Measure K}

/-- Semidirect-product (or surjective-product) period integration formula.
No condition that the period subgroups generate the full target period subgroup. -/
theorem chain (hμ : IsPeriod Γ μ) (hν : IsPeriod Δ ν) (hκ : IsPeriod Λ κ)
    (i : H →* G) (j : K →* G)
    (hi : Continuous i) (hj : Continuous j)
    (him : Δ ≤ Γ.comap i) (hjm : Λ ≤ Γ.comap j)
    (hc : IsClosed (i.range : Set G)) (hn : i.range.Normal)
    (hs : ∀ x, ∃ y z, i y * j z = x)
    {f : G → ℂ} (hf : Continuous f) (hp : LeftPeriodic Γ f) :
    ∫ x, f x ∂μ = ∫ z, ∫ y, f (i y * j z) ∂ν ∂κ := by
  have := hν.prob
  have := hκ.prob
  let q (p : K × H) := i p.2 * j p.1
  have hq : Measurable q :=
    (hi.measurable.comp measurable_snd).mul (hj.measurable.comp measurable_fst)
  let m := (κ.prod ν).map q
  have eq {g : G → ℂ} (hg : Continuous g) (hg' : LeftPeriodic Γ g) :
      ∫ x, g x ∂m = ∫ z, ∫ y, g (i y * j z) ∂ν ∂κ := by
    obtain ⟨c, hcg⟩ := hμ.bound hg hg'
    have hig : Integrable (fun p => g (q p)) (κ.prod ν) :=
      Integrable.of_bound (hg.measurable.comp hq).aestronglyMeasurable c (.of_forall fun _ => hcg _)
    rw [integral_map hq.aemeasurable hg.aestronglyMeasurable, integral_prod _ hig]
  suffices hm : IsPeriod Γ m from (hμ.unique hm hf hp).trans (eq hf hp)
  refine ⟨(isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance, hμ.reps, ?_⟩
  intro g hg hg' x
  obtain ⟨a,b,rfl⟩ := hs x
  let φ (x : G) := ∫ y, g (i y * x) ∂ν
  have hc' (x : G) : Continuous (fun y => g (i y * x)) :=
    hg.comp (hi.mul continuous_const)
  have hp' (x : G) : LeftPeriodic Δ (fun y => g (i y * x)) := by
    intro d hd y
    dsimp only
    rw [map_mul, mul_assoc, hg' _ (him hd)]
  have hφ : Continuous φ :=
    hν.continuous (hg.comp ((hi.comp continuous_snd).mul continuous_fst)) hp'
  have hφp := hν.periodic_normal i hi him hc hn hg hg'
  have hφp' : LeftPeriodic Λ (fun z => φ (j z)) := by
    intro d hd z
    dsimp only
    rw [map_mul]
    exact hφp _ (hjm hd) _
  have hga : Continuous (fun x => g (x * (i a * j b))) :=
    hg.comp (continuous_id.mul continuous_const)
  rw [eq hga (hg'.mul_right _), eq hg hg']
  calc
    _ = ∫ z, φ (j (z * b)) ∂κ := by
      congr 1
      funext z
      obtain ⟨y,hy⟩ := hn.conj_mem (i a) ⟨a,rfl⟩ (j z)
      simpa [map_mul, hy, mul_assoc, φ] using
        hν.invariant (hc' (j (z * b))) (hp' _) y
    _ = _ := hκ.invariant (hφ.comp hj) hφp' b

/-- Absorb period over a normal subgroup. -/
theorem absorb (hμ : IsPeriod Γ μ) (hν : IsPeriod Δ ν)
    (i : H →* G) (hi : Continuous i) (him : Δ ≤ Γ.comap i)
    (hc : IsClosed (i.range : Set G)) (hn : i.range.Normal)
    {f : G → ℂ} (hf : Continuous f) (hp : LeftPeriodic Γ f) :
    ∫ x, f x ∂μ = ∫ x, ∫ y, f (i y * x) ∂ν ∂μ :=
  hμ.chain hν hμ i (.id G) hi continuous_id him (fun _ hg => hg)
    hc hn (fun x => ⟨1,x,by simp⟩) hf hp

end OAI.MeasureTheory.Langlands.IsPeriod
