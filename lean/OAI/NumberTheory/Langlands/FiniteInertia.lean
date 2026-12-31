module

public import OAI.NumberTheory.Langlands.PeriodGrade
public import OAI.ArithmeticGeometry.Langlands.HT
public import OAI.NumberTheory.Langlands.FRep.Admissible.Effective
public import OAI.ArithmeticGeometry.Langlands.Sen.InertiaAPI

/-!
# The finite inertia criterion

Via graded comparison, weight zero de Rham implies Cp-admissible.
Cp-admissible, with algebraic coefficients, implies finite inertia:
we reduce to ℚp coefficients and use Sen's theorem.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open Module Function Filter Topology

namespace FRep

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {E : Type} [Field E] [Algebra ℚ_[p] E] {i : G →* Gp p} {X : FRep E G}

local notation "k" => ℚ_[p]

public theorem DRAdmissible.cp [PeriodRings] [PeriodRingFacts] [Sen.TateH0] [IsAlgClosed E]
    (h : X.DRAdmissible i) (hi : IsOpen (Set.range i))
    (hz : ∀ τ, ∀ w ∈ X.htLabels i τ, w = 0) :
    X.Admissible (Cp.rep i) := by
  rw [admissible_iff]
  intro v
  refine h.gen_lead hi (C := fun v => v ∈ X.periodSpan (Cp.rep i))
    v (Submodule.zero_mem _) ?_ (fun _ _ => Submodule.add_mem _)
  intro m y hy a
  refine periodSpan_rmul a (mem_periodSpan ?_)
  rcases lt_trichotomy m 0 with hneg | he | hpos
  · have hy' : y ∈ X.DdRFil i (m + 1) := by
      rw [(h.DdRFil_full hi _).mpr fun τ w hw => by rw [hz τ w hw]; omega]
      exact hy.1
    rw [PT.lead_zero hy'.2]
    exact Submodule.zero_mem _
  · subst m; intro g; simpa [Cp.weight] using lead_grade hy g
  · rw [(h.DdRFil_bot hi _).mpr fun τ w hw => by rw [hz τ w hw]; omega] at hy
    rw [show y = 0 from hy, map_zero]; exact Submodule.zero_mem _

private theorem model [Algebra.IsAlgebraic ℚ_[p] E]
    (h : X.Admissible (Cp.rep i)) :
    ∃ Z : FRep k G, Z.Admissible (Cp.rep i) ∧
      ∀ g g', Z.ρ g = Z.ρ g' → X.ρ g = X.ρ g' := by
  obtain ⟨F, hF, Y, e⟩ := h.exists_descent (Cp.action _)
  refine ⟨Y.restrictScalars k, ?_, fun g g' he => ?_⟩
  · rw [Y.admissible_restrict_iff k, ← Y.admissible_baseChange_iff E]
    exact h.iso e.symm
  · have hy : Y.ρ g = Y.ρ g' := LinearMap.ext fun v => LinearMap.congr_fun he v
    have hy' : (Y.baseChange E).ρ g = (Y.baseChange E).ρ g' :=
      congrArg (fun f : Module.End F Y => f.baseChange E) hy
    obtain ⟨e⟩ := e
    refine LinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := e.surjective v
    exact (e.toIntertwiningMap.isIntertwining _ _ g v).symm.trans
      ((congrArg _ (LinearMap.congr_fun hy' v)).trans (e.toIntertwiningMap.isIntertwining _ _ g' v))

public theorem Admissible.finite_inertia [Sen.TateH0] [Sen.InertiaAPI]
    [Algebra.IsAlgebraic ℚ_[p] E] [TopologicalSpace G]
    (h : X.Admissible (Cp.rep i)) (hi : IsOpen (Set.range i)) (hc : Continuous i) :
    (X.ρ '' {g | i g ∈ AbsGal.inertia k}).Finite ∧
      ∀ᶠ g in 𝓝 1, i g ∈ AbsGal.inertia k → X.ρ g = 1 := by
  have hs : Surjective i.rangeRestrict := i.rangeRestrict_surjective
  obtain ⟨Y, rfl⟩ := h.factor (Cp.action i) _ hs
    (fun _ _ e => congrArg (Cp.rep i.range.subtype) e)
  have hy : Y.Admissible (Cp.rep i.range.subtype) := (admissible_comp_iff _ hs).mp h
  obtain ⟨Z, hz, hzy⟩ := model hy
  let b := finBasis k Z
  have ho : IsOpen (Set.range i.range.subtype) := by
    rw [show Set.range i.range.subtype = i.range from Subtype.range_val]; exact hi
  have := fixedBase.finite ho
  obtain ⟨M, hu, hm⟩ := hz.matrix' (Cp.regular ho) b
  let ρ := Z.toMatrix b
  obtain ⟨-, hf, he⟩ := Sen.InertiaAPI.criterion hi ρ hu hm
  have hh g g' (e : ρ g = ρ g') : Y.ρ g = Y.ρ g' :=
    hzy _ _ ((LinearMap.toMatrix b b).injective e)
  constructor
  · refine (hf.image (Y.ρ ∘ invFun ρ)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨i.rangeRestrict g, hg, rfl⟩, hh _ _ (invFun_eq ⟨_, rfl⟩)⟩
  · have ht : Tendsto i.rangeRestrict (𝓝 1) (𝓝 1) := by
      have hh' : Continuous i.rangeRestrict := hc.subtype_mk _
      simpa only [map_one] using hh'.tendsto 1
    filter_upwards [ht.eventually he] with g hg hg'
    exact (hh _ 1 ((hg hg').trans (map_one ρ).symm)).trans (map_one Y.ρ)

end FRep

public theorem periodFiniteInertia [PeriodRings] [PeriodRingFacts] [Sen.TateH0]
    [Sen.InertiaAPI] : PeriodFiniteInertia :=
  ⟨fun hi hc _ _ hx hz => (hx.cp hi hz).finite_inertia hi hc⟩

end OAI.NumberTheory.Langlands
