module

public import OAI.GroupTheory.Langlands.GS
public import OAI.GroupTheory.Langlands.GC.Inflation
public import OAI.NumberTheory.Langlands.ContinuousMonoidHom

/-!
# Inflation to absolute group
-/

public section

namespace OAI.GroupTheory.Langlands.GS

open NumberTheory.Langlands

open GC

variable {K : Type} [Field K] [NumberField K] (S : Finset (Place K))

/-- A class comes from G_S iff it vanishes on out-of-S inertia. -/
theorem mem_range_resH_one (A : GMod (GS S)) [T1Space A] (y) :
    y ∈ (A.resH (pi S) 1).range ↔
      ∀ v : FinPlace K, v.toPlace ∉ S →
        (A.res (pi S)).resH
          (v.loc.galMap.comp (AbsGal.inertia v.Comp).subtypeₜ) 1 y = 0 := by
  rw [A.mem_range_resH_one (q := pi S) (Kill.presents (gens S)) y]
  let r (v : FinPlace K) := v.loc.galMap.comp (AbsGal.inertia v.Comp).subtypeₜ
  have acts (v : FinPlace K) (hv : v.toPlace ∉ S) (g a) :
      ((A.res (pi S)).res (r v)).ρ g a = a := by
    change A.ρ (loc S v g) a = a
    rw [loc_inertia S v hv g.2, A.act_one]
  constructor
  · intro h v hv
    rw [GMod.eq_zero_iff_evalH1 _ (acts v hv)]
    intro g
    rw [GMod.evalH1_res]
    exact h _ ⟨v,hv,_,g.2,rfl⟩
  · rintro h _ ⟨v,hv,g,hg,rfl⟩
    have := (A.res (pi S)).evalH1_res (r v) ⟨g,hg⟩ (acts v hv _) y
    rw [h v hv,map_zero] at this
    exact this.symm

variable {S} {T : Finset (Place K)}

theorem restrict_presents (h : S ⊆ T) :
    Presents (restrict h)
      {g | ∃ v : FinPlace K, v.toPlace ∈ T ∧ v.toPlace ∉ S ∧
        ∃ τ ∈ AbsGal.inertia v.Comp, loc T v τ = g} where
  quotient := .of_surjective_continuous (surjective_restrict h) (restrict h).continuous
  kill := by
    rintro _ ⟨v,_,hv,τ,hτ,rfl⟩
    rw [restrict_loc,loc_inertia S v hv hτ]
  mem N _ hc hg g := by
    obtain ⟨g,rfl⟩ := surjective T g
    rw [restrict_pi]
    refine Kill.mem (gens S) (N.comap (pi T).toMonoidHom) (hc.preimage (pi T).continuous) ?_
    rintro _ ⟨v,hv,τ,hτ,rfl⟩
    change loc T v τ ∈ N
    by_cases hT : v.toPlace ∈ T
    · exact hg ⟨v,hT,hv,τ,hτ,rfl⟩
    rw [loc_inertia T v hT hτ]
    exact N.one_mem

private theorem vanishing {G J : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]
    (A : GMod J) (q : G →ₜ* J) (g : G)
    {y} (hy : A.resH q 1 y = 0) (hg : ∀ a, A.ρ (q g) a = a) :
    A.evalH1 (q g) hg y = 0 := by
  rw [← GMod.evalH1_res, hy, map_zero]

/-- If locally zero on T∖S then descends. -/
theorem mem_range_restrict_one (h : S ⊆ T) (A : GMod (GS S)) [T1Space A] (y)
    (hy : ∀ v : FinPlace K, v.toPlace ∈ T → v.toPlace ∉ S →
      (A.res (restrict h)).resH (loc T v) 1 y = 0) :
    y ∈ (A.resH (restrict h) 1).range := by
  rw [A.mem_range_resH_one (restrict_presents h)]
  rintro _ ⟨v,hv,hs,τ,hτ,rfl⟩
  exact vanishing _ _ _ (hy v hv hs) _

end OAI.GroupTheory.Langlands.GS
