module

public import OAI.NumberTheory.Langlands.Gal

/-!
# The component group property

If the kernel of Artin is the connected component, it induces an isomorphism
of topological groups as in Paper 2 Thm 15.1.1. Descent of continuous
homomorphisms into totally disconnected targets.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.Langlands GalCompact

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [ComponentArtin K]

namespace OAI.NumberTheory.Langlands.ComponentArtin

instance normalIdentityComponent (X : Type*) [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] : (Subgroup.connectedComponentOfOne X).Normal := by
  constructor
  intro x hx y
  have h : Continuous (fun z => y * z * y⁻¹) := by fun_prop
  change _ ∈ connectedComponent (1 : X)
  simpa using h.mapsTo_connectedComponent 1 hx

/-- Artin identifies the component group with the absolute Galois group. -/
def equiv :
    (K ⧸ Subgroup.connectedComponentOfOne K) ≃ₜ* AbsGal ℚ := by
  let f := QuotientGroup.lift _ (gal K).toMonoidHom ComponentArtin.ker_eq.ge
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_one f).mpr
      rintro ⟨x⟩ hx
      exact (QuotientGroup.eq_one_iff x).mpr (ComponentArtin.ker_eq.le hx)
    · intro y
      obtain ⟨x, hx⟩ := gal_surjective K y
      exact ⟨⟦x⟧, hx⟩
  let e := MulEquiv.ofBijective f hf
  have hc : Continuous e.toEquiv :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (gal K).continuous
  exact ⟨e, hc, hc.homeoOfEquivCompactToT2.symm.continuous⟩

@[simp] theorem equiv_mk (k : K) : equiv K k = gal K k := rfl

end OAI.NumberTheory.Langlands.ComponentArtin

namespace OAI.NumberTheory.Langlands.ContinuousMonoidHom
open _root_.ContinuousMonoidHom

variable {K}
variable {G : Type*} [Monoid G] [TopologicalSpace G] [TotallyDisconnectedSpace G]

/-- Descend to the component group for totally disconnected targets. -/
def onComponent {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (f : X →ₜ* G) : (X ⧸ Subgroup.connectedComponentOfOne X) →ₜ* G :=
  let u := QuotientGroup.lift (Subgroup.connectedComponentOfOne X) f.toMonoidHom (by
    intro x hx
    have := (show Continuous f from f.continuous).mapsTo_connectedComponent 1 hx
    rw [connectedComponent_eq_singleton, map_one] at this
    exact this)
  ⟨u, (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr f.continuous⟩

/-- Descend to the absolute Galois group, for totally disconnected targets. -/
def descendGal (f : K →ₜ* G) : AbsGal ℚ →ₜ* G :=
  let e := (ComponentArtin.equiv K).symm
  (onComponent f).comp ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩

@[simp] theorem descendGal_gal (f : K →ₜ* G) (k : K) :
    f.descendGal (gal K k) = f k := by
  rw [← ComponentArtin.equiv_mk]
  change onComponent f ((ComponentArtin.equiv K).symm _) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

end OAI.NumberTheory.Langlands.ContinuousMonoidHom
