module

public import OAI.LieTheory.Langlands.TorusAPI
public import OAI.LieTheory.Langlands.SubTor.RootDefs

/-!
# API: root theory

Assume `[RootTheory.{u}]` where `G : Type u`. To be discharged in closure.
Includes `RootGeometry` (root theory before Weyl integration), which in turn
includes `TorusTheory`.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped RealInnerProductSpace Real
open Complex (I)

universe u

namespace OAI.LieTheory.Langlands

open LinearAlgebra.Langlands MeasureTheory.Langlands NumberTheory.Langlands

class RootGeometry.For (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  -- Root spaces
  mem_roots [IsCompactLie G] (T : SubTor G) {a} :
    a ∈ T.roots ↔ a ≠ 0 ∧ T.rootSpace a ≠ ⊥
  iSup_rootSpace [IsCompactLie G] (T : SubTor G) : (⨆ a, T.rootSpace a) = ⊤
  independent_rootSpace [IsCompactLie G] (T : SubTor G) : iSupIndep T.rootSpace
  root_mem_X [IsCompactLie G] (T : SubTor G) {a} (ha : a ∈ T.roots) : a ∈ T.X
  Ad_rootSpace [IsCompactLie G] (T : SubTor G) {a v} (hv : v ∈ T.rootSpace a) (t : T.S) :
    Complexif.map (LieAlg.Ad t.val).toLinearEquiv.toLinearMap v = (T.char a t) • v
  mem_rootSpace_zero [IsCompactLie G] {T : SubTor G} (hT : T.IsMax) {v} :
    v ∈ T.rootSpace 0 ↔ v.re ∈ T.h ∧ v.im ∈ T.h
  finrank_rootSpace [IsCompactLie G] {T : SubTor G} (hT : T.IsMax) {a} (ha : a ∈ T.roots) :
    Module.finrank ℂ (T.rootSpace a) = 1
  -- Root system
  neg_mem_roots [IsCompactLie G] (T : SubTor G) {a} :
    -a ∈ T.roots ↔ a ∈ T.roots
  w_mem_roots [IsCompactLie G] (T : SubTor G) (w : T.W) {a} :
    w.val a ∈ T.roots ↔ a ∈ T.roots
  coroot_mem_Y [IsCompactLie G] {T : SubTor G} (hT : T.IsMax)
    {a} (ha : a ∈ T.roots) : T.coroot a ∈ T.Y
  refl_mem_W [IsCompactLie G] {T : SubTor G} (hT : T.IsMax)
    {a} (ha : a ∈ T.roots) : T.refl a ∈ T.W
  roots_reduced [IsCompactLie G] {T : SubTor G} (hT : T.IsMax) {a} (ha : a ∈ T.roots) {r : ℝ}
    (hr : r • a ∈ T.roots) : r = 1 ∨ r = -1
  mem_center_iff [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (hT : T.IsMax) (t : T.S) :
    t.val ∈ Subgroup.center G ↔ ∀ a ∈ T.roots, T.char a t = 1
  -- Chambers
  exists_chamber [IsCompactLie G] (T : SubTor G) : Nonempty T.Chamber
  pos_or_neg [IsCompactLie G] {T : SubTor G} (C : T.Chamber)
    {a} (ha : a ∈ T.roots) : a ∈ C.pos ∨ -a ∈ C.pos
  strict_iff_dominant_regular [IsCompactLie G] {T : SubTor G} (C : T.Chamber) {x} :
    C.Strict x ↔ C.Dominant x ∧ T.Regular x
  li_simple [IsCompactLie G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax) :
    LinearIndependent ℝ (fun a : C.simple ↦ (a.val : T.h))
  closure_simple [IsCompactLie G] {T : SubTor G} (C : T.Chamber) :
    AddSubmonoid.closure (C.simple : Set T.h) = AddSubmonoid.closure (C.pos : Set T.h)
  refl_mem_pos [IsCompactLie G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax)
    {a b} (ha : a ∈ C.simple) (hb : b ∈ C.pos)
    (hne : b ≠ a) : T.refl a b ∈ C.pos
  dominant_iff [IsCompactLie G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax) {x} :
    C.Dominant x ↔ ∀ a ∈ C.simple, 0 ≤ ⟪T.coroot a, x⟫
  strict_iff [IsCompactLie G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax) {x} :
    C.Strict x ↔ ∀ a ∈ C.simple, 0 < ⟪T.coroot a, x⟫
  -- Action of connected Weyl group on chambers
  closure_reflections [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax) :
    Subgroup.closure (T.refl '' (C.simple : Set T.h)) = T.W
  exists_w_dominant [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax)
    (x) : ∃ w : T.W, C.Dominant (w.val x)
  coneLE_w [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax)
    {x} (hx : C.Dominant x)
    (w : T.W) : C.ConeLE (w.val x) x
  rootLE_w_of_integral [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax)
    {x} (hx : C.Dominant x)
    (hi : ∀ a ∈ C.simple, ∃ n : ℤ, ⟪T.coroot a, x⟫ = n)
    (w : T.W) : C.RootLE (w.val x) x
  eq_of_dominant [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax)
    {x} (hx : C.Dominant x)
    (w : T.W) (hw : C.Dominant (w.val x)) : w.val x = x
  Ad_fix_regular [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (hT : T.IsMax)
    {x} (hx : T.Regular x) (g : G) :
    LieAlg.Ad g x.val = x.val ↔ g ∈ T.S
  eq_one_of_regular [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (hT : T.IsMax)
    {x} (hx : T.Regular x)
    (w : T.W) (hw : w.val x = x) : w = 1
  -- Rho
  coroot_rho [IsCompactLie G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax)
    {a} (ha : a ∈ C.simple) :
    ⟪T.coroot a, C.rho⟫ = 1
  w_rho [IsCompactLie G] {T : SubTor G} (C : T.Chamber) (w : T.W) :
    w.val C.rho = C.rho - ∑ a ∈ C.invs w, a
  det_eq [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax)
    (w : T.W) :
    w.val.toLinearEquiv.toLinearMap.det = (-1) ^ (C.invs w).card
  -- Finiteness
  finite_down [IsCompactLie G] {T : SubTor G} (C : T.Chamber) (x : T.h) :
    {y | C.Dominant y ∧ C.RootLE y x}.Finite
  fg_Xplus_inf [IsCompactLie G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax)
    (L : AddSubgroup T.X) :
    (C.Xplus ⊓ L.toAddSubmonoid).FG

class RootGeometry : Prop extends TorusTheory.{u} where
  instRootGeometry (G : Type u) [Group G] [TopologicalSpace G] : RootGeometry.For G

attribute [instance] RootGeometry.instRootGeometry

namespace SubTor

export RootGeometry.For (
  mem_roots iSup_rootSpace independent_rootSpace root_mem_X Ad_rootSpace neg_mem_roots
  w_mem_roots exists_chamber
)

end SubTor

namespace SubTor.IsMax

export RootGeometry.For (
  mem_rootSpace_zero finrank_rootSpace coroot_mem_Y refl_mem_W roots_reduced mem_center_iff
  Ad_fix_regular eq_one_of_regular
)

end SubTor.IsMax

namespace SubTor.Chamber

export RootGeometry.For (
  pos_or_neg strict_iff_dominant_regular li_simple closure_simple refl_mem_pos dominant_iff
  strict_iff closure_reflections exists_w_dominant coneLE_w rootLE_w_of_integral eq_of_dominant
  coroot_rho w_rho det_eq finite_down fg_Xplus_inf
)

end SubTor.Chamber

class RootTheory.For (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  -- Weyl integration
  map_conj [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax)
    [MeasurableSpace G] [BorelSpace G] :
    Measure.map (fun p : G × T.S ↦ p.1 * p.2.val * p.1⁻¹)
      ((haarProb G).prod ((haarProb T.S).withDensity
        (fun t ↦ ENNReal.ofReal (C.jacobian t)))) =
    (Nat.card T.W : ENNReal) • haarProb G
  weyl_integration [IsCompactLie G] [ConnectedSpace G] {T : SubTor G} (C : T.Chamber) (hT : T.IsMax)
    [MeasurableSpace G] [BorelSpace G]
    {f : G → ℂ} (hf : Continuous f) (hc : ∀ g x, f (g * x * g⁻¹) = f x) :
    (Nat.card T.W : ℂ) * ∫ x, f x ∂haarProb G =
    ∫ t : T.S, (C.jacobian t : ℂ) * f t.val ∂haarProb T.S

class RootTheory : Prop extends RootGeometry.{u} where
  instRootTheory (G : Type u) [Group G] [TopologicalSpace G] : RootTheory.For G

attribute [instance] RootTheory.instRootTheory

namespace SubTor.Chamber

export RootTheory.For (
  map_conj weyl_integration
)

end SubTor.Chamber

namespace SubTor

variable {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [RootGeometry.{u}] {T : SubTor G}

lemma IsMax.integral_pairing (hT : T.IsMax) {m a} (hm : m ∈ T.X) (ha : a ∈ T.roots) :
    ∃ n : ℤ, ⟪T.coroot a, m⟫ = n := by
  rw [real_inner_comm]
  exact T.mem_X.mp hm _ (hT.coroot_mem_Y ha)

namespace Chamber

variable (C : T.Chamber)

lemma strict_rho (hT : T.IsMax) : C.Strict C.rho := by
  rw [C.strict_iff hT]
  intro a ha
  rw [C.coroot_rho hT ha]
  exact zero_lt_one

lemma strict_add_rho_iff (hT : T.IsMax) {m} (hm : m ∈ T.X) :
    C.Strict (m + C.rho) ↔ C.Dominant m := by
  rw [C.strict_iff hT, C.dominant_iff hT]
  refine forall₂_congr fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := hT.integral_pairing hm (C.pos_subset (C.simple_subset ha))
  rw [inner_add_right, C.coroot_rho hT ha, hn]
  norm_cast
  omega

lemma rho_sub_w_mem_X (w : T.W) : C.rho - w.val C.rho ∈ T.X := by
  classical
  rw [C.w_rho, sub_sub_cancel]
  exact T.X.sum_mem fun a ha ↦ T.root_mem_X (C.pos_subset (Finset.mem_filter.mp ha).1)

lemma rootLE_w [ConnectedSpace G] (hT : T.IsMax) {x} (hx : C.Dominant x)
    (hi : x ∈ T.X) (w : T.W) : C.RootLE (w.val x) x :=
  C.rootLE_w_of_integral hT hx
    (fun _ ha ↦ hT.integral_pairing hi (C.pos_subset (C.simple_subset ha))) w

lemma RootLE.mem_X {C : T.Chamber} {x y} (h : C.RootLE x y) :
    y - x ∈ T.X := by
  have : AddSubmonoid.closure (C.pos : Set T.h) ≤ T.X.toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr fun _ ha ↦ T.root_mem_X (C.pos_subset ha)
  exact this h

lemma fg_Xplus (hT : T.IsMax) : C.Xplus.FG := by
  simpa using C.fg_Xplus_inf hT ⊤

end Chamber

end SubTor

end OAI.LieTheory.Langlands
