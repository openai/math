module

public import OAI.CategoryTheory.Langlands.Fishing.Select

/-!
# Gauge reduction to compact
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set

section
variable {G : Type} [Group G] {s t u : Set G} {a b : G}

theorem Carries.mul (ha : Carries a s t) (hb : Carries b t u) :
    Carries (a*b) s u := by intro; rw [mul_assoc, ha, hb]

theorem Carries.inv (ha : Carries a s t) : Carries a⁻¹ t s := by
  intro; rw [← ha, mul_inv_cancel_left]

def stabilizer (s : Set G) : Subgroup G where
  carrier := {a | Carries a s s}
  mul_mem' := fun ha hb => Carries.mul ha hb
  one_mem' _ := by rw [one_mul]
  inv_mem' := fun ha => Carries.inv ha

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem stab_compact (hc : IsCompact s) (hne : s.Nonempty) :
    IsCompact (stabilizer s : Set G) := by
  have incl {b : G} (hb : ∃ᶠ y in 𝓝 b, y ∈ (stabilizer s : Set G)) {x} (hx : x ∈ s) :
      b*x ∈ s ∧ b⁻¹*x ∈ s := by
    have h := (hc.isClosed.preimage (continuous_id.mul (continuous_const (y := x)))).inter
      (hc.isClosed.preimage (continuous_id.inv.mul (continuous_const (y := x))))
    refine isClosed_iff_frequently.mp h b (hb.mono fun g (hg : Carries g s s) => ?_)
    exact ⟨(hg _).mpr hx, (hg.inv _).mpr hx⟩
  obtain ⟨x, hx⟩ := hne
  refine (hc.image (continuous_id.mul (continuous_const (y := x⁻¹)))).of_isClosed_subset ?_ ?_
  · apply isClosed_iff_frequently.mpr
    intro b hb y
    exact ⟨fun h => inv_mul_cancel_left b y ▸ (incl hb h).2, fun h => (incl hb h).1⟩
  · intro b hb
    exact ⟨b*x, (hb x).mpr hx, mul_inv_cancel_right b x⟩

end

open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable [S.Attained] {e : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X e)

variable [S.Independent] [StandardBorelSpace G]

include h in
theorem reduce {K : Set G} (hc : IsCompact K) (he : ∀ᵐ x ∂e.measure, x ∈ K) :
    ∃ (a : S.Label X G) (J : Subgroup G), e.Gaugeable a a ∧ IsCompact (J : Set G) ∧
      ∀ᵐ x ∂(e.gauge a a).measure, x ∈ (J : Set G) := by
  obtain ⟨B⟩ := (inferInstance : Nonempty (Bays G))
  obtain ⟨z, f, hf, hy, hne, hz⟩ := choose_light h B hc he
  have hk := stab_compact hz hne
  let a := (lights h B).map f hf
  refine ⟨a, _, ⟨?_, ?_⟩, hk, ?_⟩
  · unfold a cyl
    rw [push_map]
    exact (lights_left h B).map_left f hf
  · unfold a lcyl
    rw [push_map]
    exact (lights_right h B).map_left f hf
  · have s := pool_stream h B
    have read : (pool h B).Read (e.gauge a a) (fun w => f w.2.1 * w.1 * (f w.2.2)⁻¹) := by
      unfold gauge a cyl lcyl
      rw [push_map, push_map]
      exact ((s.left.map f hf).mul s.edge).mul (s.right.map f hf).inv
    have hl : ∀ᵐ y ∂((lights h B).cyl X).measure, (f y, z, y) ∈ (pool h B).law.support := by
      rw [← ae_law, cyl_law _ h.pos]
      exact hy
    have hr : ∀ᵐ y ∂((lights h B).lcyl X).measure, (f y, z, y) ∈ (pool h B).law.support := by
      rw [← ae_law, lcyl_law _ h.pos]
      exact hy
    have hw : ∀ᵐ w ∂(pool h B).measure, w ∈ (pool h B).law.support := by
      rw [← ae_law]
      exact Measure.support_mem_ae
    apply (read.ae_iff hk.isClosed.measurableSet).mpr
    filter_upwards [hw, s.left.ae hl, s.right.ae hr] with w hw hl hr
    exact ((pool_carries h B hl).mul (pool_carries h B hw)).mul (pool_carries h B hr).inv

end OAI.CategoryTheory.Langlands.Fishing
