module

public import OAI.NumberTheory.BSD.C11.F.Score

/-! The score identities define a closed convex cone. -/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.C11.IsScore

variable {ι : Type*} {v w : Score ι}

theorem zero : IsScore (0 : Score ι) :=
  ⟨fun _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem add (hv : IsScore v) (hw : IsScore w) : IsScore (v + w) where
  nonneg z u := add_nonneg (hv.nonneg z u) (hw.nonneg z u)
  rot z u := congrArg₂ (· + ·) (hv.rot z u) (hw.rot z u)
  right _ hq z u := congrArg₂ (· + ·) (hv.right _ hq z u) (hw.right _ hq z u)
  transverse _ _ hz _ hu := (congrArg₂ (· + ·)
    (hv.transverse _ _ hz _ hu) (hw.transverse _ _ hz _ hu)).trans (zero_add _)

theorem smul (hv : IsScore v) {a : ℝ} (ha : 0 ≤ a) : IsScore (a • v) where
  nonneg z u := mul_nonneg ha (hv.nonneg z u)
  rot z u := congrArg (a * ·) (hv.rot z u)
  right _ hq z u := congrArg (a * ·) (hv.right _ hq z u)
  transverse _ _ hz _ hu :=
    (congrArg (a * ·) (hv.transverse _ _ hz _ hu)).trans (mul_zero _)

theorem convex : Convex ℝ {v : Score ι | IsScore v} :=
  fun _ hv _ hw _ _ ha hb _ => IsScore.add (IsScore.smul hv ha) (IsScore.smul hw hb)

open Set Filter
open scoped Quaternion Topology

theorem isClosed [Finite ι] : IsClosed {v : Score ι | IsScore v} := by
  let := Fintype.ofFinite ι
  rw [←closure_subset_iff_isClosed]
  intro v hv
  have hmem : ∀ᶠ w in 𝓝[{w : Score ι | IsScore w}] v, IsScore w := self_mem_nhdsWithin
  have := mem_closure_iff_nhdsWithin_neBot.mp hv
  have he (z : ι → ℍ) (u : ι → ℂ) : Tendsto (fun w : Score ι => w z u)
      (𝓝[{w : Score ι | IsScore w}] v) (𝓝 (v z u)) :=
    ((continuous_id.quad_app continuous_const).quad_app continuous_const).continuousWithinAt
  exact {
    nonneg := fun z u => ge_of_tendsto (he z u) (hmem.mono fun _ hw => hw.nonneg z u)
    rot := fun z u => tendsto_nhds_unique_of_eventuallyEq (he _ _) (he z u)
      (hmem.mono fun _ hw => hw.rot z u)
    right := fun _ hq z u => tendsto_nhds_unique_of_eventuallyEq (he _ _) (he z u)
      (hmem.mono fun _ hw => hw.right _ hq z u)
    transverse := fun _ z hz u hu => tendsto_nhds_unique_of_eventuallyEq
      (he z u) tendsto_const_nhds (hmem.mono fun _ hw => hw.transverse _ z hz u hu)
  }

end OAI.NumberTheory.BSD.C11.IsScore
