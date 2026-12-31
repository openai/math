module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait

/-! Radial and cofinal depth of unary and paired width thresholds. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Supply Cuisine

open Stereo Tide Filter Topology

def Radial (wide : Qty → Prop) : Prop :=
  ∀ {v}, wide v → ∀ᶠ t : ℚ in 𝓝[<] 1, wide (t • v)

def DeepShore (F : Face) (wide : Qty → Prop) : Prop :=
  ∃ b : ℝ, ∀ q : Qty, F.supports q → (∀ i : F, b < q i) → F.White q ∧ wide q

private theorem shrink (q : Qty) (i : Col) (b : ℝ) (h : b < q i) :
    ∀ᶠ t : ℚ in 𝓝[<] 1, b < ((t • q) i : ℝ) := by
  have : Continuous (fun t : ℚ => (↑(t * q i) : ℝ)) :=
    Rat.continuous_coe_real.comp (continuous_id.mul continuous_const)
  exact (this.continuousAt.continuousWithinAt).eventually (lt_mem_nhds (by simpa using h))

private theorem pale {F : Face} {q : Qty} (h : F.White q) :
    ∀ᶠ t : ℚ in 𝓝[<] 1, F.White (t • q) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one' ℚ))] with t ht
  refine ⟨fun i hi => ?_,fun i => mul_nonneg ht.le (h.nonneg i),fun r hr => ?_⟩
  · simp [h.supports i hi]
  · exact (h.positive r hr).imp fun _ => mul_pos ht

theorem strait_radial {t} (σ : Strait t) : Radial σ.Wide := by
  intro q h
  exact (pale h.1).and ((shrink _ _ _ h.2.1).and (shrink _ _ _ h.2.2))

theorem bay_radial {F} (σ : Bay F) : Radial σ.Wide := by
  intro q h
  exact (pale h.1).and (shrink _ _ _ h.2)

private theorem white {F : Face} {q : Qty} {b : ℝ} (s : F.supports q)
    (h : ∀ i : F, b < q i) (n : 0 ≤ b) : F.White q := by
  have pos (i : Col) (hi : i ∈ F) : 0 < q i := by
    exact_mod_cast lt_of_le_of_lt n (h ⟨i,hi⟩)
  refine ⟨s,fun i => ?_,fun r hr => ?_⟩
  · by_cases hi : i ∈ F
    · exact (pos i hi).le
    · exact (s i hi).ge
  · obtain ⟨⟨r,k⟩,hy,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨k, pos _ hy⟩

theorem bay_deep {F} {σ : Bay F} (h : σ.Sound) : DeepShore F σ.Wide :=
  ⟨σ.bound, fun _ s high =>
    let w := white s high h.nonneg
    ⟨w,w,high ⟨_,h.mem⟩⟩⟩

theorem strait_deep {t} {σ : Strait t} (h : σ.Sound) : DeepShore t.face σ.Wide :=
  ⟨σ.bound, fun _ s a =>
    let w := white s a h.nonneg
    ⟨w,w,a ⟨_,Finset.mem_union_left _ h.left⟩,a ⟨_,Finset.mem_union_right _ h.right⟩⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
