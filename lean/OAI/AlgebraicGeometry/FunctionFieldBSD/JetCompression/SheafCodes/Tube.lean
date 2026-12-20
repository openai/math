module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PowFlatBasic

/-!
# Testing two cuts in either order
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

variable {X Y : Scheme.{0}} {M : X.Mod} {i : Y ⟶ X} {s t : X.Raw}

/-- Test vanishing of a (possibly raw) section on the intersection. -/
def OnIntersection (s t : X.Raw) (v : ∀ x, M x) : Prop :=
  ∀ x, ∃ a b, v x = s x • a + t x • b

lemma intersection_symm (v : ∀ x, M x) :
    OnIntersection s t v ↔ OnIntersection t s v :=
  forall_congr' fun _ =>
    ⟨fun ⟨a,b,e⟩ => ⟨b,a,e.trans (add_comm ..)⟩, fun ⟨b,a,e⟩ => ⟨a,b,e.trans (add_comm ..)⟩⟩

lemma intersection_cut (hi : i.IsHypersurface s) (v : ∀ x, M x) :
    OnIntersection s t v ↔
      ∀ y, ∃ b, M.unit i y (v (i y)) = i.rawMap t y • b := by
  have := hi.closed
  have hu := M.isBC_unit i
  constructor
  · intro h y
    obtain ⟨a,b,e⟩ := h (i y)
    refine ⟨M.unit i y b, ?_⟩
    rw [e, map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
      show i.map𝒪 y _ = 0 from congrFun hi.eq_zero y, zero_smul, zero_add]; rfl
  · intro h x
    by_cases hx : IsUnit (s x)
    · obtain ⟨a,e⟩ := hx.smul_bijective.2 (v x)
      exact ⟨a,0,by rw [smul_zero, add_zero]; exact e.symm⟩

    · obtain ⟨y,rfl⟩ := (hi.mem_range_iff x).mpr hx
      obtain ⟨b,e⟩ := h y
      obtain ⟨b,rfl⟩ := hu.surjective_stalk_closed y b
      obtain ⟨a,ea⟩ := (hi.exact_stalk hu y (v (i y) - t (i y) • b)).mp (by
        rw [map_sub, LinearMap.map_smulₛₗ, e]; exact sub_self _)
      exact ⟨a,b,sub_eq_iff_eq_add.mp ea.symm⟩

/-- Combine local tests from pairwise disjoint cuts. -/
lemma divides_prod {R A : Type*} [CommMonoid R] [MulAction R A]
    {I : Type*} [Fintype I] (f : I → R) (v : A)
    (hd : ∀ i j, ¬ IsUnit (f i) → ¬ IsUnit (f j) → i = j)
    (h : ∀ i, ∃ w, v = f i • w) :
    ∃ w, v = (∏ i, f i) • w := by
  classical
  by_cases e : ∀ i, IsUnit (f i)
  · obtain ⟨w,ew⟩ := (IsUnit.prod_univ_iff.mpr e).smul_bijective.2 v
    exact ⟨w,ew.symm⟩
  obtain ⟨i,hi⟩ := not_forall.mp e
  obtain ⟨v,rfl⟩ := h i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : IsUnit (∏ j ∈ Finset.univ.erase i, f j) :=
    IsUnit.prod_iff.mpr fun j hj =>
      of_not_not fun h => (Finset.mem_erase.mp hj).1 (hd j i h hi)
  obtain ⟨w,rfl⟩ := this.smul_bijective.2 v
  exact ⟨w,(mul_smul ..).symm⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
