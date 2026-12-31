module

public import OAI.NumberTheory.Langlands.Multiplicity

/-!
# Dimensions and intertwiner spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FlowRep

open Analysis.Langlands


open scoped ENNReal

/-- A vector space of prescribed finite dimension. -/
structure Mass (V : Type*) [AddCommGroup V] [Module ℂ V] (m : ℝ≥0∞) : Prop where
  finite : FiniteDimensional ℂ V
  eq_mass : ↑(Module.finrank ℂ V) = m

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {m n : ℝ≥0∞}

theorem Mass.of_equiv (h : Mass W m) (e : V ≃ₗ[ℂ] W) : Mass V m := by
  have := h.finite
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,
    by rw [e.finrank_eq, h.eq_mass]⟩

theorem Mass.prod (h : Mass V m) (h' : Mass W n) : Mass (V × W) (m + n) := by
  have := h.finite
  have := h'.finite
  exact ⟨inferInstance, by rw [Module.finrank_prod, Nat.cast_add, h.eq_mass, h'.eq_mass]⟩

theorem Mass.zero [Subsingleton V] : Mass V 0 :=
  ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩

section

open Representation IntertwiningMap
variable {G : Type*} [Group G] {X Y : FRep ℂ G} {A : Representation ℂ G V}

/-- Precomposition. -/
def pre (e : X.Equiv Y) :
    X.ρ.IntertwiningMap A ≃ₗ[ℂ] Y.ρ.IntertwiningMap A where
  toFun f := f.comp e.symm.toIntertwiningMap
  invFun f := f.comp e.toIntertwiningMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext x
    exact congrArg f (e.symm_apply_apply x)
  right_inv f := by
    ext x
    exact congrArg f (e.apply_symm_apply x)

def prodEquiv : (X.prod Y).ρ.IntertwiningMap A ≃ₗ[ℂ]
    (X.ρ.IntertwiningMap A × Y.ρ.IntertwiningMap A) where
  toFun f := (f.comp (inl ..), f.comp (inr ..))
  invFun p := p.1.comp (fst ..) + p.2.comp (snd ..)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext p
    change f (p.1,0) + f (0,p.2) = _
    rw [← map_add]
    exact congrArg f (Prod.ext (add_zero _) (zero_add _))
  right_inv p := by
    ext x
    · change p.1 x + p.2 0 = _
      rw [map_zero, add_zero]
      rfl
    · change p.1 0 + p.2 x = _
      rw [map_zero, zero_add]
      rfl

theorem zero_mass :
    Mass ((0 : FRep ℂ G).ρ.IntertwiningMap A) 0 := by
  have : Subsingleton (0 : FRep ℂ G) := inferInstanceAs (Subsingleton Unit)
  have : Subsingleton ((0 : FRep ℂ G).ρ.IntertwiningMap A) :=
    ⟨fun f g ↦ by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact Mass.zero

end

open Complex

variable {K : Type*} [Group K] [TopologicalSpace K]
    (H : HilbRep (TimeGroup K)) (t : ℝ)

@[instance_reducible] def twist (X : FRep ℂ (TimeGroup K)) (t : ℝ) : FRep ℂ (TimeGroup K) :=
  X.twist ((timeChar t).toMonoidHom.comp (MonoidHom.fst _ _))

theorem moveTwist_iff (X : FRep ℂ (TimeGroup K)) (f : X →ₗ[ℂ] H) :
    (∀ g, f ∘ₗ X.ρ g = (H.timeTwist (I*t)).rep g ∘ₗ f) ↔
      (∀ g, f ∘ₗ (twist X (-t)).ρ g = H.rep g ∘ₗ f) := by
  simp_rw [LinearMap.ext_iff, LinearMap.comp_apply]
  refine forall_congr' fun g ↦ forall_congr' fun x ↦ ?_
  change f (X.ρ g x) = timeChar t g.1 • H.rep g (f x) ↔
    f (timeChar (-t) g.1 • X.ρ g x) = _
  rw [map_smul]
  exact ⟨fun h ↦ by rw [h, smul_smul, timeChar_neg_mul, one_smul],
    fun h ↦ by rw [← h, smul_smul, timeChar_mul_neg, one_smul]⟩

def moveTwist (X : FRep ℂ (TimeGroup K)) :
    X.ρ.IntertwiningMap (H.timeTwist (I*t)).rep ≃ₗ[ℂ]
      (twist X (-t)).ρ.IntertwiningMap H.rep where
  toFun f := ⟨f.toLinearMap, (moveTwist_iff H t X f.toLinearMap).mp f.isIntertwining'⟩
  invFun f := ⟨f.toLinearMap, (moveTwist_iff H t X f.toLinearMap).mpr f.isIntertwining'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end OAI.NumberTheory.Langlands.FlowRep
