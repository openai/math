module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Coordinates

/-!
# Support calculus for TensorPrice objects

We use the TensorPrice library and its layout support calculus.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {S T K X : Type} [Field K]

theorem obj_inj {f : S → T} (hf : Function.Injective f) :
    Function.Injective (Obj.map (K := K) f) := by
  rintro x y h
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [Raw.obj_eq]
  rw [← Raw.map_obj, ← Raw.map_obj, Raw.obj_eq] at h
  rcases h with ⟨e,he,h⟩|h
  · refine .inl ⟨e, fun i x y hxy => ?_, h⟩
    rw [← s.lay.rel_map_of_injective f hf]
    exact he _ ((r.lay.rel_map_of_injective f hf i x y).mpr hxy)
  · exact .inr h

theorem obj_range (f : S → T) (x : Obj K T) :
    x ∈ Set.range (Obj.map f) ↔ x.supp ⊆ Set.range f := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [Obj.supp_map]
    exact Set.image_subset_range ..
  intro h
  cases isEmpty_or_nonempty S
  · by_cases hx : x = 0
    · exact ⟨0,(map_zero _).trans hx.symm⟩
    obtain ⟨r,rfl⟩ := x.exists_rep
    rw [Obj.supp_obj hx] at h
    have : Subsingleton r.X :=
      Layout.subsingleton_of_supp (L := r.lay)
        (Set.eq_empty_of_forall_notMem fun i hi => isEmptyElim (h hi).choose)
    refine ⟨(Raw.of (.subsingle S r.X) r.val).obj, ?_⟩
    rw [← Raw.map_obj, Raw.obj_eq]
    refine .inl ⟨Equiv.refl _, ?_, fun _ => rfl⟩
    intro i a b _
    rw [Subsingleton.elim (α := r.X) b a]
  · refine ⟨Obj.map (Function.invFun f) x, ?_⟩
    rw [Obj.map_map, Obj.map_congr (g := id), Obj.map_id]
    intro y hy
    exact Function.invFun_eq (h hy)

/-- Literal Cartesian representatives including the empty site set. -/
theorem obj_cart [Finite S] (x : Obj K S) :
    ∃ (A : S → Type) (_ : ∀ s, Finite (A s)) (t : (∀ s, A s) → K),
      x = (Raw.of (cart A) t).obj := by
  by_cases hx : x = 0
  · exact ⟨fun _ => Unit, fun _ => inferInstance, 0, hx.trans (Raw.obj_zero.mpr rfl).symm⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  have : Nonempty r.X := (Raw.exists_ne hx).nonempty
  refine ⟨_,fun _ => inferInstance,r.val ∘ r.lay.legEquiv.symm, ?_⟩
  rw [Raw.obj_eq]
  exact .inl ⟨_,r.lay.local_legEquiv, fun i =>
    congrArg r.val (r.lay.legEquiv.symm_apply_apply i).symm⟩

theorem obj_finite (x : Obj K S) :
    ∃ (s : Finset S) (y : Obj K s), Obj.map (Subtype.val : s → S) y = x := by
  refine ⟨x.finite_supp.toFinset,(obj_range _ _).mpr ?_⟩
  simp

/-- Compatible values glue (cf. `GlueValues`). -/
theorem glue_obj {V : Type*} (p : (s : Finset S) → Obj K s → V) :
    (∀ (s t : Finset S) (h : s ⊆ t) x, p t (Obj.map (Set.inclusion h) x) = p s x) ↔
      (∃! q : Obj K S → V, ∀ (s : Finset S) x, q (Obj.map (Subtype.val : s → S) x) = p s x) := by
  classical
  constructor
  · intro h
    have well (s t : Finset S) (x : Obj K s) (y : Obj K t)
        (he : Obj.map (Subtype.val : s → S) x = Obj.map (Subtype.val : t → S) y) :
        p s x = p t y := by
      rw [← h s (s ∪ t) Finset.subset_union_left, ← h t (s ∪ t) Finset.subset_union_right]
      apply congrArg
      apply obj_inj Subtype.val_injective
      rw [Obj.map_map, Obj.map_map]
      exact he
    choose s y hy using fun x : Obj K S => obj_finite x
    refine ⟨fun x => p _ (y x), fun t z => well _ _ _ _ (hy _), ?_⟩
    intro q hq
    exact funext fun x => (congrArg q (hy x).symm).trans (hq _ _)
  · rintro ⟨_,h,-⟩ s t hst x
    rw [← h,← h,Obj.map_map]
    rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
