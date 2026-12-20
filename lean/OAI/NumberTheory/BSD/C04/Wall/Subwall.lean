module
public import OAI.NumberTheory.BSD.C04.Wall.Defs
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Restrict wall action to shifted graded subobject
-/

public section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD

variable {C : Stage} {I : Type*} [AddCommGroup I] {X Y Z : I → C.Obj}

namespace GOp

private theorem through {A B D : C.Obj} {f : A ⟶ₒ D} {p : B ⟶ₒ D}
    (hp : Function.Injective p) (h : f.range ≤ p.range) :
    ∃ g, p ∘ₒ g = f := by
  refine ⟨(p.subIso hp rfl).symm.hom ∘ₒ f.restrict _ h, ?_⟩
  ext x
  exact congrArg p.range.incl ((p.subIso hp rfl).apply_symm_apply (f.restrict _ h x))

theorem Mono.factor {f : GOp X Z} {p : GOp Y Z} (hp : p.Mono)
    (h : ∀ i, f.range i ≤ p.range i) :
    ∃ g, p ∘g g = f := by
  have hi (i j) : ∃ g, p.run j (j+p.deg) ∘ₒ g = f.run i (j+p.deg) :=
    through (hp rfl) (((f.run_range_le ..).trans (h _)).trans_eq (p.range_eq rfl))
  choose g hg using hi
  refine ⟨create (f.deg - p.deg) (fun i j _ => g i j), ext_on (sub_add_cancel ..) ?_⟩
  intro i k hk
  rw [deg_comp, deg_create, ← add_assoc] at hk
  subst k
  rw [run_comp_right _ _ rfl, deg_create, run_create _ _ rfl]
  exact hg ..

theorem exists_mono_range (U : ∀ i, (X i).Cut) (d : I) :
    ∃ Y, ∃ p : GOp Y X, p.deg = d ∧ p.Mono ∧ p.range = U := by
  let Y i := (U (i+d)).sub
  let p : GOp Y X := create d fun i _ e => e ▸ (U (i+d)).incl
  have hp (i) : p.run i (i+d) = (U (i+d)).incl := run_create _ _ rfl
  refine ⟨Y, p, rfl, ?_, ?_⟩
  · rintro i _ rfl
    rw [show p.deg = d from rfl, hp]
    exact Cut.incl_injective _
  · funext j
    obtain ⟨i, rfl⟩ : ∃ i, i+d = j := ⟨_, sub_add_cancel ..⟩
    rw [p.range_eq (show i+p.deg=i+d from rfl), hp, Cut.range_incl]

end GOp

variable {ι R : Type*} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {w : WallPos ι R →+ I}

open GOp in
theorem WallAct.exists_subwall (D : WallAct w Y) {p : GOp X Y} (hp : p.Mono)
    (h : ∀ a i j, ((D a).run i j).map (p.range i) ≤ p.range j) :
    ∃ E : WallAct w X, E.Intertwine D p := by
  have h' (a j) : (D a ∘g p).range j ≤ p.range j := by
    rw [range_comp _ _ (sub_add_cancel j _)]
    exact h ..
  choose f hf using fun a => hp.factor (h' a)
  refine ⟨⟨f, ?_, ?_, ?_⟩, hf⟩
  · intro a
    rw [← D.deg]
    exact add_right_cancel ((congrArg GOp.deg (hf a)).trans (add_comm ..))
  · apply hp.cancel
    rw [hf, D.zero, one_comp, comp_one]
  · intro a b
    apply hp.cancel
    rw [hf, D.add, mul_eq_comp, mul_eq_comp, ← assoc p, hf, assoc, assoc, hf]

end OAI.NumberTheory.BSD
