module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Meter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Measuring modules across CRT
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio.RR Function

section Binary

variable {R : Type} [Ring R]
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]
  {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module R X] [Module R Y] [Module R Z]
  {f : A →ₗ[R] C} {g : B →ₗ[R] C}

lemma coprod_quotient (h : Bijective (f.coprod g)) :
    Bijective (g.range.mkQ ∘ₗ f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy⟩ := hx
    have e : (x,(0:B)) = (0,y) := h.1 (by simp [hy])
    exact congrArg Prod.fst e
  · intro z
    obtain ⟨x,rfl⟩ := g.range.mkQ_surjective z
    obtain ⟨⟨u,v⟩,rfl⟩ := h.2 x
    have hv : g.range.mkQ (g v) = 0 := by simp
    refine ⟨u,?_⟩
    rw [LinearMap.comp_apply, LinearMap.coprod_apply, map_add, hv, add_zero]

variable {a : A →ₗ[R] X} {b : B →ₗ[R] Y} {c : C →ₗ[R] Z}
  {i : X →ₗ[R] Z} {j : Y →ₗ[R] Z}

def rangeArrow (h : ∀ x, i (a x) = c (f x)) : a.range →ₗ[R] c.range :=
  i.restrict (by rintro _ ⟨x,rfl⟩; exact ⟨_,(h x).symm⟩)

lemma split_ranges (h : ∀ x, i (a x) = c (f x)) (k : ∀ y, j (b y) = c (g y))
    (source : Surjective (f.coprod g))
    (detect : ∀ x y, i (a x) + j (b y) = 0 → a x = 0 ∧ b y = 0) :
    Bijective ((rangeArrow h).coprod (rangeArrow k)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨⟨_,x,rfl⟩,⟨_,y,rfl⟩⟩ e
    obtain ⟨hx,hy⟩ := detect x y (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  · rintro ⟨_,z,rfl⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := source z
    refine ⟨(a.rangeRestrict x,b.rangeRestrict y),Subtype.ext ?_⟩
    change i (a x) + j (b y) = c (f x + g y)
    rw [h,k,map_add]

end Binary

variable {P : Type} [AddCommGroup P] [Fuel P] [Lattice P] [IsOrderedAddMonoid P]
  (b : ℝ) (E : Point)
  (A : P → Type) [∀ x, AddCommGroup (A x)] [∀ x, Module E.R (A x)]

lemma meter_length (f : ∀ {x y}, x ≤ y → (A x →ₗ[E.R] A y))
    (split : ∀ {x y z} (s : Split b x y z),
      Bijective ((f s.le₁).coprod (f s.le₂))) :
    Meter b (fun x => E.length (A x)) where
  split s := by
    rw [← E.length_prod, E.length_equiv (LinearEquiv.ofBijective _ (split s))]
  cancel s s' := by
    have e := E.length_equiv (LinearEquiv.ofBijective _ (coprod_quotient (split s)))
    exact e.trans (E.length_equiv (LinearEquiv.ofBijective _
      (coprod_quotient (split s')))).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
