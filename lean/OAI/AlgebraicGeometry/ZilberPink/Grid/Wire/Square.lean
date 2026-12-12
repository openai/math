module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Wire.Exact

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire
variable [M : World] {A B C D : Wire}

namespace Hom

/-- Exact square: push f then pull g = pull u then push v. -/
@[implicit_reducible] def Square (f : Hom A B) (g : Hom C B) (u : Hom D A) (v : Hom D C) :=
  ∀ x y, f x = g y ↔ ∃ z, u z = x ∧ v z = y

variable {f : Hom A B} {g : Hom C B} {u : Hom D A} {v : Hom D C}

section
variable [PortKit M]

lemma square_iff :
    Square f g u v ↔ Exact (u.prod v) (f.coprod (-g)) := by
  constructor
  · intro h x
    obtain ⟨x,y,rfl⟩ := surjective_pair x
    simpa [← sub_eq_add_neg, sub_eq_zero] using h x y
  · intro h x y
    simpa [← sub_eq_add_neg, sub_eq_zero] using h (pair x y)

lemma ses_graph (h : Hom A B) : SES ((id A).prod h) ((-h).coprod (id B)) := by
  refine ⟨inj_of_leftInverse (fst_prod ..), ?_, surj_of_rightInverse (coprod_inr ..)⟩
  intro p
  obtain ⟨x,y,rfl⟩ := surjective_pair p
  simp
  rw [add_comm,← sub_eq_add_neg,sub_eq_zero,eq_comm]

end

variable [ExactWireKit M]

lemma Exact.left_factor {f : Hom A B} {g : Hom B C} (h : Exact f g) :
    ∃ p : Hom A g.kernel, p.Surj ∧ g.kin.comp p = f := by
  obtain ⟨p,hp⟩ := lift f g.kin_inj fun x =>
    (g.exact_kernel _).mp ((h _).mpr ⟨x,rfl⟩)
  subst f
  refine ⟨p,fun y => ?_,rfl⟩
  obtain ⟨x,hx⟩ := (h _).mp ((g.exact_kernel _).mpr ⟨y,rfl⟩)
  rw [comp_apply] at hx
  exact ⟨x,g.kin_inj hx⟩

lemma pushout (iu : u.Inj) (sv : v.Surj) :
    ∃ (B : Wire) (f : Hom A B) (g : Hom C B), f.Surj ∧ g.Inj ∧ Square f g u v := by
  let p := (u.prod v).cout
  let f := p.comp (inl ..)
  let g := (-p).comp (inr ..)
  have eq : f.coprod (-g) = p := by
    apply ext_prod
    simp [f,g,← WireKit.map_add]
  have sq : Square f g u v := square_iff.mpr (eq.symm ▸ (u.prod v).exact_cokernel)
  refine ⟨_,f,g,fun y => ?_,?_,sq⟩
  · obtain ⟨r,hr⟩ := (u.prod v).cout_surj y
    obtain ⟨a,c,rfl⟩ := surjective_pair r
    change p (pair a c) = y at hr
    obtain ⟨x,rfl⟩ := sv c
    rw [← eq,coprod_pair,neg_apply, ← (sq _ _).mpr ⟨x,rfl,rfl⟩,
      ← sub_eq_add_neg,← map_sub] at hr
    exact ⟨_,hr⟩
  · intro y y' h
    obtain ⟨x,hx,xv⟩ := (sq 0 (y-y')).mp (by simp [h])
    have xz : x = 0 := iu (by simp [hx])
    simpa [xz,sub_eq_zero] using xv.symm

end Hom

end OAI.AlgebraicGeometry.ZilberPink.Grid
