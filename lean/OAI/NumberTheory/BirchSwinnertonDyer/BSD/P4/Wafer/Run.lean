module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Boot
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
Square reduction on abelian groups.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

universe v

private lemma pre {X Y Z : AddCommGrpCat.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ExactPair f g) {y : Y} (e : g y = 0) :
    ∃ x : X, f x = y :=
  h.sc.ab_exact_iff.mp h.exact y e

variable {s t : Square AddCommGrpCat.{v}} {f : s ⟶ t}

lemma Boots.kill (b : Boots f) (x : s.X₁)
    (h : s.f₁₂ x = 0) (v : s.f₁₃ x = 0) :
    f.τ₁ x = 0 := by
  obtain ⟨k,l,p,q,i,_,⟨⟨_,_,e,z⟩,_⟩⟩ := b
  obtain ⟨a, rfl⟩ := pre k.top.toExactPair h
  have : k.d a = 0 := by
    apply (AddCommGrpCat.mono_iff_injective _).mp k.bot.mono
    rw [map_zero, ← ConcreteCategory.comp_apply, ← k.comm]
    exact v
  obtain ⟨_, rfl⟩ := pre e this
  rw [← ConcreteCategory.comp_apply, i, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply _ p, z]
  simp

lemma Boots.lift (b : Boots f) (x : s.X₂) (y : s.X₃)
    (w : s.f₂₄ x = s.f₃₄ y) :
    ∃ a : t.X₁, t.f₁₂ a = f.τ₂ x ∧ t.f₁₃ a = f.τ₃ y := by
  obtain ⟨k,l,p,q,_,j,⟨_,_,_,e,z⟩⟩ := b
  obtain ⟨a, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp k.top.epi x
  have : s.f₃₄ (y - s.f₁₃ a) = 0 := by
    rw [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply, ← s.fac]
    exact w.symm
  obtain ⟨u, hu⟩ := pre k.bot.toExactPair this
  obtain ⟨v, hv⟩ := pre e (y := q u) (by rw [← ConcreteCategory.comp_apply, z]; rfl)
  refine ⟨f.τ₁ a + l.i v, ?_, ?_⟩
  · rw [map_add, ← ConcreteCategory.comp_apply, ← f.comm₁₂,
      ← ConcreteCategory.comp_apply, l.top.zero]
    exact add_zero _
  · rw [map_add, ← ConcreteCategory.comp_apply, ← f.comm₁₃,
      ← ConcreteCategory.comp_apply, l.comm, ConcreteCategory.comp_apply l.d,
      hv, ← ConcreteCategory.comp_apply, ← j, ConcreteCategory.comp_apply k.j, hu, map_sub,
      ConcreteCategory.comp_apply, add_sub_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
