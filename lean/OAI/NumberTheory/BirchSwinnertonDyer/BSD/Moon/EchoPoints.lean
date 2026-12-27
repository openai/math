module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints

/-!
Sections of a morphism, especially points over the base.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory AlgebraicGeometry Land

variable {X Y Z W : Land}

/-- Y-points of X over Z. -/
abbrev Samples (f : X ⟶ Z) (a : Y ⟶ Z) : Type :=
  {s : Y ⟶ X // s ≫ f = a}

/-- Sections of f. -/
abbrev Sections (f : X ⟶ Y) := Samples f (𝟙 Y)

def Samples.scmEquiv (f : X ⟶ Z) (a : Y ⟶ Z) :
    Samples f a ≃ {s : Y.scm ⟶ X.scm // s ≫ f.scm = a.scm} where
  toFun s := ⟨s.1.scm, by rw [← comp_scm, s.2]⟩
  invFun s := ⟨arrow s.1, arrow_ext (by rw [comp_scm, arrow_scm, s.2])⟩
  left_inv s := Subtype.ext (arrow_eq _)
  right_inv s := Subtype.ext (arrow_scm _)

/-- Fiber formula for composite. -/
def Samples.comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : W ⟶ Z) :
    (Σ s : Samples g a, Samples f s.1) ≃ Samples (f ≫ g) a where
  toFun
    | ⟨s,t⟩ => ⟨t.1, by rw [← Category.assoc, t.2, s.2]⟩
  invFun t := ⟨⟨t.1 ≫ f, t.2⟩, ⟨t.1,rfl⟩⟩
  left_inv := by rintro ⟨⟨s,_⟩,t,e⟩; cases e; rfl
  right_inv _ := rfl


variable {P : Land} {u : P ⟶ X} {v : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Points of fiber. -/
def PB.samples (h : PB u v f g) (a : W ⟶ Y) :
    Samples v a ≃ Samples f (a ≫ g) := by
  refine Equiv.ofBijective (fun s => ⟨s.1 ≫ u, ?_⟩) ?_
  · rw [Category.assoc, h.w, ← Category.assoc, s.2]
  · constructor
    · intro s t e
      exact Subtype.ext (h.hom_ext (congrArg Subtype.val e) (s.2.trans t.2.symm))
    · intro s
      obtain ⟨t,e,d⟩ := h.exists_lift _ _ s.2
      exact ⟨⟨t,d⟩,Subtype.ext e⟩

def PB.sections (h : PB u v f g) : Sections v ≃ Samples f g :=
  h.samples _

section
variable {k : Type} [Field k] [Finite k]

theorem Ft.finite_sections {f : X ⟶ spec k} (hf : Ft f) : Finite (Sections f) := by
  let Y : Over (Spec (.of k)) := Over.mk f.scm
  have : LocallyOfFiniteType Y.hom := hf
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact f.scm)
  have := Common.finite_over_hom (RingHom.id k) Y
  refine Finite.of_injective (β := Common.spOver (RingHom.id k) ⟶ Y)
    (fun s => Over.homMk s.1.scm ?_) ?_
  · change s.1.scm ≫ f.scm = Common.spMap _
    rw [← comp_scm, s.2, id_scm, Common.spMap_id]
    rfl
  · intro s t e
    exact Subtype.ext (arrow_ext (congrArg (fun u => u.left) e))


theorem Ft.finite_samples (hf : Ft f) (a : spec k ⟶ Z) : Finite (Samples f a) := by
  obtain ⟨_,_,_,h⟩ := hf.pb a
  have := (hf.bc h).finite_sections
  exact Finite.of_equiv _ h.sections


end

theorem Imm.isIso_of_surjective [AlgebraicGeometry.IsReduced Z.scm]
    (hf : Imm f) (h : Function.Surjective f) : IsIso f := by
  have hh := surjective_scm h
  have : Surjective f.scm := ⟨hh⟩
  have : IsClosedImmersion f.scm :=
    ⟨⟨f.scm.isEmbedding, by rw [Set.range_eq_univ.mpr hh]; exact isClosed_univ⟩⟩
  exact (isIso_iff_scm _).mpr (isIso_of_isClosedImmersion_of_surjective f.scm)

theorem Imm.lift_reduced [AlgebraicGeometry.IsReduced Y.scm]
    (hf : Imm f) (g : Y ⟶ Z) (h : Set.range g ⊆ Set.range f) :
    ∃ s : Y ⟶ X, s ≫ f = g := by
  obtain ⟨_,u,v,hp⟩ := hf.ft.pb g
  have := (hf.bc hp).isIso_of_surjective fun y => (hp.mem_range y).mpr (h ⟨_,rfl⟩)
  exact ⟨inv v ≫ u, by rw [Category.assoc, hp.w, IsIso.inv_hom_id_assoc]⟩

variable {k : Type} [Field k] [Countable k]

theorem Imm.lift_point (hf : Imm f) (g : spec k ⟶ Z) (x : (spec k).Pt)
    (h : g x ∈ Set.range f) :
    ∃ s : spec k ⟶ X, s ≫ f = g := by
  have : AlgebraicGeometry.IsReduced (spec k).scm :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of k)))
  apply hf.lift_reduced
  rintro _ ⟨y,rfl⟩

  have : Subsingleton (spec k).scm := inferInstanceAs (Subsingleton (Spec (.of k)))
  rw [hf.ft.mem_range,apply_top] at h ⊢
  rwa [Subsingleton.elim y.top x.top]

def Samples.map (f : X ⟶ Y) (g : Y ⟶ Z) (a : W ⟶ Z) :
    Samples (f ≫ g) a → Samples g a :=
  fun s => ⟨s.1 ≫ f, s.2⟩

theorem Samples.map_injective (f : X ⟶ Y) (g : Y ⟶ Z) (a : W ⟶ Z) [Mono f] :
    Function.Injective (map f g a) := fun _ _ h =>
  Subtype.ext ((cancel_mono f).mp (congrArg Subtype.val h))

/-- Splitting along a geometric point partition into locally closed subsets. -/
def Samples.split (hf : Imm f) (hg : Imm g) (eq : Set.range g = (Set.range f)ᶜ)
    (h : Z ⟶ W) (a : spec k ⟶ W) :
    Samples (f ≫ h) a ⊕ Samples (g ≫ h) a ≃ Samples h a :=
  Equiv.ofBijective (Sum.elim (map f h a) (map g h a)) (by
    obtain ⟨x,_⟩ := (spec k).top_surjective (IsLocalRing.closedPoint k)
    constructor
    · have := hf.mono
      have := hg.mono
      rw [Sum.elim_injective]
      refine ⟨map_injective .., map_injective .., ?_⟩
      intro s t e
      have e' : s.1 ≫ f = t.1 ≫ g := congrArg Subtype.val e
      have hmem : (s.1 ≫ f) x ∈ Set.range g := by rw [e']; exact ⟨t.1 x,rfl⟩
      rw [eq] at hmem
      exact hmem ⟨s.1 x,rfl⟩

    · intro s
      by_cases e : s.1 x ∈ Set.range f
      · obtain ⟨t,ht⟩ := hf.lift_point _ x e
        exact ⟨.inl ⟨t,by rw [← Category.assoc,ht,s.2]⟩,Subtype.ext ht⟩
      · obtain ⟨t,ht⟩ := hg.lift_point s.1 x (by rwa [eq])
        exact ⟨.inr ⟨t,by rw [← Category.assoc,ht,s.2]⟩,Subtype.ext ht⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
