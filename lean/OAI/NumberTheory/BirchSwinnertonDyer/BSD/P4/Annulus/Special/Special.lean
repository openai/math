module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatTowerLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Specialization

On specializing an integral pencil on the unit annulus:
completed Laurent extension, SES description (ordinary evaluation represents
cone-specialization) and lengths by specialization kernels and cokernels on
cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace Special

open SharedCat Weft _root_.HomologicalComplex HomologicalComplex Preadditive
open scoped ENNReal

variable {C : Type*} [Category* C] [Abelian C]

section Scalar

variable (K : CochainComplex C ℤ) (s : 𝟭 C ⟶ 𝟭 C)

def times : K ⟶ K where
  f _ := s.app _
  comm' i j _ := (s.naturality (K.d i j)).symm

lemma homology_times (i : ℤ) :
    homologyMap (times K s) i = s.app _ := by
  have h : cyclesMap (times K s) i = s.app _ := by
    rw [← cancel_mono (K.iCycles i), cyclesMap_i]
    exact s.naturality _
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, h]
  exact (s.naturality _).symm

end Scalar

lemma segment {A B M D E : C}
    {a : A ⟶ B} {b : B ⟶ M} {c : M ⟶ D} {d : D ⟶ E}
    (h : ExactPair a b) (k : ExactPair b c) (l : ExactPair c d) :
    IsSES (cokernel.desc a b h.zero) (kernel.lift d c l.zero) := by
  refine ⟨?_, h.exact.mono_cokernelDesc, l.exact.epi_kernelLift⟩
  rw [← exactPair_epi_comp_iff (cokernel.π a), ← exactPair_comp_mono_iff (kernel.ι d),
    cokernel.π_desc, kernel.lift_ι]
  exact k

lemma length_segment [LengthInf C] {A B M D E : C}
    {a : A ⟶ B} {b : B ⟶ M} {c : M ⟶ D} {d : D ⟶ E}
    (h : ExactPair a b) (k : ExactPair b c) (l : ExactPair c d) :
    elen M = elen (cokernel a) + elen (kernel d) :=
  elen_shortExact (segment h k l).shortExact

/-! ## Translation -/

variable {X : ℤ → C} (D : Ink X)

section

variable {F G : C ⥤ C} [F.Additive] [G.Additive] (z : F ⟶ F) (w : G ⟶ G)

/-- Substitution u = z − 1. -/
abbrev atZ := D.complex F (z - 𝟙 F)

@[instance_reducible]
def between (m : ∀ i, F.obj (X i) ⟶ G.obj (X i))
    (hm : ∀ i j (f : X i ⟶ X j), F.map f ≫ m j = m i ≫ G.map f)
    (h : ∀ i, z.app _ ≫ m i = m i ≫ w.app _) :
    atZ D z ⟶ atZ D w where
  f := m
  comm' := by
    rintro i _ rfl
    rw [Ink.complex_d, Ink.complex_d, Ink.step, Ink.step, comp_add, add_comp, hm,
      Category.assoc, ← reassoc_of% (hm _ _ (D.d₁ i)), NatTrans.app_sub, NatTrans.app_sub,
      sub_comp, comp_sub, h, NatTrans.id_app, NatTrans.id_app, Category.id_comp, Category.comp_id]

@[instance_reducible]
def act : atZ D z ⟶ atZ D z :=
  between D z z (fun _ => z.app _) (fun _ _ f => z.naturality f) (fun _ => rfl)

end

open Adic
attribute [local instance_reducible] Hat.functor

variable [HasLimitsOfShape ℕᵒᵖ C] (p : ℕ)

lemma hat_scalar (s : 𝟭 C ⟶ 𝟭 C) (A : C) :
    (Hat.functor p).map (s.app A) = s.app _ := by
  have h (n : ℕ) : Red.map n (s.app A) = s.app (Red n A) := by
    rw [← cancel_epi (mk n A), Red.mk_map]
    exact (s.naturality (mk n A)).symm
  apply Hat.hom_ext
  intro n
  rw [Hat.functor_map, Hat.map_π, h]
  exact s.naturality (Hat.π p A n)

variable [HasCoproductsOfShape ℤ C]

/-- Completed Laurent extension. -/
abbrev base : C ⥤ C := Pols ⋙ Hat.functor p

/-- z action on completed Laurent extension. -/
@[instance_reducible]
def action : base p (C:=C) ⟶ base p :=
  Functor.whiskerRight Pols.z (Hat.functor p)

abbrev whole := atZ D (action p)

abbrev shift := act D (action p)

/-! ## Evaluation after completion -/

variable (s : 𝟭 C ⟶ 𝟭 C) (hc : ∀ i, Complete p (X i)) [∀ i, IsIso (s.app (X i))]

def specialize : whole D p ⟶ atZ D s :=
  have : ∀ i, IsIso (ι p (X i)) := hc
  between D _ _ (fun i => (Hat.functor p).map (Pols.eval (X i) s) ≫ inv (ι p (X i)))
    (fun i j f => by
      change (Hat.functor p).map (Pols.map f) ≫ _ = _ ≫ f
      rw [← Functor.map_comp_assoc, Pols.map_eval, Functor.map_comp, Category.assoc,
        Category.assoc]
      congr 1
      rw [← cancel_epi (ι p (X i)), Hat.functor_map, Hat.ι_map_assoc, IsIso.hom_inv_id,
        Category.comp_id, IsIso.hom_inv_id_assoc])
    (fun i => by
      change (Hat.functor p).map _ ≫ _ = _
      rw [← Functor.map_comp_assoc, Pols.z_eval, Functor.map_comp, hat_scalar, Category.assoc,
        Category.assoc]
      congr 1
      exact (s.naturality (inv (ι p (X i)))).symm)

lemma ses : IsSES (shift D p - times _ s) (specialize D p s hc) := by
  refine .of_f fun i => ?_
  have := (hc i).isIso
  have h : IsSES ((Hat.functor p).map (Pols.r s (X i))) ((Hat.functor p).map (Pols.eval (X i) s)) :=
    ((Pols.splitting (X i) s).map (Hat.functor p)).shortExact.ses
  rw [Pols.r, Functor.map_sub, hat_scalar] at h
  exact h.of_iso (.refl _) (.refl _) (asIso (ι p (X i))).symm
    (by rw [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
    (by rw [Iso.refl_hom, Category.id_comp]; rfl)

include hc in
lemma length_specialize [LengthInf C] (i : ℤ) :
    elen ((atZ D s).homology i) =
      plus s (homologyMap (shift D p) i) + minus s (homologyMap (shift D p) (i+1)) := by
  have h := ses D p s hc
  have k := h.exact₂ i
  have l := h.exact₁ i
  rw [homologyMap_sub, homology_times] at k l
  exact length_segment k (h.exact₃ i) l

end Special
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
