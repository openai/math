module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Prefix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Serre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FP.Universal


noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Envelope

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    {s : Scheme D F}

namespace Presentation

open scoped ZeroObject

variable {C : Type u} [SmallCategory C] [Abelian C]
    (j : Interval s ⥤ C) [PreservesFiniteLimits j] [j.Additive] [j.Full] [j.Faithful]
    (pr : ∀ A, Projective (j.obj A))
    (gen : ∀ X, ∃ (A : Interval s) (p : j.obj A ⟶ X), Epi p)
    (η : C ⥤ G) [PreservesFiniteLimits η] [PreservesFiniteColimits η]
    (point : Interval.generic s ≅ j ⋙ η)

include pr gen in
theorem euler : Euler j Interval.d where
  full := inferInstance
  faithful := inferInstance
  additive := inferInstance
  leftExact := inferInstance
  projective := pr
  generate := gen
  iso := Interval.d_iso
  add := Interval.d_biprod

section

variable {j} (L : Euler j Interval.d)

section
omit [PreservesFiniteLimits j] [j.Additive] [j.Full] [j.Faithful]

-- As in the proof of `P2.H.deg_iso`.
theorem val_iso_aux {X Y Z : C} (e : X ≅ Y) (h : IsZero Z) :
    L.value Y = L.value X + L.value Z := by
  let S : ShortComplex C := .mk e.hom (0 : Y ⟶ Z) comp_zero
  have b : S.Splitting :=
    .mk e.inv 0 e.hom_inv_id (h.eq_of_src _ _) (by
      change e.inv ≫ e.hom + (0 : Y ⟶ Z) ≫ 0 = _
      rw [zero_comp, add_zero, e.inv_hom_id])
  exact L.value_exact b.shortExact

theorem val_zero {X : C} (h : IsZero X) : L.value X = 0 := by
  simpa only [left_eq_add] using val_iso_aux L (Iso.refl X) h

theorem val_iso {X Y : C} (e : X ≅ Y) : L.value X = L.value Y := by
  rw [val_iso_aux L e (isZero_zero _), val_zero L (isZero_zero _), add_zero]

theorem val_epi {X Y : C} (p : X ⟶ Y) [Epi p] :
    L.value Y = L.value X - L.value (kernel p) := by
  apply eq_sub_of_add_eq'
  let S : ShortComplex C := .mk _ _ (kernel.condition p)
  have h : S.ShortExact := {
    mono_f := inferInstanceAs (Mono (kernel.ι p))
    epi_g := inferInstanceAs (Epi p)
    exact := S.exact_of_f_is_kernel (kernelIsKernel p) }
  exact (L.value_exact h).symm

end

omit [Length G] [PreservesFiniteColimits η] in
lemma η_epi_ker {X Y : C} (p : X ⟶ Y) (h : IsZero (η.obj Y)) :
    Epi (η.map (kernel.ι p)) := by
  rw [← kernelComparison_comp_ι]
  have : Epi (kernel.ι (η.map p)) := by
    exact epi_of_epi_fac (kernel.lift_ι _ (𝟙 _) (h.eq_of_tgt ..))
  infer_instance

include point

omit [j.Faithful] in
theorem val_nonneg (X : C) (hX : IsZero (η.obj X)) : 0 ≤ L.value X := by
  obtain ⟨B, p, ep⟩ := L.generate X
  obtain ⟨A, q, eq'⟩ := L.generate (kernel p)
  obtain ⟨f, hf⟩ := j.map_surjective (q ≫ kernel.ι p)
  have he : Epi ((Interval.generic s).map f) := by
    have := η_epi_ker η p hX
    have : Epi ((j ⋙ η).map f) := by
      change Epi (η.map (j.map f))
      rw [hf, η.map_comp]
      infer_instance
    exact epi_of_epi_fac (point.inv.naturality f).symm
  let i : j.obj (kernel f) ≅ kernel q :=
    PreservesKernel.iso j f ≪≫
    kernel.mapIso _ (q ≫ kernel.ι p) (Iso.refl _) (Iso.refl _) (by simp [hf]) ≪≫
    kernelCompMono _ _
  rw [val_epi L p, val_epi L q, ← val_iso L i,
    L.value_obj, L.value_obj, L.value_obj]
  exact sub_nonneg.mpr (Interval.split_nonneg f he)

def weight : Len C Weight where
  toFun X := toLex (len (η.obj X), L.value X)
  zero' h := by rw [len_of_isZero (η.map_isZero h), val_zero L h]; rfl
  iso' e := by rw [len_iso (η.mapIso e), val_iso L e]
  exact' {S} h := by
    have a : len (η.obj S.X₂) = len (η.obj S.X₁) + len (η.obj S.X₃) :=
      ((Length.std G).precomp η).exact' h
    rw [a, L.value_exact h]; rfl
  nonneg' X := by
    rw [Prod.Lex.le_iff]
    rcases (len_nonneg (η.obj X)).lt_or_eq with h|h
    · exact .inl h
    · exact .inr ⟨h, val_nonneg η point L X (len_eq_zero.mp h.symm)⟩

end

/-! ## Serre quotient -/

open Localization.Construction

section
variable {j} {η} {point}
    (W : Len C Weight)
    (wr : ∀ X, rankPart (W X) = len (η.obj X))
    (wd : ∀ A, degreePart (W (j.obj A)) = A.d)

local notation "P" => W.null
local notation "Q" => W.null.isoModSerre.Q

include wr in
theorem inverts : W.null.isoModSerre.IsInvertedBy η := by
  refine Serre.inverts_of_kills _ _ fun X (h : W X = 0) => len_eq_zero.mp ?_
  rw [← wr, h]; rfl

include point gen wr wd in
omit [j.Additive] [j.Faithful] in
theorem exists_seed_aux : Nonempty (Seed s) := by
  refine ⟨{
    C₀ := _
    j₀ := j ⋙ Q
    η₀ := lift η (inverts W wr)
    left_j₀ := comp_preservesFiniteLimits ..
    weight₀ := W.quotient P (fun _ => id)
    faithful₀ := W.quotient_null_faithful
    point := point ≪≫ eqToIso (by
      change j ⋙ η = j ⋙ Q ⋙ lift η (inverts W wr)
      rw [fac])
    span₀ := ?_
    rank₀ := fun X => by
      induction X using Serre.ind P with
      | obj X => exact wr X
    degree₀ := wd
  }⟩
  intro X A f
  induction X using Serre.ind P with
  | obj X =>
    change (Q).obj X ⟶ (Q).obj (j.obj A) at f
    obtain ⟨Z, t, g, ht, hg⟩ := Serre.exists_roof P f
    obtain ⟨B, p, hp⟩ := gen Z
    obtain ⟨h, hh⟩ := j.map_surjective (p ≫ g)
    have := W.null.isoModSerre.Q_inverts t ht
    refine ⟨B, (Q).map p ≫ (Q).map t, h,
      inferInstanceAs (Epi ((Q).map p ≫ (Q).map t)), ?_⟩
    change ((Q).map p ≫ (Q).map t) ≫ f = (Q).map (j.map h)
    rw [hh, Category.assoc, hg, Functor.map_comp]

end

include point pr gen in
theorem exists_seed : Nonempty (Seed s) :=
  let L := euler j pr gen
  exists_seed_aux (point := point) gen (weight η point L)
    (fun _ => rfl) (fun A => L.value_obj A)

end Presentation

variable (s)

/-- Construction of a Seed, using the projective presentation category
and extension of the left exact generic functor. -/
public theorem seed_exists : Nonempty (Seed s) :=
  Presentation.exists_seed
    (FP.y (Interval s))
    (fun _ => inferInstance)
    (fun X => ⟨_, FP.π X, inferInstance⟩)
    (FP.extend (Interval.generic s))
    (FP.extendIso _).symm

end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
