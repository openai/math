module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Putting the Seed category over the generic fiber
-/

@[expose] public section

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

namespace Seed

variable (K : Seed s)

structure Fiber (x : G) where
  raw : K.C₀
  iso : x ≅ K.η₀.obj raw

/-- The heart, definitionally a category over G. -/
def C := FiberObj G K.Fiber

def unbox (X : K.C) : K.C₀ := (FiberObj.data X).raw

instance : SmallCategory K.C :=
  inferInstanceAs (SmallCategory (InducedCategory K.C₀ K.unbox))

def reduce : K.C ⥤ K.C₀ := inducedFunctor K.unbox

instance : K.reduce.IsEquivalence where
  faithful := inferInstanceAs (inducedFunctor K.unbox).Faithful
  full := inferInstanceAs (inducedFunctor K.unbox).Full
  essSurj := ⟨fun X => ⟨⟨_, X, Iso.refl _⟩, ⟨Iso.refl _⟩⟩⟩

@[no_expose] noncomputable instance : Abelian K.C :=
  letI : Preadditive K.C := Preadditive.inducedCategory K.unbox
  have : HasFiniteProducts K.C :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence K.reduce⟩
  abelianOfEquivalence K.reduce

def iso (X : K.C) : FiberObj.point X ≅ K.η₀.obj (K.reduce.obj X) :=
  (FiberObj.data X).iso

@[instance_reducible]
def η : K.C ⥤ G where
  obj X := FiberObj.point X
  map {X Y} f := (K.iso X).hom ≫ K.η₀.map (K.reduce.map f) ≫ (K.iso Y).inv
  map_id X := by simp
  map_comp f g := by simp

def ηIso : K.η ≅ K.reduce ⋙ K.η₀ :=
  NatIso.ofComponents K.iso (by intros; simp [η])

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

instance : PreservesFiniteLimits K.η := preservesFiniteLimits_of_natIso K.ηIso.symm
instance : PreservesFiniteColimits K.η := preservesFiniteColimits_of_natIso K.ηIso.symm
instance : K.η.Additive := K.η.additive_of_preserves_binary_products

@[instance_reducible]
def j : Interval s ⥤ K.C where
  obj A := ⟨A.g, K.j₀.obj A, K.point.app A⟩
  map f := ⟨K.j₀.map f⟩
  map_id X := K.reduce.map_injective (K.j₀.map_id X)
  map_comp f g := K.reduce.map_injective (K.j₀.map_comp f g)

instance : PreservesFiniteLimits K.j :=
  have : PreservesFiniteLimits (K.j ⋙ K.reduce) := K.left_j₀
  preservesFiniteLimits_of_reflects_of_preserves K.j K.reduce

instance : K.j.Additive := K.j.additive_of_preserves_binary_products

lemma η_j {A B} (f : A ⟶ B) :
    K.η.map (K.j.map f) = (Interval.generic s).map f := by
  change K.point.hom.app A ≫ (K.j₀ ⋙ K.η₀).map f ≫ K.point.inv.app B =
    (Interval.generic s).map f
  rw [← K.point.hom.naturality_assoc]
  simp

instance : K.j.Faithful where
  map_injective {A B} f g h := by
    apply (Interval.generic s).map_injective
    rw [← K.η_j, ← K.η_j, h]

lemma span {X A} (f : X ⟶ K.j.obj A) :
    ∃ (B : Interval s) (p : K.j.obj B ⟶ X) (g : B ⟶ A), Epi p ∧ p ≫ f = K.j.map g := by
  obtain ⟨B, p, g, hp, eq⟩ := K.span₀ (A := A) (K.reduce.map f)
  exact ⟨B, ⟨p⟩, g, K.reduce.epi_of_epi_map hp, K.reduce.map_injective eq⟩

lemma cover (X : K.C) :
    ∃ (A : Interval s) (p : K.j.obj A ⟶ X), Epi p := by
  obtain ⟨A, p, _, hp, _⟩ := K.span (0 : X ⟶ K.j.obj (Interval.zero s))
  exact ⟨A,p,hp⟩

@[instance_reducible]
def asFiberCat : FiberCat G where
  Fiber := K.Fiber
  cat := inferInstanceAs (SmallCategory K.C)
  abelian := inferInstanceAs (Abelian K.C)
  map := K.η.map
  id := K.η.map_id
  comp := K.η.map_comp

def weight : Len K.C Weight := K.weight₀.precomp K.reduce

def rank (X : K.C) := len (K.η.obj X)
def deg (X : K.C) := degreePart (K.weight X)

lemma deg_j (A : Interval s) : K.deg (K.j.obj A) = A.d := K.degree₀ A

lemma faithful : K.weight.Faithful := by
  intro X h
  have z : IsZero (K.reduce.obj X) := K.faithful₀ h
  rw [IsZero.iff_id_eq_zero]
  exact K.reduce.map_injective (z.eq_of_src ..)

lemma rank_eq (X : K.C) : rankPart (K.weight X) = K.rank X :=
  (K.rank₀ _).trans (len_iso (K.iso X).symm)

variable {K}
variable {X Y : K.C}

lemma weight_le :
    K.weight X ≤ K.weight Y ↔
    K.rank X < K.rank Y ∨ K.rank X = K.rank Y ∧ K.deg X ≤ K.deg Y := by
  rw [← rank_eq, ← rank_eq]
  exact Prod.Lex.le_iff

lemma rank_iso (i : X ≅ Y) : K.rank X = K.rank Y := len_iso (K.η.mapIso i)

lemma rank_zero : K.rank X = 0 ↔ IsZero (K.η.obj X) := len_eq_zero

lemma deg_iso (i : X ≅ Y) : K.deg X = K.deg Y :=
  congrArg degreePart (K.weight.len_iso i)

lemma deg_short_exact {S : ShortComplex K.C} (h : S.ShortExact) :
    K.deg S.X₂ = K.deg S.X₁ + K.deg S.X₃ :=
  congrArg degreePart (K.weight.len_shortExact h)

lemma isZero_of_deg (h : IsZero (K.η.obj X)) (h' : K.deg X ≤ 0) : IsZero X := by
  apply K.faithful
  apply le_antisymm _ (K.weight.len_nonneg X)
  exact Prod.Lex.le_iff.mpr (.inr ⟨(K.rank_eq X).trans (rank_zero.mpr h), h'⟩)

lemma deg_mk (f : X ⟶ Y) [Mono f] : K.deg (Subobject.mk f) = K.deg X :=
  congrArg degreePart (K.weight.size_mk f)

lemma deg_image (f : X ⟶ Y) :
    K.deg (imageSubobject f) = K.deg X - K.deg (kernel f) := by
  apply eq_sub_of_add_eq'
  exact congrArg degreePart (K.weight.len_kernel_add_rk f)

lemma epi_of_deg (f : X ⟶ Y) (e : Epi (K.η.map f))
    (h : K.deg Y ≤ K.deg (imageSubobject f)) : Epi f := by
  rw [Preadditive.epi_iff_isZero_cokernel]
  apply isZero_of_deg
  · exact ((Preadditive.epi_iff_isZero_cokernel _).mp e).of_iso (PreservesCokernel.iso ..)
  · have e' : K.deg (imageSubobject f) + K.deg (cokernel f) = K.deg Y :=
      congrArg degreePart (K.weight.rk_add_len_cokernel f)
    simpa using e'.le.trans h

lemma torsion_size (h : IsZero (K.η.obj X)) :
    IsSize (fun U : Subobject X => K.deg U) where
  bot := congrArg degreePart (K.weight.size_bot X)
  strictMono := by
    have z (U : Subobject X) : K.rank U = 0 :=
      rank_zero.mpr (h.of_mono (K.η.map U.arrow))
    intro U V huv
    exact lt_of_not_ge fun hn =>
      huv.ne (K.weight.eq_of_le_of_size_le K.faithful huv.le
        (weight_le.mpr (.inr ⟨(z V).trans (z U).symm, hn⟩)) Contravariant.AddLECancellable)
  modular U V := congrArg degreePart (K.weight.size_inf_add_size_sup U V)

/-- Bundle: torsion free. -/
def Bundle (X : K.C) : Prop := P2.H.ArithAux.bundle K.η X

lemma Bundle.sub_zero (hY : Bundle Y) (f : X ⟶ Y) [Mono f] (h : IsZero (K.η.obj X)) :
    IsZero X := by
  let i := Subobject.underlyingIso f
  exact (hY (.mk f) (h.of_iso (K.η.mapIso i))).of_iso i.symm

lemma Bundle.sub (hY : Bundle Y) (f : X ⟶ Y) [Mono f] : Bundle X :=
  fun U h => hY.sub_zero (U.arrow ≫ f) h

lemma Bundle.mono (hX : Bundle X) (f : X ⟶ Y) (hf : Mono (K.η.map f)) : Mono f :=
  (Preadditive.mono_iff_isZero_kernel _).mpr (hX.sub_zero (kernel.ι f)
    (((Preadditive.mono_iff_isZero_kernel _).mp hf).of_iso (PreservesKernel.iso ..)))

lemma Bundle.map_zero (hY : Bundle Y) {f : X ⟶ Y} (h : K.η.map f = 0) : f = 0 := by
  have h₁ : K.η.map (image.ι f) = 0 := by
    rw [← cancel_epi (K.η.map (factorThruImage f)), ← Functor.map_comp, image.fac, h, comp_zero]
  have h₂ : IsZero (image f) := by
    apply hY.sub_zero (image.ι f)
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (K.η.map (image.ι f)), h₁]
    simp
  rw [← image.fac f, h₂.eq_of_src (image.ι f) 0, comp_zero]

lemma Bundle.greatest (hY : Bundle Y) (f : X ⟶ Y) (h : Mono (K.η.map f)) :
    IsGreatest {U : Subobject X | IsZero (K.η.obj U)} (kernelSubobject f) := by
  constructor
  · exact ((Preadditive.mono_iff_isZero_kernel _).mp h).of_iso
      (K.η.mapIso (kernelSubobjectIso f) ≪≫ PreservesKernel.iso ..)
  · intro U hU
    rw [Subobject.le_kernel_iff]
    exact hY.map_zero (IsZero.eq_of_src hU ..)

end Seed
end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
