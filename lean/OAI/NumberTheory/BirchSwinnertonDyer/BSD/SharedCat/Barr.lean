module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Universal additive exactness via a quotient probe

Utilities for exactness arguments tested by applying *all* additive realizations
to abelian groups, including lifting solutions of pp implications and detecting
(split) middle exactness by a partial contracting homotopy.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Preadditive

namespace BSD.SharedCat.Barr

universe v
variable {C : Type*} [Category.{v} C] [Preadditive C]
  {W X Y Z : C}

section

variable (f : X ⟶ Y)

def probeObj (Z : C) : AddCommGrpCat :=
  AddCommGrpCat.of ((X ⟶ Z) ⧸ (leftComp Z f).range)

def probeMk : (X ⟶ Z) →+ (probeObj f Z) := QuotientAddGroup.mk' _

lemma probe_surj : Function.Surjective (probeMk (Z := Z) f) :=
  QuotientAddGroup.mk'_surjective _

def probeMap (g : Z ⟶ W) : probeObj f Z ⟶ probeObj f W :=
  AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (rightComp X g) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨a ≫ g, (Category.assoc _ _ _).symm⟩))

lemma probeMap_mk (a : X ⟶ Z) (g : Z ⟶ W) :
    probeMap f g (probeMk f a) = probeMk f (a ≫ g) := rfl

/-- The additive probe `Hom(X,-)/im Hom(Y,-)`. -/
def QuotProbe : C ⥤ AddCommGrpCat.{v} where
  obj := probeObj f
  map := probeMap f
  map_id Z := by
    ext z
    obtain ⟨a, rfl⟩ := probe_surj f z
    rw [probeMap_mk, Category.comp_id]
    rfl
  map_comp g h := by
    ext z
    obtain ⟨a, rfl⟩ := probe_surj f z
    rw [ConcreteCategory.comp_apply, probeMap_mk, probeMap_mk, probeMap_mk, Category.assoc]

namespace QuotProbe

def mk : (X ⟶ Z) →+ (QuotProbe f).obj Z := probeMk f

lemma surj : Function.Surjective (mk (Z := Z) f) := probe_surj f

lemma mk_eq_zero (a : X ⟶ Z) : mk f a = 0 ↔ ∃ k, f ≫ k = a :=
  QuotientAddGroup.eq_zero_iff _

@[simp]
lemma map_mk (g : Z ⟶ W) (a : X ⟶ Z) :
    (QuotProbe f).map g (mk f a) = mk f (a ≫ g) := rfl

instance : (QuotProbe f).Additive where
  map_add := by
    intro Z W g h
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨a, rfl⟩ := surj f x
    rw [map_mk, comp_add, map_add]
    rfl

lemma kills : (QuotProbe f).map f (mk f (𝟙 X)) = 0 := by
  rw [map_mk, Category.id_comp, mk_eq_zero]
  exact ⟨_, Category.comp_id _⟩

end QuotProbe
end

open QuotProbe

lemma solve_right (f : X ⟶ Y) (g : X ⟶ Z)
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive] (x : F.obj X),
      F.map f x = 0 → F.map g x = 0) : ∃ k, f ≫ k = g := by
  have eq := h (QuotProbe f) _ (kills f)
  rwa [map_mk, Category.id_comp, mk_eq_zero] at eq

lemma solve (f : X ⟶ Y) (g : W ⟶ Z) (r : X ⟶ Z)
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive] (x : F.obj X),
      F.map f x = 0 → ∃ w, F.map g w = F.map r x) :
    ∃ (j : X ⟶ W) (k : Y ⟶ Z), j ≫ g + f ≫ k = r := by
  obtain ⟨w, hw⟩ := h (QuotProbe f) _ (kills f)
  obtain ⟨j, rfl⟩ := surj f w
  rw [map_mk, map_mk, Category.id_comp, eq_comm, ← sub_eq_zero, ← map_sub, mk_eq_zero] at hw
  obtain ⟨k, hk⟩ := hw
  exact ⟨j, k, by rw [hk, add_sub_cancel]⟩

lemma solve_left (g : W ⟶ Z) (r : X ⟶ Z)
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive] (x : F.obj X),
      ∃ w, F.map g w = F.map r x) : ∃ j, j ≫ g = r := by
  obtain ⟨j, k, hk⟩ := solve (0 : X ⟶ X) g r fun F _ x _ => h F x
  exact ⟨j, by rwa [zero_comp, add_zero] at hk⟩

lemma eq_zero (g : X ⟶ Y)
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], F.map g = 0) : g = 0 := by
  obtain ⟨_, hk⟩ := solve_right (0 : X ⟶ X) g fun F _ _ _ => by rw [h F]; rfl
  rw [← hk, zero_comp]

lemma eq (f g : X ⟶ Y)
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], F.map f = F.map g) : f = g :=
  sub_eq_zero.mp (eq_zero _ fun F _ => by rw [Functor.map_sub, h F, sub_self])

lemma of_monic (f : X ⟶ Y)
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], Mono (F.map f)) : IsSplitMono f := by
  obtain ⟨k, hk⟩ := solve_right f (𝟙 _) fun F _ x hx => by
    rw [F.map_id, ConcreteCategory.id_apply]
    apply (AddCommGrpCat.mono_iff_injective _).mp (h F)
    rw [hx, map_zero]
  exact ⟨⟨⟨k, hk⟩⟩⟩

lemma of_epic (f : X ⟶ Y)
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], Epi (F.map f)) : IsSplitEpi f := by
  obtain ⟨k, hk⟩ := solve_left f (𝟙 _) fun F _ _ =>
    (AddCommGrpCat.epi_iff_surjective _).mp (h F) _
  exact ⟨⟨⟨k, hk⟩⟩⟩

lemma isIso (f : X ⟶ Y)
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], IsIso (F.map f)) : IsIso f := by
  have := of_monic f (fun _ _ => inferInstance)
  have := of_epic f (fun _ _ => inferInstance)
  exact isIso_of_mono_of_isSplitEpi _

end BSD.SharedCat.Barr

namespace BSD.SharedCat

universe v
variable {C : Type*} [Category.{v} C] {X Y Z : C} {D : Type*} [Category* D]

/-- von Neumann regularity. -/
def HasPartialInverse (f : X ⟶ Y) : Prop := ∃ g, f ≫ g ≫ f = f

namespace HasPartialInverse

lemma map {f : X ⟶ Y} (hf : HasPartialInverse f) (F : C ⥤ D) :
    HasPartialInverse (F.map f) := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨F.map g, by rw [← F.map_comp, ← F.map_comp, hg]⟩

lemma mono (f : X ⟶ Y) [IsSplitMono f] : HasPartialInverse f :=
  ⟨retraction f, IsSplitMono.id_assoc _ _⟩

lemma epi (f : X ⟶ Y) [IsSplitEpi f] : HasPartialInverse f :=
  ⟨section_ f, by rw [IsSplitEpi.id, Category.comp_id]⟩

lemma isSplitMono {f : X ⟶ Y} (hf : HasPartialInverse f) [Mono f] : IsSplitMono f := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨⟨⟨g, by rw [← cancel_mono f, Category.assoc, hg, Category.id_comp]⟩⟩⟩

lemma isSplitEpi {f : X ⟶ Y} (hf : HasPartialInverse f) [Epi f] : IsSplitEpi f := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨⟨⟨g, by rw [← cancel_epi f, hg, Category.comp_id]⟩⟩⟩

lemma epi_comp (f : X ⟶ Y) [IsSplitEpi f] {g : Y ⟶ Z} (hg : HasPartialInverse g) :
    HasPartialInverse (f ≫ g) := by
  obtain ⟨k, hk⟩ := hg
  refine ⟨k ≫ section_ f, ?_⟩
  rw [Category.assoc, Category.assoc, IsSplitEpi.id_assoc, hk]

lemma comp_mono {f : X ⟶ Y} (hf : HasPartialInverse f) (g : Y ⟶ Z) [IsSplitMono g] :
    HasPartialInverse (f ≫ g) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨retraction g ≫ k, ?_⟩
  rw [Category.assoc, Category.assoc, IsSplitMono.id_assoc, ← Category.assoc k,
    ← Category.assoc, hk]

lemma of_epi_comp (f : X ⟶ Y) [Epi f] {g : Y ⟶ Z} (h : HasPartialInverse (f ≫ g)) :
    HasPartialInverse g := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k ≫ f, by rw [← cancel_epi f, Category.assoc k, ← Category.assoc f, hk]⟩

lemma of_comp_mono {f : X ⟶ Y} (g : Y ⟶ Z) [Mono g] (h : HasPartialInverse (f ≫ g)) :
    HasPartialInverse f := by
  obtain ⟨k, hk⟩ := h
  exact ⟨g ≫ k, by rw [← cancel_mono g]; simpa only [Category.assoc] using hk⟩

end HasPartialInverse

variable [Preadditive C] [Preadditive D]

/-- A partial contracting homotopy. -/
def ContractsMiddle (S : ShortComplex C) : Prop :=
  ∃ (j : S.X₂ ⟶ S.X₁) (k : S.X₃ ⟶ S.X₂), j ≫ S.f + S.g ≫ k = 𝟙 S.X₂

lemma Barr.contracts (S : ShortComplex C)
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], (S.map F).Exact) : ContractsMiddle S := by
  refine Barr.solve _ _ _ fun F _ x hx => ?_
  rw [F.map_id, ConcreteCategory.id_apply]
  exact (ShortComplex.ab_exact_iff _).mp (h F) _ hx

namespace ContractsMiddle

variable {S : ShortComplex C}

lemma map (h : ContractsMiddle S) (F : C ⥤ D) [F.Additive] : ContractsMiddle (S.map F) := by
  obtain ⟨j, k, h⟩ := h
  exact ⟨F.map j, F.map k, by simpa using! congrArg (F.map) h⟩

lemma lift (h : ContractsMiddle S) (f : X ⟶ S.X₂) (w : f ≫ S.g = 0) :
    ∃ j, j ≫ S.f = f := by
  obtain ⟨j, k, h⟩ := h
  refine ⟨f ≫ j, ?_⟩
  have t := f ≫= h
  rwa [comp_add, ← Category.assoc f S.g, w, zero_comp, add_zero,
    Category.comp_id, ← Category.assoc] at t

lemma desc (h : ContractsMiddle S) (g : S.X₂ ⟶ X) (w : S.f ≫ g = 0) :
    ∃ k, S.g ≫ k = g := by
  obtain ⟨j, k, h⟩ := h
  refine ⟨k ≫ g, ?_⟩
  have t := h =≫ g
  rwa [add_comp, Category.assoc, w, comp_zero, zero_add, Category.id_comp, Category.assoc] at t

lemma f (h : ContractsMiddle S) : HasPartialInverse S.f := by
  obtain ⟨j, k, h⟩ := h
  refine ⟨j, ?_⟩
  have t := S.f ≫= h
  rwa [comp_add, S.zero_assoc, zero_comp, add_zero, Category.comp_id] at t

lemma g (h : ContractsMiddle S) : HasPartialInverse S.g := by
  obtain ⟨j, k, h⟩ := h
  refine ⟨k, ?_⟩
  have t := h =≫ S.g
  rwa [add_comp, Category.assoc, S.zero, comp_zero, zero_add,
    Category.assoc, Category.id_comp] at t

lemma exact (h : ContractsMiddle S) [S.HasHomology] : S.Exact := by
  obtain ⟨j, hj⟩ := h.lift _ S.iCycles_g
  rw [S.exact_iff_iCycles_pOpcycles_zero, ← hj, Category.assoc, S.f_pOpcycles, comp_zero]

lemma splits (h : ContractsMiddle S) [Mono S.f] [Epi S.g] : Nonempty S.Splitting := by
  obtain ⟨j, k, h⟩ := h
  refine ⟨⟨j, k, ?_, ?_, h⟩⟩
  · have t := S.f ≫= h
    rw [comp_add, S.zero_assoc, zero_comp, add_zero, Category.comp_id] at t
    rwa [← cancel_mono S.f, Category.assoc, Category.id_comp]
  · have t := h =≫ S.g
    rw [add_comp, Category.assoc, S.zero, comp_zero, zero_add,
      Category.assoc, Category.id_comp] at t
    rwa [← cancel_epi S.g, Category.comp_id]

end ContractsMiddle

lemma Barr.splits (S : ShortComplex C)
    (hex : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], (S.map F).Exact)
    (hmono : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], Mono (F.map S.f))
    (hepi : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], Epi (F.map S.g)) :
    Nonempty S.Splitting := by
  have := of_monic _ hmono
  have := of_epic _ hepi
  exact (contracts S hex).splits

section

variable [IsIdempotentComplete C]

omit [Preadditive C] in
lemma HasPartialInverse.factor {f : X ⟶ Y} (h : HasPartialInverse f) :
    ∃ (I : C) (e : X ⟶ I) (i : I ⟶ Y), e ≫ i = f ∧ IsSplitEpi e ∧ IsSplitMono i := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨I, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split Y (g ≫ f)
    (by rw [Category.assoc, hg])
  refine ⟨I, f ≫ p, i, by rw [Category.assoc, hpi, hg],
    ⟨⟨⟨i ≫ g, ?_⟩⟩⟩, ⟨⟨⟨p, hip⟩⟩⟩⟩
  rw [Category.assoc, ← Category.assoc g, ← hpi, Category.assoc, hip, Category.comp_id, hip]

lemma HasPartialInverse.kernel {f : X ⟶ Y} (h : HasPartialInverse f) :
    ∃ (K : C) (i : K ⟶ X) (w : i ≫ f = 0), IsSplitMono i ∧ ContractsMiddle (.mk i f w) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨I, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - f ≫ g)
    (Idempotents.idem_of_id_sub_idem _ (by rw [Category.assoc, ← Category.assoc g,
      ← Category.assoc, hg]))
  have : IsSplitEpi p := ⟨⟨⟨i, hip⟩⟩⟩
  have w : i ≫ f = 0 := by
    rw [← cancel_epi p, ← Category.assoc, hpi, sub_comp, Category.id_comp,
      Category.assoc, hg, sub_self, comp_zero]
  exact ⟨I, i, w, ⟨⟨⟨p, hip⟩⟩⟩, p, g, eq_sub_iff_add_eq.mp hpi⟩

lemma HasPartialInverse.cokernel {f : X ⟶ Y} (h : HasPartialInverse f) :
    ∃ (K : C) (p : Y ⟶ K) (w : f ≫ p = 0), IsSplitEpi p ∧ ContractsMiddle (.mk f p w) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨I, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split Y (𝟙 Y - g ≫ f)
    (Idempotents.idem_of_id_sub_idem _ (by rw [Category.assoc, hg]))
  have : IsSplitMono i := ⟨⟨⟨p, hip⟩⟩⟩
  have w : f ≫ p = 0 := by
    rw [← cancel_mono i, Category.assoc, hpi, comp_sub, Category.comp_id, hg, sub_self, zero_comp]
  exact ⟨I, p, w, ⟨⟨⟨i, hip⟩⟩⟩, g, i, eq_sub_iff_add_eq'.mp hpi⟩

lemma complement_mono (f : X ⟶ Y) [IsSplitMono f] :
    ∃ (Z : C) (p : Y ⟶ Z) (w : f ≫ p = 0), Nonempty (ShortComplex.mk f p w).Splitting := by
  obtain ⟨Z, p, w, _, h⟩ := (HasPartialInverse.mono f).cokernel
  exact ⟨Z, p, w, @ContractsMiddle.splits _ _ _ _ h (inferInstanceAs (Mono f))
    (inferInstanceAs (Epi p))⟩

lemma complement_epi (f : X ⟶ Y) [IsSplitEpi f] :
    ∃ (Z : C) (i : Z ⟶ X) (w : i ≫ f = 0), Nonempty (ShortComplex.mk i f w).Splitting := by
  obtain ⟨Z, i, w, _, h⟩ := (HasPartialInverse.epi f).kernel
  exact ⟨Z, i, w, @ContractsMiddle.splits _ _ _ _ h (inferInstanceAs (Mono i))
    (inferInstanceAs (Epi f))⟩

end

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
