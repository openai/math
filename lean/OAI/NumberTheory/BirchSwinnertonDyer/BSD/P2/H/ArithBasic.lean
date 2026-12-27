module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Ranks, degrees, bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject

universe u
variable {A : Arith.{u}} {X Y Z : A.C}

instance : A.η.Additive :=
  haveI := preservesBinaryBiproducts_of_preservesBinaryProducts A.η
  A.η.additive_of_preservesBinaryBiproducts

/-- Shorthand for `deg (S : A.C)`. -/
abbrev subdeg (S : Subobject X) := deg (S : A.C)

/-- Rank as an additive length function. -/
def Arith.massLen (A : Arith.{u}) : Len A.C ℝ := (Length.std A.G).precomp A.η

@[simp] theorem massLen_apply (X : A.C) : A.massLen X = mass X := rfl
@[simp] theorem len_generic (X : A.C) : len (A.η.obj X) = mass X := rfl

theorem mass_nonneg (X : A.C) : 0 ≤ mass X := len_nonneg _

theorem mass_eq_zero : mass X = 0 ↔ Torsion X :=
  len_eq_zero.trans ⟨Torsion.mk, fun h => h.generic_zero⟩

theorem mass_of_isZero (h : IsZero X) : mass X = 0 := A.massLen.len_of_isZero h

theorem Torsion.mass_zero (h : Torsion X) : mass X = 0 := mass_eq_zero.mpr h

theorem mass_iso (e : X ≅ Y) : mass X = mass Y := A.massLen.len_iso e

theorem mass_shortExact {s : ShortComplex A.C} (h : s.ShortExact) :
    mass s.X₂ = mass s.X₁ + mass s.X₃ :=
  A.massLen.len_shortExact h

theorem deg_shortExact {s : ShortComplex A.C} (h : s.ShortExact) :
    deg s.X₂ = deg s.X₁ + deg s.X₃ :=
  A.deg_shortExact h

private theorem deg_iso_aux (e : X ≅ Y) (h : IsZero Z) :
    deg Y = deg X + deg Z := by
  let s : ShortComplex A.C := .mk e.hom (0 : Y ⟶ Z) comp_zero
  have b : s.Splitting :=
    .mk e.inv 0 e.hom_inv_id (h.eq_of_src _ _) (by
      change e.inv ≫ e.hom + (0 : Y ⟶ Z) ≫ 0 = _
      rw [zero_comp, add_zero, e.inv_hom_id])
  exact deg_shortExact b.shortExact

theorem deg_of_isZero (h : IsZero X) : deg X = 0 := by
  simpa only [left_eq_add] using deg_iso_aux (Iso.refl X) h

@[simp] theorem deg_zero : deg (0 : A.C) = 0 := deg_of_isZero (isZero_zero _)

theorem deg_iso (e : X ≅ Y) : deg X = deg Y := by
  rw [deg_iso_aux e (isZero_zero _), deg_zero, add_zero]

theorem Torsion.deg_nonneg (h : Torsion X) : 0 ≤ deg X := by
  by_cases h' : IsZero X
  · exact (deg_of_isZero h').ge
  exact (A.deg_pos_torsion X h.generic_zero h').le

theorem isZero_of_mass_deg (h : mass X = 0) (h' : deg X ≤ 0) : IsZero X := by
  by_contra h''
  exact not_lt.mpr h' (A.deg_pos_torsion X (mass_eq_zero.mp h).generic_zero h'')

/-- Rank and degree together form a faithful length to an ordered group. -/
def Arith.weight (A : Arith.{u}) : Len A.C (ℝ ×ₗ ℝ) where
  toFun X := toLex (mass X, deg X)
  zero' h := by rw [mass_of_isZero h, deg_of_isZero h]; rfl
  iso' e := by rw [mass_iso e, deg_iso e]
  exact' h := by rw [mass_shortExact h, H.deg_shortExact h]; rfl
  nonneg' X := by
    rw [Prod.Lex.le_iff]
    rcases (mass_nonneg X).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, (mass_eq_zero.mp h.symm).deg_nonneg⟩

theorem Arith.weight_faithful (A : Arith.{u}) : A.weight.Faithful := by
  intro X h
  apply isZero_of_mass_deg (congrArg (fun x => (ofLex x).1) h)
  exact (congrArg (fun x => (ofLex x).2) h).le

theorem weight_le :
    A.weight X ≤ A.weight Y ↔
    mass X < mass Y ∨ mass X = mass Y ∧ deg X ≤ deg Y :=
  Prod.Lex.le_iff

theorem weight_le_iff (h : mass X = mass Y) :
    A.weight X ≤ A.weight Y ↔ deg X ≤ deg Y := by
  rw [weight_le, h]
  simp

/-- Second component on lex pairs, for applying `congrArg`. -/
abbrev degPart (p : ℝ ×ₗ ℝ) := (ofLex p).2

theorem mass_le_of_mono (f : X ⟶ Y) [Mono f] : mass X ≤ mass Y :=
  A.massLen.len_le_of_mono f

theorem mass_le_of_epi (f : X ⟶ Y) [Epi f] : mass Y ≤ mass X :=
  A.massLen.len_le_of_epi f

theorem deg_le_of_mono (f : X ⟶ Y) [Mono f] (h : mass X = mass Y) : deg X ≤ deg Y :=
  (weight_le_iff h).mp (A.weight.len_le_of_mono f)

theorem deg_le_of_epi (f : X ⟶ Y) [Epi f] (h : mass X = mass Y) : deg Y ≤ deg X :=
  (weight_le_iff h.symm).mp (A.weight.len_le_of_epi f)

theorem isIso_of_mono_of_deg_le (f : X ⟶ Y) [Mono f] (h : mass X = mass Y)
    (hd : deg Y ≤ deg X) : IsIso f :=
  A.weight.isIso_of_mono_of_len_le A.weight_faithful f
    ((weight_le_iff h.symm).mpr hd) Contravariant.AddLECancellable

theorem isIso_of_epi_of_deg_le (f : X ⟶ Y) [Epi f] (h : mass X = mass Y)
    (hd : deg X ≤ deg Y) : IsIso f :=
  A.weight.isIso_of_epi_of_len_le A.weight_faithful f
    ((weight_le_iff h).mpr hd) Contravariant.AddLECancellable

@[simp] theorem mass_biprod (X Y : A.C) : mass (X ⊞ Y) = mass X + mass Y :=
  A.massLen.len_biprod X Y

@[simp] theorem deg_biprod (X Y : A.C) : deg (X ⊞ Y) = deg X + deg Y :=
  congrArg degPart (A.weight.len_biprod X Y)

@[simp] theorem mass_mk (f : X ⟶ Y) [Mono f] : mass (Subobject.mk f : A.C) = mass X :=
  A.massLen.size_mk f

@[simp] theorem subdeg_mk (f : X ⟶ Y) [Mono f] : subdeg (Subobject.mk f) = deg X :=
  congrArg degPart (A.weight.size_mk f)

@[simp] theorem mass_top (X : A.C) : mass ((⊤ : Subobject X) : A.C) = mass X :=
  A.massLen.size_top X

@[simp] theorem subdeg_top (X : A.C) : subdeg (⊤ : Subobject X) = deg X :=
  congrArg degPart (A.weight.size_top X)

@[simp] theorem mass_bot (X : A.C) : mass ((⊥ : Subobject X) : A.C) = 0 :=
  A.massLen.size_bot X

@[simp] theorem subdeg_bot (X : A.C) : subdeg (⊥ : Subobject X) = 0 :=
  congrArg degPart (A.weight.size_bot X)

theorem mass_quot (S : Subobject X) : mass S.quot = mass X - mass (S : A.C) := by
  apply eq_sub_of_add_eq'
  exact A.massLen.size_add_len_quot S

theorem deg_quot (S : Subobject X) : deg S.quot = deg X - subdeg S := by
  apply eq_sub_of_add_eq'
  exact congrArg degPart (A.weight.size_add_len_quot S)

theorem mass_kernel (f : X ⟶ Y) :
    mass (kernel f) = mass X - mass (imageSubobject f : A.C) := by
  apply eq_sub_of_add_eq
  exact A.massLen.len_kernel_add_rk f

theorem deg_kernel (f : X ⟶ Y) :
    deg (kernel f) = deg X - subdeg (imageSubobject f) := by
  apply eq_sub_of_add_eq
  exact congrArg degPart (A.weight.len_kernel_add_rk f)

theorem mass_cokernel (f : X ⟶ Y) :
    mass (cokernel f) = mass Y - mass (imageSubobject f : A.C) := by
  apply eq_sub_of_add_eq'
  exact A.massLen.rk_add_len_cokernel f

theorem deg_cokernel (f : X ⟶ Y) :
    deg (cokernel f) = deg Y - subdeg (imageSubobject f) := by
  apply eq_sub_of_add_eq'
  exact congrArg degPart (A.weight.rk_add_len_cokernel f)

@[simp] theorem mass_zero : mass (0 : A.C) = 0 :=
  mass_of_isZero (isZero_zero _)

theorem mass_biproduct {ι : Type*} [Fintype ι] (B : ι → A.C) :
    mass (⨁ B) = ∑ i, mass (B i) :=
  A.massLen.len_biproduct B

theorem deg_biproduct {ι : Type*} [Fintype ι] (B : ι → A.C) :
    deg (⨁ B) = ∑ i, deg (B i) := by
  let f : (ℝ ×ₗ ℝ) →+ ℝ := ⟨⟨degPart, rfl⟩, fun _ _ => rfl⟩
  exact (congrArg f (A.weight.len_biproduct B)).trans (map_sum f _ _)

@[simp] theorem mass_unit : mass (𝟙_ A.C) = 1 :=
  (len_iso (Functor.Monoidal.εIso A.η).symm).trans len_unit

@[simp] theorem mass_tensor (X Y : A.C) : mass (X ⊗ Y) = mass X * mass Y :=
  (len_iso (Functor.Monoidal.μIso A.η _ _).symm).trans (len_tensor _ _)

theorem deg_tensor (X Y : A.C) [Bundle X] :
    deg (X ⊗ Y) = mass X * deg Y + deg X * mass Y :=
  A.deg_tensor X Y Bundle.isZero_of_sub_torsion

theorem deg_tensor_right (X Y : A.C) [Bundle Y] :
    deg (X ⊗ Y) = mass X * deg Y + deg X * mass Y := by
  rw [deg_iso (β_ X Y), deg_tensor, mul_comm, add_comm, mul_comm]

/-! ### Compatibility of generic cut with lattice operations -/

@[simp] theorem liftCut_top (X : A.C) : liftCut (⊤ : Subobject X) = ⊤ :=
  Subobject.fmap_top _

@[simp] theorem liftCut_bot (X : A.C) : liftCut (⊥ : Subobject X) = ⊥ :=
  Subobject.fmap_bot _

theorem liftCut_mono : Monotone (liftCut (X := X)) :=
  fun _ _ h => Subobject.fmap_mono _ h

theorem liftCut_mk (f : X ⟶ Y) [Mono f] :
    liftCut (Subobject.mk f) = Subobject.mk (A.η.map f) :=
  (Subobject.fmap_mk _ _).trans (imageSubobject_mono _)

theorem liftCut_eq_mk (S : Subobject X) : liftCut S = Subobject.mk (A.η.map S.arrow) :=
  S.fmap_eq_mk _

@[simp] theorem size_liftCut (S : Subobject X) : size (liftCut S) = mass (S : A.C) := by
  rw [liftCut_eq_mk, size_mk, len_generic]

theorem liftCut_eq_bot (S : Subobject X) : liftCut S = ⊥ ↔ Torsion (S : A.C) := by
  rw [← size_eq_zero, size_liftCut, mass_eq_zero]

theorem liftCut_sup (S T : Subobject X) : liftCut (S ⊔ T) = liftCut S ⊔ liftCut T :=
  S.fmap_sup _ T

theorem liftCut_inf (S T : Subobject X) : liftCut (S ⊓ T) = liftCut S ⊓ liftCut T :=
  S.fmap_inf _ T

theorem liftCut_push (f : X ⟶ Y) (S : Subobject X) :
    liftCut (S.push f) = pushCut f (liftCut S) :=
  S.fmap_push _ f

theorem liftCut_pull (f : X ⟶ Y) (T : Subobject Y) :
    liftCut (T.pull f) = pullCut f (liftCut T) :=
  T.fmap_pull _ f

theorem liftCut_image (f : X ⟶ Y) :
    liftCut (imageSubobject f) = imageSubobject (A.η.map f) :=
  Subobject.fmap_image _ _

theorem liftCut_kernel (f : X ⟶ Y) :
    liftCut (kernelSubobject f) = kernelSubobject (A.η.map f) :=
  Subobject.fmap_kernel _ _

theorem liftCut_eq_top (S : Subobject X) : liftCut S = ⊤ ↔ Torsion S.quot := by
  rw [← mass_eq_zero, mass_quot, sub_eq_zero, ← size_liftCut, ← len_generic,
      ← size_eq_len_iff]
  exact eq_comm

theorem subdeg_le {S T : Subobject X} (h : S ≤ T) (he : liftCut S = liftCut T) :
    subdeg S ≤ subdeg T :=
  deg_le_of_mono (S.ofLE T h) (by rw [← size_liftCut, he, size_liftCut])

theorem eq_of_subdeg_le {S T : Subobject X} (h : S ≤ T) (he : liftCut S = liftCut T)
    (hd : subdeg T ≤ subdeg S) : S = T :=
  A.weight.eq_of_le_of_size_le A.weight_faithful h
    ((weight_le_iff (by rw [← size_liftCut, ← he, size_liftCut])).mpr hd)
    Contravariant.AddLECancellable

theorem eq_bot_iff_isZero (S : Subobject X) : S = ⊥ ↔ IsZero (S : A.C) :=
  (A.weight.size_eq_zero A.weight_faithful _).symm.trans
    (A.weight.len_eq_zero A.weight_faithful)

/-! ### Torsion and bundles -/

theorem Torsion.of_isZero (h : IsZero X) : Torsion X :=
  ⟨A.η.map_isZero h⟩

theorem Torsion.of_mono (f : X ⟶ Y) [Mono f] (hy : Torsion Y) : Torsion X :=
  ⟨hy.generic_zero.of_mono (A.η.map f)⟩

theorem Torsion.of_epi (f : X ⟶ Y) [Epi f] (hx : Torsion X) : Torsion Y :=
  ⟨hx.generic_zero.of_epi (A.η.map f)⟩

instance : Torsion (0 : A.C) := .of_isZero (isZero_zero _)

instance [h : Torsion X] (S : Subobject X) : Torsion (S : A.C) :=
  h.of_mono S.arrow

instance (f : X ⟶ Y) [h : Torsion X] : Torsion (kernel f) :=
  h.of_mono (kernel.ι f)

instance (f : X ⟶ Y) [h : Torsion Y] : Torsion (cokernel f) :=
  h.of_epi (cokernel.π f)

instance [h : Torsion X] : Torsion (X ⊗ Y) :=
  mass_eq_zero.mp (by rw [mass_tensor, h.mass_zero, zero_mul])

instance [h : Torsion Y] : Torsion (X ⊗ Y) :=
  mass_eq_zero.mp (by rw [mass_tensor, h.mass_zero, mul_zero])

instance [h : Torsion X] [h' : Torsion Y] : Torsion (X ⊞ Y) :=
  mass_eq_zero.mp (by rw [mass_biprod, h.mass_zero, h'.mass_zero, add_zero])

instance {ι : Type*} [Finite ι] (B : ι → A.C) [h : ∀ i, Torsion (B i)] :
    Torsion (⨁ B) := by
  cases nonempty_fintype ι
  rw [← mass_eq_zero, mass_biproduct]
  exact Finset.sum_eq_zero (fun i _ => (h i).mass_zero)

theorem size_eq_subdeg [h : Torsion X] (S : Subobject X) :
    size S = subdeg S := rfl

theorem bundle_iff_bot : Bundle X ↔ ∀ S : Subobject X, liftCut S = ⊥ → S = ⊥ := by
  simp only [liftCut_eq_bot, eq_bot_iff_isZero]
  constructor
  · exact fun h S hS => h.isZero_of_sub_torsion S hS.generic_zero
  · exact fun h => ⟨fun S hS => h S ⟨hS⟩⟩

theorem Bundle.eq_bot (h : Bundle X) (S : Subobject X) (hS : liftCut S = ⊥) : S = ⊥ :=
  bundle_iff_bot.mp h S hS

theorem Bundle.of_mono (f : X ⟶ Y) [Mono f] (h : Bundle Y) : Bundle X := by
  rw [bundle_iff_bot]
  intro S hS
  apply Subobject.push_injective f
  rw [Subobject.push_bot]
  apply h.eq_bot
  rw [liftCut_push, hS, pushCut, Subobject.push_bot]

instance [h : Bundle X] (S : Subobject X) : Bundle (S : A.C) :=
  h.of_mono S.arrow

instance [h : Bundle X] (f : X ⟶ Y) : Bundle (kernel f) :=
  h.of_mono (kernel.ι f)

theorem Bundle.of_isZero (h : IsZero X) : Bundle X :=
  ⟨fun S _ => h.of_mono S.arrow⟩

instance : Bundle (0 : A.C) := .of_isZero (isZero_zero _)

theorem Bundle.eq_zero_of_map (h : Bundle Y) {f : X ⟶ Y} (hf : A.η.map f = 0) :
    f = 0 := by
  rw [← Subobject.image_eq_bot_iff]
  apply h.eq_bot
  rw [liftCut_image, hf, imageSubobject_zero]

theorem generic_map_injective [h : Bundle Y] :
    Function.Injective (A.η.map (X := X) (Y := Y)) := by
  intro f g e
  apply sub_eq_zero.mp
  apply h.eq_zero_of_map
  rw [A.η.map_sub, e, sub_self]

theorem Bundle.mono_of_map (h : Bundle X) {f : X ⟶ Y} (hf : Mono (A.η.map f)) :
    Mono f := by
  rw [← Subobject.kernel_eq_bot_iff]
  apply h.eq_bot
  rw [liftCut_kernel, Subobject.kernel_eq_bot_iff]
  exact hf

theorem mono_generic_iff [h : Bundle X] (f : X ⟶ Y) : Mono (A.η.map f) ↔ Mono f :=
  ⟨h.mono_of_map, fun _ => inferInstance⟩

theorem Bundle.eq_zero_of_torsion (h : Bundle Y) (h' : Torsion X) (f : X ⟶ Y) :
    f = 0 :=
  h.eq_zero_of_map (h'.generic_zero.eq_of_src _ _)

theorem Bundle.isZero_of_torsion (h : Bundle X) (h' : Torsion X) : IsZero X :=
  (IsZero.iff_id_eq_zero _).mpr (h.eq_zero_of_torsion h' _)

theorem mass_eq_zero_iff [h : Bundle X] : mass X = 0 ↔ IsZero X :=
  ⟨fun h' => h.isZero_of_torsion (mass_eq_zero.mp h'), mass_of_isZero⟩

theorem bundle_iff_hom : Bundle Y ↔ ∀ ⦃X : A.C⦄, Torsion X → ∀ f : X ⟶ Y, f = 0 := by
  constructor
  · exact fun h _ h' => h.eq_zero_of_torsion h'
  intro h
  rw [bundle_iff_bot]
  intro S hS
  have hh := h ((liftCut_eq_bot _).mp hS) S.arrow
  exact (Subobject.mk_arrow S).symm.trans (Subobject.mk_eq_bot_iff_zero.mpr hh)

instance [hx : Bundle X] [hy : Bundle Y] : Bundle (X ⊞ Y) := by
  rw [bundle_iff_hom]
  intro _ h f
  ext
  · rw [zero_comp]; exact hx.eq_zero_of_torsion h _
  · rw [zero_comp]; exact hy.eq_zero_of_torsion h _

instance {ι : Type*} [Finite ι] (B : ι → A.C) [hb : ∀ i, Bundle (B i)] :
    Bundle (⨁ B) := by
  rw [bundle_iff_hom]
  intro _ h f
  apply biproduct.hom_ext
  intro i
  rw [zero_comp]
  exact (hb i).eq_zero_of_torsion h _

theorem bundle_of_shortExact {s : ShortComplex A.C} (h : s.ShortExact)
    (h1 : Bundle s.X₁) (h3 : Bundle s.X₃) : Bundle s.X₂ := by
  rw [bundle_iff_hom]
  intro _ ht f
  have := h.mono_f
  have e := h3.eq_zero_of_torsion ht (f ≫ s.g)
  rw [← h.exact.lift_f f e, h1.eq_zero_of_torsion ht (h.exact.lift f e), zero_comp]

theorem exists_bundle_epi (X : A.C) :
    ∃ (B : A.C) (_ : Bundle B) (f : B ⟶ X), Epi f := by
  simpa only [bundle_iff] using A.bundle_cover X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
