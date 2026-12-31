module

public import OAI.NumberTheory.Langlands.UFrame.Ring
public import OAI.CategoryTheory.Langlands.PiQLinear
public import OAI.NumberTheory.Langlands.Serre.AbelDefs

/-!
# Ultraproducing additive categories

Plain ultraproduction, as distinct from further quotienting by vanishing
limiting length. Objects are raw sequences, arrows given by sequences
modulo equality along the ultrafilter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter
open scoped Ac

variable {I : Type*} (U : UFrame I) (C : I → Ac)

/-- Quotient-category data. -/
@[instance_reducible]
def prodData : Serre.Data (Ac.pi C) where
  Hom X Y := U.Germ (fun i => Mor (Ac.eval C i X) (Ac.eval C i Y))
  seq := U.map₂ (fun _ => Mor.seq)
  map f := U.cls (fun i => (Ac.eval C i).map f)
  map_seq _ _ := rfl
  map_add _ _ := rfl
  id_seq f := by
    obtain ⟨g, rfl⟩ := U.cls_surjective f
    exact U.cls_eq.mpr (Eventually.of_forall fun i => Mor.aid_seq (g i))
  seq_id f := by
    obtain ⟨g, rfl⟩ := U.cls_surjective f
    exact U.cls_eq.mpr (Eventually.of_forall fun i => Mor.seq_aid (g i))

  seq_assoc f g h := by
    obtain ⟨a, rfl⟩ := U.cls_surjective f
    obtain ⟨b, rfl⟩ := U.cls_surjective g
    obtain ⟨c, rfl⟩ := U.cls_surjective h
    exact U.cls_eq.mpr (Eventually.of_forall fun i => Mor.seq_assoc (a i) (b i) (c i))
  add_seq f g h := by
    obtain ⟨a, rfl⟩ := U.cls_surjective f
    obtain ⟨b, rfl⟩ := U.cls_surjective g
    obtain ⟨c, rfl⟩ := U.cls_surjective h
    exact U.cls_eq.mpr (Eventually.of_forall fun i => Mor.add_seq (a i) (b i) (c i))
  seq_add f g h := by
    obtain ⟨a, rfl⟩ := U.cls_surjective f
    obtain ⟨b, rfl⟩ := U.cls_surjective g
    obtain ⟨c, rfl⟩ := U.cls_surjective h
    exact U.cls_eq.mpr (Eventually.of_forall fun i => Mor.seq_add (a i) (b i) (c i))

/-- Plain ultraproduct category. -/
@[instance_reducible]
def prodCat : Ac := (U.prodData C).cat

/-- Quotient from the product. -/
@[instance_reducible]
def prodQ : AF (Ac.pi C) (U.prodCat C) := (U.prodData C).F

/-- Inverse on objects. -/
@[instance_reducible]
def prodRepr : U.prodCat C → Ac.pi C := fun X => X

@[simp] theorem prodQ_prodRepr (X : U.prodCat C) : U.prodQ C (U.prodRepr C X) = X := rfl

@[simp] theorem prodRepr_prodQ (X : Ac.pi C) : U.prodRepr C (U.prodQ C X) = X := rfl

/-- Constructor. -/
@[instance_reducible]
def prodObj (x : ∀ i, C i) : U.prodCat C := x

variable {U C}

/-- Raw component. -/
@[instance_reducible]
def _root_.OAI.NumberTheory.Langlands.Ac.Obj.atU (X : U.prodCat C) (i : I) : C i := X i

variable (U C)

@[simp] theorem prodQ_atU (X : Ac.pi C) (i : I) :
    (U.prodQ C X).atU i = Ac.eval C i X := rfl

@[simp] theorem prodObj_atU (x : ∀ i, C i) (i : I) :
    (U.prodObj C x).atU i = x i := rfl

@[simp] theorem zero_atU (i : I) : (0 : U.prodCat C).atU i = 0 := rfl

@[simp] theorem bip_atU (X Y : U.prodCat C) (i : I) :
    (bip X Y).atU i = bip (X.atU i) (Y.atU i) := rfl

theorem prod_ext {X Y : U.prodCat C} (h : ∀ i, X.atU i = Y.atU i) : X = Y :=
  funext h

variable {C}

def arrow (X Y : U.prodCat C) (f : ∀ i, Mor (X.atU i) (Y.atU i)) : Mor X Y :=
  U.cls f

theorem arrow_eq {X Y : U.prodCat C} {f g : ∀ i, Mor (X.atU i) (Y.atU i)} :
    U.arrow X Y f = U.arrow X Y g ↔ ∀ᶠ i in U.f, f i = g i :=
  U.cls_eq

theorem arrow_eval {X Y : Ac.pi C} (f : Mor X Y) :
    U.arrow (U.prodQ C X) (U.prodQ C Y) (fun i => (Ac.eval C i).map f) =
      (U.prodQ C).map f := rfl

variable {U} in
/-- A representative arrow; operations with these are generally valid only eventually. -/
def _root_.OAI.NumberTheory.Langlands.Mor.atU {X Y : U.prodCat C} (f : Mor X Y) :
    ∀ i, Mor (X.atU i) (Y.atU i) :=
  Germ.rep f

@[simp] theorem arrow_atU {X Y : U.prodCat C} (f : Mor X Y) :
    U.arrow X Y f.atU = f :=
  Germ.cls_rep f

theorem atU_arrow (X Y : U.prodCat C) (f : ∀ i, Mor (X.atU i) (Y.atU i)) :
    ∀ᶠ i in U.f, (U.arrow X Y f).atU i = f i :=
  U.arrow_eq.mp (U.arrow_atU _)

theorem arrow_surjective (X Y : U.prodCat C) :
    Function.Surjective (U.arrow X Y) :=
  fun f => ⟨_, U.arrow_atU f⟩

theorem prodQ_full : (U.prodQ C).Full := by
  intro X Y f
  exact ⟨Ac.piMor f.atU, U.arrow_atU f⟩

instance [∀ i, QLinear (C i)] : QLinear (U.prodCat C) where
  isIso_nsmul_aid X n hn := by
    have h := (U.prodQ C).map_isIso (QLinear.isIso_nsmul_aid (U.prodRepr C X) n hn)
    have e : (U.prodQ C).map (n • aid (U.prodRepr C X)) = n • aid X :=
      map_nsmul ((U.prodQ C).mapHom _ _) _ _
    exact e ▸ h

variable (X Y Z : U.prodCat C)

@[simp] theorem arrow_aid :
    U.arrow X X (fun i => aid (X.atU i)) = aid X := rfl

@[simp] theorem arrow_zero :
    U.arrow X Y (fun _ => 0) = 0 := rfl

theorem arrow_seq (f : ∀ i, Mor (X.atU i) (Y.atU i))
    (g : ∀ i, Mor (Y.atU i) (Z.atU i)) :
    U.arrow X Z (fun i => f i ≫ₐ g i) = U.arrow X Y f ≫ₐ U.arrow Y Z g := rfl

theorem arrow_add (f g : ∀ i, Mor (X.atU i) (Y.atU i)) :
    U.arrow X Y (fun i => f i + g i) = U.arrow X Y f + U.arrow X Y g := rfl

theorem arrow_neg (f : ∀ i, Mor (X.atU i) (Y.atU i)) :
    U.arrow X Y (fun i => - f i) = - U.arrow X Y f := rfl

theorem arrow_sub (f g : ∀ i, Mor (X.atU i) (Y.atU i)) :
    U.arrow X Y (fun i => f i - g i) = U.arrow X Y f - U.arrow X Y g := rfl

theorem arrow_fst :
    U.arrow (bip X Y) X (fun i => bip.fst (Y := Y.atU i)) = bip.fst := rfl

theorem arrow_snd :
    U.arrow (bip X Y) Y (fun i => bip.snd (X := X.atU i)) = bip.snd := rfl

theorem arrow_inl :
    U.arrow X (bip X Y) (fun i => bip.inl (Y := Y.atU i)) = bip.inl := rfl

theorem arrow_inr :
    U.arrow Y (bip X Y) (fun i => bip.inr (X := X.atU i)) = bip.inr := rfl

theorem arrow_bip_map (W : U.prodCat C) (f : ∀ i, Mor (X.atU i) (Y.atU i))
    (g : ∀ i, Mor (Z.atU i) (W.atU i)) :
    U.arrow (bip X Z) (bip Y W) (fun i => bip.map (f i) (g i)) =
      bip.map (U.arrow X Y f) (U.arrow Z W g) := rfl

theorem arrow_isIso (f : ∀ i, Mor (X.atU i) (Y.atU i)) :
    (U.arrow X Y f).IsIso ↔ ∀ᶠ i in U.f, (f i).IsIso := by
  unfold Mor.IsIso
  rw [← U.arrow_aid X, ← U.arrow_aid Y, U.eventually_exists,
    (U.arrow_surjective Y X).exists]
  simp only [← arrow_seq, arrow_eq, eventually_and]

def prodIso (e : ∀ i, IsoA (X.atU i) (Y.atU i)) : IsoA X Y where
  hom := U.arrow X Y fun i => (e i).hom
  inv := U.arrow Y X fun i => (e i).inv
  hom_inv := by simp [← arrow_seq]
  inv_hom := by simp [← arrow_seq]

variable {X Y Z}

/-- To justify a choice of representative. -/
theorem atU_of_arrow {f : Mor X Y} {g : ∀ i, Mor (X.atU i) (Y.atU i)}
    (h : U.arrow X Y g = f) :
    ∀ᶠ i in U.f, f.atU i = g i :=
  U.arrow_eq.mp ((U.arrow_atU f).trans h.symm)

theorem eq_iff_atU (f g : Mor X Y) :
    f = g ↔ ∀ᶠ i in U.f, f.atU i = g.atU i := by
  rw [← U.arrow_eq, arrow_atU, arrow_atU]

theorem atU_aid (X : U.prodCat C) :
    ∀ᶠ i in U.f, (aid X).atU i = aid (X.atU i) :=
  U.atU_of_arrow (U.arrow_aid X)

theorem atU_seq (f : Mor X Y) (g : Mor Y Z) :
    ∀ᶠ i in U.f, (f ≫ₐ g).atU i = f.atU i ≫ₐ g.atU i :=
  U.atU_of_arrow (by rw [U.arrow_seq X Y Z, arrow_atU, arrow_atU])

theorem atU_zero (X Y : U.prodCat C) :
    ∀ᶠ i in U.f, (0 : Mor X Y).atU i = 0 :=
  U.atU_of_arrow (U.arrow_zero X Y)

theorem atU_add (f g : Mor X Y) :
    ∀ᶠ i in U.f, (f + g).atU i = f.atU i + g.atU i :=
  U.atU_of_arrow (by rw [arrow_add, arrow_atU, arrow_atU])

theorem atU_isIso (f : Mor X Y) :
    f.IsIso ↔ ∀ᶠ i in U.f, (f.atU i).IsIso := by
  rw [← U.arrow_isIso, arrow_atU]

end OAI.NumberTheory.Langlands.UFrame
