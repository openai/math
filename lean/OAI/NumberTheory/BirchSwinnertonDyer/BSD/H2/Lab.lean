module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Internal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Lab

Additive category of labels. For each morphism `u`, `Lab.Rep u f` means
that `f` (an almost additive sequence of functions) represents `u`.
Like CountCat, via tests; here all finite-rate labels (no thinness
requirement), and tests indexed by labels to stay in Type.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open BSD.P2.Count
open Filter

namespace BSD.H2

/-- Wrapper distinguishing the additive category of labels. -/
structure Lab (σ : Scale) where
  label : Label σ

abbrev Label.lab {σ : Scale} (A : Label σ) : Lab σ := ⟨A⟩

namespace Lab

variable {σ : Scale} {A B C : Lab σ}

instance : CoeFun (Lab σ) (fun _ => ℕ → Letter) := ⟨fun A => A.label⟩

abbrev carrier (A : Lab σ) (n : ℕ) : Type := A n

abbrev Map (A B : Lab σ) := Label.Map A.label B.label

abbrev IndexOf (I : Lab σ) : Index where
  val := I.carrier
  fintype _ := Fintype.ofFinite _

abbrev Test (A I : Lab σ) := Reduced σ (IndexOf I) A.carrier

abbrev test (A I : Lab σ) : Map I A →+ Test A I :=
  Reduced.mk σ (IndexOf I) A.carrier

variable {I : Lab σ}

-- Following [Category](../P2/Category.lean) and [Internal](../P2/Internal.lean)
abbrev reindex {J : Lab σ} (p : Map J I) : Test A I →+ Test A J := Reduced.reindex p

def Natural {X Y : Lab σ} (u : ∀ I : Lab σ, X.Test I →+ Y.Test I) : Prop :=
  ∀ (I J : Lab σ) (p : ∀ n, J n → I n) (x : X.Test I),
    reindex p (u I x) = u J (reindex p x)

def homGroup (X Y : Lab σ) : AddSubgroup (∀ I : Lab σ, X.Test I →+ Y.Test I) where
  carrier := {u | Natural (X:=X) (Y:=Y) u}
  zero_mem' _ _ p _ := map_zero (reindex p)
  add_mem' {u v} hu hv I J p x := by
    simp only [Pi.add_apply, AddMonoidHom.add_apply, map_add, hu I J p x, hv I J p x]
  neg_mem' {u} hu I J p x := by
    simp only [Pi.neg_apply, AddMonoidHom.neg_apply, map_neg, hu I J p x]


instance : SmallCategory (Lab σ) where
  Hom X Y := homGroup X Y
  id _ := ⟨fun _ => AddMonoidHom.id _, fun _ _ _ _ => rfl⟩
  comp u v := ⟨fun I => (v.1 I).comp (u.1 I), fun I J p x =>
    (v.2 I J p (u.1 I x)).trans (congrArg (v.1 J) (u.2 I J p x))⟩

variable {X Y Z : Lab σ}

def app (I : Lab σ) (u : X ⟶ Y) : X.Test I →+ Y.Test I := u.1 I

theorem naturality (u : X ⟶ Y) {I J : Lab σ} (p : ∀ n, J n → I n) (x : X.Test I) :
    reindex p (app I u x) = app J u (reindex p x) := u.2 I J p x

@[ext] theorem hom_ext {u v : X ⟶ Y}
    (h : ∀ I x, app I u x = app I v x) : u = v :=
  Subtype.ext <| funext fun I => AddMonoidHom.ext (h I)

def mkHom (u : ∀ I, X.Test I →+ Y.Test I)
    (hu : Natural (X:=X) (Y:=Y) u) : X ⟶ Y := ⟨u, hu⟩

instance : Preadditive (Lab σ) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homGroup X Y))
  add_comp _ _ _ u v w := hom_ext fun I x => map_add (app I w) (app I u x) (app I v x)
  comp_add _ _ _ _ _ _ := rfl


@[simp] theorem app_id (I : Lab σ) (x : X.Test I) : app I (𝟙 X) x = x := rfl

@[simp] theorem app_comp (I : Lab σ) (u : X ⟶ Y) (v : Y ⟶ Z) (x : X.Test I) :
    app I (u ≫ v) x = app I v (app I u x) := rfl

@[simp] theorem app_add (I : Lab σ) (u v : X ⟶ Y) (x : X.Test I) :
    app I (u + v) x = app I u x + app I v x := rfl

@[simp] theorem app_sub (I : Lab σ) (u v : X ⟶ Y) (x : X.Test I) :
    app I (u - v) x = app I u x - app I v x := rfl

@[simp] theorem app_zero (I : Lab σ) (x : X.Test I) : app I (0 : X ⟶ Y) x = 0 := rfl

abbrev prod (A B : Lab σ) := (A.label ⊗ B.label).lab

open Reduced (mk_surj mk_eq_mk)

def universal (X : Lab σ) : X.Test X :=
  X.test _ (fun _ x => x)

theorem hom_ext_universal {u v : X ⟶ Y}
    (h : app X u X.universal = app X v X.universal) : u = v := by
  apply hom_ext
  intro I x
  obtain ⟨x,rfl⟩ := mk_surj x
  change app I u (reindex x X.universal) = app I v (reindex x X.universal)
  rw [← naturality, h, naturality]

/-- The arrow is represented by an internal function. -/
def Rep (u : X ⟶ Y) (f : ∀ n, X n → Y n) : Prop :=
  app X u X.universal = Y.test X f

theorem exists_rep (u : X ⟶ Y) : ∃ f, Rep u f := by
  obtain ⟨f,h⟩ := mk_surj (app X u X.universal)
  exact ⟨f,h.symm⟩

namespace Rep

variable {u v : X ⟶ Y} {f g : ∀ n, X n → Y n}

theorem app_test (h : Rep u f) (x : ∀ n, I n → X n) :
    app I u (X.test I x) = Y.test I (fun n i => f n (x n i)) := by
  change app I u (reindex x X.universal) = _
  unfold Rep at h
  rw [← naturality, h]; rfl

theorem eq_iff (h : Rep u f) (k : Rep v g) :
    u = v ↔ cost σ (f-g) = 0 := by
  unfold Rep at *
  rw [←mk_eq_mk (I := X.IndexOf), ← h, ← k]
  exact ⟨fun e => by rw [e], hom_ext_universal⟩

theorem congr (h : Rep u f) (k : cost σ (f-g) = 0) : Rep u g :=
  h.trans ((mk_eq_mk ..).mpr k)

theorem comp {v : Y ⟶ Z} {g} (h : Rep u f) (k : Rep v g) :
    Rep (u ≫ v) (fun n => g n ∘ f n) := by
  unfold Rep at h ⊢
  rw [app_comp,h]
  exact k.app_test _

theorem add (h : Rep u f) (k : Rep v g) : Rep (u+v) (f+g) := by
  unfold Rep at *
  rw [app_add, h, k, map_add]

theorem sub (h : Rep u f) (k : Rep v g) : Rep (u-v) (f-g) := by
  unfold Rep at *
  rw [app_sub, h, k, map_sub]

theorem id : Rep (𝟙 X) (fun _ x => x) := rfl

theorem zero : Rep (0 : X ⟶ Y) 0 := by rw [Rep, app_zero, map_zero]

end Rep
/-- Build arrow from an internal function (use if almost-additive). -/
def byRep (X Y : Lab σ) (f : ∀ n, X n → Y n) : X ⟶ Y := by
  classical
  exact if h : AlmostAdd σ f then mkHom (fun I => h.reduced I.IndexOf)
    (fun I J p x => by obtain ⟨x,rfl⟩ := mk_surj x; rfl) else 0

variable {f : ∀ n, X n → Y n}

theorem rep_byRep (h : AlmostAdd σ f) : Rep (byRep X Y f) f := by
  rw [byRep, _root_.dite_eq_left h]; rfl

theorem test_eq_test {x y : Map I X} :
    test X I x = test X I y ↔ cost σ (x-y) = 0 :=
  mk_eq_mk (I := I.IndexOf) x y

theorem Rep.almostAdd {u : X ⟶ Y} (h : Rep u f) : AlmostAdd σ f :=
  aux (I := X.prod X) (fun _ => Prod.fst) (fun _ => Prod.snd)
where
  aux {I : Lab σ} (x y : Map I X) :
      cost σ ((fun n i => f n ((x+y) n i)) -
        ((fun n i => f n (x n i)) + (fun n i => f n (y n i)))) = 0 := by
    rw [← test_eq_test (X := Y) (I := I), map_add,
        ← h.app_test, ← h.app_test, ← h.app_test, map_add, map_add]

theorem almostAdd_iff : AlmostAdd σ f ↔ ∃ u : X ⟶ Y, Rep u f :=
  ⟨fun h => ⟨_,rep_byRep h⟩, fun ⟨_,h⟩ => h.almostAdd⟩

def ofAdd (X Y : Lab σ) (f : ∀ n, X n →+ Y n) : X ⟶ Y :=
  byRep X Y (fun n => f n)

theorem rep_ofAdd (f : ∀ n, X n →+ Y n) :
    Rep (ofAdd X Y f) (fun n => f n) :=
  rep_byRep (.of_eventually (Eventually.of_forall fun _ => map_add _))


theorem Rep.ext {u v : X ⟶ Y} {f g} (h : Rep u f) (k : Rep v g)
    (eq : ∀ n x, f n x = g n x) : u = v :=
  hom_ext_universal (h.trans ((congrArg _ (funext fun n => funext (eq n))).trans k.symm))

def frame (X Y : Lab σ) : SumFrame X Y (X.prod Y) :=
  let P := X.prod Y
  let fst := ofAdd P X (fun n => .fst (X n) (Y n))
  have rfst : Rep fst (fun _ => Prod.fst) := rep_ofAdd _
  let snd := ofAdd P Y (fun n => .snd (X n) (Y n))
  have rsnd : Rep snd (fun _ => Prod.snd) := rep_ofAdd _
  let inl := ofAdd X P (fun n => .inl (X n) (Y n))
  have rinl : Rep inl (fun _ => (fun x => (x,0))) := rep_ofAdd _
  let inr := ofAdd Y P (fun n => .inr (X n) (Y n))
  have rinr : Rep inr (fun _ => (fun y => (0,y))) := rep_ofAdd _
  { fst, snd, inl, inr
    inl_fst := (rinl.comp rfst).ext .id (fun _ _ => rfl)
    inl_snd := (rinl.comp rsnd).ext .zero (fun _ _ => rfl)
    inr_fst := (rinr.comp rfst).ext .zero (fun _ _ => rfl)
    inr_snd := (rinr.comp rsnd).ext .id (fun _ _ => rfl)
    total := ((rfst.comp rinl).add (rsnd.comp rinr)).ext .id fun _ z =>
      Prod.ext (add_zero z.1) (zero_add z.2) }


namespace Rep

theorem fst : Rep (frame X Y).fst (fun _ => Prod.fst) :=
  rep_ofAdd _

theorem snd : Rep (frame X Y).snd (fun _ => Prod.snd) :=
  rep_ofAdd _

theorem inl : Rep (frame X Y).inl (fun _ => (fun x => (x,0))) :=
  rep_ofAdd _

theorem inr : Rep (frame X Y).inr (fun _ => (fun y => (0,y))) :=
  rep_ofAdd _

theorem neg {u : X ⟶ Y} (h : Rep u f) : Rep (-u) (-f) := by
  simpa only [zero_sub] using Rep.zero.sub h

theorem of_eq {u : X ⟶ Y} (h : Rep u f) {g : Map X Y}
    (eq : ∀ n x, f n x = g n x) : Rep u g :=
  h.trans (congrArg _ (funext fun n => funext (eq n)))

theorem lift {u : Z ⟶ X} {v : Z ⟶ Y} {f g} (h : Rep u f) (k : Rep v g) :
    Rep ((frame X Y).bin.lift u v) (fun n z => (f n z, g n z)) :=
  ((h.comp inl).add (k.comp inr)).of_eq fun n z =>
    Prod.ext (add_zero (f n z)) (zero_add (g n z))

theorem desc {u : X ⟶ Z} {v : Y ⟶ Z} {f g} (h : Rep u f) (k : Rep v g) :
    Rep ((frame X Y).bin.desc u v) (fun n z => f n z.1 + g n z.2) :=
  (fst.comp h).add (snd.comp k)

end Rep

open CategoryTheory.Limits

theorem unit_isZero : IsZero (𝟙_ (Label σ)).lab :=
  (IsZero.iff_id_eq_zero _).mpr (Rep.id.ext .zero (fun _ _ => rfl))


instance : HasZeroObject (Lab σ) := ⟨_,unit_isZero⟩

instance : HasBinaryBiproducts (Lab σ) :=
  ⟨fun X Y => hasBinaryBiproduct_of_total (frame X Y).bin.toBinaryBicone (frame X Y).total⟩


instance : HasFiniteBiproducts (Lab σ) :=
  have : HasFiniteProducts (Lab σ) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts


/-- The shear automorphism on the biproduct is represented by the label shear. -/
theorem Rep.shear {u : X ⟶ Y} (h : Rep u f) :
    Rep (𝟙 (X.prod Y) + (frame X Y).fst ≫ u ≫ (frame X Y).inr)
      (Label.shear (A := X.label) (B := Y.label) f) :=
  (Rep.id.add (Rep.fst.comp (h.comp Rep.inr))).of_eq fun _ z =>
    Prod.ext (add_zero z.1) rfl

end Lab
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
