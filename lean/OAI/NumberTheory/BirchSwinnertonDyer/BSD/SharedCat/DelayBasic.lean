module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Basic.Real.Basic

/-!
# Additive delay filtrations

An additive delay filtration on a category is a family, indexed by real delays, of
subgroups of morphism spaces. Composition adds delay bounds.

We do not require isomorphisms to have nonnegative delay! Consequently, when using
direct sums or retracts, we need to make sure the *chosen* sums or retracts have
structural morphisms of delay ≥0. We call these fast sums and fast splittings.

This file also sets up delay-preserving functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive Limits

namespace BSD.SharedCat

universe w v v' v'' u u' u''

/-- A delay filtration on a preadditive category. -/
class FDel (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- `del a f` says that `f` has delay at least `a`. -/
  del {X Y : C} (a : ℝ) (f : X ⟶ Y) : Prop
  mono {X Y : C} {a b : ℝ} {f : X ⟶ Y} : del a f → b ≤ a → del b f
  zero {X Y : C} {a : ℝ} : del a (0 : X ⟶ Y)
  neg {X Y : C} {a : ℝ} {f : X ⟶ Y} : del a f → del a (-f)
  add {X Y : C} {a : ℝ} {f g : X ⟶ Y} : del a f → del a g → del a (f + g)
  id (X : C) : del 0 (𝟙 X)
  comp {X Y Z : C} {a b : ℝ} {f : X ⟶ Y} {g : Y ⟶ Z} :
    del a f → del b g → del (a + b) (f ≫ g)
  exists_del {X Y : C} (f : X ⟶ Y) : ∃ a, del a f

variable {C : Type u} [Category.{v} C] [Preadditive C] [FDel C]
  {X Y Z : C} {a b c : ℝ}

/-- `Del a f` says that `f` has delay at least `a`. -/
abbrev Del (a : ℝ) (f : X ⟶ Y) := FDel.del a f

theorem exists_del (f : X ⟶ Y) : ∃ a, Del a f := FDel.exists_del f

namespace Del

theorem mono {f : X ⟶ Y} (hf : Del a f) (h : b ≤ a) : Del b f := FDel.mono hf h

@[simp] theorem zero : Del a (0 : X ⟶ Y) := FDel.zero

theorem neg {f : X ⟶ Y} (hf : Del a f) : Del a (-f) := FDel.neg hf

@[simp] theorem neg_iff {f : X ⟶ Y} : Del a (-f) ↔ Del a f :=
  ⟨fun h => by simpa using h.neg, neg⟩

theorem add {f g : X ⟶ Y} (hf : Del a f) (hg : Del a g) : Del a (f + g) := FDel.add hf hg

theorem sub {f g : X ⟶ Y} (hf : Del a f) (hg : Del a g) : Del a (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

@[simp] theorem id (X : C) : Del 0 (𝟙 X) := FDel.id _

theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Del a f) (hg : Del b g) :
    Del (a + b) (f ≫ g) := FDel.comp hf hg

theorem comp_of_le {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Del a f) (hg : Del b g) (h : c ≤ a + b) :
    Del c (f ≫ g) := (hf.comp hg).mono h

theorem zero_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Del 0 f) (hg : Del b g) :
    Del b (f ≫ g) := by simpa using hf.comp hg

theorem comp_zero {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Del a f) (hg : Del 0 g) :
    Del a (f ≫ g) := by simpa using hf.comp hg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → (X ⟶ Y)} (h : ∀ i ∈ s, Del a (f i)) :
    Del a (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

theorem nsmul {f : X ⟶ Y} (hf : Del a f) (n : ℕ) : Del a (n • f) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [succ_nsmul] using ih.add hf

theorem zsmul {f : X ⟶ Y} (hf : Del a f) (n : ℤ) : Del a (n • f) := by
  cases n with
  | ofNat n => simpa using hf.nsmul n
  | negSucc n => simpa using (hf.nsmul (n+1)).neg

@[simp] theorem eqToHom (h : X = Y) : Del 0 (eqToHom h) := by subst h; simp

end Del

/-- Chosen splitting of an idempotent with structure maps of delay ≥0. -/
structure FastSplit (p : X ⟶ X) where
  obj : C
  ι : obj ⟶ X
  π : X ⟶ obj
  ι_π : ι ≫ π = 𝟙 _
  π_ι : π ≫ ι = p
  ι_del : Del 0 ι
  π_del : Del 0 π

/-- Fast completeness for idempotents of delay ≥0. -/
class HasFastSplitting (C : Type u) [Category.{v} C] [Preadditive C] [FDel C] : Prop where
  exists_split {X : C} (p : X ⟶ X) : p ≫ p = p → Del 0 p → Nonempty (FastSplit p)

/-- Chosen fast splitting. -/
def fastSplit [HasFastSplitting C] {p : X ⟶ X} (hp : p ≫ p = p)
    (hd : Del 0 p) : FastSplit p :=
  (HasFastSplitting.exists_split p hp hd).some

/-- A sum in fast coordinates. -/
structure FastSum {J : Type w} (F : J → C) where
  obj : C
  ι (j : J) : F j ⟶ obj
  π (j : J) : obj ⟶ F j
  ι_π_self (j : J) : ι j ≫ π j = 𝟙 _
  ι_π_ne {i j : J} : i ≠ j → ι i ≫ π j = 0
  total [Fintype J] : ∑ j, π j ≫ ι j = 𝟙 _
  ι_del (j : J) : Del 0 (ι j)
  π_del (j : J) : Del 0 (π j)

/-- Fast finite sums. -/
class HasFastSums (C : Type u) [Category.{v} C] [Preadditive C] [FDel C] : Prop where
  exists_sum {J : Type} [Finite J] (F : J → C) : Nonempty (FastSum F)

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [FDel D]
  {E : Type u''} [Category.{v''} E] [Preadditive E] [FDel E]

/-- Delay-preserving functors. -/
class PreservesDel (F : C ⥤ D) : Prop where
  map_del {X Y : C} {a : ℝ} {f : X ⟶ Y} : Del a f → Del a (F.map f)

theorem Del.map (F : C ⥤ D) [PreservesDel F] {f : X ⟶ Y} (hf : Del a f) :
    Del a (F.map f) := PreservesDel.map_del hf

instance : PreservesDel (𝟭 C) where map_del := fun h => h

instance (F : C ⥤ D) (G : D ⥤ E) [PreservesDel F] [PreservesDel G] :
    PreservesDel (F ⋙ G) where map_del h := (h.map F).map G

namespace FastSplit

variable {p : X ⟶ X} (S : FastSplit p)

attribute [reassoc (attr := simp)] ι_π π_ι
attribute [simp] ι_del π_del

@[reassoc (attr := simp)]
lemma p_π : p ≫ S.π = S.π := by
  conv_lhs => lhs; rw [← S.π_ι]
  simp only [Category.assoc, ι_π, Category.comp_id]

@[reassoc (attr := simp)]
lemma ι_p : S.ι ≫ p = S.ι := by
  conv_lhs => rhs; rw [← S.π_ι]
  simp only [ι_π_assoc]

instance : Mono S.ι := ⟨fun f g h => by simpa using h =≫ S.π⟩

instance : Epi S.π := ⟨fun f g h => by simpa using S.ι ≫= h⟩

/-- Image under a delay-preserving functor. -/
@[simps]
def map (G : C ⥤ D) [PreservesDel G] : FastSplit (G.map p) where
  obj := G.obj S.obj
  ι := G.map S.ι
  π := G.map S.π
  ι_π := by rw [← G.map_comp, ι_π, G.map_id]
  π_ι := by rw [← G.map_comp, π_ι]
  ι_del := S.ι_del.map G
  π_del := S.π_del.map G

end FastSplit

namespace FastSum

variable {J : Type*} {F : J → C} (S : FastSum F)

attribute [reassoc (attr := simp)] ι_π_self
attribute [reassoc] ι_π_ne
attribute [simp] total ι_del π_del

@[reassoc]
theorem ι_π [DecidableEq J] (i j : J) :
    S.ι i ≫ S.π j = if h : i = j then eqToHom (congrArg F h) else 0 := by
  split
  · subst j; simp
  · exact S.ι_π_ne ‹_›

/-- Image under a delay-preserving additive functor. -/
@[simps]
def map (G : C ⥤ D) [G.Additive] [PreservesDel G] : FastSum (fun j => G.obj (F j)) where
  obj := G.obj S.obj
  ι j := G.map (S.ι j)
  π j := G.map (S.π j)
  ι_π_self j := by rw [← G.map_comp, ι_π_self, G.map_id]
  ι_π_ne h := by rw [← G.map_comp, S.ι_π_ne h, G.map_zero]
  total := by intro _; simp only [← G.map_comp, ← G.map_sum, total, G.map_id]
  ι_del j := (S.ι_del j).map G
  π_del j := (S.π_del j).map G

/-- Pullback to a smaller enumeration. -/
def reindex {J' : Type*} (e : J' ≃ J) : FastSum (F ∘ e) where
  obj := S.obj
  ι j := S.ι (e j)
  π j := S.π (e j)
  ι_π_self j := S.ι_π_self (e j)
  ι_π_ne h := S.ι_π_ne (e.injective.ne h)
  total := by
    intro _
    let := Fintype.ofEquiv J' e
    exact (e.sum_comp (fun j => S.π j ≫ S.ι j)).trans S.total
  ι_del j := S.ι_del (e j)
  π_del j := S.π_del (e j)

/-- Underlying bicone. -/
@[simps]
def bicone : Bicone F where
  pt := S.obj
  ι := S.ι
  π := S.π
  ι_π := by
    classical
    exact S.ι_π

variable [Finite J]

/-- The underlying bilimit. -/
def isBilimit : S.bicone.IsBilimit :=
  letI := Fintype.ofFinite J
  isBilimitOfTotal _ S.total

theorem ext_to {f g : X ⟶ S.obj} (h : ∀ j, f ≫ S.π j = g ≫ S.π j) : f = g :=
  S.isBilimit.isLimit.hom_ext (fun j => h j.as)

theorem ext_from {f g : S.obj ⟶ X} (h : ∀ j, S.ι j ≫ f = S.ι j ≫ g) : f = g :=
  S.isBilimit.isColimit.hom_ext (fun j => h j.as)

/-- Into a fast sum. -/
def lift (f : ∀ j, X ⟶ F j) : X ⟶ S.obj :=
  letI := Fintype.ofFinite J
  ∑ j, f j ≫ S.ι j

/-- Out of a fast sum. -/
def desc (f : ∀ j, F j ⟶ X) : S.obj ⟶ X :=
  letI := Fintype.ofFinite J
  ∑ j, S.π j ≫ f j

@[reassoc (attr := simp)]
lemma lift_π (f : ∀ j, X ⟶ F j) (j : J) : S.lift f ≫ S.π j = f j := by
  classical
  let := Fintype.ofFinite J
  simp [lift, sum_comp, ι_π, comp_dite]

@[reassoc (attr := simp)]
lemma ι_desc (f : ∀ j, F j ⟶ X) (j : J) : S.ι j ≫ S.desc f = f j := by
  classical
  let := Fintype.ofFinite J
  simp [desc, comp_sum, ι_π_assoc, dite_comp]

lemma del_lift {f : ∀ j, X ⟶ F j} (hf : ∀ j, Del a (f j)) : Del a (S.lift f) :=
  letI := Fintype.ofFinite J
  Del.sum (fun j _ => (hf j).comp_zero (S.ι_del j))

lemma del_desc {f : ∀ j, F j ⟶ X} (hf : ∀ j, Del a (f j)) : Del a (S.desc f) :=
  letI := Fintype.ofFinite J
  Del.sum (fun j _ => (S.π_del j).zero_comp (hf j))

lemma del_to {f : X ⟶ S.obj} (hf : ∀ j, Del a (f ≫ S.π j)) : Del a f := by
  rw [show f = _ from (S.ext_to (S.lift_π (fun j => f ≫ S.π j))).symm]
  exact S.del_lift hf

lemma del_from {f : S.obj ⟶ X} (hf : ∀ j, Del a (S.ι j ≫ f)) : Del a f := by
  rw [show f = _ from (S.ext_from (S.ι_desc (fun j => S.ι j ≫ f))).symm]
  exact S.del_desc hf

end FastSum

/-- A choice of fast sum. -/
def fastSum [HasFastSums C] {J : Type w} [Finite J] (F : J → C) : FastSum F := by
  letI := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let S := (HasFastSums.exists_sum (F ∘ e.symm)).some
  rw [show F = (F ∘ e.symm) ∘ e by ext j; simp]
  exact S.reindex e

theorem HasFastSums.hasFiniteBiproducts [HasFastSums C] : HasFiniteBiproducts C :=
  ⟨fun _ => ⟨fun F => HasBiproduct.mk ⟨_, (fastSum F).isBilimit⟩⟩⟩

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
