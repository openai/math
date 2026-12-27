module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Basic
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.Additive
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES
import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open BSD.SharedCat
namespace BSD.P3.Replay



/-- Engine producing complexes on coefficients. -/
structure Engine (E D : Type*) [Category* E] [Category* D] [Preadditive E] [Preadditive D] where
  F : E ⥤ CochainComplex D ℤ
  add : F.Additive
  ge (M : E) : (F.obj M).IsStrictlyGE 0

attribute [instance] Engine.add Engine.ge

/-- Auxiliary layer. -/
structure Layer (E : Type*) [Category* E] [Preadditive E] where
  B : E ⥤ E
  addB : B.Additive
  Q : E ⥤ E
  addQ : Q.Additive
  η : 𝟭 E ⟶ B
  π : B ⟶ Q
  zero (M : E) : η.app M ≫ π.app M = 0

attribute [instance] Layer.addB Layer.addQ

variable {E D : Type*} [Category* E] [Preadditive E] [Category* D] [Preadditive D]

/-- Period replacement augmentation. -/
structure Aug (P : Engine E E) where
  ι : 𝟭 E ⟶ P.F ⋙ eval E _ 0
  zero (M : E) : ι.app M ≫ (P.F.obj M).d 0 1 = 0

namespace Engine

variable (C : Engine E D)

instance (M : E) : CochainLower (C.F.obj M) :=
  ⟨⟨0, C.ge _⟩⟩

lemma geX (M : E) (j : ℤ) (hj : j < 0) : IsZero ((C.F.obj M).X j) :=
  (isStrictlyGE_iff _ _).mp (C.ge _) j hj

lemma isZeroX (M : E) (h : IsZero M) (j : ℤ) : IsZero ((C.F.obj M).X j) :=
  (eval D _ j).map_isZero (C.F.map_isZero h)


/-- Apply engine termwise. -/
abbrev bi : CochainComplex E ℤ ⥤ Bichain D :=
  C.F.mapHomologicalComplex _

instance (M : CochainComplex E ℤ) [CochainLower M] :
    Bichain.Lower (C.bi.obj M) := by
  obtain ⟨n,hn⟩ := CochainLower.bound (X := M)
  refine ⟨⟨n, 0, fun i j h ↦ ?_⟩⟩
  exact h.elim
    (fun hi ↦ C.isZeroX _ ((isStrictlyGE_iff _ _).mp hn i hi) j)
    (C.geX (M.X i) j)

section
variable [HasFiniteBiproducts D]

/-- Play on a coefficient complex. -/
def play (M : CochainComplex E ℤ) [CochainLower M] : CochainComplex D ℤ :=
  (C.bi.obj M).tot

lemma ge_play (M : CochainComplex E ℤ) [CochainLower M] (n : ℤ) (h : M.IsStrictlyGE n) :
    (C.play M).IsStrictlyGE n := by
  apply (isStrictlyGE_iff _ _).mpr
  intro k hk
  apply ((C.bi.obj M).parts k).isZero_iff.mpr
  rintro ⟨⟨i,j⟩,hij⟩
  change i+j=k at hij
  by_cases hj : j < 0
  · exact C.geX (M.X i) j hj
  · exact C.isZeroX _ ((isStrictlyGE_iff _ _).mp h i (by omega)) j


section
variable {M N T : CochainComplex E ℤ} [CochainLower M] [CochainLower N] [CochainLower T]

def playMap (f : M ⟶ N) : C.play M ⟶ C.play N :=
  Bichain.map (C.bi.map f)

lemma playMap_id : C.playMap (𝟙 M) = 𝟙 _ := by
  unfold playMap play
  rw [C.bi.map_id, Bichain.map_id]

lemma playMap_comp (f : M ⟶ N) (g : N ⟶ T) :
    C.playMap (f ≫ g) = C.playMap f ≫ C.playMap g := by
  unfold playMap play
  simp only [Functor.map_comp, Bichain.map_comp]

lemma playMap_add (f g : M ⟶ N) :
    C.playMap (f + g) = C.playMap f + C.playMap g := by
  unfold playMap play
  simp only [Functor.map_add, Bichain.map_add]

end

/-- Apply the engine to the replacement coefficient complex. -/
def per (P : Engine E E) : Engine E D where
  F := {
    obj M := C.play (P.F.obj M)
    map f := C.playMap (P.F.map f)
    map_id M := by rw [P.F.map_id, playMap_id]
    map_comp f g := by rw [P.F.map_comp, playMap_comp]
  }
  add := ⟨by
    intro M N f g
    change C.playMap (P.F.map (f + g)) = C.playMap (P.F.map f) + C.playMap (P.F.map g)
    rw [P.F.map_add, playMap_add]⟩
  ge M := C.ge_play _ _ (P.ge M)

end


section
variable [HasBinaryBiproducts D]

lemma isZero_biprod {X Y : D} (hX : IsZero X) (hY : IsZero Y) : IsZero (X ⊞ Y) := by
  apply (IsZero.iff_id_eq_zero _).2
  exact biprod.hom_ext _ _ (hX.eq_of_tgt ..) (hY.eq_of_tgt ..)

/-- Save one axis with a layer of auxiliary coefficients. -/
def save (S : Layer E) : Engine E D where
  F := {
    obj M := mappingFiber (C.F.map (S.π.app M))
    map f := mappingFiber.map _ _ (C.F.map (S.B.map f)) (C.F.map (S.Q.map f)) (by
      rw [← C.F.map_comp, S.π.naturality, C.F.map_comp])
    map_id _ := by simp
    map_comp _ _ := by simp only [Functor.map_comp, ← mappingFiber.map_comp]
  }
  add := ⟨by
    intro M N f g
    dsimp only
    simp only [Functor.map_add, ← mappingFiber.map_add]⟩
  ge M := (isStrictlyGE_iff _ _).mpr <| fun j hj ↦
    isZero_biprod (C.geX (S.B.obj M) j hj) (C.geX (S.Q.obj M) (j-1) (by omega))

end

end Engine

/-- Engine concentrated in degree zero. -/
def center [HasZeroObject D] (H : E ⥤ D) [H.Additive] : Engine E D where
  F := H ⋙ single D _ 0
  add := inferInstance
  ge M := by
    change CochainComplex.IsStrictlyGE ((single D _ 0).obj (H.obj M)) 0
    infer_instance


variable [HasFiniteBiproducts D]
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Three-term recipe (before period and coefficient-complex totalizations). -/
def core (H : E ⥤ D) [H.Additive] (S T : Layer E) : Engine E D :=
  ((center H).save T).save S

/-- Replay recipe, using `H` only on final auxiliaries
(`T.B` or `T.Q` of `S.B` or `S.Q` of each `(P.F.obj (M.X i)).X j`). -/
def recipe (H : E ⥤ D) [H.Additive] (P : Engine E E) (S T : Layer E)
    (M : CochainComplex E ℤ) : Bichain D :=
  ((core H S T).per P).bi.obj M

/-- Ditto with actual cochains in place of the H⁰-engine. -/
def envelope (C : Engine E D) (P : Engine E E) (S T : Layer E)
    (M : CochainComplex E ℤ) : Bichain D :=
  (((C.save T).save S).per P).bi.obj M

section finiteness
/-! Finiteness of terms, tested after any additive functor. -/
variable {A : Type*} [Category* A] [Preadditive A] (G : A)

lemma finite_parts {I : Type*} {X : I → A} {Y : A} (p : Parts X Y)
    (h : ∀ i, Finite (G ⟶ X i)) : Finite (G ⟶ Y) := by
  refine Finite.of_injective (β := ∀ i : p.support, G ⟶ X i.1) (fun f i ↦ f ≫ p.π i.1) ?_
  intro f g e
  apply p.π_ext
  intro i
  by_cases hi : i ∈ p.support
  · exact congrFun e ⟨i,hi⟩
  · exact (p.isZero hi).eq_of_tgt ..


variable (W : D ⥤ A) [W.Additive]

lemma finite_biprod {X Y : D}
    (hx : Finite (G ⟶ W.obj X)) (hy : Finite (G ⟶ W.obj Y)) :
    Finite (G ⟶ W.obj (X ⊞ Y)) := by
  refine Finite.of_injective (fun f ↦ (f ≫ W.map biprod.fst, f ≫ W.map biprod.snd)) ?_
  intro f g h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [← Category.comp_id f, ← Category.comp_id g, ← W.map_id, ← biprod.total,
      W.map_add, Preadditive.comp_add, Preadditive.comp_add]
  simp only [W.map_comp, ← Category.assoc, h₁,h₂]

lemma finite_center (H : E ⥤ D) [H.Additive] (h : ∀ M, Finite (G ⟶ W.obj (H.obj M))) (M : E) (n : ℤ) :
    Finite (G ⟶ W.obj (((center H).F.obj M).X n)) := by
  change Finite (G ⟶ W.obj (((single D (.up ℤ) 0).obj (H.obj M)).X n))
  by_cases hn : n = 0
  · subst n
    let e := W.mapIso (singleObjXSelf (.up ℤ) 0 (H.obj M))
    exact Finite.of_injective (fun f ↦ f ≫ e.hom) (fun _ _ he ↦ (cancel_mono _).mp he)
  · have z := W.map_isZero (isZero_single_obj_X (.up ℤ) 0 (H.obj M) n hn)
    exact Finite.of_injective (fun _ ↦ ()) (fun _ _ _ ↦ z.eq_of_tgt ..)


lemma finite_save (C : Engine E D) (S : Layer E)
    (h : ∀ M n, Finite (G ⟶ W.obj ((C.F.obj M).X n))) (M : E) (n : ℤ) :
    Finite (G ⟶ W.obj (((C.save S).F.obj M).X n)) :=
  finite_biprod G W (h (S.B.obj M) n) (h (S.Q.obj M) (n-1))

lemma finite_play (C : Engine E D)
    (h : ∀ M n, Finite (G ⟶ W.obj ((C.F.obj M).X n)))
    (M : CochainComplex E ℤ) [CochainLower M] (n : ℤ) :
    Finite (G ⟶ W.obj ((C.play M).X n)) :=
  finite_parts G (((C.bi.obj M).parts n).map W) (fun _ ↦ h ..)

/-- Terms of the recipe finite if values of `H` are finite. -/
lemma finite_recipe (H : E ⥤ D) [H.Additive] (P : Engine E E) (S T : Layer E)
    (h : ∀ M, Finite (G ⟶ W.obj (H.obj M)))
    (M : CochainComplex E ℤ) (i n : ℤ) :
    Finite (G ⟶ W.obj (((recipe H P S T M).X i).X n)) :=
  have h' := finite_save G W _ S (finite_save G W _ T (finite_center G W H h))
  finite_play G W (core H S T) h' (P.F.obj (M.X i)) n

end finiteness

section support
/-! Support bounds. -/

def Engine.Holds (q : E → Prop) (r : D → Prop) (C : Engine E D) : Prop :=
  ∀ M, q M → ∀ i : ℤ, r ((C.F.obj M).X i)

def Layer.Holds (q : E → Prop) (S : Layer E) : Prop :=
  ∀ M, q M → q (S.B.obj M) ∧ q (S.Q.obj M)

variable {A : Type*} [Category* A] [Preadditive A]

def nullAt (W : D ⥤ A) (X : D) : Prop := IsZero (W.obj X)

namespace Engine.Holds

variable {q : E → Prop} {W : D ⥤ A} [W.Additive] {C : Engine E D}

lemma at_center (H : E ⥤ D) [H.Additive] (h : ∀ M, q M → nullAt W (H.obj M)) :
    (center H).Holds q (nullAt W) := by
  intro M hM n
  by_cases hn : n=0
  · subst n
    exact (IsZero.of_iso (h M hM) (W.mapIso (singleObjXSelf (.up ℤ) 0 (H.obj M))))
  · exact W.map_isZero (isZero_single_obj_X _ _ _ _ hn)

lemma at_biprod {X Y : D} (hx : nullAt W X) (hy : nullAt W Y) : nullAt W (X ⊞ Y) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  unfold nullAt at hx hy
  rw [← W.map_id, ← biprod.total, W.map_add, W.map_comp, W.map_comp]
  rw [hx.eq_of_src (W.map biprod.inl) 0, hy.eq_of_src (W.map biprod.inr) 0,
     comp_zero, comp_zero, add_zero]

lemma save (h : C.Holds q (nullAt W)) {S : Layer E} (hS : S.Holds q) :
    (C.save S).Holds q (nullAt W) :=
  fun M hM n ↦ at_biprod (h _ (hS M hM).1 n) (h _ (hS M hM).2 (n-1))

lemma per (h : C.Holds q (nullAt W)) {P : Engine E E} (hP : P.Holds q q) :
    (C.per P).Holds q (nullAt W) :=
  fun M hM n ↦ (((C.bi.obj (P.F.obj M)).parts n).map W).isZero_iff.mpr
    (fun _ ↦ h _ (hP M hM _) _)

end Engine.Holds
end support

end BSD.P3.Replay


/-! Conditions for the replay lemma, independent of its proof. -/
namespace BSD.P3.Replay

variable {E D : Type*} [Category* E] [Preadditive E] [Category* D] [Abelian D]

namespace Engine
variable (C : Engine E D)

/-- Initial data used for replay. -/
abbrev H : E ⥤ D :=
  C.F ⋙ homologyFunctor D _ 0

/-- Layer exact for ordinary cochains. -/
def Good (S : Layer E) : Prop :=
  ∀ M : E, IsSES (C.F.map (S.η.app M)) (C.F.map (S.π.app M))

def Effaces (S : Layer E) (n : ℤ) (M : E) : Prop :=
  homologyMap (C.F.map (S.η.app M)) n = 0

/-- Layers fit for saving twice on M. -/
structure Fits (S T : Layer E) (M : E) : Prop where
  high : (C.F.obj M).IsLE 2
  two : C.Effaces S 2 M
  oneB : C.Effaces T 1 (S.B.obj M)
  oneQ : C.Effaces T 1 (S.Q.obj M)


variable {P : Engine E E}

/-- Exact augmented resolution after `C`. -/
structure Resolved (e : Aug P) (M : E) : Prop where
  mono : Mono (C.F.map (e.ι.app M))
  first : ExactPair (C.F.map (e.ι.app M)) (C.F.map ((P.F.obj M).d 0 1))
  next (i : ℤ) (hi : 0 ≤ i) :
    ExactPair (C.F.map ((P.F.obj M).d i (i+1))) (C.F.map ((P.F.obj M).d (i+1) (i+1+1)))

/-- Full recipe hypotheses. -/
structure Ready (e : Aug P) (S T : Layer E) (M : CochainComplex E ℤ) : Prop where
  goodS : C.Good S
  goodT : C.Good T
  res (i : ℤ) : C.Resolved e (M.X i)
  fit (i j : ℤ) : C.Fits S T ((P.F.obj (M.X i)).X j)

end Engine
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
