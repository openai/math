module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SubobjectComplete
public import Mathlib.Algebra.Order.Group.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Shuttling across masks

Given a tower indexed by an ordered group (pole(s)), with joint
detection by some kernels, we have a calculus of solving binary
masking problems by arrows that cost a certain shift up the tower.
Uniqueness still applies at any larger pole.

Optionally restrict inputs and outputs to a certain extra
subobject (a spectator kernel). This expresses preservation of
that subobject by the unrestricted operator whenever it exists,
by uniqueness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat _root_.CategoryTheory CategoryTheory Limits Subobject

variable {C : Type*} [Category* C] [Abelian C]

namespace Shuttle

variable {X Y Z : C}

/-- An arrow lands in a subobject. -/
def In (x : X ⟶ Y) (S : Subobject Y) : Prop := imageSubobject x ≤ S

variable {x y : X ⟶ Y} {S : Subobject Y}

lemma In.mono (h : In x S) {T} (le : S ≤ T) : In x T := le_trans h le
lemma In.top (x : X ⟶ Y) : In x ⊤ := le_top

lemma In.zero : In (0 : X ⟶ Y) S := by rw [In, imageSubobject_zero]; exact bot_le
lemma In.arrow (S : Subobject Y) : In S.arrow S := by rw [In, imageSubobject_mono, mk_arrow]

lemma In.add (hx : In x S) (hy : In y S) : In (x+y) S := by
  rw [In, ← push_top]
  exact (push_add_le ..).trans (by rw [push_top, push_top]; exact sup_le hx hy)

lemma In.pre (hx : In x S) (f : Z ⟶ X) : In (f ≫ x) S := by
  rw [In, image_comp]
  exact (push_mono _ le_top).trans (by rw [push_top]; exact hx)

lemma In.sub (hx : In x S) (hy : In y S) : In (x-y) S := by
  simpa [sub_eq_add_neg] using hx.add (hy.pre (-𝟙 X))

lemma In.post (hx : In x S) (f : Y ⟶ Z) {T} (h : S.push f ≤ T) : In (x ≫ f) T := by
  rw [In, image_comp]
  exact (push_mono _ hx).trans h

lemma In.parts {T} (h : In x (S ⊔ T)) (dis : Disjoint S T) :
    ∃ y, In (x-y) S ∧ In y T := by
  have := disjoint_iff_mono_desc.mp dis
  rw [In, sup_eq_image_desc, imageSubobject_mono (biprod.desc ..), image_le_iff, mk_factors_iff] at h
  change ∃ g, g ≫ biprod.desc S.arrow T.arrow = x at h
  obtain ⟨g,rfl⟩ := h
  change ∃ y, In (g ≫ biprod.desc S.arrow T.arrow - y) S ∧ _
  rw [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
  refine ⟨_,?_,(In.arrow T).pre (g ≫ biprod.snd)⟩
  rw [add_sub_cancel_right]
  exact (In.arrow S).pre _

end Shuttle

/-- Tower of objects with kernels maintained on inclusions. -/
structure Shuttle (C : Type*) [Category* C] [Abelian C] (G : Type*) [PartialOrder G] (I : Type) where
  obj : G → C
  up {p q} : p ≤ q → (obj p ⟶ obj q)
  comp {p q r} (h : p ≤ q) (k : q ≤ r) : up h ≫ up k = up (h.trans k)
  probe (p) (i : I) : Subobject (obj p)
  push_probe {p q} (h : p ≤ q) (i) : (probe p i).push (up h) ≤ probe q i

namespace Shuttle

variable {G : Type*} [PartialOrder G]
variable {I : Type}
  (V : Shuttle C G I)

structure Leaf where
  obj (p) : Subobject (V.obj p)
  push {p q} (h : p ≤ q) : (obj p).push (V.up h) ≤ obj q

def all : V.Leaf where
  obj _ := ⊤
  push _ := le_top

variable [SubobjectComplete C]

def K (p : G) (S : Set I) : Subobject (V.obj p) := ⨅ i ∈ S, V.probe p i

def Detects : Prop := ∀ p S, Disjoint (V.K p S) (V.K p Sᶜ)

lemma in_K {p} {S} {X : C} {x : X ⟶ V.obj p} :
    In x (V.K p S) ↔ ∀ i ∈ S, In x (V.probe p i) := by simp [In,K]

/-- Mask solution at one pole. -/
def Solves {p : G} {X : C} (S : Set I) (x y : X ⟶ V.obj p) : Prop :=
  In (x-y) (V.K p S) ∧ In y (V.K p Sᶜ)

namespace Solves

variable {V} {p : G} {X : C} {S : Set I} {x y : X ⟶ V.obj p}

lemma pre (h : V.Solves S x y) {Y} (f : Y ⟶ X) : V.Solves S (f ≫ x) (f ≫ y) :=
  ⟨by rw [← Preadditive.comp_sub]; exact h.1.pre _, h.2.pre _⟩

lemma unique (h : V.Solves S x y) (det : V.Detects) {z} (hz : V.Solves S x z) : y = z := by
  apply sub_eq_zero.mp
  apply image_eq_bot_iff.mp
  apply bot_unique
  refine det p S ?_ (h.2.sub hz.2)
  rw [show y-z = (x-z)-(x-y) from (sub_sub_sub_cancel_left _ _ _).symm]
  exact hz.1.sub h.1


lemma post (h : V.Solves S x y) {q} (f : V.obj p ⟶ V.obj q)
    (hf : ∀ i, (V.probe p i).push f ≤ V.probe q i) :
    V.Solves S (x ≫ f) (y ≫ f) := by
  refine ⟨V.in_K.mpr fun i hi => ?_, V.in_K.mpr fun i hi => ?_⟩
  · rw [← Preadditive.sub_comp]
    exact (V.in_K.mp h.1 i hi).post f (hf i)
  · exact (V.in_K.mp h.2 i hi).post f (hf i)

lemma up (h : V.Solves S x y) {q} (le : p ≤ q) :
    V.Solves S (x ≫ V.up le) (y ≫ V.up le) :=
  h.post _ (V.push_probe le)

end Solves

variable [AddCommGroup G] [IsOrderedAddMonoid G]

/-- A price to solve for any input landing on leaf `L`. -/
structure Can (L : V.Leaf) (S : Set I) (c : G) : Prop where
  nonneg : 0 ≤ c
  solve {p q X} (le : p ≤ q) (pay : p+c ≤ q) (x : X ⟶ V.obj p) (hx : In x (L.obj p)) :
    ∃ y, V.Solves S (x ≫ V.up le) y ∧ In y (L.obj q)

namespace Can

variable {V} {S T : Set I} {c d p q : G} {L : V.Leaf}

lemma of_cover (det : V.Detects) (hc : 0 ≤ c)
    (h : ∀ q, (L.obj (q-c)).push (V.up (sub_le_self q hc)) ≤
      V.K q S ⊔ (V.K q Sᶜ ⊓ L.obj q)) :
    V.Can L S c where
  nonneg := hc
  solve {p q X} le pay x hx := by
    have hp := le_sub_iff_add_le.mpr pay
    have both := (hx.post _ (L.push hp)).post _ (h q)
    rw [Category.assoc, V.comp] at both
    obtain ⟨y,miss,hit⟩ := both.parts ((det q S).mono_right inf_le_left)
    exact ⟨y,⟨miss,hit.mono inf_le_left⟩, hit.mono inf_le_right⟩

lemma of_full_cover (det : V.Detects) (hc : 0 ≤ c)
    (h : ∀ q, imageSubobject (V.up (sub_le_self q hc)) ≤ V.K q S ⊔ V.K q Sᶜ) :
    V.Can V.all S c :=
  of_cover det hc (fun q => by simpa [all, push_top] using h q)

lemma mono (h : V.Can L S c) (le : c ≤ d) : V.Can L S d :=
  ⟨h.nonneg.trans le, fun pq pay => h.solve pq ((by gcongr : _+c ≤ _+d).trans pay)⟩

section
omit [IsOrderedAddMonoid G]

lemma empty : V.Can L ∅ 0 :=
  ⟨le_rfl, fun _ _ _ _ =>
    ⟨0,⟨V.in_K.mpr (by simp), In.zero⟩, In.zero⟩⟩

lemma compl (h : V.Can L S c) : V.Can L Sᶜ c where
  nonneg := h.nonneg
  solve le pay x hx := by
    obtain ⟨y,⟨a,b⟩,m⟩ := h.solve le pay x hx
    exact ⟨_,⟨by rwa [sub_sub_cancel], by rwa [compl_compl]⟩,
      (hx.post _ (L.push le)).sub m⟩

lemma union (h : V.Can L S c) (k : V.Can L T c) (dis : Disjoint S T) :
    V.Can L (S ∪ T) c where
  nonneg := h.nonneg
  solve le pay x hx := by
    obtain ⟨y,⟨ay,by'⟩,m⟩ := h.solve le pay x hx
    obtain ⟨z,⟨az,bz⟩,n⟩ := k.solve le pay x hx
    rw [V.in_K] at ay by' az bz
    refine ⟨y+z,⟨V.in_K.mpr ?_, V.in_K.mpr ?_⟩, m.add n⟩
    · rintro i (hi|hi)
      · rw [← sub_sub]
        exact (ay i hi).sub (bz i (Set.disjoint_left.mp dis hi))
      · rw [add_comm, ← sub_sub]
        exact (az i hi).sub (by' i (Set.disjoint_left.mp dis.symm hi))
    · rw [Set.compl_union]
      exact fun i hi => (by' i hi.1).add (bz i hi.2)

lemma arrow (h : V.Can V.all S c) (le : p ≤ q) (pay : p+c ≤ q) :
    ∃ y, V.Solves S (V.up le) y := by
  obtain ⟨y,k,-⟩ := h.solve le pay (𝟙 _) le_top
  rw [Category.id_comp] at k
  exact ⟨y,k⟩

lemma cover (h : V.Can V.all S c) (le : p ≤ q) (pay : p+c ≤ q) :
    imageSubobject (V.up le) ≤ V.K q S ⊔ V.K q Sᶜ := by
  obtain ⟨y,a,b⟩ := h.arrow le pay
  have := (a.mono (le_sup_left (b := V.K q Sᶜ))).add (b.mono le_sup_right)
  rw [sub_add_cancel] at this
  exact this

lemma keeps (h : V.Can L S c) (det : V.Detects) {le : p ≤ q}
    (pay : p+c ≤ q) {f} (hf : V.Solves S (V.up le) f) :
    (L.obj p).push f ≤ L.obj q := by
  obtain ⟨y,k,m⟩ := h.solve le pay _ (In.arrow _)
  rw [k.unique det (hf.pre _)] at m
  exact m

end

lemma inter (h : V.Can L S c) (k : V.Can L T d) : V.Can L (S ∩ T) (c+d) where
  nonneg := add_nonneg h.nonneg k.nonneg
  solve {p q X} le pay x hx := by
    have a : p ≤ p+c := le_add_of_nonneg_right h.nonneg
    rw [← add_assoc] at pay
    have b := (le_add_of_nonneg_right k.nonneg).trans pay
    obtain ⟨y,⟨ay,by'⟩,m⟩ := h.solve a le_rfl x hx
    obtain ⟨z,⟨az,bz⟩,n⟩ := k.solve b pay y m
    rw [V.in_K] at ay by' az bz
    refine ⟨z,⟨V.in_K.mpr fun i hi => ?_, V.in_K.mpr fun i hi => ?_⟩, n⟩
    · have := ((ay i hi.1).post _ (V.push_probe b i)).add (az i hi.2)
      rwa [Preadditive.sub_comp, Category.assoc, V.comp, sub_add_sub_cancel] at this
    · by_cases ht : i ∈ T
      · have := ((by' i (fun e => hi ⟨e,ht⟩)).post _ (V.push_probe b i)).sub (az i ht)
        rwa [sub_sub_cancel] at this
      · exact bz i ht

lemma of_singletons [Finite I] (hc : 0 ≤ c) (h : ∀ i, V.Can L {i} c) (T) :
    V.Can L T c := by
  induction T, T.toFinite using Set.Finite.induction_on with
  | empty => exact empty.mono hc
  | @insert i T hi _ ih =>
    rw [← Set.singleton_union]
    exact (h i).union ih (Set.disjoint_singleton_left.mpr hi)

end Can
end Shuttle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
