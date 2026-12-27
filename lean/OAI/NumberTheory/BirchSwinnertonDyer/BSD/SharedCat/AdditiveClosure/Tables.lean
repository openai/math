module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tensor on additive closures: table calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AdditiveClosure

open CategoryTheory Limits MonoidalCategory

variable {C E : Type*} [Category* E] [Category* C] (J : E ⥤ C) {X Y Z : C}

/-- Binary sums generate (zero not required). -/
def Generates [Preadditive C] : Prop :=
  ∀ P : C → Prop,
    (∀ {A X}, (J.obj A ≅ X) → P X) →
    (∀ {X Y Z}, SumFrame X Y Z → P X → P Y → P Z) → ∀ X, P X

/-- A probe in both directions. -/
structure Probe (X : C) where
  A : E
  i : J.obj A ⟶ X
  o : X ⟶ J.obj A

variable {J} {I K : Type*}

def Sq (p : Probe J X) (q : Probe J Y) (a : p.A ⟶ q.A) (f : X ⟶ Y) : Prop :=
  p.i ≫ f = J.map a ≫ q.i

lemma Probe.id (p : Probe J X) : Sq p p (𝟙 _) (𝟙 X) := by simp [Sq]

lemma Sq.pipe {p : Probe J X} {q : Probe J Y} {r : Probe J Z} {a : p.A ⟶ q.A}
    {b : q.A ⟶ r.A} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Sq p q a f) (k : Sq q r b g) : Sq p r (a ≫ b) (f ≫ g) := by
  unfold Sq
  rw [← Category.assoc, h, Category.assoc, k, J.map_comp, Category.assoc]

lemma Sq.inv {p : Probe J X} {q : Probe J Y} {a : p.A ≅ q.A} {f : X ≅ Y}
    (h : Sq p q a.hom f.hom) : Sq q p a.inv f.inv := by
  unfold Sq
  rw [← cancel_mono f.hom]
  simp [show _ = _ from h]

lemma Sq.matching {p : Probe J X} {q : Probe J Y} {a b : p.A ⟶ q.A} {f g : X ⟶ Y}
    (h : Sq p q a f) (k : Sq p q b g) (w : a = b) :
    p.i ≫ f = p.i ≫ g := by rw [h, k, w]

namespace Probe

@[instance_reducible] def iso {A : E} (e : J.obj A ≅ X) : Probe J X := ⟨_, e.hom, e.inv⟩

variable (J) in
abbrev self (A : E) : Probe J (J.obj A) := iso (Iso.refl _)

lemma self_sq (J : E ⥤ C) {A B : E} (a : A ⟶ B) :
    Sq (self J A) (self J B) a (J.map a) := by simp [Sq, iso]

@[instance_reducible] def act (p : Probe J X) (f : X ⟶ Y) (g : Y ⟶ X) : Probe J Y :=
  ⟨p.A, p.i ≫ f, g ≫ p.o⟩

variable [J.Full]

def dot (p q : Probe J X) : p.A ⟶ q.A := J.preimage (p.i ≫ q.o)

def entry (p : Probe J X) (q : Probe J Y) (f : X ⟶ Y) : p.A ⟶ q.A :=
  J.preimage (p.i ≫ f ≫ q.o)

@[reassoc (attr := simp)] lemma map_dot (p q : Probe J X) :
    J.map (p.dot q) = p.i ≫ q.o := J.map_preimage _

@[reassoc (attr := simp)] lemma map_entry (p : Probe J X) (q : Probe J Y) (f : X ⟶ Y) :
    J.map (p.entry q f) = p.i ≫ f ≫ q.o := J.map_preimage _

end Probe

variable [Preadditive C]

namespace Probe

@[instance_reducible] def next (p : Probe J X) (f : X ⟶ Y) := p.act f 0

lemma fwd (p : Probe J X) (f : X ⟶ Y) : Sq p (p.next f) (𝟙 p.A) f := by
  change _ = J.map (𝟙 p.A) ≫ p.i ≫ f
  rw [J.map_id, Category.id_comp]

end Probe

/-- The identity decomposes as the sum of some probe projectors. -/
def Total (p : I → Probe J X) : Prop :=
  ∀ P : (X ⟶ X) → Prop,
    (∀ i, P ((p i).o ≫ (p i).i)) →
    (∀ a b, P a → P b → P (a + b)) → P (𝟙 X)

namespace Total

variable {p : I → Probe J X} {q : K → Probe J Y}

lemma ext (hp : Total p) {f g : X ⟶ Y} (h : ∀ i, (p i).i ≫ f = (p i).i ≫ g) :
    f = g := by
  simpa using hp (fun a => a ≫ f = a ≫ g) (by intro; simp [h])
    (by intros; simp only [Preadditive.add_comp, *])

lemma ext' (hp : Total p) {f g : Y ⟶ X} (h : ∀ i, f ≫ (p i).o = g ≫ (p i).o) :
    f = g := by
  simpa using hp (fun a => f ≫ a = g ≫ a) (by intro; rw [← Category.assoc, h, Category.assoc])
    (by intros; simp only [Preadditive.comp_add, *])

lemma entry_ext [J.Full] (hp : Total p) (hq : Total q) {f g : X ⟶ Y}
    (h : ∀ i j, (p i).entry (q j) f = (p i).entry (q j) g) : f = g :=
  hp.ext fun i => hq.ext' fun j => by simpa using congrArg J.map (h i j)

lemma interpolate (hp : Total p) (hq : Total q)
    (a : ∀ i, J.obj (p i).A ⟶ Y) (b : ∀ j, X ⟶ J.obj (q j).A)
    (h : ∀ i j, a i ≫ (q j).o = (p i).i ≫ b j) :
    ∃ f : X ⟶ Y, (∀ i, (p i).i ≫ f = a i) ∧ ∀ j, f ≫ (q j).o = b j := by
  obtain ⟨f,hf⟩ := hp (fun e => ∃ f : X ⟶ Y, ∀ j, f ≫ (q j).o = e ≫ b j)
    (fun i => ⟨(p i).o ≫ a i, fun j => by rw [Category.assoc, Category.assoc, h]⟩)
    (by
      rintro _ _ ⟨f,hf⟩ ⟨g,hg⟩
      exact ⟨f + g, fun j => by rw [Preadditive.add_comp, Preadditive.add_comp, hf, hg]⟩)
  simp only [Category.id_comp] at hf
  exact ⟨f, fun i => hq.ext' fun j => by rw [Category.assoc, hf, h], hf⟩

lemma reindex (hp : Total p) (s : K → I) (hs : Function.Surjective s) :
    Total (fun k => p (s k)) :=
  fun P h => hp P (by intro i; obtain ⟨k,rfl⟩ := hs i; exact h k)

lemma equiv (hp : Total p) (s : K ≃ I) :
    Total (fun k => p (s k)) := hp.reindex s s.surjective

lemma relabel [J.Full] {q : I → Probe J Y} (hp : Total p) (hq : Total q)
    (e : ∀ i, (p i).A ⟶ (q i).A)
    (h : ∀ i j, (p i).dot (p j) ≫ e j = e i ≫ (q i).dot (q j)) :
    ∃ f : X ⟶ Y, ∀ i, Sq (p i) (q i) (e i) f := by
  obtain ⟨f,hf,-⟩ := hp.interpolate hq (fun i => J.map (e i) ≫ (q i).i)
    (fun i => (p i).o ≫ J.map (e i)) (fun i j => by simpa using congrArg J.map (h i j).symm)
  exact ⟨f,hf⟩

lemma relabel_iso [J.Full] {q : K → Probe J Y} (hp : Total p) (hq : Total q)
    (s : I ≃ K) (e : ∀ i, (p i).A ≅ (q (s i)).A)
    (h : ∀ i j, (p i).dot (p j) ≫ (e j).hom =
      (e i).hom ≫ (q (s i)).dot (q (s j))) :
    ∃ f : X ≅ Y, ∀ i, Sq (p i) (q (s i)) (e i).hom f.hom := by
  obtain ⟨f,hf⟩ := hp.relabel (hq.equiv s) (fun i => (e i).hom) h
  obtain ⟨g,hg⟩ := (hq.equiv s).relabel hp (fun i => (e i).inv) (fun i j => by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc])
  exact ⟨⟨f, g, hp.ext fun i => ((hf i).pipe (hg i)).matching (p i).id (by simp),
    (hq.equiv s).ext fun i => ((hg i).pipe (hf i)).matching (q (s i)).id (by simp)⟩, hf⟩

variable (J) in
lemma self (A : E) : Total (fun _ : Unit => Probe.self J A) :=
  fun _ h _ => by simpa [Probe.self, Probe.iso] using h ()

lemma affine (hp : Total p)
    (a : Y ⟶ X) (b : X ⟶ Y) (P : (Y ⟶ Y) → Prop)
    (h : ∀ i, P (a ≫ (p i).o ≫ (p i).i ≫ b))
    (add : ∀ f g, P f → P g → P (f + g)) :
    P (a ≫ b) := by
  simpa using hp (fun f => P (a ≫ f ≫ b)) (by simpa using h)
    (by intros; rw [Preadditive.add_comp, Preadditive.comp_add]; apply add <;> assumption)

end Total

lemma Generates.total (h : Generates J) (X : C) : Total (fun p : Probe J X => p) :=
  h (fun X => Total (fun p : Probe J X => p))
    (fun e _ hp _ => by simpa [Probe.iso] using hp (.iso e))
    (by
      intro X Y Z s hx hy P hp add
      rw [← s.total]
      exact add _ _
        (hx.affine _ _ P (fun p => by simpa [Probe.act] using hp (p.act s.inl s.fst)) add)
        (hy.affine _ _ P (fun p => by simpa [Probe.act] using hp (p.act s.inr s.snd)) add)) X

variable [J.Full] [J.Faithful]

section
omit [Preadditive C]

lemma Sq.entry {p : Probe J X} {q : Probe J Y} {a : p.A ⟶ q.A} {f : X ⟶ Y}
    (h : Sq p q a f) (r : Probe J Y) :
    p.entry r f = a ≫ q.dot r := by
  apply J.map_injective
  rw [Probe.map_entry, ← Category.assoc, h, J.map_comp, Category.assoc, Probe.map_dot]

namespace Probe

lemma dot_act₁ (p : Probe J X) (q : Probe J Y) (f : X ⟶ Y) (g : Y ⟶ X) :
    (p.act f g).dot q = p.entry q f := by
  apply J.map_injective
  rw [map_dot, map_entry]
  exact Category.assoc ..

omit [J.Faithful] in
lemma dot_act₂ (p : Probe J X) (q : Probe J Y) (f : X ⟶ Y) (g : Y ⟶ X) :
    p.dot (q.act g f) = p.entry q f := rfl

@[simp] lemma entry_id (p q : Probe J X) : p.entry q (𝟙 X) = p.dot q := by
  apply J.map_injective
  simp

lemma entry_proj (p q r : Probe J X) :
    p.entry q (r.o ≫ r.i) = p.dot r ≫ r.dot q := by
  apply J.map_injective
  simp

@[simp] lemma dot_iso {A : E} (e : J.obj A ≅ X) :
    (iso e).dot (iso e) = 𝟙 A := by
  apply J.map_injective
  erw [map_dot, J.map_id]
  exact e.hom_inv_id

@[simp] lemma dot_self (J : E ⥤ C) [J.Full] [J.Faithful] (A : E) :
    (self J A).dot (self J A) = 𝟙 A := dot_iso _

end Probe

end

namespace Probe

variable [Preadditive E] [J.Additive]

lemma entry_add (p : Probe J X) (q : Probe J Y) (f g : X ⟶ Y) :
    p.entry q (f + g) = p.entry q f + p.entry q g := by
  apply J.map_injective
  simp [Preadditive.add_comp, Preadditive.comp_add]

@[simp] lemma entry_zero (p : Probe J X) (q : Probe J Y) :
    p.entry q 0 = 0 := by
  apply J.map_injective
  simp

end Probe

/-! ## Multiplying tables -/

variable (J) [MonoidalCategory E]

structure ProductData (X Y : C) where
  obj : C
  i (p : Probe J X) (q : Probe J Y) : J.obj (p.A ⊗ q.A) ⟶ obj
  o (p : Probe J X) (q : Probe J Y) : obj ⟶ J.obj (p.A ⊗ q.A)

variable {J}

abbrev ProductData.pair (T : ProductData J X Y) (p : Probe J X) (q : Probe J Y) :
    Probe J T.obj :=
  ⟨p.A ⊗ q.A, T.i p q, T.o p q⟩

variable (J) in
/-- A tensor product is determined up to unique isomorphism by having
maps in both directions from products of probes, with the expected Gram
matrix, spanning the identity. -/
structure Product (X Y : C) extends ProductData J X Y where
  dot (p r : Probe J X) (q s : Probe J Y) :
    (toProductData.pair p q).dot (toProductData.pair r s) =
      p.dot r ⊗ₘ q.dot s
  total : Total (fun a : _ × _ => toProductData.pair a.1 a.2)

namespace Product

variable (T : Product J X Y) {X' Y' : C} (U : Product J X' Y')

lemma exists_map (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃ t : T.obj ⟶ U.obj, ∀ (p : Probe J X) (q : Probe J Y)
      (r : Probe J X') (s : Probe J Y'),
      (T.pair p q).entry (U.pair r s) t = p.entry r f ⊗ₘ q.entry s g := by
  have col (p : Probe J X) (q : Probe J Y) (r : Probe J X') (s : Probe J Y') :
      (U.pair (p.act f 0) (q.act g 0)).dot (U.pair r s) =
        p.entry r f ⊗ₘ q.entry s g := by
    erw [U.dot, Probe.dot_act₁, Probe.dot_act₁]
  obtain ⟨t,ht,-⟩ := T.total.interpolate U.total
    (fun a => (U.pair (a.1.act f 0) (a.2.act g 0)).i)
    (fun b => (T.pair (b.1.act 0 f) (b.2.act 0 g)).o)
    (by
      rintro ⟨p,q⟩ ⟨r,s⟩
      erw [← Probe.map_dot, ← Probe.map_dot, col, T.dot, Probe.dot_act₂, Probe.dot_act₂])
  refine ⟨t, fun p q r s => ?_⟩
  apply J.map_injective
  erw [Probe.map_entry, ← Category.assoc, ht (p,q), ← col, Probe.map_dot]

def map (f : X ⟶ X') (g : Y ⟶ Y') : T.obj ⟶ U.obj := (T.exists_map U f g).choose

lemma entry (p : Probe J X) (q : Probe J Y) (r : Probe J X') (s : Probe J Y')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (T.pair p q).entry (U.pair r s) (T.map U f g) = p.entry r f ⊗ₘ q.entry s g :=
  (T.exists_map U f g).choose_spec ..

lemma sq {p : Probe J X} {q : Probe J Y} {r : Probe J X'} {s : Probe J Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {a : p.A ⟶ r.A} {b : q.A ⟶ s.A}
    (h : Sq p r a f) (k : Sq q s b g) :
    Sq (T.pair p q) (U.pair r s) (a ⊗ₘ b) (T.map U f g) := by
  apply U.total.ext'
  rintro ⟨u,v⟩
  erw [Category.assoc, ← Probe.map_entry, Category.assoc, ← Probe.map_dot, ← J.map_comp,
    T.entry, U.dot, h.entry, k.entry, tensorHom_comp_tensorHom]

lemma id : T.map T (𝟙 _) (𝟙 _) = 𝟙 _ :=
  T.total.ext fun ⟨p,q⟩ =>
    (T.sq T p.id q.id).matching (T.pair p q).id (id_tensorHom_id ..)

lemma comp {X'' Y'' : C} (V : Product J X'' Y'')
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    T.map U f g ≫ U.map V f' g' = T.map V (f ≫ f') (g ≫ g') :=
  T.total.ext fun ⟨p,q⟩ =>
    ((T.sq U (p.fwd f) (q.fwd g)).pipe
      (U.sq V ((p.next f).fwd f') ((q.next g).fwd g'))).matching
      (T.sq V ((p.fwd f).pipe ((p.next f).fwd f')) ((q.fwd g).pipe ((q.next g).fwd g')))
      (tensorHom_comp_tensorHom ..)

lemma map_proj (p : Probe J X) (q : Probe J Y) :
    T.map T (p.o ≫ p.i) (q.o ≫ q.i) = (T.pair p q).o ≫ (T.pair p q).i :=
  T.total.entry_ext T.total fun ⟨_,_⟩ ⟨_,_⟩ => by
    erw [T.entry, Probe.entry_proj, Probe.entry_proj, Probe.entry_proj, T.dot, T.dot,
      tensorHom_comp_tensorHom]

variable [Preadditive E] [J.Additive] [MonoidalPreadditive E]

open MonoidalPreadditive

lemma add₁ (f f' : X ⟶ X') (g : Y ⟶ Y') :
    T.map U (f + f') g = T.map U f g + T.map U f' g :=
  T.total.entry_ext U.total fun _ _ => by
    erw [Probe.entry_add, T.entry, T.entry, T.entry, Probe.entry_add, add_tensor]

lemma add₂ (f : X ⟶ X') (g g' : Y ⟶ Y') :
    T.map U f (g + g') = T.map U f g + T.map U f g' :=
  T.total.entry_ext U.total fun _ _ => by
    erw [Probe.entry_add, T.entry, T.entry, T.entry, Probe.entry_add, tensor_add]

lemma total_pair {p : I → Probe J X} {q : K → Probe J Y} (hp : Total p) (hq : Total q) :
    Total (fun a : I × K => T.pair (p a.1) (q a.2)) := by
  intro P h add
  rw [← T.id]
  refine hp (fun f => P (T.map T f (𝟙 _))) (fun i => ?_)
    (fun _ _ h k => by rw [add₁]; exact add _ _ h k)
  exact hq (fun g => P (T.map T _ g)) (fun j => by rw [map_proj]; exact h (i,j))
    (fun _ _ h k => by rw [add₂]; exact add _ _ h k)

end Product

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AdditiveClosure
