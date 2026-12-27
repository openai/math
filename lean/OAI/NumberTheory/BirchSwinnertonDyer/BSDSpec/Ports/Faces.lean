module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Test

/-!
# Reading the paired complex from the analytic star system

We use cohomological comparison: after any additive realization,
the paired complex has the cohomology objects specified by the
formal-face cochain complex.

The systems here are indexed by stars (`Test`), on ℕ as the axis set.
We say face for a finite subset of axes. The cochain complex is
built using all stars simultaneously, with an inverse limit for each
face. In other words we take **formal** faces; see also the
Laurent comparison specification about this convention. Here we
describe the formulas each time after applying an additive realization,
thus using just ordinary limits within a fixed category.

The face limit is specified with both universal properties:
take all stars on that precise face; equivalently (on nonempty
faces) all stars on faces containing that one, which also identifies
the restriction maps between these limits.

The alternating differential is signed by the number of *greater*
vertices. As usual signs only depend on an ordering convention and do
not change cohomology. Degree is cardinality. Empty face gives the limit
of no data, i.e. the zero object.

We allow a projector on stars; then we read off the **image** under
this projector on cohomology. For the headline unprojected potential
just take the identity projector.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSDSpec.Ports
open Laurent


variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}

/-- Computing cohomology from stars. -/
structure Cube (Y : Test ⥤ D.Obj)
    {C : Type 1} [LargeCategory C] [Abelian C] (H : D.Obj ⥤ C) where
  /-- Formal faces -/
  F : Finset ℕ ⥤ C
  proj {s} (x : Test) (h : s ⊆ x.face) : F.obj s ⟶ H.obj (Y.obj x)
  /-- Product over faces of equal size -/
  chain : CochainComplex C ℤ
  π (n : ℤ) (s) : chain.X n ⟶ F.obj s

  -- faces
  restrict {s t} (le : s ⊆ t) (x : Test) (h : t ⊆ x.face) :
    F.map (homOfLE le) ≫ proj x h = proj x (le.trans h)
  cone {s} {x y : Test} (f : x ⟶ y) (hx : s ⊆ x.face) (hy : s ⊆ y.face) :
    proj x hx ≫ H.map (Y.map f) = proj y hy
  exact_face (s) {T : C}
    (w : ∀ x : Test, x.face = s → (T ⟶ H.obj (Y.obj x)))
    (hw : ∀ {x y} (f : x ⟶ y) (hx hy), w x hx ≫ H.map (Y.map f) = w y hy) :
    ∃! l : T ⟶ F.obj s, ∀ (x : Test) (h : x.face = s), l ≫ proj x h.ge = w x h
  larger_faces (s : Finset ℕ) (hs : s.Nonempty) {T : C}
    (w : ∀ x : Test, s ⊆ x.face → (T ⟶ H.obj (Y.obj x)))
    (hw : ∀ {x y} (f : x ⟶ y) (hx hy), w x hx ≫ H.map (Y.map f) = w y hy) :
    ∃ l : T ⟶ F.obj s, ∀ (x) (h), l ≫ proj x h = w x h

  -- cochain product
  zero (n : ℤ) (s : Finset ℕ) (h : (s.card : ℤ) ≠ n) : π n s = 0
  product_term (n : ℤ) {T : C} (w : ∀ s : Finset ℕ, (s.card : ℤ) = n → (T ⟶ F.obj s)) :
    ∃! l : T ⟶ chain.X n, ∀ s h, l ≫ π n s = w s h
  alternating (n : ℤ) (s : Finset ℕ) :
    chain.d n (n+1) ≫ π (n+1) s =
      ∑ i ∈ s, ((-1 : ℤ)^((s.erase i).filter (i < ·)).card) •
        (π n (s.erase i) ≫ F.map (homOfLE (Finset.erase_subset _ _)))

/-- Map on cubes induced by a map on stars, in an additive realization. -/
structure Cube.Map {Y Z : Test ⥤ D.Obj}
    {C : Type 1} [LargeCategory C] [Abelian C] {H : D.Obj ⥤ C}
    (c : Cube Y H) (d : Cube Z H) (f : Y ⟶ Z) where
  map : c.chain ⟶ d.chain
  reading (n : ℤ) (s) (x : Test) (h : s ⊆ x.face) :
    map.f n ≫ d.π n s ≫ d.proj x h = c.π n s ≫ c.proj x h ≫ H.map (f.app x)

/-- `Q` represents `Y` projected by `e`, in the sense of cohomology objects. -/
structure Models (Y : Test ⥤ D.Obj) (e : Y ⟶ Y) (Q : Pair D) : Prop where
  projector : e ≫ e = e
  jumps : Q.Jumps
  compare (C : Type 1) [LargeCategory C] [Abelian C] [HasLimits C]
    (H : D.Obj ⥤ C) [H.Additive] :
    (∃ c : Cube Y H, Nonempty (c.Map c e)) ∧ Nonempty (Q.Reading H) ∧
      ∀ (c : Cube Y H) (p : c.Map c e) (q : Q.Reading H) (n : ℤ),
        Nonempty (image (HomologicalComplex.homologyMap p.map n) ≅ q.chain.homology n)

theorem Models.similar {Y : Test ⥤ D.Obj} {e} {Q R : Pair D}
    (h : Models Y e Q) (k : Models Y e R) : Similar Q R := by
  intro C _ _ _ H _ q r n
  obtain ⟨c,⟨p⟩⟩ := (h.compare C H).1
  obtain ⟨a⟩ := (h.compare C H).2.2 c p q n
  obtain ⟨b⟩ := (k.compare C H).2.2 c p r n
  exact ⟨a.symm ≪≫ b⟩

/-- Compatibility of lane maps with their paired structure, and bounds. -/
structure Pair.Acts (Q R : Pair D) (f : ∀ i, Q.R i ⟶ R.R i) : Prop where
  a (i) : f i ≫ R.a i = Q.a i ≫ f (i+1)
  b (i) : f i ≫ R.b i = Q.b i ≫ f (i+1+1)
  c (i) : f i ≫ R.c i = Q.c i ≫ f (i+1)
  p (i) : f i ≫ R.p i = Q.p i ≫ f i
  delay : D.Delay 0 0 f
  constant (i) : D.Constant (f i)

/-- Masking the perturbation by a lane projector `e`:
use the basic differential on the complementary summand. -/
def Masks (Q : Pair D) (e : ∀ i, Q.R i ⟶ Q.R i) (R : Pair D) : Prop :=
  Q.Acts Q e ∧ (∀ i, e i ≫ e i = e i) ∧
  ∃ h : R.R = Q.R,
    let j := fun i => eqToHom (congrFun h i)
    ∀ i,
      R.a i ≫ j (i+1) = j i ≫ e i ≫ Q.a i ∧
      R.b i ≫ j (i+1+1) = j i ≫ e i ≫ Q.b i ∧
      R.c i ≫ j (i+1) = j i ≫ e i ≫ Q.c i ∧
      (R.p i - 𝟙 _) ≫ j i = j i ≫ e i ≫ (Q.p i - 𝟙 _)

/-- Map on paired readings induced by lane maps. -/
structure Pair.Reading.Map {Q R : Pair D}
    {C : Type 1} [LargeCategory C] [Abelian C] {H : D.Obj ⥤ C} [H.Additive]
    (q : Q.Reading H) (r : R.Reading H) (f : ∀ i, Q.R i ⟶ R.R i) where
  map : q.chain ⟶ r.chain
  term (i) :
    (q.chart i).inv ≫ map.f (i+1) ≫ (r.chart i).hom =
      biprod.map (H.map (f i)) (H.map (f (i+1)))

open HomologicalComplex

/-- Joint comparison on any diagram (`I` nodes, `edge` arrows).
This is about the ambient systems, before projection. -/
structure Joint {I : Type*} (Y : I → Test ⥤ D.Obj) (Q : I → Pair D)
    (edge : I → I → Type*)
    (star : ∀ i j, edge i j → (Y i ⟶ Y j))
    (lane : ∀ i j, edge i j → ∀ n, (Q i).R n ⟶ (Q j).R n) : Prop where
  acts (i j b) : (Q i).Acts (Q j) (lane i j b)
  compare (C : Type 1) [LargeCategory C] [Abelian C] [HasLimits C]
    (H : D.Obj ⥤ C) [H.Additive] :
    ∃ (c : ∀ i, Cube (Y i) H)
      (q : ∀ i, (Q i).Reading H)
      (iso : ∀ i n, (c i).chain.homology n ≅ (q i).chain.homology n),
      ∀ i j b, ∃ (f : (c i).Map (c j) (star i j b))
        (g : (q i).Map (q j) (lane i j b)),
        ∀ n, homologyMap f.map n ≫ (iso j n).hom =
          (iso i n).hom ≫ homologyMap g.map n

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
