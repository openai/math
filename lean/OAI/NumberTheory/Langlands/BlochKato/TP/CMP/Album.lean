module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Fan
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Curve
public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef
public import OAI.NumberTheory.Langlands.PlacesGalois

/-!
# Star slots with finite coefficients: data

Interface for the *raw* (pre subdivision-extension) theory. The booking of
curves and their depth filtrations in an `Album` is independent of punctures,
of any finite list of active axes and of coefficient action. The curves
include not only all-color stars but individual color parts. In Laurent slots
there is a handy way to state root-dependence: compare two values at a point
of the profinite *color* space, meaning compare as germs. (No time-stalks!)

Based on Synthetic Arithmetic Cohomology II, especially "Galois action and comparison".
-/

@[expose] public section
noncomputable section
open TopologicalSpace
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

abbrev Labels := ℕ → AbsGal ℚ

/-- A star with clopen colors on its edges. -/
structure Test extends Fan where
  tint : ℕ → Clopens (AbsGal ℚ)

def Fan.test (X : Fan) : Test := ⟨X, fun _ => ⊤⟩

def Test.labels (X : Test) : Set Labels :=
  {g | ∀ i ∈ X.leaves, g i * (g X.root)⁻¹ ∈ X.tint i}

instance : Preorder Test where
  le X Y := X.toFan ≤ Y.toFan ∧ X.labels ⊆ Y.labels
  le_refl _ := ⟨le_rfl, by rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

lemma Fan.test_labels (X : Fan) : X.test.labels = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ => trivial

lemma Fan.test_mono : Monotone Fan.test := fun _ _ h => ⟨h, by simp [test_labels]⟩

/-- Nominal sections; amplification on finite coefficients. -/
structure Nominal (R : Type) [Ring R] where
  val : Coef → Ob R
  map : ∀ {M N : Coef}, (M →+ N) → val M →ₗ[R] val N

variable {R : Type} [Ring R]

structure Nominal.Exact (W : Nominal R) : Prop where
  id (M) (x : W.val M) : W.map (AddMonoidHom.id M) x = x
  add {M N : Coef} (f g : M →+ N) x : W.map (f + g) x = W.map f x + W.map g x
  comp {M N K : Coef} (g : N →+ K) (f : M →+ N) x :
    W.map (g.comp f) x = W.map g (W.map f x)
  exact {M N K : Coef} (f : M →+ N) (g : N →+ K) :
    Function.Exact f g → Function.Exact (W.map f) (W.map g)

/-- The raw album. Properties and connections to frames will be separate. -/
structure Album (W : Nominal R) where
  curve : Coef → Test → Curve R
  fil : ∀ M X, (curve M X).Fil
  map : ∀ {M N : Coef}, (M →+ N) → (X : Test) → (curve M X).Hom (curve N X)
  plain : ∀ M {X Y}, X ≤ Y → (curve M Y).Hom (curve M X)
  nom : ∀ M X, W.val M →ₗ[R] (curve M X).A

  /-- Vanishing at a tuple of colors (including root place chosen by its label). -/
  shade : ∀ M X v (_g : Labels), Submodule R ((curve M X).L v)

/-- Switching uses a representation at finite coefficients.
Only locally constant functions matter; others included to make data total. -/
abbrev Dye (M : Coef) := AbsGal ℚ → (M →+ M)

structure Dye.Action {M : Coef} (a : Dye M) : Prop where
  locallyConstant : IsLocallyConstant a
  one (x) : a 1 x = x
  mul (g h x) : a (g*h) x = a g (a h x)

variable {W : Nominal R}

namespace Album

variable (B : Album W)

/-- Characterizes ordinary-to-switched restriction across an arrow.
The map acts on meromorphic sections and all local expansions. -/
def Switches {M : Coef} (a : Dye M) {X Y} (h : X ≤ Y)
    (f : (B.curve M Y).Hom (B.curve M X)) :=
  ∀ v g y, f.loc v y - (B.map (a (g X.root * (g Y.root)⁻¹)) X).loc v
    ((B.plain M h).loc v y) ∈ B.shade M X v g

/-- Intended for locally constant actions. Uniform choice. -/
def switch {M : Coef} (a : Dye M) {X Y} (h : X ≤ Y) : (B.curve M Y).Hom (B.curve M X) :=
  if p : ∃ f, B.Switches a h f then p.choose else B.plain M h

abbrev nomL (M X v) := (B.curve M X).ev v ∘ₗ B.nom M X

structure Basic : Prop where
  good (M X) : (B.fil M X).Good
  switches {M : Coef} {a : Dye M} : a.Action → ∀ {X Y} (h : X ≤ Y), B.Switches a h (B.switch a h)

  detect : ∀ {M X v y}, (∀ g, y ∈ B.shade M X v g) → y = 0
  off : ∀ M X v g, g ∉ X.labels → B.shade M X v g = ⊤
  shade_plain : ∀ M {X Y} (h : X ≤ Y) v g,
    B.shade M Y v g ≤ (B.shade M X v g).comap ((B.plain M h).loc v)
  shade_map : ∀ {M N : Coef} (f : M →+ N) X v g,
    B.shade M X v g ≤ (B.shade N X v g).comap ((B.map f X).loc v)
  reg_nom : ∀ M X x, B.nom M X x ∈ (B.fil M X).reg 0
  vertex_nom : ∀ M r, Function.Injective (B.nom M (Fan.vertex r).test) ∧
    (B.nom M (Fan.vertex r).test).range = (B.fil M (Fan.vertex r).test).reg 0
  plain_id : ∀ M X, B.plain M (le_refl X) = .id _
  plain_comp : ∀ M {X Y Z} (h : X ≤ Y) (k : Y ≤ Z),
    B.plain M (h.trans k) = (B.plain M h).comp (B.plain M k)
  map_id : ∀ (M : Coef) X, B.map (AddMonoidHom.id M) X = .id _
  map_comp : ∀ {M N K : Coef} (g : N →+ K) (f : M →+ N) X,
    B.map (g.comp f) X = (B.map g X).comp (B.map f X)
  cross : ∀ {M N : Coef} (f : M →+ N) {X Y} (h : X ≤ Y),
    (B.plain N h).comp (B.map f Y) = (B.map f X).comp (B.plain M h)

  map_nom : ∀ {M N : Coef} (f : M →+ N) X x, (B.map f X).glob (B.nom M X x) =
    B.nom N X (W.map f x)
  plain_nom : ∀ M {X Y} (h : X ≤ Y) x, (B.plain M h).glob (B.nom M Y x) = B.nom M X x
  map_add : ∀ {M N : Coef} (f g : M →+ N) X v y,
    (B.map (f+g) X).loc v y = (B.map f X).loc v y + (B.map g X).loc v y
  map_tail : ∀ {M N : Coef} (f : M →+ N) X v d,
    (B.fil M X).tail v d ≤ ((B.fil N X).tail v d).comap ((B.map f X).loc v)
  plain_tail : ∀ M {X Y} (h : X ≤ Y) v d, (X.root = Y.root ∨ d = 0) →
    (B.fil M Y).tail v d ≤ ((B.fil M X).tail v d).comap ((B.plain M h).loc v)
  plain_bound : ∀ M {X Y} (h : X ≤ Y) v d, ∃ c,
    (B.fil M Y).tail v c ≤ ((B.fil M X).tail v d).comap ((B.plain M h).loc v)
  loc_exact : ∀ {M N K : Coef} (f : M →+ N) (g : N →+ K) X v, Function.Exact f g →
    Function.Exact ((B.map f X).loc v) ((B.map g X).loc v)

end Album
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
