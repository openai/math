module

public import OAI.CategoryTheory.Langlands.Form.Cone
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Finite witnesses

Clouds are already clouds on a finite subquiver. We prove finitary descent
of expressions using a filter of sufficiently large finite masks on vertices
and arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Form

open NumberTheory.Langlands

open _root_.CategoryTheory Limits Filter

abbrev Mask (G : Type*) [Quiver G] :=
  Finset (G ⊕ (Σ x y : G, x ⟶ y))

variable {G : Type*} [Quiver G]

/-- Finite subquiver. -/
structure Cut (s : Mask G) where
  vertex : G
  mem : Sum.inl vertex ∈ s

namespace Cut

instance (s : Mask G) : Finite (Cut s) := by
  refine Finite.of_injective (β := ↥s) (fun x => ⟨_, x.mem⟩) ?_
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

instance (s : Mask G) : Quiver (Cut s) :=
  ⟨fun x y => { f : x.vertex ⟶ y.vertex // Sum.inr ⟨_,_,f⟩ ∈ s }⟩

instance {s : Mask G} (x y : Cut s) : Finite (x ⟶ y) := by
  refine Finite.of_injective (β := ↥s) (fun f => ⟨_, f.property⟩) ?_
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp
  rintro rfl
  rfl

def incl (s : Mask G) : Cut s ⥤q G where
  obj := vertex
  map := Subtype.val

end Cut


variable {I : Type*} {C : I → TriCat} (M : ∀ i, G ⥤q C i)

abbrev onCut (s : Mask G) (i : I) : Cut s ⥤q C i := (Cut.incl s).comp (M i)

namespace Term

def Fits (s : Mask G) : Term G → Prop
  | var x => Sum.inl x ∈ s
  | zero => True
  | sum x y => x.Fits s ∧ y.Fits s

def cut {s : Mask G} : (x : Term G) → x.Fits s → Term (Cut s)
  | var x, h => .var ⟨x,h⟩
  | zero, _ => .zero
  | sum x y, h => .sum (x.cut h.1) (y.cut h.2)

lemma eventually_fits (x : Term G) : ∀ᶠ s in atTop, x.Fits s := by
  induction x with
  | var x =>
    filter_upwards [eventually_ge_atTop ({.inl x} : Mask G)]
      with _ h using h (Finset.mem_singleton_self _)
  | zero => exact Eventually.of_forall fun _ => True.intro
  | sum x y hx hy => exact hx.and hy

def cutIso (i : I) {s : Mask G} :
    (x : Term G) → (h : x.Fits s) → x.eval (M i) ≅ (x.cut h).eval (onCut M s i)
  | .var _, _ => .refl _
  | .zero, _ => .refl _
  | .sum x y, h => biprod.mapIso (x.cutIso i h.1) (y.cutIso i h.2)

end Term


lemma Expr.eventually_cut {x y : Term G} (a : Expr x y) :
    ∀ᶠ s in atTop, ∀ (hx : x.Fits s) (hy : y.Fits s),
      ∃ b : Expr (x.cut hx) (y.cut hy), ∀ i,
        a.eval (M i) ≫ (y.cutIso M i hy).hom =
          (x.cutIso M i hx).hom ≫ b.eval (onCut M s i) := by
  induction a with
  | edge f =>
    filter_upwards [eventually_ge_atTop ({.inr ⟨_,_,f⟩} : Mask G)] with s h hx hy
    refine ⟨.edge ⟨f, h (Finset.mem_singleton_self _)⟩, fun i => ?_⟩
    change (M i).map f ≫ 𝟙 _ = 𝟙 _ ≫ (M i).map f
    simp
  | zero =>
    exact Eventually.of_forall fun _ _ _ => ⟨.zero, by simp [eval]⟩
  | id =>
    exact Eventually.of_forall fun _ _ _ => ⟨.id _, by simp [eval]⟩
  | @comp x y z a b ha hb =>
    filter_upwards [y.eventually_fits, ha, hb] with s hy ha hb hx hz
    obtain ⟨a', ha'⟩ := ha hx hy; obtain ⟨b', hb'⟩ := hb hy hz
    refine ⟨.comp a' b', fun i => ?_⟩
    rw [eval, eval, Category.assoc, hb', reassoc_of% ha']
  | neg a ha =>
    filter_upwards [ha] with s ha hx hy
    obtain ⟨a', ha'⟩ := ha hx hy
    exact ⟨.neg a', by simp [eval, ha']⟩
  | add a b ha hb =>
    filter_upwards [ha, hb] with s ha hb hx hy
    obtain ⟨a', ha'⟩ := ha hx hy; obtain ⟨b', hb'⟩ := hb hx hy
    exact ⟨.add a' b', by simp [eval, Preadditive.add_comp, Preadditive.comp_add, ha', hb']⟩
  | lift a b ha hb =>
    filter_upwards [ha, hb] with s ha hb hx hy
    obtain ⟨a', ha'⟩ := ha hx hy.1; obtain ⟨b', hb'⟩ := hb hx hy.2
    refine ⟨.lift a' b', fun i => ?_⟩
    simp only [eval, Term.cutIso, Term.cut, Term.eval]
    ext <;> simp [ha', hb']
  | desc a b ha hb =>
    filter_upwards [ha, hb] with s ha hb hx hy
    obtain ⟨a', ha'⟩ := ha hx.1 hy; obtain ⟨b', hb'⟩ := hb hx.2 hy
    refine ⟨.desc a' b', fun i => ?_⟩
    simp only [eval, Term.cutIso, Term.cut, Term.eval]
    ext <;> simp [ha', hb']

variable {M}
lemma Cloud.finite {Z : ∀ i, C i} (h : Cloud M Z) :
    ∃ s : Mask G, Cloud (onCut M s) Z := by
  classical
  obtain ⟨x, y, a, h⟩ := h
  obtain ⟨s, hx, hy, ha⟩ :=
    (x.eventually_fits.and (y.eventually_fits.and (a.eventually_cut M))).exists
  obtain ⟨b, hb⟩ := ha hx hy
  exact ⟨s, _, _, b, fun i => (h i).conj _ _ (hb i)⟩

end OAI.CategoryTheory.Langlands.Form
