module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxBasic
public import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-! # Filtered colimits -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {I : Type*} [Category* I]

abbrev Ab.Transitions (A : I → Ab) := ∀ {i j : I}, (i ⟶ j) → (A i →+ A j)

structure System {A : I → Ab} (a : Ab.Transitions A) : Prop where
  id (i) (x) : a (𝟙 i) x = x
  comp {i j k} (f : i ⟶ j) (g : j ⟶ k) (x) : a (f ≫ g) x = a g (a f x)

/-- Elementwise colimit property (for filtered index). -/
structure Colim {A : I → Ab} (a : Ab.Transitions A) {X : Ab}
    (u : ∀ i, A i →+ X) : Prop extends System a where
  w {i j} (f : i ⟶ j) (x) : u j (a f x) = u i x
  rep (z : X) : ∃ i x, u i x = z
  kill {i} (x) : u i x = 0 → ∃ (j : I) (f : i ⟶ j), a f x = 0

namespace Colim

variable {A B C : I → Ab} {X Y Z : Ab}
variable {a : Ab.Transitions A} {u : ∀ i, A i →+ X}
variable {b : Ab.Transitions B} {v : ∀ i, B i →+ Y}
variable {c : Ab.Transitions C} {t : ∀ i, C i →+ Z}

lemma eq (h : Colim a u) {i} {x y} (e : u i x = u i y) :
    ∃ (j : I) (f : i ⟶ j), a f x = a f y := by
  simpa only [map_sub, sub_eq_zero] using h.kill (x-y) (by rw [map_sub, e, sub_self])

variable [IsFiltered I]

lemma rep₂ (h : Colim a u) (k : Colim b v) (x : X) (y : Y) :
    ∃ i x' y', u i x' = x ∧ v i y' = y := by
  obtain ⟨i, x, rfl⟩ := h.rep x
  obtain ⟨j, y, rfl⟩ := k.rep y
  obtain ⟨_, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs i j
  exact ⟨_, _, _, h.w f x, k.w g y⟩

lemma rep₃ (h : Colim a u) (k : Colim b v) (l : Colim c t)
    (x : X) (y : Y) (z : Z) :
    ∃ i x' y' z', u i x' = x ∧ v i y' = y ∧ t i z' = z := by
  obtain ⟨i, x, y, rfl, rfl⟩ := h.rep₂ k x y
  obtain ⟨j, z, rfl⟩ := l.rep z
  obtain ⟨_, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs i j
  exact ⟨_, _, _, _, h.w f x, k.w f y, l.w g z⟩

lemma eventual (h : Colim a u) {i j} {x y} (e : u i x = u j y) :
    ∃ (k : I) (f : i ⟶ k) (g : j ⟶ k), a f x = a g y := by
  obtain ⟨k, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs i j
  obtain ⟨_, p, hp⟩ := h.eq (show u k (a f x) = u k (a g y) by rw [h.w, h.w, e])
  exact ⟨_, f ≫ p, g ≫ p, by rw [h.comp, h.comp, hp]⟩

variable {M : Type*} [AddCommGroup M]

lemma exists_lift (h : Colim a u) (l : ∀ i, A i →+ M)
    (hl : ∀ ⦃i j⦄ (f : i ⟶ j) x, l j (a f x) = l i x) :
    ∃ g : X →+ M, ∀ i x, g (u i x) = l i x := by
  choose r s hs using h.rep
  let g (x) := l (r x) (s x)
  have hg (i) (x) : g (u i x) = l i x := by
    obtain ⟨_, p, q, e⟩ := h.eventual (hs (u i x))
    rw [← hl q, ← e, hl]
  refine ⟨.mk' g ?_, hg⟩
  intro x y
  obtain ⟨_, _, _, rfl, rfl⟩ := h.rep₂ h x y
  rw [← map_add, hg, hg, hg, map_add]

def lift (h : Colim a u) (l : ∀ i, A i →+ M)
    (hl : ∀ ⦃i j⦄ (f : i ⟶ j) x, l j (a f x) = l i x) : X →+ M :=
  (h.exists_lift l hl).choose

@[simp] lemma lift_apply (h : Colim a u) (l : ∀ i, A i →+ M) (hl) (i) (x) :
    h.lift l hl (u i x) = l i x := (h.exists_lift l hl).choose_spec i x

lemma exists_pair (h : Colim a u) (k : Colim b v)
    (p : ∀ i, A i →+ B i →+ M)
    (hp : ∀ ⦃i j⦄ (f : i ⟶ j) x y, p j (a f x) (b f y) = p i x y) :
    ∃ g : X →+ Y →+ M, ∀ i x y, g (u i x) (v i y) = p i x y := by
  choose r s t hs ht using h.rep₂ k
  let g (x y) := p (r x y) (s x y) (t x y)
  have hg (i) (x) (y) : g (u i x) (v i y) = p i x y := by
    obtain ⟨j, l, m, e⟩ := h.eventual (hs (u i x) (v i y))
    obtain ⟨_, f, hf⟩ := k.eq (show v j (b l (t (u i x) (v i y))) = v j (b m y) by rw [k.w, ht, k.w])
    rw [← hp m, ← hp f, ← hf, ← e, hp, hp]
  refine ⟨bi g ?_ ?_, hg⟩
  · intro x x' y
    obtain ⟨_, _, _, _, rfl, rfl, rfl⟩ := h.rep₃ h k x x' y
    rw [← map_add, hg, hg, hg, map_add]
    rfl
  · intro x y y'
    obtain ⟨_, _, _, _, rfl, rfl, rfl⟩ := h.rep₃ k k x y y'
    rw [← map_add, hg, hg, hg, map_add]

def pair (h : Colim a u) (k : Colim b v)
    (p : ∀ i, A i →+ B i →+ M)
    (hp : ∀ ⦃i j⦄ (f : i ⟶ j) x y, p j (a f x) (b f y) = p i x y) :
    X →+ Y →+ M :=
  (h.exists_pair k p hp).choose

@[simp] lemma pair_apply (h : Colim a u) (k : Colim b v)
    (p : ∀ i, A i →+ B i →+ M) (hp) (i) (x y) :
    h.pair k p hp (u i x) (v i y) = p i x y :=
  (h.exists_pair k p hp).choose_spec ..

omit [IsFiltered I] in
lemma unique (h : Colim a u) {v : ∀ i, A i →+ Y} (k : Colim a v)
    (f : X →+ Y) (hf : ∀ i x, f (u i x) = v i x) : Function.Bijective f := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨i, y, rfl⟩ := h.rep x
    rw [hf] at hx
    obtain ⟨_, g, hg⟩ := k.kill y hx
    rw [← h.w g, hg, map_zero]
  · intro y
    obtain ⟨i, x, rfl⟩ := k.rep y
    exact ⟨_, hf i x⟩

end Colim

namespace System

variable {I : Type 1} [SmallCategory I] [IsFiltered I]
  {A : I → Ab} {a : Ab.Transitions A}

open CategoryTheory.Limits in
lemma exists_colim (h : System a) :
    ∃ (X : Ab) (u : ∀ i, A i →+ X), Colim a u := by
  let F : I ⥤ AddCommGrpCat.{1} :=
    { obj := fun i => .of (A i)
      map := fun f => AddCommGrpCat.ofHom (a f)
      map_id := fun i => by ext x; exact h.id ..
      map_comp := fun f g => by ext x; exact h.comp .. }
  let C := AddCommGrpCat.FilteredColimits.colimitCocone.{1,1} F
  let s : IsColimit C := AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit F
  refine ⟨.of C.pt, fun i => (C.ι.app i).hom, h, ?_, ?_, ?_⟩
  · intro i j f x
    exact ConcreteCategory.congr_hom (C.w f) x
  · exact Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget _) s)
  · intro i x hx
    obtain ⟨j, f, hf⟩ := (s.eq_iff' x 0).mp (hx.trans (map_zero _).symm)
    exact ⟨j, f, hf.trans (map_zero (a f))⟩

def obj (h : System a) : Ab := h.exists_colim.choose

def ι (h : System a) : ∀ i, A i →+ h.obj := h.exists_colim.choose_spec.choose

lemma colim (h : System a) : Colim a h.ι := h.exists_colim.choose_spec.choose_spec

end System
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
