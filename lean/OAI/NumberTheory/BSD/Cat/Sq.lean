module
public import OAI.NumberTheory.BSD.Cat.Compose
public import OAI.NumberTheory.BSD.Cat.FunDefs

/-!
# Commutative squares
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C D : Stage} {A B X Y P Q : C.Obj}

/-- A commutative square in a Stage. Order: **left, right, top, bottom**.
```
  A --t-→ B
  |       |
  l       r
  ↓       ↓
  X --b-→ Y
``` -/
structure Sq (l : A ⟶ₒ X) (r : B ⟶ₒ Y) (t : A ⟶ₒ B) (b : X ⟶ₒ Y) : Prop where
  w : r ∘ₒ t = b ∘ₒ l

namespace Sq
variable {l : A ⟶ₒ X} {r : B ⟶ₒ Y} {t : A ⟶ₒ B} {b : X ⟶ₒ Y}

theorem w_apply (h : Sq l r t b) (x : A) : r (t x) = b (l x) :=
  DFunLike.congr_fun h.w x

theorem of_apply (h : ∀ x, r (t x) = b (l x)) : Sq l r t b := ⟨Hom.ext h⟩

theorem w_assoc (h : Sq l r t b) (f : P ⟶ₒ A) : r ∘ₒ t ∘ₒ f = b ∘ₒ l ∘ₒ f :=
  congrArg (· ∘ₒ f) h.w

theorem flip (h : Sq l r t b) : Sq t b l r := ⟨h.w.symm⟩

theorem hid (l : A ⟶ₒ X) : Sq l l A.id X.id := ⟨rfl⟩
theorem vid (t : A ⟶ₒ B) : Sq A.id B.id t t := ⟨rfl⟩

theorem horiz {t' : B ⟶ₒ P} {b' : Y ⟶ₒ Q} {r' : P ⟶ₒ Q}
    (h : Sq l r t b) (h' : Sq r r' t' b') :
    Sq l r' (t' ∘ₒ t) (b' ∘ₒ b) :=
  ⟨by rw [h'.w_assoc, h.w, Hom.assoc]⟩

theorem vert {l' : X ⟶ₒ P} {r' : Y ⟶ₒ Q} {b' : P ⟶ₒ Q}
    (h : Sq l r t b) (h' : Sq l' r' b b') :
    Sq (l' ∘ₒ l) (r' ∘ₒ r) t b' :=
  (h.flip.horiz h'.flip).flip

theorem hinv {t : A ≅ₒ B} {b : X ≅ₒ Y} (h : Sq l r t.hom b.hom) :
    Sq r l t.symm.hom b.symm.hom := by
  apply of_apply
  intro x
  apply b.injective
  simpa only [Iso.hom_apply, Iso.apply_symm_apply] using (h.w_apply (t.symm x)).symm

theorem vinv {l : A ≅ₒ X} {r : B ≅ₒ Y} (h : Sq l.hom r.hom t b) :
    Sq l.symm.hom r.symm.hom b t :=
  h.flip.hinv.flip

theorem of_right {t' : B ⟶ₒ P} {b' : Y ⟶ₒ Q} {r' : P ⟶ₒ Q}
    (h : Sq l r' (t' ∘ₒ t) (b' ∘ₒ b)) (hr : Sq r r' t' b') (hb : Function.Injective b') :
    Sq l r t b := by
  apply of_apply
  intro x
  apply hb
  rw [← hr.w_apply]
  exact h.w_apply x

theorem of_left {t' : P ⟶ₒ A} {b' : Q ⟶ₒ X} {l' : P ⟶ₒ Q}
    (h : Sq l' r (t ∘ₒ t') (b ∘ₒ b')) (hl : Sq l' l t' b') (ht : Function.Surjective t') :
    Sq l r t b := by
  apply of_apply
  intro x
  obtain ⟨x, rfl⟩ := ht x
  rw [hl.w_apply]
  exact h.w_apply x

theorem of_bot {l' : X ⟶ₒ P} {r' : Y ⟶ₒ Q} {b' : P ⟶ₒ Q}
    (h : Sq (l' ∘ₒ l) (r' ∘ₒ r) t b') (hb : Sq l' r' b b') (hr : Function.Injective r') :
    Sq l r t b :=
  (h.flip.of_right hb.flip hr).flip

theorem of_top {l' : P ⟶ₒ A} {r' : Q ⟶ₒ B} {t' : P ⟶ₒ Q}
    (h : Sq (l ∘ₒ l') (r ∘ₒ r') t' b) (ht : Sq l' r' t' t) (hl : Function.Surjective l') :
    Sq l r t b :=
  (h.flip.of_left ht.flip hl).flip

theorem hadd {t' : A ⟶ₒ B} {b' : X ⟶ₒ Y}
    (h : Sq l r t b) (h' : Sq l r t' b') :
    Sq l r (t + t') (b + b') := by
  apply of_apply; intro x; simp [h.w_apply,h'.w_apply]

theorem map (h : Sq l r t b) (F : AddFun C D) :
    Sq (F.map l) (F.map r) (F.map t) (F.map b) :=
  ⟨by rw [← F.map_comp, h.w, F.map_comp]⟩

theorem map_iff (F : AddFun C D) [F.Faithful] :
    Sq (F.map l) (F.map r) (F.map t) (F.map b) ↔ Sq l r t b :=
  ⟨fun h => ⟨F.injective_map (by rw [F.map_comp, F.map_comp]; exact h.w)⟩,
    fun h => h.map F⟩

theorem w_map (h : Sq l r t b) (U : A.Cut) :
    r.map (t.map U) = b.map (l.map U) := by
  rw [← Hom.comp_map, h.w, Hom.comp_map]

theorem w_comap (h : Sq l r t b) (U : Y.Cut) :
    t.comap (r.comap U) = l.comap (b.comap U) := by
  rw [← Hom.comp_comap, h.w, Hom.comp_comap]

theorem map_comap_le (h : Sq l r t b) (U : X.Cut) :
    t.map (l.comap U) ≤ r.comap (b.map U) := by
  rw [← r.gc, h.w_map]
  exact b.map_mono (l.gc.l_u_le U)

theorem map_ker_le (h : Sq l r t b) :
    t.map l.ker ≤ r.ker := by simpa using h.map_comap_le ⊥

theorem map_range_le (h : Sq l r t b) :
    b.map l.range ≤ r.range := by
  rw [← Hom.map_top, ← h.w_map]
  exact r.map_mono le_top

theorem map_graph (h : Sq l r t b) :
    (Hom.prodMap t b).map l.graph ≤ r.graph := by
  rw [Hom.map_le]
  rintro ⟨x,y⟩ (h : l x = y)
  subst y
  exact ‹Sq l r t b›.w_apply x

theorem of_map_graph (h : (Hom.prodMap t b).map l.graph ≤ r.graph) : Sq l r t b := by
  apply of_apply
  intro x
  exact Hom.mem_graph.mp (Hom.map_le.mp h (l.graph_mem x))

theorem prod {X' Y' : C.Obj} {l' : P ⟶ₒ X'} {r' : Q ⟶ₒ Y'} {t' : P ⟶ₒ Q} {b' : X' ⟶ₒ Y'}
    (h : Sq l r t b) (h' : Sq l' r' t' b') :
    Sq (l.prodMap l') (r.prodMap r') (t.prodMap t') (b.prodMap b') := by
  apply of_apply; intro x; simp [h.w_apply,h'.w_apply]

theorem surjective_of_left (h : Sq l r t b)
    (hl : Function.Surjective l) (hb : Function.Surjective b) :
    Function.Surjective r := by
  intro y
  obtain ⟨x, rfl⟩ := hb y
  obtain ⟨x, rfl⟩ := hl x
  exact ⟨t x, h.w_apply x⟩

theorem injective_of_right (h : Sq l r t b)
    (hr : Function.Injective r) (ht : Function.Injective t) :
    Function.Injective l := by
  intro x y hxy
  apply ht; apply hr; rw [h.w_apply,h.w_apply,hxy]

/-- Descend exactness horizontally; first, middle horizontal maps surjective;
third injective. -/
theorem exact_of_left {l' : X ⟶ₒ P} {r' : Y ⟶ₒ Q} {b' : P ⟶ₒ Q}
    (h : Sq l r t b) (h' : Sq l' r' b b') (hl : l.Exact l')
    (ht : Function.Surjective t) (hb : Function.Surjective b) (hb' : Function.Injective b') :
    r.Exact r' := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
    obtain ⟨y,rfl⟩ := ht y
    rw [h.w_apply]
    exact h'.map_ker_le (b.map_mem (by rw [← hl]; exact l.range_mem y))
  · intro x hx
    obtain ⟨x,rfl⟩ := hb x
    have : x ∈ l'.ker := Hom.mem_ker.mpr (hb' (by rw [map_zero, ← h'.w_apply]; exact hx))
    rw [← hl] at this
    exact h.map_range_le (b.map_mem this)

theorem exact_of_right {l' : X ⟶ₒ P} {r' : Y ⟶ₒ Q} {b' : P ⟶ₒ Q}
    (h : Sq l r t b) (h' : Sq l' r' b b') (hr : r.Exact r')
    (ht : Function.Surjective t) (hb : Function.Injective b) (hb' : Function.Injective b') :
    l.Exact l' := by
  apply le_antisymm
  · intro x hx
    apply Hom.mem_ker.mpr
    apply hb'; rw [map_zero, ← h'.w_apply]
    exact Hom.mem_ker.mp (by rw [← hr]; exact h.map_range_le (b.map_mem hx))
  · intro x hx
    have hy := h'.map_ker_le (b.map_mem hx)
    rw [← hr] at hy
    obtain ⟨y,hy⟩ := Hom.mem_range.mp hy
    obtain ⟨y,rfl⟩ := ht y
    exact Hom.mem_range.mpr ⟨y, hb ((h.w_apply y).symm.trans hy)⟩


section Iso
variable {t : A ≅ₒ B} {b : X ≅ₒ Y}
variable {l' : X ⟶ₒ P} {r' : Y ⟶ₒ Q} {b' : P ≅ₒ Q}

theorem inj (h : Sq l r t.hom b.hom)
    (hl : Function.Injective l) : Function.Injective r :=
  h.hinv.injective_of_right hl t.symm.injective

theorem surj (h : Sq l r t.hom b.hom)
    (hl : Function.Surjective l) : Function.Surjective r :=
  h.surjective_of_left hl b.surjective

theorem exact (h : Sq l r t.hom b.hom) (h' : Sq l' r' b.hom b'.hom)
    (hl : l.Exact l') : r.Exact r' :=
  h.exact_of_left h' hl t.surjective b.surjective b'.injective

theorem lexact (h : Sq l r t.hom b.hom) (h' : Sq l' r' b.hom b'.hom)
    (hl : l.LExact l') : r.LExact r' :=
  ⟨h.inj hl.1, h.exact h' hl.2⟩

theorem rexact (h : Sq l r t.hom b.hom) (h' : Sq l' r' b.hom b'.hom)
    (hl : l.RExact l') : r.RExact r' :=
  ⟨h.exact h' hl.1, h'.surj hl.2⟩

theorem short (h : Sq l r t.hom b.hom) (h' : Sq l' r' b.hom b'.hom)
    (hl : l.Short l') : r.Short r' :=
  ⟨h.inj hl.1, h.rexact h' hl.2⟩

end Iso
end Sq

namespace AddFun
variable {F G : AddFun C D}

theorem NatTrans.sq (η : F.NatTrans G) (t : A ⟶ₒ B) :
    Sq (η.app A) (η.app B) (F.map t) (G.map t) := ⟨η.naturality t⟩

theorem NatIso.sq (η : F.NatIso G) (t : A ⟶ₒ B) :
    Sq (η.app A).hom (η.app B).hom (F.map t) (G.map t) := ⟨η.naturality t⟩

namespace Link
variable {x y : D.Obj} (l : F.Link X x) (r : F.Link Y y)

theorem relHom_iff_sq (f : X ⟶ₒ Y) (g : x ⟶ₒ y) :
    l.relHom r f g ↔ Sq l.iso.hom r.iso.hom (F.map f) g := by
  constructor
  · rintro rfl
    apply Sq.of_apply
    intro z
    simp only [map, Hom.comp_apply, Iso.hom_apply, Iso.symm_apply_apply]
  · intro h
    apply Hom.ext
    intro z
    simp only [map, Hom.comp_apply, h.w_apply, Iso.hom_apply, Iso.apply_symm_apply]

variable {l r}

theorem relHom.sq {f : X ⟶ₒ Y} {g : x ⟶ₒ y}
    (h : l.relHom r f g) : Sq l.iso.hom r.iso.hom (F.map f) g :=
  (l.relHom_iff_sq r f g).mp h

end Link
end AddFun

end OAI.NumberTheory.ShaFiniteness.Stage
