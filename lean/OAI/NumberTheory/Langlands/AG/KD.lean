module

public import OAI.NumberTheory.Langlands.AG.Net.K.KPool
public import OAI.NumberTheory.Langlands.AG.Net.K.Tri
public import OAI.NumberTheory.Langlands.AG.Fluid.Pad
public import OAI.NumberTheory.Langlands.AG.Fluid.Mark
import OAI.NumberTheory.Langlands.AG.Net.K.TriLocal
import OAI.NumberTheory.Langlands.AG.Fluid.Upward

/-!
# Perfect diagrams

`Whole` means pointwise perfect and cartesian. Descent of iso and
triangle conditions. Reflection under dense full restrictions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Fluid.Cover BComplex

namespace Net.K
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k} {X : Fluid k}
  {x : X.obj A} {y : X.obj B}

abbrev KD (X : Fluid k) := Diag X (complexes k)

structure Whole (D : KD X) : Prop where
  perf {A : _} (x : X.obj A) : BComplex.IsPerf (D.val x)
  cart {A B : _} {x : X.obj A} {y : X.obj B} (f : X.hom x y) : Cart (D.map f)

variable {D E P D' E' P' : KD X}

lemma Whole.strong (d : Whole D) : D.Strong := fun _ _ _ _ f _ _ => d.cart f

lemma Whole.along (d : Whole D) : D.AlongFlat := fun _ _ _ _ f _ _ _ => d.cart f

lemma Whole.good (d : Whole D) : D.Good (pool k) :=
  fun _ x _ => ok_iff.mpr (d.perf x)

lemma whole (g : D.Good (pool k)) (c : D.Strong) : Whole D where
  perf _ := ok_iff.mp (g _)
  cart f := c f _ _

def up (D : KD X) : KD X where
  obj h := BComplex.shift (D.obj h)
  arr f h i := sh (D.arr f h i)
  base f h i := D.base ..
  comp f g h i j := by erw [D.comp f g h i j, sh_comp]

lemma Whole.up (d : Whole D) : Whole (up D) where
  perf x := d.perf x
  cart f := sh_cart (d.cart f)

def upNat (a : D.Nat E) : (up D).Nat (up E) where
  app h := sh (a.app h)
  base _ := a.base ..
  nat f h i := (sh_comp ..).symm.trans ((congrArg sh (a.nat f h i)).trans (sh_comp ..))

def Like (D E : KD X) := ∃ a : D.Nat E, a.Iso

lemma Like.refl (D : KD X) : Like D D :=
  ⟨⟨fun _ => (complexes _).id _, fun _ => base_id _ _, fun _ _ _ => by simp⟩,
    fun _ _ _ => cart_id _⟩

lemma Like.symm (h : Like D E) : Like E D := by
  obtain ⟨_, c⟩ := h
  obtain ⟨_, d, _⟩ := c.symm
  exact ⟨_, d⟩

lemma Like.trans (h : Like D E) (h' : Like E P) : Like D P := by
  obtain ⟨a, ca⟩ := h
  obtain ⟨b, cb⟩ := h'
  exact ⟨a.trans b, fun _ _ i => (ca i).comp (cb i)⟩

lemma _root_.OAI.NumberTheory.Langlands.AG.Fluid.Diagram.Nat.Iso.cart {a : D.Nat E} (h : a.Iso) (x : X.obj A) :
    Cart (a.eval x) := h _

def TestTri (a : D.Nat E) (b : E.Nat P) (c : P.Nat (up D)) (x : X.obj A) :=
  Tri (a.eval x) (b.eval x) (c.eval x)

def Round (D E P : KD X) :=
  ∃ a b c, ∀ {A} (x : X.obj A), TestTri (D := D) (E := E) (P := P) a b c x

lemma across {u : D.Nat D'} (h : u.Iso) (a : D.Nat E) (v : E.Nat E') :
    ∃ b : D'.Nat E', ∀ {A} (x : X.obj A),
      a.eval x ≫ₐ v.eval x = u.eval x ≫ₐ b.eval x := by
  obtain ⟨w, _, e⟩ := h.symm
  refine ⟨w.trans (a.trans v), fun x => ?_⟩
  change _ = u.eval x ≫ₐ w.eval x ≫ₐ a.eval x ≫ₐ v.eval x
  have l : u.eval x ≫ₐ w.eval x = _ := (e _).1
  rw [← Fluid.assoc, l, id_comp]

lemma Round.move (t : Round D E P)
    (d : Whole D) (e : Whole E) (d' : Whole D') (e' : Whole E')
    (i : Like D D') (j : Like E E') (k : Like P P') : Round D' E' P' := by
  obtain ⟨a, b, c, h⟩ := t
  obtain ⟨u, cu⟩ := i
  obtain ⟨v, cv⟩ := j
  obtain ⟨w, cw⟩ := k
  obtain ⟨a', aa⟩ := across cu a v
  obtain ⟨b', bb⟩ := across cv b w
  obtain ⟨c', cc⟩ := across cw c (upNat u)
  exact ⟨a', b', c', fun x =>
    Tri.ascend (h x) (d.perf x) (e.perf x) (d'.perf x) (e'.perf x)
      (u.base_eval _) (v.base_eval _) (w.base_eval _) (cu.cart x) (cv.cart x) (cw.cart x)
      (aa x) (bb x) (cc x) (a'.base_eval x) (b'.base_eval x) (c'.base_eval x)⟩

lemma iso_advance (d : Whole D) (e : Whole E) {a : D.Nat E} (h : Cart (a.eval x))
    (f : X.hom x y) : Cart (a.eval y) :=
  (d.cart f).of_comp (by rw [a.naturality]; exact h.comp (e.cart f))

lemma iso_local (d : Whole D) (e : Whole E) {a : D.Nat E}
    (s : FLocal A (fun {B} φ => ∃ (y : X.obj B) (f : X.hom x y), ⌊f⌋ₐ = φ ∧ Cart (a.eval y))) :
    Cart (a.eval x) := by
  refine (pool k).clear (ok_iff.mpr (d.perf x)) (ok_iff.mpr (e.perf x)) (s.mono ?_)
  rintro _ _ ⟨_, f, rfl, h⟩ _
  exact ⟨_, _, E.base_map f, e.cart f, by rw [← a.naturality]; exact (d.cart f).comp h⟩

variable {a : D.Nat E} {b : E.Nat P} {c : P.Nat (up D)}

lemma tri_advance (d : Whole D) (e : Whole E) (p : Whole P)
    (t : TestTri a b c x) (f : X.hom x y) : TestTri a b c y :=
  Tri.ascend t (d.perf x) (e.perf x) (d.perf y) (e.perf y)
    (D.base_map f) (E.base_map f) (P.base_map f)
    (d.cart f) (e.cart f) (p.cart f)
    (a.naturality f).symm (b.naturality f).symm (c.naturality f).symm
    (a.base_eval _) (b.base_eval _) (c.base_eval _)

lemma tri_here (d : Whole D) (e : Whole E) (p : Whole P)
    (s : FLocal A (fun {B} φ => ∃ (y : X.obj B) (f : X.hom x y),
      ⌊f⌋ₐ = φ ∧ TestTri a b c y)) :
    TestTri a b c x := by
  refine tri_local (d.perf x) (e.perf x) (p.perf x)
    (a.base_eval _) (b.base_eval _) (c.base_eval _) (s.mono ?_)
  rintro _ _ ⟨y, f, rfl, h⟩ _
  exact ⟨_, _, _, _, _, _, _, _, _, d.perf y, e.perf y, p.perf y,
    D.base_map f, E.base_map f, P.base_map f, d.cart f, e.cart f, p.cart f,
    (a.naturality f).symm, (b.naturality f).symm, (c.naturality f).symm, h⟩

lemma Whole.res (d : Whole D) (m : Mark X) : Whole (m.res D) where
  perf x := d.perf (m.app x)
  cart f := d.cart f

variable {m : Mark X} {q : m.Selector} [Free X]

lemma dense_like (s : m.Dense q) (d : Whole D) (e : Whole E)
    (h : Like (m.res D) (m.res E)) : Like D E := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, rfl⟩ := (s.bijective d.good d.strong e.along).2 u
  refine ⟨a, fun _ x _ => iso_local d e (x := x) ((s.seed x).mono ?_)⟩
  rintro _ _ ⟨_, f, rfl, _, i, ⟨g⟩⟩
  exact ⟨_, f, rfl, iso_advance d e (hu.cart i) g⟩

lemma dense_round (s : m.Dense q) (d : Whole D) (e : Whole E) (p : Whole P)
    (t : Round (m.res D) (m.res E) (m.res P)) : Round D E P := by
  obtain ⟨a, b, c, h⟩ := t
  change (m.res P).Nat (m.res (up D)) at c
  obtain ⟨u, rfl⟩ := (s.bijective d.good d.strong e.along).2 a
  obtain ⟨v, rfl⟩ := (s.bijective e.good e.strong p.along).2 b
  obtain ⟨w, rfl⟩ := (s.bijective p.good p.strong d.up.along).2 c
  refine ⟨u, v, w, fun x => tri_here d e p ((s.seed x).mono ?_)⟩
  rintro _ _ ⟨_, f, rfl, _, i, ⟨g⟩⟩
  exact ⟨_, f, rfl, tri_advance d e p (h i) g⟩

lemma dense_extend (s : m.Dense q) {D : KD m.shape} (d : Whole D) :
    ∃ E : KD X, Whole E ∧ Like (m.res E) D := by
  obtain ⟨E, g, c, l⟩ := s.extend d.good d.strong
  exact ⟨E, whole g c, l⟩

end Net.K
end OAI.NumberTheory.Langlands.AG
