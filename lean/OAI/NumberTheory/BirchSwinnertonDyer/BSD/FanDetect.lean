module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSlotTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel

/-!
# Single rectangle detection

When operations are determined by their rectangular restrictions, they
can be tested on a **single** sufficiently wide rectangle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory P2 Rect SharedCat P3
attribute [local instance 2000] Preorder.smallCategory

variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  {C : Type*} [Category* C]

namespace P2.Rect
omit [Lattice P] [IsOrderedAddMonoid P]

theorem put_add (i : I) (s t : I → P) (a b : P) :
    put i (s+t) (a+b) = put i s a + put i t b := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem put_add_right (i : I) (s t : I → P) (a : P) :
    put i (s+t) (a+t i) = put i s a + t := by rw [put_add, put_rfl]

end P2.Rect

namespace SharedCat.Sat

variable {F G : Net (I → P) C} {d : I → P}

/-- Restrict to an axis. -/
def onLine (f : Sat F G d) (i : I) (s : I → P) :
    Sat (line F i s) (line G i (s+d)) (d i) :=
  f.reindex₂ _ _ fun _ => (put_add_right ..).ge

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {V W : T ⥤ C} {e : T}

def AgreeAt (f g : Sat V W e) (x : T) : Prop :=
  f.app x _ le_rfl = g.app x _ le_rfl

lemma agreeAt_iff {f g : Sat V W e} {x y : T}
    (l : x+e ≤ y) (r : y ≤ x+e) :
    f.AgreeAt g x ↔ f.app x y l = g.app x y l := by
  constructor
  · intro h
    rw [← f.post le_rfl (homOfLE l), h, g.post]
  · intro h
    rw [AgreeAt, ← f.post l (homOfLE r), h, g.post]

end

variable {f g : Sat F G d}

lemma agreeAt_onLine_iff (i : I) (s : I → P) (a : P) :
    (f.onLine i s).AgreeAt (g.onLine i s) a ↔
      f.AgreeAt g (put i s a) :=
  (agreeAt_iff (put_add_right i s d a).ge (put_add_right ..).le).symm

variable [Mass P ℝ] [Flexible P] [Preadditive C]
  (hF : BoxLaw 0 F) (hG : BoxLaw 0 G)
include hF hG

lemma AgreeAt.put {x : I → P} (h : f.AgreeAt g x)
    (i : I) (a : P) (hx : mass (d i) < mass (x i)) :
    f.AgreeAt g (put i x a) := by
  have h1 : (f.onLine i x).AgreeAt (g.onLine i x) (x i) := by
    rwa [agreeAt_onLine_iff, put_rfl]
  have e : f.onLine i x = g.onLine i x :=
    ext_wire (hF _ _) (hG _ _) hx h1
  rw [← agreeAt_onLine_iff, e]
  rfl

/-- Test a homogeneous operation on any single sufficiently wide box. -/
lemma ext_box [Finite I] {x : I → P} (hx : ∀ i, mass (d i) < mass (x i))
    (h : f.app x _ le_rfl = g.app x _ le_rfl) : f = g := by
  classical
  let := Fintype.ofFinite I
  apply ext'
  intro y
  suffices ∀ s : Finset I, ∀ z, (∀ i ∉ s, z i = x i) → f.AgreeAt g z from
    this Finset.univ y (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    have : z = x := funext fun i => hz i (by simp)
    subst z
    exact h
  | @insert i s hi ih =>
    intro z hz
    have h0 := ih (put i z (x i)) (by
      intro j hj
      by_cases h : j = i
      · simp [h]
      · simpa [h] using hz j (by simp [h,hj]))
    simpa using h0.put hF hG i (z i) (by simpa using hx i)

end SharedCat.Sat

variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable [Mass P ℝ]

namespace P2.Twist

/-- Single rectangle test. -/
structure Tests (q d : Twist I P S) : Prop where
  seam : q.seam = 0
  fee : d.seam = 0
  width (i : I) : mass (d.pole i) < mass (q.pole i)

end P2.Twist

namespace P3

/-- Every rectangular shift is determined at one sufficiently wide rectangle. -/
def SingleTest (F G : Twist I P S ⥤ C) : Prop :=
  ∀ {d q : Twist I P S}, q.Tests d → ∀ {f g : Sat F G d},
    f.app q _ le_rfl = g.app q _ le_rfl → f = g

lemma singleTest_of_rect [Finite I] [Flexible P] [Preadditive C]
    {F G : Twist I P S ⥤ C}
    (hF : BoxLaw 0 (rects ⋙ F))
    (hG : BoxLaw 0 (rects ⋙ G))
    (h : ∀ d, Function.Injective (Sat.rect (F := F) (G := G) (d := d))) :
    SingleTest F G := by
  rintro ⟨d,ds⟩ ⟨q,qs⟩ ⟨sq,sd,l⟩
  change qs = 0 at sq
  change ds = 0 at sd
  subst qs ds
  change ∀ {f g : Sat F G (Twist.rectangle d)},
    f.app (Twist.rectangle q) _ le_rfl = g.app _ _ le_rfl → f = g
  intro f g e
  apply h d
  apply Sat.ext_box hF hG (x := q) l
  rw [Sat.rect_app, Sat.rect_app, ← f.post le_rfl (homOfLE (rects_add_le le_rfl)),
    e, g.post]


namespace SingleTest

variable [Finite I] [LinearOrder I] [Abelian C]
variable {J U D : Type*} [Finite J] [LinearOrder J]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U] [Category* D] [Abelian D]
variable {F G : C ⥤ D} {τ σ : TMap (Twist I P S) U}
  {X X' : Sh I (Twist I P S) C} {Y Y' : Sh J U D}
  {d q : Twist I P S} {e : U}

set_option backward.isDefEq.respectTransparency false in
lemma compare (test : SingleTest (Γ X ⋙ F) (Γ X' ⋙ G))
    (hq : q.Tests d)
    (R : Txn F τ X Y) (R' : Txn G σ X' Y')
    (f : Sat (Γ X ⋙ F) (Γ X' ⋙ G) d)
    (g : Sat Y Y' e)
    (fee : Txn.Fee τ σ d e)
    (hq' : f.app q _ le_rfl ≫ (R'.app (q+d)).hom =
      (R.app q).hom ≫ g.Γ.app (τ q) (σ (q+d)) (fee le_rfl))
    (x y : Twist I P S) (l : x+d ≤ y) :
    f.app x y l ≫ (R'.app y).hom =
      (R.app x).hom ≫ g.Γ.app (τ x) (σ y) (fee l) := by
  let k := g.Γ.reindex₂ τ.functor σ.functor (show ∀ x, τ x + e ≤ σ (x+d) from fun _ => fee le_rfl)
  let r := (k.append R'.iso.inv).prepend R.iso.hom
  have hr : f = r := by
    apply test hq
    change _ = (R.app q).hom ≫ g.Γ.app _ _ _ ≫ (R'.app _).inv
    rw [← Category.assoc, ← hq', Category.assoc, Iso.hom_inv_id,Category.comp_id]
  rw [hr]
  change ((R.app x).hom ≫ g.Γ.app (τ x) (σ y) (fee l) ≫ (R'.app y).inv) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma rel (test : SingleTest (Γ X ⋙ F) (Γ X' ⋙ F))
    (hq : q.Tests d)
    {R : Txn F τ X Y} {R' : Txn F σ X' Y'}
    {f : Sat X X' d}
    {g : Sat Y Y' e}
    (fee : Txn.Fee τ σ d e)
    (hq' : F.map (f.Γ.app q _ le_rfl) ≫ (R'.app (q+d)).hom =
      (R.app q).hom ≫ g.Γ.app (τ q) (σ (q+d)) (fee le_rfl)) :
    R.Rel R' f g :=
  ⟨fee, test.compare hq R R' (f.Γ.map F) g fee hq'⟩

set_option backward.isDefEq.respectTransparency false in
lemma natural (test : SingleTest (Γ X ⋙ F) (Γ X ⋙ G))
    (hq : q.Tests 0)
    (R : Txn F τ X Y) (R' : Txn G σ X Y')
    (a : F ⟶ G) (g : Sat Y Y' e)
    (fee : ∀ x, τ x + e ≤ σ x)
    (hq' : a.app _ ≫ (R'.app q).hom =
      (R.app q).hom ≫ g.Γ.app (τ q) (σ q) (fee q))
    (x : Twist I P S) :
    a.app _ ≫ (R'.app x).hom =
      (R.app x).hom ≫ g.Γ.app (τ x) (σ x) (fee x) := by
  let f := Sat.ofNat (Functor.whiskerLeft (Γ X) a)
  have fx (x : Twist I P S) (h : x + 0 ≤ x) : f.app x x h = a.app _ := by
    simp [f]
  have p : Txn.Fee τ σ 0 e := fun x _ h => (fee x).trans (σ.monotone (by simpa using h))
  suffices f.app x x (add_zero x).le ≫ (R'.app x).hom =
      (R.app x).hom ≫ g.Γ.app (τ x) (σ x) (fee x) by rwa [fx] at this
  refine test.compare hq R R' f g p ?_ _ _ (add_zero x).le
  suffices ∀ y (hy : y = q) (l : q + 0 ≤ y), f.app q y l ≫ (R'.app y).hom =
      (R.app q).hom ≫ g.Γ.app _ _ (p l) from this _ (add_zero q) _
  rintro _ rfl l
  rw [fx]
  exact hq'

end SingleTest
end P3
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
