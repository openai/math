module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre

/-!
# Coupon dictionary: typed and stable conventions

We already assume stable sites. See Venue for presentation of arbitrary
local categories by stable sites.

* `Fmt`, `Mor`: format and arrow.
* `Panel`: coupons per format with maps (multilinear lax symmetric monoidal).
* `Fits`: match with a stable presentation.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Typed
open Filter
open scoped Classical

variable {O I K : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable (S : s → Site O)

@[ext]
structure Fmt where
  val : ∀ i, (S i).R
  obj i : (S i).Obj (val i)
  fin : ∀ᶠ i in cofinite, val i = (S i).e

variable {S}

instance : CoeFun (Fmt S) (fun _ => ∀ i, (S i).R) := ⟨Fmt.val⟩

@[simp] lemma Fmt.idem (X : Fmt S) (i) : X i * X i = X i := (S i).idem (X.obj i)

instance : One (Fmt S) where
  one := ⟨fun i => (S i).e, fun i => (S i).obj_e, Eventually.of_forall fun _ => rfl⟩

instance : Mul (Fmt S) where
  mul X Y :=
    ⟨fun i => (S i).t (X i) (Y i), fun i => (S i).obj_t (X.obj i) (Y.obj i),
      (X.fin.and Y.fin).mono fun i h => by rw [h.1, h.2, (S i).te]⟩

@[simp] lemma Fmt.one_apply (i) : (1 : Fmt S) i = (S i).e := rfl
@[simp] lemma Fmt.mul_apply (X Y : Fmt S) (i) : (X * Y) i = (S i).t (X i) (Y i) := rfl

@[ext]
structure Mor (X Y : Fmt S) where
  val : ∀ i, (S i).R
  l i : Y i * val i = val i
  r i : val i * X i = val i
  fin : ∀ᶠ i in cofinite, val i = (S i).e

namespace Mor

variable {X Y Z W : Fmt S}

instance : CoeFun (Mor X Y) (fun _ => ∀ i, (S i).R) := ⟨Mor.val⟩

def id (X : Fmt S) : Mor X X :=
  ⟨X, X.idem, X.idem, X.fin⟩

def comp (g : Mor Y Z) (f : Mor X Y) : Mor X Z :=
  ⟨fun i => g i * f i,
    fun i => by rw [← mul_assoc, g.l],
    fun i => by rw [mul_assoc, f.r],
    (g.fin.and f.fin).mono fun i h => by rw [h.1, h.2, (S i).idem (S i).obj_e]⟩

def tensor (f : Mor X Y) (g : Mor Z W) : Mor (X * Z) (Y * W) :=
  ⟨fun i => (S i).t (f i) (g i),
    fun i => by rw [Fmt.mul_apply, (S i).tt, f.l, g.l],
    fun i => by rw [Fmt.mul_apply, (S i).tt, f.r, g.r],
    (f.fin.and g.fin).mono fun i h => by rw [h.1, h.2, (S i).te]⟩

@[simp] lemma id_apply (X : Fmt S) (i) : id X i = X i := rfl
@[simp] lemma comp_apply (g : Mor Y Z) (f : Mor X Y) (i) : g.comp f i = g i * f i := rfl
@[simp] lemma tensor_apply (f : Mor X Y) (g : Mor Z W) (i) :
    f.tensor g i = (S i).t (f i) (g i) := rfl

lemma edges {U A : Type} [Mul U] [Mul A] {F G f g : U → A}
    (h : Between F G f g) (x : U) (e : x * x = x) :
    G x * f x = f x ∧ f x * F x = f x := by
  rw [h.fl, h.fr, e]
  exact ⟨rfl, rfl⟩

def left (X : Fmt S) : Mor (1 * X) X :=
  ⟨fun i => (S i).L (X i),
    fun i => (edges (S i).left _ (X.idem i)).1,
    fun i => (edges (S i).left _ (X.idem i)).2,
    X.fin.mono fun i h => by rw [h, (S i).Le]⟩

def right (X : Fmt S) : Mor (X * 1) X :=
  ⟨fun i => (S i).Rho (X i),
    fun i => (edges (S i).right _ (X.idem i)).1,
    fun i => (edges (S i).right _ (X.idem i)).2,
    X.fin.mono fun i h => by rw [h, (S i).Re]⟩

def braid (X Y : Fmt S) : Mor (X * Y) (Y * X) :=
  ⟨fun i => (S i).B (X i) (Y i),
    fun i => (edges (S i).braid (X i, Y i) (by ext <;> simp)).1,
    fun i => (edges (S i).braid (X i, Y i) (by ext <;> simp)).2,
    (X.fin.and Y.fin).mono fun i h => by rw [h.1, h.2, (S i).Be]⟩

def assoc (X Y Z : Fmt S) : Mor (X * Y * Z) (X * (Y * Z)) :=
  ⟨fun i => (S i).A (X i) (Y i) (Z i),
    fun i => (edges (S i).assoc (X i, Y i, Z i) (by ext <;> simp)).1,
    fun i => (edges (S i).assoc (X i, Y i, Z i) (by ext <;> simp)).2,
    (X.fin.and (Y.fin.and Z.fin)).mono fun i h => by rw [h.1, h.2.1, h.2.2, (S i).Ae]⟩

end Mor

variable (K S) in
structure Panel where
  T : Fmt S → Type
  [add (X) : AddCommGroup (T X)]
  [mod (X) : Module K (T X)]
  map {X Y} : Mor X Y → T X →ₗ[K] T Y
  map_id {X} (x) : map (.id X) x = x
  map_comp {X Y Z} (g : Mor Y Z) (f : Mor X Y) (x) :
    map (g.comp f) x = map g (map f x)
  map_add {X Y} (i) (f g h : Mor X Y) (same : ∀ j, j ≠ i → f j = h j ∧ g j = h j)
    (sum : h i = f i + g i) (x) : map h x = map f x + map g x
  map_smul {X Y} (i) (f h : Mor X Y) (a : O) (same : ∀ j, j ≠ i → f j = h j)
    (eq : h i = a • f i) (x) : map h x = algebraMap O K a • map f x
  u : T 1
  t {X Y} : T X →ₗ[K] T Y →ₗ[K] T (X * Y)
  nat {X Y Z W} (f : Mor X Y) (g : Mor Z W) (x y) :
    map (f.tensor g) (t x y) = t (map f x) (map g y)
  left {X} (x) : map (.left X) (t u x) = x
  right {X} (x) : map (.right X) (t x u) = x
  braid {X Y} (x y) : map (.braid X Y) (t x y) = t y x
  assoc {X Y Z} (x y z) : map (.assoc X Y Z) (t (t x y) z) = t x (t y z)

attribute [instance] Panel.add Panel.mod

def Fixed (C : Base O K s) (X : Fmt C.S) (v : C.V) :=
  ∀ i, C.act i (X i) v = v

structure Fits (C : Base O K s) (D : Panel K C.S) where
  ink {X} : D.T X →ₗ[K] C.V
  inj {X} : Function.Injective (ink (X := X))
  image (X v) : Fixed C X v ↔ ∃ x : D.T X, ink x = v
  total (v) : ∃ X, Fixed C X v
  /-- To compute action of a format arrow, can omit all positions where
  its entry equals the source idempotent, in particular all identities. -/
  action {X Y} (f : Mor X Y) (p : Finset s) (h : ∀ i ∉ p, f i = X i) (x) :
    ink (D.map f x) = C.op p f (ink x)
  u : ink D.u = C.u
  t {X Y} (x : D.T X) (y : D.T Y) : ink (D.t x y) = C.t (ink x) (ink y)

end Typed
end OAI.NumberTheory.Langlands.BlochKato.Price
