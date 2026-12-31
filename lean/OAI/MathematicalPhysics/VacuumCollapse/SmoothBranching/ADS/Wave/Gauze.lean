module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Gauze and wallets

Two pieces of vocabulary for the Robinson-field approach (Wave ledger and surrounding
calculations):

* `Gauze E` is a class for priced spaces with sufficiently many good projections to
  the scalar field. Think arbitrary products of copies of the field. The definitions
  avoid depending on any particular coordinates.
* A `Wallet` on a space carves out a collection of closed balls (of affordable vectors),
  respecting the nonarchimedean structure and refining the prices. E.g., more restrictive
  weights on certain coordinates, or linear conditions on Fourier content.

These support an analytic calculus including the sharp Schwarz principle. All spaces here
are small (`Type`); structural instances like `Module` and `Prices` are separate.

See also `Gauze.equiv` for a way of installing instances on a structure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter

variable [Zoom]

/-- Maps useful for observing priced spaces and their arcs: linear, non-expansive,
carrying arcs to arcs. -/
structure Eye (E F : Type)
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    [AddCommGroup F] [Module K F] [Prices F] [Arcs F] where
  view : E → F
  add (x y) : view (x + y) = view x + view y
  smul (a : K) (x) : view (a • x) = a • view x
  price {p x} : Price p x → Price p (view x)
  arc {f} : Arc f → Arc (fun t => view (f t))

section Spaces

variable {E F G : Type}
variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
variable [AddCommGroup F] [Module K F] [Prices F] [Arcs F]
variable [AddCommGroup G] [Module K G] [Prices G] [Arcs G]
variable {ι : Type} {A : ι → Type}
variable [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
variable [∀ i, Prices (A i)] [∀ i, Arcs (A i)]

instance : CoeFun (Eye E F) (fun _ => E → F) := ⟨Eye.view⟩

/-- The scalar observations characterize both price and arc; also completeness holds.
Spaces need not be finite dimensional; elements needn't have finite prices. -/
class Gauze (E : Type) [AddCommGroup E] [Module K E] [Prices E] [Arcs E] : Prop where
  group : PriceGroup E
  smul : PriceSMul K E
  complete : PriceComplete E
  price {p x} : (∀ e : Eye E K, Price p (e x)) → Price p x
  arc {f} : (∀ e : Eye E K, Arc (fun t => e (f t))) → Arc f

attribute [instance 2] Gauze.group Gauze.smul Gauze.complete

namespace Eye

variable (e : Eye E F)

def linear : E →ₗ[K] F := ⟨⟨e, e.add⟩, e.smul⟩

theorem zero : e 0 = 0 := map_zero e.linear
theorem sub (x y) : e (x - y) = e x - e y := map_sub e.linear x y
theorem neg (x) : e (-x) = -e x := map_neg e.linear x

theorem sum {I : Type*} (s : Finset I) (f : I → E) :
    e (∑ i ∈ s, f i) = ∑ i ∈ s, e (f i) :=
  map_sum e.linear f s

theorem convs {s : ℕ → E} {x} (h : Convs s x) : Convs (fun n => e (s n)) (e x) :=
  fun p => (h p).mono fun _ g => (e.sub ..) ▸ e.price g

theorem hasDifZ {D : Type} [Add D] [SMul K D] {f : D → E} {x v y}
    (h : HasDifZ f x v y) : HasDifZ (fun z => e (f z)) x v (e y) := by
  intro p
  obtain ⟨r, hr⟩ := h p
  refine ⟨r, fun _ ht hn => ?_⟩
  rw [← e.sub, ← e.smul, ← e.sub]
  exact e.price (hr _ ht hn)

def ident : Eye E E := ⟨id, fun _ _ => rfl, fun _ _ => rfl, id, id⟩

def comp (f : Eye F G) (g : Eye E F) : Eye E G where
  view x := f (g x)
  add _ _ := by rw [g.add, f.add]
  smul _ _ := by rw [g.smul, f.smul]
  price h := f.price (g.price h)
  arc h := f.arc (g.arc h)

def fst : Eye (E × F) E :=
  ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl, Price.fst, Arc.fst⟩

def snd : Eye (E × F) F :=
  ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl, Price.snd, Arc.snd⟩

def eval (i) : Eye (∀ j, A j) (A i) :=
  ⟨fun x => x i, fun _ _ => rfl, fun _ _ => rfl, fun h => h i, fun h => h i⟩

def coord [Cart E] (i : Cart.Index E) : Eye E K where
  view x := Cart.coord x i
  add _ _ := by rw [map_add]; rfl
  smul _ _ := by rw [map_smul]; rfl
  price h := Cart.price_iff.mp h i
  arc h := Cart.arc_iff.mp h i

end Eye

namespace Gauze

instance (priority := 5) [Cart E] : Gauze E where
  group := inferInstance
  smul := inferInstance
  complete := inferInstance
  price h := Cart.price_iff.mpr fun i => h (Eye.coord i)
  arc h := Cart.arc_iff.mpr fun i => h (Eye.coord i)

instance [Gauze E] [Gauze F] : Gauze (E × F) where
  group := inferInstance
  smul := inferInstance
  complete := inferInstance
  price h := ⟨price fun e => h (e.comp .fst), price fun e => h (e.comp .snd)⟩
  arc h := ⟨arc fun e => h (e.comp .fst), arc fun e => h (e.comp .snd)⟩

instance [∀ i, Gauze (A i)] : Gauze (∀ i, A i) where
  group := inferInstance
  smul := inferInstance
  complete := inferInstance
  price h i := price fun e => h (e.comp (.eval i))
  arc h i := arc fun e => h (e.comp (.eval i))

theorem ext [Gauze E] {x y} (h : ∀ e : Eye E K, e x = e y) : x = y :=
  eq_of_price fun _ => price fun e => by rw [e.sub, h, sub_self]; exact .zero

/-- Transfer through an eye made from an isometric embedding with closed range. -/
theorem of_closed [Gauze F] (e : Eye E F) (hinj : Function.Injective e)
    (hp : ∀ ⦃p x⦄, Price p (e x) → Price p x)
    (ha : ∀ ⦃f⦄, Arc (fun t => e (f t)) → Arc f)
    (hc : ∀ ⦃s : ℕ → E⦄ ⦃y⦄, Convs (fun n => e (s n)) y → y ∈ Set.range e) : Gauze E where
  group := {
    zero := hp (by rw [e.zero]; exact .zero)
    add h g := hp (by rw [e.add]; exact (e.price h).add (e.price g))
    neg h := hp (by rw [e.neg]; exact (e.price h).neg)
    sep h := hinj (by rw [e.zero]; exact zero_of_price fun p => e.price (h p))
  }
  smul := {
    smul h g := hp (by rw [e.smul]; exact h.smul (e.price g))
  }
  complete := {
    complete {s} h := by
      have g : PriceCauchy (fun n => e (s n)) := by
        intro p
        obtain ⟨n, hn⟩ := h p
        exact ⟨n, fun _ i _ j => by rw [← e.sub]; exact e.price (hn _ i _ j)⟩
      obtain ⟨y, hy⟩ := g.complete
      obtain ⟨x, rfl⟩ := hc hy
      exact ⟨x, fun p => (hy p).mono fun _ h => hp (by rw [e.sub]; exact h)⟩
  }
  price h := hp (price fun f => h (f.comp e))
  arc h := ha (arc fun f => h (f.comp e))

end Gauze
end Spaces

/-! ## Transfer -/

namespace Gauze

variable {E F : Type}

/-- Prices by pullback. -/
@[instance_reducible] def prices [Prices F] (e : E → F) : Prices E where
  price p x := Price p (e x)
  mono h := h.mono
  close h := Price.close h

/-- Arcs by pullback. -/
@[instance_reducible] def arcs [Arcs F] (e : E → F) : Arcs E where
  arc f := Arc (fun t => e (f t))
  congr h g := h.congr fun _ ht => congrArg e (g ht)
  const _ := .const _

variable [AddCommGroup F] [Module K F] [Prices F] [Arcs F]

theorem linearEquiv [Gauze F] [AddCommGroup E] [Module K E] (e : E ≃ₗ[K] F) :
    letI := prices e; letI := arcs e; Gauze E :=
  letI := prices e; letI := arcs e
  of_closed ⟨e, map_add e, map_smul e, fun h => h, fun h => h⟩ e.injective
    (fun _ _ h => h) (fun _ h => h) (fun _ _ _ => e.surjective _)

/-- An instance via an equivalence. Example pattern with equivalence `e` (e.g. flattening
a structure to a product):
```
instance : AddCommGroup E := e.addCommGroup
instance : Module K E := e.module K
instance : Prices E := Gauze.prices e
instance : Arcs E := Gauze.arcs e
instance : Gauze E := Gauze.equiv e
```
A big product may need (locally) a larger `synthInstance.maxSize`.
-/
theorem equiv [Gauze F] (e : E ≃ F) :
    letI := e.addCommGroup; letI := e.addEquiv.module K
    letI := prices e; letI := arcs e; Gauze E :=
  letI := e.addCommGroup; letI := e.addEquiv.module K
  let h := linearEquiv (E := E) (e.addEquiv.linearEquiv K)
  h

end Gauze

/-! ## Wallets -/

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E]

/-- Closed balls in a finer pricing, possibly with infinite costs. The closedness of
each ball itself (`limit`) uses the **ambient** pricing throughout. -/
structure IsWallet (W : ℝ → E → Prop) : Prop where
  zero {p} : W p 0
  add {p x y} : W p x → W p y → W p (x + y)
  smul {p q x} {a : K} : Price p a → W q x → W (p + q) (a • x)
  mono {p q x} : W p x → q ≤ p → W q x
  close {p x} : (∀ q, q < p → W q x) → W p x
  bound {p x} : W p x → Price p x
  limit {p s x} : Convs s x → (∀ᶠ n in atTop, W p (s n)) → W p x

/-- A packaged `IsWallet`. -/
structure Wallet (E : Type) [AddCommGroup E] [Module K E] [Prices E] where
  val : ℝ → E → Prop
  law : IsWallet val

instance : CoeFun (Wallet E) (fun _ => ℝ → E → Prop) := ⟨Wallet.val⟩

namespace Wallet

variable {W : Wallet E}
variable {x y : E} {p q : ℝ} {a : K}

namespace val

theorem zero : W p 0 := W.law.zero

theorem add (h : W p x) (g : W p y) : W p (x + y) := W.law.add h g

theorem price (h : W p x) : Price p x := W.law.bound h

theorem mono (h : W p x) (hq : q ≤ p) : W q x := W.law.mono h hq

theorem smul (ha : Price p a) (h : W q x) : W (p + q) (a • x) := W.law.smul ha h

theorem smul0 (ha : Price 0 a) (h : W p x) : W p (a • x) := by
  simpa only [zero_add] using h.smul ha

theorem neg (h : W p x) : W p (-x) := by
  have r : Price 0 (-1 : K) := Price.one.neg
  simpa only [neg_one_smul] using h.smul0 r

theorem sub (h : W p x) (g : W p y) : W p (x - y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sub_symm (h : W p (x - y)) : W p (y - x) := by
  simpa only [neg_sub] using h.neg

theorem sub_trans {z} (h : W p (x - y)) (g : W p (y - z)) : W p (x - z) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem sum {ι : Type*} {s : Finset ι} {f : ι → E} (h : ∀ i ∈ s, W p (f i)) :
    W p (∑ i ∈ s, f i) :=
  Finset.sum_induction f (W p) (fun _ _ => add) zero h

theorem close (h : ∀ q, q < p → W q x) : W p x := W.law.close h

theorem limit {s} (hs : Convs s x) (h : ∀ᶠ n in atTop, W p (s n)) : W p x :=
  W.law.limit hs h

end val

theorem smul_iff (ha : ExactPrice p a) : W (p + q) (a • x) ↔ W q x := by
  refine ⟨fun h => ?_, val.smul ha.price⟩
  simpa only [inv_smul_smul₀ ha.ne_zero, neg_add_cancel_left] using h.smul ha.inv.price

/-- The finite-cost space. -/
def Has (W : Wallet E) (x : E) : Prop := ∃ p, W p x

theorem val.has (h : W p x) : W.Has x := ⟨_, h⟩

theorem Has.zero : W.Has 0 := ⟨0, .zero⟩

theorem Has.add (h : W.Has x) (g : W.Has y) : W.Has (x + y) :=
  let ⟨_, h⟩ := h
  let ⟨_, g⟩ := g
  ((h.mono (min_le_left ..)).add (g.mono (min_le_right ..))).has

theorem Has.smul (h : W.Has x) (a : K) : W.Has (a • x) :=
  let ⟨_, h⟩ := h
  let ⟨_, g⟩ := exists_price a
  (h.smul g).has

theorem Has.neg (h : W.Has x) : W.Has (-x) :=
  let ⟨_, h⟩ := h
  h.neg.has

theorem Has.sub (h : W.Has x) (g : W.Has y) : W.Has (x - y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Has.price (h : W.Has x) : ∃ p, Price p x :=
  let ⟨_, h⟩ := h
  ⟨_, h.price⟩

/-- Wallet ball (closed, even though we may test on the open disk of parameters). -/
def ball (W : Wallet E) (p : ℝ) (x : E) : Set E := {y | W p (y - x)}

theorem mem_ball : y ∈ W.ball p x ↔ W p (y - x) := Iff.rfl

theorem ball_self : x ∈ W.ball p x := by rw [mem_ball, sub_self]; exact .zero

theorem ball_congr (h : y ∈ W.ball p x) : W.ball p y = W.ball p x :=
  have h' := mem_ball.mp h
  Set.ext fun _ => ⟨fun g => val.sub_trans g h', fun g => val.sub_trans g h'.sub_symm⟩

theorem ball_mono (h : p ≤ q) : W.ball q x ⊆ W.ball p x := fun _ g => val.mono g h

/-! ## Inclusion -/

theorem ext {V : Wallet E} (h : ∀ p x, W p x ↔ V p x) : W = V := by
  cases W; cases V
  rw [Wallet.mk.injEq]
  exact funext fun p => funext fun x => propext (h p x)

instance : PartialOrder (Wallet E) where
  le W V := ∀ ⦃p x⦄, W p x → V p x
  le_refl _ _ _ h := h
  le_trans _ _ _ h g _ _ a := g (h a)
  le_antisymm _ _ h g := ext fun _ _ => ⟨fun a => h a, fun a => g a⟩

theorem val.incl {V : Wallet E} (h : W p x) (g : W ≤ V) : V p x := g h

theorem Has.incl {V : Wallet E} (h : W.Has x) (g : W ≤ V) : V.Has x :=
  let ⟨_, h⟩ := h
  (h.incl g).has

theorem ball_subset {V : Wallet E} (h : W ≤ V) : W.ball p x ⊆ V.ball p x := fun _ g => h g

/-! ## Examples -/

variable (E) in
/-- Unrestricted wallet. -/
def cash [PriceGroup E] [PriceSMul K E] : Wallet E where
  val := Price
  law := ⟨.zero, Price.add, Price.smul, Price.mono, Price.close, id, Convs.price⟩

theorem le_cash [PriceGroup E] [PriceSMul K E] : W ≤ cash E := fun _ _ h => h.price

theorem cash_iff [PriceGroup E] [PriceSMul K E] : cash E p x ↔ Price p x := Iff.rfl

def inter (W V : Wallet E) : Wallet E where
  val p x := W p x ∧ V p x
  law := {
    zero := ⟨.zero, .zero⟩
    add h g := ⟨h.1.add g.1, h.2.add g.2⟩
    smul ha h := ⟨h.1.smul ha, h.2.smul ha⟩
    mono h g := ⟨h.1.mono g, h.2.mono g⟩
    close h := ⟨.close fun _ g => (h _ g).1, .close fun _ g => (h _ g).2⟩
    bound h := h.1.price
    limit hs h := ⟨.limit hs (h.mono fun _ => And.left), .limit hs (h.mono fun _ => And.right)⟩
  }

theorem inter_iff {V : Wallet E} : W.inter V p x ↔ W p x ∧ V p x := Iff.rfl

variable {F : Type} [AddCommGroup F] [Module K F] [Prices F]

def prod (W : Wallet E) (V : Wallet F) : Wallet (E × F) where
  val p x := W p x.1 ∧ V p x.2
  law := {
    zero := ⟨.zero, .zero⟩
    add h g := ⟨h.1.add g.1, h.2.add g.2⟩
    smul ha h := ⟨h.1.smul ha, h.2.smul ha⟩
    mono h g := ⟨h.1.mono g, h.2.mono g⟩
    close h := ⟨.close fun _ g => (h _ g).1, .close fun _ g => (h _ g).2⟩
    bound h := ⟨h.1.price, h.2.price⟩
    limit {p s x} hs h := by
      have h₁ : Convs (fun n => (s n).1) x.1 := fun q => (hs q).mono fun _ g => g.1
      have h₂ : Convs (fun n => (s n).2) x.2 := fun q => (hs q).mono fun _ g => g.2
      exact ⟨.limit h₁ (h.mono fun _ => And.left), .limit h₂ (h.mono fun _ => And.right)⟩
  }

theorem prod_iff {V : Wallet F} {z} : W.prod V p z ↔ W p z.1 ∧ V p z.2 := Iff.rfl

variable {ι : Type} {A : ι → Type}
variable [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, Prices (A i)]

def pi (V : ∀ i, Wallet (A i)) : Wallet (∀ i, A i) where
  val p x := ∀ i, V i p (x i)
  law := {
    zero _ := .zero
    add h g i := (h i).add (g i)
    smul ha h i := (h i).smul ha
    mono h g i := (h i).mono g
    close h i := .close fun _ g => h _ g i
    bound h i := (h i).price
    limit {p s x} hs h i := by
      have hi : Convs (fun n => s n i) (x i) := fun q => (hs q).mono fun _ g => g i
      exact .limit hi (h.mono fun _ g => g i)
  }

theorem pi_iff {V : ∀ i, Wallet (A i)} {z} : pi V p z ↔ ∀ i, V i p (z i) := Iff.rfl

end Wallet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
