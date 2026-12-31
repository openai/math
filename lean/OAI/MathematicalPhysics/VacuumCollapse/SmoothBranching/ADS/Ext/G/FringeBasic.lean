module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Profile calculus: rates, families and supports

The simultaneous estimate used for the G high oscillations. Like
`Stored`, it's a combination of price, liftability and an arc test.
Unlike `Stored`:

* Only relevant on a specified **region**.
* No periodicity here.
* More general rates, for conormal losses near the wall.
* **Families**: the fields can have extra arguments such as a
  frequency vector, with smoothness tested by plots; useful for
  variation of parameters and summing over labels.

`Pad` describes a region with plots (a bare-bones diffeology);
`Pad.Path` = plot staying in the region. In particular, from a
`Mesh` — region + neighbourhoods + worst rate — there's the Pad of
arcs staying in a neighbourhood. Pads combine by products.

`Fringe P p f` says that the field `f` lifts on region P, has price
p there and is analytic along paths. `Hem` adds a support restriction.

Typical use with a family `f : I → X → A`:
```
variable (P : Pad I) (M : Mesh X)
-- P specifies smooth dependence on parameters
-- M specifies rates in X (e.g. spacetime)
--       Fringe (P.prod M.pad) p (Function.uncurry f)
-- or    Fringe (P.prod M.pad) p (fun a => f a.1 a.2)
```

`Pad.loose S` can be used for parameters **without** smooth
dependence. (Liftability is still joint!) `Mesh.disc` has isotropic
rate. `Mesh.prod` gives the product pad with the max of the worst
rates. Both for Pad and Mesh there's
* `.cut T`: additionally restrict to T,
* `≤` allowing a reduction in paths (Mesh: smaller hoods) including
  shrinking the region.
`Pad.Map` is for changes of variables. No stability properties of
the region are assumed in general. When taking derivatives on a
Mesh you'll want a `Mesh.Cozy` proof (the neighbourhoods partition,
worst rate adequate).

Here too is the basic arithmetic. With `Hem` the coefficient in a
product need only be controlled on the support set; we need **no**
liftability property of the support set itself, just a stability
property. See "Support and liftability".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set

/-! ## Pads -/

variable [Zoom]

/-- A region with tests for smooth dependence on a parameter in it.
We use this both for coordinates and auxiliary parameters.
Use `Pad.Path` to test curves within the region. -/
structure Pad (A : Type) where
  s : Set A
  plot : (K → A) → Prop
  const (x : A) : plot (fun _ => x)
  congr {g h} : plot g → EqOn g h delta → plot h

variable {A B C X Y I : Type}

namespace Pad

structure Path (P : Pad A) (g : K → A) : Prop where
  plot : P.plot g
  maps : MapsTo g delta P.s

def cut (P : Pad A) (T : Set A) : Pad A :=
  { P with s := P.s ∩ T }

def prod (P : Pad A) (Q : Pad B) : Pad (A × B) where
  s := P.s ×ˢ Q.s
  plot g := P.plot (fun t => (g t).1) ∧ Q.plot (fun t => (g t).2)
  const x := ⟨P.const x.1, Q.const x.2⟩
  congr h e := ⟨P.congr h.1 (fun _ ht => congrArg Prod.fst (e ht)),
    Q.congr h.2 (fun _ ht => congrArg Prod.snd (e ht))⟩

/-- For parameters without regularity. -/
def loose (S : Set A) : Pad A where
  s := S
  plot g := ∀ t ∈ delta, g t = g 0
  const _ _ _ := rfl
  congr h e _ ht := (e ht).symm.trans ((h _ ht).trans (e zero_mem_delta))

def whole [Arcs A] (S : Set A) : Pad A where
  s := S
  plot g := Arc g
  const := Arc.const
  congr := Arc.congr

/-- A path-stable condition. -/
def Still (P : Pad A) (T : Set A) : Prop :=
  ∀ ⦃g⦄, P.Path g → ∀ ⦃t⦄, t ∈ delta → (g t ∈ T ↔ g 0 ∈ T)

instance : LE (Pad A) where
  le P Q := ∀ ⦃g⦄, P.Path g → Q.Path g

instance : Preorder (Pad A) where
  le_refl _ _ := id
  le_trans _ _ _ h k _ p := k (h p)

variable {P P' : Pad A} {Q Q' : Pad B} {g : K → A} {S T : Set A}

theorem Path.zero (h : P.Path g) : g 0 ∈ P.s :=
  h.maps zero_mem_delta

theorem Path.const {x} (hx : x ∈ P.s) : P.Path (fun _ => x) :=
  ⟨P.const x, fun _ _ => hx⟩

theorem Path.congr (h : P.Path g) {g'} (e : EqOn g g' delta) : P.Path g' :=
  ⟨P.congr h.plot e, h.maps.congr e⟩

theorem Path.fst {g} (h : (P.prod Q).Path g) : P.Path (fun t => (g t).1) :=
  ⟨h.plot.1, fun _ ht => (h.maps ht).1⟩

theorem Path.snd {g} (h : (P.prod Q).Path g) : Q.Path (fun t => (g t).2) :=
  ⟨h.plot.2, fun _ ht => (h.maps ht).2⟩

theorem Path.pair {j} (h : P.Path g) (k : Q.Path j) :
    (P.prod Q).Path (fun t => (g t, j t)) :=
  ⟨⟨h.plot, k.plot⟩, h.maps.prodMk k.maps⟩

theorem Path.cut (h : P.Path g) (hT : MapsTo g delta T) : (P.cut T).Path g :=
  ⟨h.plot, h.maps.inter hT⟩

theorem Path.uncut (h : (P.cut T).Path g) : P.Path g :=
  ⟨h.plot, fun _ ht => (h.maps ht).1⟩

theorem Path.mono (h : P.Path g) (h' : P ≤ P') : P'.Path g :=
  h' h

theorem subset (h : P ≤ P') : P.s ⊆ P'.s :=
  fun _ hx => (h (.const hx)).zero

theorem eq {Q : Pad A} (h : P.s = Q.s) (k : ∀ g, P.plot g ↔ Q.plot g) : P = Q := by
  have : P.plot = Q.plot := funext fun g => propext (k g)
  cases P; cases Q
  cases h; cases this; rfl

theorem le_iff : P ≤ P' ↔ ∀ ⦃g⦄, P.Path g → P'.Path g := Iff.rfl

theorem prod_mono (h : P ≤ P') (k : Q ≤ Q') : P.prod Q ≤ P'.prod Q' :=
  fun _ hg => (h hg.fst).pair (k hg.snd)

theorem cut_le : P.cut T ≤ P := fun _ h => h.uncut

theorem le_cut (h : P ≤ P') (k : P.s ⊆ T) : P ≤ P'.cut T :=
  fun _ hg => (h hg).cut fun _ ht => k (hg.maps ht)

theorem cut_mono (h : P ≤ P') (k : S ⊆ T) : P.cut S ≤ P'.cut T :=
  le_cut (le_trans cut_le h) fun _ hx => k hx.2

theorem loose_le (h : T ⊆ P.s) : loose T ≤ P :=
  fun _ hg => (Path.const (h hg.zero)).congr fun _ ht => (hg.plot _ ht).symm

namespace Still

theorem mono (h : P.Still T) (h' : P' ≤ P) : P'.Still T :=
  fun _ hg => h (h' hg)

theorem cut (h : P.Still T) (hg : P.Path g) (h0 : g 0 ∈ T) : (P.cut T).Path g :=
  hg.cut fun _ ht => (h hg ht).mpr h0

theorem univ : P.Still Set.univ := fun _ _ _ _ => Iff.rfl

theorem compl (h : P.Still T) : P.Still Tᶜ :=
  fun _ hg _ ht => not_congr (h hg ht)

theorem inter (h : P.Still S) (k : P.Still T) : P.Still (S ∩ T) :=
  fun _ hg _ ht => and_congr (h hg ht) (k hg ht)

theorem union (h : P.Still S) (k : P.Still T) : P.Still (S ∪ T) :=
  fun _ hg _ ht => or_congr (h hg ht) (k hg ht)

end Still

section

variable {A₀ B₀ C₀ : Type} [Reps A A₀] [Reps B B₀] [Reps C C₀]

/-- Compatible change of variables/parameters. -/
structure Map (P : Pad A) (Q : Pad B) (f : A → B) : Prop where
  lift : LiftsOn f P.s
  path {g : K → A} : P.Path g → Q.Path (fun t => f (g t))

namespace Map

variable {f : A → B} {R : Pad C}

theorem maps (h : Map P Q f) : MapsTo f P.s Q.s :=
  fun _ hx => (h.path (.const hx)).zero

theorem of_le (h : P ≤ P') : Map P P' (fun x => x) :=
  ⟨.id, fun hg => h hg⟩

theorem id : Map P P (fun x => x) :=
  of_le le_rfl

theorem const {b} (hb : b ∈ Q.s) : Map P Q (fun _ => b) :=
  ⟨.const _, fun _ => .const hb⟩

theorem congr (h : Map P Q f) {f'} (e : EqOn f f' P.s) : Map P Q f' :=
  ⟨h.lift.congr e, fun hg => (h.path hg).congr (fun _ ht => e (hg.maps ht))⟩

theorem comp {k} (hf : Map P Q f) (hk : Map R P k) :
    Map R Q (fun x => f (k x)) :=
  ⟨hf.lift.comp hk.lift hk.maps, fun hg => hf.path (hk.path hg)⟩

theorem pair {k} (hf : Map P Q f) (hk : Map P R k) :
    Map P (Q.prod R) (fun x => (f x, k x)) :=
  ⟨hf.lift.pair hk.lift, fun hg => (hf.path hg).pair (hk.path hg)⟩

theorem fst {k} (h : Map P (Q.prod R) k) : Map P Q (fun x => (k x).1) :=
  ⟨h.lift.fst, fun hg => (h.path hg).fst⟩

theorem snd {k} (h : Map P (Q.prod R) k) : Map P R (fun x => (k x).2) :=
  ⟨h.lift.snd, fun hg => (h.path hg).snd⟩

theorem left : Map (P.prod Q) P (fun x => x.1) := id.fst

theorem right : Map (P.prod Q) Q (fun x => x.2) := id.snd

theorem mono_left (h : Map P Q f) (k : P' ≤ P) : Map P' Q f :=
  h.comp (.of_le k)

theorem mono_right (h : Map P Q f) (k : Q ≤ Q') : Map P Q' f :=
  (of_le k).comp h

theorem cut {T : Set B} (h : Map P Q f) (k : MapsTo f P.s T) :
    Map P (Q.cut T) f :=
  ⟨h.lift, fun hg => (h.path hg).cut fun _ ht => k (hg.maps ht)⟩

theorem loose {Q : Pad B} (l : LiftsOn f S) (h : MapsTo f S Q.s) :
    Map (Pad.loose S) Q f :=
  ⟨l, fun hg => (Path.const (h hg.zero)).congr fun _ ht => congrArg f (hg.plot _ ht).symm⟩

end Map

theorem Still.preimage {T : Set B} {f} (k : Q.Still T) (h : Map P Q f) :
    P.Still (f ⁻¹' T) :=
  fun _ hg _ ht => k (h.path hg) ht

end

end Pad

/-! ## Meshes -/

/-- Region with neighbourhoods and one crude minimum width. -/
structure Mesh (X : Type) where
  s : Set X
  hood : X → Set X
  cost : ℝ
  self (x : X) : x ∈ hood x

namespace Mesh

def pad [Arcs X] (M : Mesh X) : Pad X where
  s := M.s
  plot g := Arc g ∧ MapsTo g delta (M.hood (g 0))
  const _ := ⟨.const _, fun _ _ => M.self _⟩
  congr h e := ⟨h.1.congr e, by rw [← e zero_mem_delta]; exact h.2.congr e⟩

/-- Well-formed mesh: hoods partition and always give at least
the crude width. -/
structure Cozy [Prices X] [Sub X] (M : Mesh X) : Prop where
  sub {x} : x ∈ M.s → M.hood x ⊆ M.s
  eq {x y} : x ∈ M.s → y ∈ M.hood x → M.hood y = M.hood x
  disc {x} : x ∈ M.s → disc M.cost x ⊆ M.hood x

def prod (M : Mesh X) (N : Mesh Y) : Mesh (X × Y) where
  s := M.s ×ˢ N.s
  hood x := M.hood x.1 ×ˢ N.hood x.2
  cost := max M.cost N.cost
  self x := ⟨M.self x.1, N.self x.2⟩

def cut (M : Mesh X) (T : Set X) : Mesh X :=
  {M with s := M.s ∩ T}

/-- Stability under moving within a hood, useful when cutting down
the region. -/
def Sat (M : Mesh X) (T : Set X) : Prop :=
  ∀ ⦃x y⦄, x ∈ M.s → y ∈ M.hood x → (y ∈ T ↔ x ∈ T)

/-- A stable switch for a family over a parameter `I` and spacetime
(or other variable with a mesh). -/
structure Lined [Arcs X] (M : Mesh X) (P : Pad I) (T : Set (I × X)) : Prop where
  still : (P.prod M.pad).Still T
  hood {i x y} : i ∈ P.s → x ∈ M.s → y ∈ M.hood x → ((i,y) ∈ T ↔ (i,x) ∈ T)

instance : LE (Mesh X) where
  le M N := M.s ⊆ N.s ∧ ∀ ⦃x⦄, x ∈ M.s → M.hood x ⊆ N.hood x

omit [Zoom] in
instance : Preorder (Mesh X) where
  le_refl _ := ⟨.rfl, fun _ _ => .rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, fun _ hx => (h.2 hx).trans (k.2 (h.1 hx))⟩

variable {M M' : Mesh X} {N N' : Mesh Y} {T : Set X}

section
omit [Zoom]

theorem prod_mono (h : M ≤ M') (k : N ≤ N') : M.prod N ≤ M'.prod N' :=
  ⟨Set.prod_mono h.1 k.1, fun _ hx => Set.prod_mono (h.2 hx.1) (k.2 hx.2)⟩

theorem cut_le : M.cut T ≤ M :=
  ⟨inter_subset_left, fun _ _ => .rfl⟩

variable [Prices X] [Sub X]

theorem Cozy.swap (h : M.Cozy) {x y} (hx : x ∈ M.s) (hy : y ∈ M.hood x) :
    x ∈ M.hood y := by
  rw [h.eq hx hy]; exact M.self x

theorem Cozy.cut (h : M.Cozy) (k : M.Sat T) : (M.cut T).Cozy where
  sub hx _ hy := ⟨h.sub hx.1 hy, (k hx.1 hy).mpr hx.2⟩
  eq hx hy := h.eq hx.1 hy
  disc hx := h.disc hx.1

theorem Cozy.sat (h : M.Cozy)
    (k : ∀ ⦃x⦄, x ∈ M.s → x ∈ T → M.hood x ⊆ T) : M.Sat T :=
  fun _ _ hx hy =>
    ⟨fun y => k (h.sub hx hy) y (h.swap hx hy), fun x => k hx x hy⟩

theorem Cozy.prod [Prices Y] [Sub Y] (h : M.Cozy) (k : N.Cozy) :
    (M.prod N).Cozy where
  sub hx := Set.prod_mono (h.sub hx.1) (k.sub hx.2)
  eq hx hy := congrArg₂ Set.prod (h.eq hx.1 hy.1) (k.eq hx.2 hy.2)
  disc hx _ hy := ⟨h.disc hx.1 ((mem_disc.mp hy).fst.mono (le_max_left ..)),
    k.disc hx.2 ((mem_disc.mp hy).snd.mono (le_max_right ..))⟩

end

section
variable [Arcs X]

theorem pad_mono (h : M ≤ M') : M.pad ≤ M'.pad :=
  fun _ hg => ⟨⟨hg.plot.1, fun _ ht => h.2 hg.zero (hg.plot.2 ht)⟩,
    fun _ ht => h.1 (hg.maps ht)⟩

theorem pad_cut : (M.cut T).pad = M.pad.cut T := rfl

theorem Sat.still (h : M.Sat T) : M.pad.Still T :=
  fun _ hg _ ht => h hg.zero (hg.plot.2 ht)

theorem pad_prod [Arcs Y] : (M.prod N).pad = M.pad.prod N.pad :=
  Pad.eq rfl fun _ => ⟨fun h => ⟨⟨h.1.fst, fun _ ht => (h.2 ht).1⟩,
    ⟨h.1.snd, fun _ ht => (h.2 ht).2⟩⟩,
    fun h => ⟨h.1.1.pair h.2.1, h.1.2.prodMk h.2.2⟩⟩

namespace Lined

variable {P Q : Pad I} {R S : Set (I × X)}

theorem mono (h : M.Lined P R) (m : M' ≤ M) (p : Q ≤ P) : M'.Lined Q R where
  still := h.still.mono (Pad.prod_mono p (pad_mono m))
  hood hi hx hy := h.hood (Pad.subset p hi) (m.1 hx) (m.2 hx hy)

theorem univ : M.Lined P Set.univ where
  still := .univ
  hood _ _ _ := Iff.rfl

theorem compl (h : M.Lined P R) : M.Lined P Rᶜ where
  still := h.still.compl
  hood hi hx hy := not_congr (h.hood hi hx hy)

theorem inter (h : M.Lined P R) (k : M.Lined P S) : M.Lined P (R ∩ S) where
  still := h.still.inter k.still
  hood hi hx hy := and_congr (h.hood hi hx hy) (k.hood hi hx hy)

theorem fst {S : Set I} (h : P.Still S) : M.Lined P (Prod.fst ⁻¹' S) where
  still _ g _ ht := h g.fst ht
  hood _ _ _ := Iff.rfl

theorem snd (h : M.Sat T) : M.Lined P (Prod.snd ⁻¹' T) where
  still _ g _ ht := h.still g.snd ht
  hood _ hx hy := h hx hy

theorem of_sections
    (a : ∀ i ∈ P.s, M.Sat {x | (i,x) ∈ R}) (b : ∀ x ∈ M.s, P.Still {i | (i,x) ∈ R}) :
    M.Lined P R where
  still g hg _ ht :=
    (a _ (hg.maps ht).1 hg.snd.zero (hg.snd.plot.2 ht)).trans
      (b (g 0).2 hg.snd.zero hg.fst ht)
  hood hi hx hy := a _ hi hx hy

end Lined

theorem Cozy.path [Prices X] [Sub X] (h : M.Cozy) {x g}
    (hx : x ∈ M.s) (hg : Arc g) (k : MapsTo g delta (M.hood x)) : M.pad.Path g :=
  ⟨⟨hg, (h.eq hx (k zero_mem_delta)).symm ▸ k⟩, fun _ ht => h.sub hx (k ht)⟩

end

section
omit [Zoom]
variable [AddCommGroup X] [Prices X] [PriceGroup X] {p q : ℝ}

def disc (p : ℝ) (S : Set X) : Mesh X where
  s := S
  hood := ZoomCalc.disc p
  cost := p
  self _ := mem_disc.mpr (by rw [sub_self]; exact .zero)

theorem cozy_disc (h : ∀ x ∈ T, ZoomCalc.disc p x ⊆ T) : (disc p T).Cozy where
  sub hx := h _ hx
  eq _ hy := disc_eq hy
  disc _ := .rfl

theorem cozy_disc_univ : (disc p (univ : Set X)).Cozy :=
  cozy_disc fun _ _ => subset_univ _

theorem disc_mono {S : Set X} (h : p ≤ q) (k : S ⊆ T) : disc q S ≤ disc p T :=
  ⟨k, fun _ _ _ hy => (mem_disc.mp hy).mono h⟩

theorem Cozy.disc_le (h : M.Cozy) : Mesh.disc M.cost M.s ≤ M :=
  ⟨.rfl, fun _ hx => h.disc hx⟩

end

end Mesh

/-! ## Profiles -/

variable {A₀ B₀ C₀ : Type} [Reps A A₀] [Reps B B₀] [Reps C C₀]
  [Prices B] [Arcs B]

/-- Simultaneous price, regularity and lift estimate.
For a family use the product Pad of parameters and coordinates.
Only values on the region matter. -/
structure Fringe (P : Pad A) (p : ℝ) (f : A → B) : Prop where
  lift : LiftsOn f P.s
  price {x} : x ∈ P.s → Price p (f x)
  arc {g} : P.Path g → Arc (fun t => f (g t))

/-- Fringe, additionally supported in T. Often T will be stable
under paths (`Pad.Still`). -/
structure Hem [Zero B] (P : Pad A) (T : Set A) (p : ℝ) (f : A → B) : Prop
    extends Fringe P p f where
  vanish {x} : x ∈ P.s → x ∉ T → f x = 0

variable {P P' : Pad A} {Q : Pad C} {S T : Set A} {p q : ℝ} {f f' : A → B}

namespace Fringe

theorem congr (h : Fringe P p f) (e : EqOn f f' P.s) : Fringe P p f' where
  lift := h.lift.congr e
  price hx := (e hx) ▸ h.price hx
  arc hg := (h.arc hg).congr fun _ ht => e (hg.maps ht)

theorem reprice (h : Fringe P p f) (k : ∀ x ∈ P.s, Price q (f x)) :
    Fringe P q f := ⟨h.lift, k _, h.arc⟩

theorem mono (h : Fringe P p f) (k : q ≤ p) : Fringe P q f :=
  h.reprice fun _ hx => (h.price hx).mono k

theorem const {b : B} (h : Price p b) : Fringe P p (fun _ => b) :=
  ⟨.const _, fun _ => h, fun _ => .const _⟩

theorem comp {g} (h : Fringe P p f) (k : Q.Map P g) : Fringe Q p (fun x => f (g x)) where
  lift := h.lift.comp k.lift k.maps
  price hx := h.price (k.maps hx)
  arc hi := h.arc (k.path hi)

theorem restrict (h : Fringe P p f) (k : P' ≤ P) : Fringe P' p f :=
  h.comp (.of_le k)

theorem cut (h : Fringe P p f) : Fringe (P.cut T) p f :=
  h.restrict Pad.cut_le

theorem left (h : Fringe P p f) :
    Fringe (P.prod Q) p (fun a => f a.1) :=
  h.comp .left

theorem right (h : Fringe P p f) :
    Fringe (Q.prod P) p (fun a => f a.2) :=
  h.comp .right

theorem fixLeft {f : A × C → B} (h : Fringe (P.prod Q) p f) {x} (hx : x ∈ P.s) :
    Fringe Q p (fun y => f (x,y)) :=
  h.comp (.pair (.const hx) .id)

theorem fixRight {f : A × C → B} (h : Fringe (P.prod Q) p f) {y} (hy : y ∈ Q.s) :
    Fringe P p (fun x => f (x,y)) :=
  h.comp (.pair .id (.const hy))

theorem hem_univ [Zero B] (h : Fringe P p f) : Hem P univ p f :=
  ⟨h, fun _ hn => (hn trivial).elim⟩

theorem map (h : Fringe P p f) {V} (k : MapsTo f P.s V) : P.Map (Pad.whole V) f :=
  ⟨h.lift, fun hg => ⟨h.arc hg, fun _ ht => k (hg.maps ht)⟩⟩

theorem map_price (h : Fringe P p f) : P.Map (Pad.whole {x | Price p x}) f :=
  h.map fun _ hx => h.price hx

theorem map_mesh (h : Fringe P p f) {M : Mesh B} (m : MapsTo f P.s M.s)
    (k : ∀ ⦃g⦄, P.Path g → ∀ ⦃t⦄, t ∈ delta → f (g t) ∈ M.hood (f (g 0))) :
    P.Map M.pad f :=
  ⟨h.lift, fun hg => ⟨⟨h.arc hg, fun _ ht => k hg ht⟩, fun _ ht => m (hg.maps ht)⟩⟩

theorem loose (l : LiftsOn f S) (k : ∀ x ∈ S, Price p (f x)) :
    Fringe (Pad.loose S) p f :=
  ⟨l, k _, fun hg => (Arc.const _).congr fun _ ht => congrArg f (hg.plot _ ht).symm⟩

section
variable [Arcs A] {M : Mesh A}

theorem whole (l : LiftsOn f S) (k : ∀ x ∈ S, Price p (f x)) (h : Hol f S) :
    Fringe (Pad.whole S) p f :=
  ⟨l, k _, fun hg => h hg.plot hg.maps⟩

theorem mesh (l : LiftsOn f M.s) (k : ∀ x ∈ M.s, Price p (f x))
    (h : ∀ x ∈ M.s, Hol f (M.hood x)) : Fringe M.pad p f :=
  ⟨l, k _, fun hg => h _ hg.zero hg.plot.1 hg.plot.2⟩

variable [Prices A] [Sub A] {x : A}

theorem hol (h : Fringe M.pad p f) (m : M.Cozy) (hx : x ∈ M.s) :
    Hol f (M.hood x) :=
  fun _ a b => h.arc (m.path hx a b)

theorem hol_disc (h : Fringe M.pad p f) (m : M.Cozy) (hx : x ∈ M.s) :
    Hol f (disc M.cost x) :=
  (h.hol m hx).mono (m.disc hx)

theorem holAt (h : Fringe M.pad p f) (m : M.Cozy) (hx : x ∈ M.s) :
    HolAt f x :=
  ⟨_, h.hol_disc m hx⟩

end

end Fringe

namespace Hem
variable [Zero B]

theorem congr (h : Hem P T p f) (e : EqOn f f' P.s) : Hem P T p f' :=
  ⟨h.toFringe.congr e, fun hx hn => (e hx).symm.trans (h.vanish hx hn)⟩

theorem reprice (h : Hem P T p f) (k : ∀ x ∈ P.s, Price q (f x)) :
    Hem P T q f :=
  ⟨h.toFringe.reprice k, h.vanish⟩

theorem mono (h : Hem P T p f) (k : q ≤ p) : Hem P T q f :=
  ⟨h.toFringe.mono k, h.vanish⟩

theorem enlarge (h : Hem P S p f) (k : S ⊆ T) : Hem P T p f :=
  ⟨h.toFringe, fun hx hn => h.vanish hx fun hs => hn (k hs)⟩

theorem restrict (h : Hem P T p f) (k : P' ≤ P) : Hem P' T p f :=
  ⟨h.toFringe.restrict k, fun hx => h.vanish (Pad.subset k hx)⟩

theorem cut (h : Hem P T p f) : Hem (P.cut S) T p f :=
  h.restrict Pad.cut_le

theorem comp {g} (h : Hem P T p f) (k : Q.Map P g) :
    Hem Q (g ⁻¹' T) p (fun x => f (g x)) :=
  ⟨h.toFringe.comp k, fun hx => h.vanish (k.maps hx)⟩

end Hem

/-! ## Components and linear combinations -/

section Products
variable [Prices C] [Arcs C]
variable {g : A → C} {k : A → B × C}

namespace Fringe

theorem fst (h : Fringe P p k) : Fringe P p (fun a => (k a).1) :=
  ⟨h.lift.fst, fun ha => (h.price ha).fst, fun hs => (h.arc hs).fst⟩

theorem snd (h : Fringe P p k) : Fringe P p (fun a => (k a).2) :=
  ⟨h.lift.snd, fun ha => (h.price ha).snd, fun hs => (h.arc hs).snd⟩

theorem pair (h : Fringe P p f) (j : Fringe P p g) : Fringe P p (fun a => (f a, g a)) :=
  ⟨h.lift.pair j.lift, fun ha => (h.price ha).pair (j.price ha),
    fun hs => (h.arc hs).pair (j.arc hs)⟩

end Fringe

namespace Hem
variable [Zero B] [Zero C]

theorem fst (h : Hem P T p k) : Hem P T p (fun a => (k a).1) :=
  ⟨h.toFringe.fst, fun ha hn => congrArg Prod.fst (h.vanish ha hn)⟩

theorem snd (h : Hem P T p k) : Hem P T p (fun a => (k a).2) :=
  ⟨h.toFringe.snd, fun ha hn => congrArg Prod.snd (h.vanish ha hn)⟩

theorem pair (h : Hem P T p f) (j : Hem P T p g) : Hem P T p (fun a => (f a, g a)) :=
  ⟨h.toFringe.pair j.toFringe, fun ha hn => Prod.ext (h.vanish ha hn) (j.vanish ha hn)⟩

end Hem
end Products

section Arrays
variable {D D₀ : I → Type} [∀ i, Reps (D i) (D₀ i)] [∀ i, Prices (D i)] [∀ i, Arcs (D i)]
  {F : A → ∀ i, D i} {M : A → Matrix X Y B}

namespace Fringe

theorem apply (h : Fringe P p F) (i : I) : Fringe P p (fun a => F a i) :=
  ⟨h.lift.apply i, fun ha => (h.price ha).apply i, fun hs => (h.arc hs).apply i⟩

theorem pi (h : ∀ i, Fringe P p (fun a => F a i)) : Fringe P p F :=
  ⟨.pi (fun i => (h i).lift), fun ha i => (h i).price ha, fun hs i => (h i).arc hs⟩

theorem entry (h : Fringe P p M) (i : X) (j : Y) : Fringe P p (fun a => M a i j) :=
  ⟨h.lift.entry i j, fun ha => (h.price ha).entry i j, fun hs => (h.arc hs).entry i j⟩

theorem matrix (h : ∀ i j, Fringe P p (fun a => M a i j)) : Fringe P p M :=
  ⟨.matrix (fun i j => (h i j).lift), fun ha i j => (h i j).price ha,
    fun hs i j => (h i j).arc hs⟩

end Fringe

namespace Hem
variable [∀ i, Zero (D i)] [Zero B]

theorem apply (h : Hem P T p F) (i : I) : Hem P T p (fun a => F a i) :=
  ⟨h.toFringe.apply i, fun ha hn => congrFun (h.vanish ha hn) i⟩

theorem pi (h : ∀ i, Hem P T p (fun a => F a i)) : Hem P T p F :=
  ⟨.pi (fun i => (h i).toFringe), fun ha hn => funext fun i => (h i).vanish ha hn⟩

theorem entry (h : Hem P T p M) (i : X) (j : Y) : Hem P T p (fun a => M a i j) :=
  ⟨h.toFringe.entry i j, fun ha hn => congrArg (· i j) (h.vanish ha hn)⟩

theorem matrix (h : ∀ i j, Hem P T p (fun a => M a i j)) : Hem P T p M :=
  ⟨.matrix (fun i j => (h i j).toFringe),
    fun ha hn => Matrix.ext fun i j => (h i j).vanish ha hn⟩

end Hem
end Arrays

theorem Fringe.zero [AddCommGroup B] [PriceGroup B] : Fringe P p (fun _ => (0 : B)) :=
  .const .zero

theorem Hem.zero [AddCommGroup B] [PriceGroup B] : Hem P T p (fun _ => (0 : B)) :=
  ⟨.zero, fun _ _ => rfl⟩

section Add
variable [AddCommGroup B] [Module K B] [Cart B] [AddCommGroup B₀] [RepsGroup B B₀]
variable {ι : Type*} {s : Finset ι} {g : A → ι → B}

namespace Fringe

theorem add (h : Fringe P p f) (k : Fringe P p f') : Fringe P p (fun a => f a + f' a) :=
  ⟨h.lift.add k.lift, fun ha => (h.price ha).add (k.price ha),
    fun hs => (h.arc hs).add (k.arc hs)⟩

theorem neg (h : Fringe P p f) : Fringe P p (fun a => -f a) :=
  ⟨h.lift.neg, fun ha => (h.price ha).neg, fun hs => (h.arc hs).neg⟩

theorem sub (h : Fringe P p f) (k : Fringe P p f') : Fringe P p (fun a => f a - f' a) :=
  (h.add k.neg).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem sum (h : ∀ i ∈ s, Fringe P p (fun a => g a i)) :
    Fringe P p (fun a => ∑ i ∈ s, g a i) :=
  ⟨.sum (fun i hi => (h i hi).lift), fun ha => .sum fun i hi => (h i hi).price ha,
    fun hv => .sum fun i hi => (h i hi).arc hv⟩

theorem finsum [Finite ι] (h : ∀ i, Fringe P p (fun a => g a i)) :
    Fringe P p (fun a => ∑ᶠ i, g a i) := by
  let := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

end Fringe

namespace Hem

theorem add (h : Hem P T p f) (k : Hem P T p f') : Hem P T p (fun a => f a + f' a) :=
  ⟨h.toFringe.add k.toFringe, fun ha hn => by rw [h.vanish ha hn, k.vanish ha hn, add_zero]⟩

theorem neg (h : Hem P T p f) : Hem P T p (fun a => -f a) :=
  ⟨h.toFringe.neg, fun ha hn => neg_eq_zero.mpr (h.vanish ha hn)⟩

theorem sub (h : Hem P T p f) (k : Hem P T p f') : Hem P T p (fun a => f a - f' a) :=
  (h.add k.neg).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem sum (h : ∀ i ∈ s, Hem P T p (fun a => g a i)) :
    Hem P T p (fun a => ∑ i ∈ s, g a i) :=
  ⟨.sum (fun i hi => (h i hi).toFringe), fun ha hn =>
    Finset.sum_eq_zero fun i hi => (h i hi).vanish ha hn⟩

theorem finsum [Finite ι] (h : ∀ i, Hem P T p (fun a => g a i)) :
    Hem P T p (fun a => ∑ᶠ i, g a i) := by
  let := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

end Hem
end Add

section Linear
variable [AddCommGroup B] [Module K B] [Cart B] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

theorem Fringe.coord (h : Fringe P p f) :
    Fringe P p (fun a => Cart.coord (f a)) :=
  ⟨h.lift.coord, fun ha => Cart.price_coord.mpr (h.price ha),
    fun hs => Cart.arc_coord.mpr (h.arc hs)⟩

theorem Fringe.of_coord (h : Fringe P p (fun a => Cart.coord (f a))) :
    Fringe P p f :=
  ⟨.of_coord h.lift, fun ha => Cart.price_coord.mp (h.price ha),
    fun hs => Cart.arc_coord.mp (h.arc hs)⟩

variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀]

theorem Fringe.linearMap (h : Fringe P p f) (L : B →ₗ[K] C)
    (k : ∀ ⦃x⦄, Price p x → Price q (L x)) :
    Fringe P q (fun a => L (f a)) :=
  ⟨h.lift.linear L, fun ha => k (h.price ha), fun hs => (h.arc hs).linear L⟩

theorem Hem.linearMap (h : Hem P T p f) (L : B →ₗ[K] C)
    (k : ∀ ⦃x⦄, Price p x → Price q (L x)) :
    Hem P T q (fun a => L (f a)) :=
  ⟨h.toFringe.linearMap L k, fun ha hn => by rw [h.vanish ha hn, map_zero]⟩

variable {D D₀ : Type} [Reps D D₀] [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [AddCommGroup D₀] [Module ℝ D₀] [RepsCart D D₀] {g : A → C}

theorem Fringe.bilinearMap {r : ℝ} (h : Fringe P p f) (k : Fringe P q g)
    (L : B →ₗ[K] C →ₗ[K] D)
    (a : ∀ ⦃x y⦄, Price p x → Price q y → Price r (L x y)) :
    Fringe P r (fun x => L (f x) (g x)) where
  lift := by
    let := Fintype.ofFinite (Cart.Index C)
    have t : LiftsOn (fun x => ∑ i, Cart.coord (g x) i • L (f x) (Cart.unit i)) P.s :=
      LiftsOn.sum fun i _ => (k.coord.lift.apply i).smul (h.lift.linear (L.flip (Cart.unit i)))
    exact t.congr fun x _ => by simp only [← map_smul, ← map_sum, Cart.sum_coord]
  price hx := a (h.price hx) (k.price hx)
  arc hs := (h.arc hs).bilinear (k.arc hs) L

end Linear

section Mul

variable [Ring B] [Module K B] [Cart B] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [IsScalarTower K B B] [SMulCommClass K B B] [PriceMul B]

theorem Fringe.mul (h : Fringe P p f) (k : Fringe P q f') :
    Fringe P (p+q) (fun a => f a * f' a) :=
  h.bilinearMap k (LinearMap.mul K B) fun _ _ hx hy => hx.mul hy

theorem Hem.mul (h : Hem P T p f) (k : Fringe P q f') :
    Hem P T (p+q) (fun a => f a * f' a) :=
  ⟨h.toFringe.mul k, fun ha hn => by rw [h.vanish ha hn, zero_mul]⟩

theorem Fringe.mul_hem (h : Fringe P p f) (k : Hem P T q f') :
    Hem P T (p+q) (fun a => f a * f' a) :=
  ⟨h.mul k.toFringe, fun ha hn => by rw [k.vanish ha hn, mul_zero]⟩

theorem Fringe.pow [PriceOne B] (h : Fringe P p f) (n : ℕ) :
    Fringe P (n * p) (fun a => f a ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact .const .one
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul h

end Mul

section SMul

variable [Ring C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀]
variable [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [Module C B] [IsScalarTower K C B] [SMulCommClass K C B] [PriceSMul C B] {c : A → C}

theorem Fringe.smul (h : Fringe P p c) (k : Fringe P q f) :
    Fringe P (p+q) (fun a => c a • f a) :=
  h.bilinearMap k
    (LinearMap.mk₂ K (· • ·) add_smul smul_assoc smul_add
      (fun _ _ _ => (smul_comm _ _ _).symm))
    (fun _ _ hx hy => hx.smul hy)

theorem Hem.smul (h : Hem P T p c) (k : Fringe P q f) :
    Hem P T (p+q) (fun a => c a • f a) :=
  ⟨h.toFringe.smul k, fun ha hn => by rw [h.vanish ha hn, zero_smul]⟩

theorem Fringe.smul_hem (h : Fringe P p c) (k : Hem P T q f) :
    Hem P T (p+q) (fun a => c a • f a) :=
  ⟨h.smul k.toFringe, fun ha hn => by rw [k.vanish ha hn, smul_zero]⟩

end SMul

/-! ## Support and liftability

In a linear equation preserving support, coefficients only need to
be well behaved **where the solution may live** — importantly we need
not have global lifts of coefficients, nor require that the supporting
condition itself have any liftability property.

The basic argument is about a guarded quantity `f`. It's liftable on
a smaller domain, and on the rest it's zero; furthermore there's
a guard witnessing where the bound is needed. One can take this to
be a globally lifting field `g`, zero outside the smaller domain,
such that `f` is small where `g` is small. To lift `f`, shrink toward
zero by a tiny fixed amount. Then one can glue lifts using detectable
conditions on the guard. Finally pass to a uniform limit.

For example: to treat the product of a coefficient with a field from
the support class, the latter field itself works as a guard. -/

section Guard
variable [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

theorem liftsOn_of_small_cover
    (h : ∀ p, ∃ G H : A → Prop, DetectOn S G ∧ DetectOn S H ∧
      (∀ a ∈ S, G a ∨ H a) ∧ LiftsOn f {a ∈ S | G a} ∧
      ∀ a ∈ S, H a → Price p (f a)) :
    LiftsOn f S := by
  refine LiftsOn.coord_iff.mpr fun i => LiftsOn.limit fun p => ?_
  obtain ⟨G,H,dG,dH,c,l,s⟩ := h (p+1)
  let g a := Cart.coord (f a) i
  let e a := max (-mon p) (min (mon p) (g a))
  refine ⟨fun a => g a - e a, LiftsOn.glue₂ dG dH c ?_ ?_, ?_⟩
  · have lg := l.coord.apply i
    exact lg.sub (.max (.const _) (.min (.const _) lg))
  · refine (LiftsOn.const 0).congr fun a ha => ?_
    have he : High p (g a) :=
      (Cart.price_iff.mp (s _ ha.1 ha.2) i).high (lt_add_one _)
    obtain ⟨h₁,h₂⟩ := abs_lt.mp he.abs_lt_mon
    exact (sub_eq_zero.mpr (by unfold e; rw [min_eq_right h₂.le, max_eq_right h₁.le])).symm
  · intro a _
    change Price p (g a - e a - g a)
    rw [sub_sub_cancel_left]
    exact (Price.of_mon (abs_le.mpr ⟨le_max_left ..,
      max_le (neg_le_self (mon_pos _).le) (min_le_left ..)⟩)).neg

variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀] {g : A → C}

theorem liftsOn_of_guard (l : LiftsOn f (S ∩ T)) (k : LiftsOn g S)
    (z : ∀ a ∈ S, a ∉ T → g a = 0)
    (h : ∀ p, ∃ q, ∀ a ∈ S, Price q (g a) → Price p (f a)) :
    LiftsOn f S := by
  refine liftsOn_of_small_cover fun p => ?_
  obtain ⟨q,hq⟩ := h p
  exact ⟨_, _, .ne k (.const 0), .high k q,
    fun a _ => (eq_or_ne (g a) 0).elim (fun e => .inr (e.symm ▸ High.zero)) .inl,
    l.mono (fun a ha => ⟨ha.1, by_contra fun hn => ha.2 (z a ha.1 hn)⟩),
    fun a ha h => hq a ha h.price⟩

theorem Hem.of_guard
    (l : Fringe (P.cut T) p f) (hs : P.Still T)
    (z : ∀ a ∈ P.s, a ∉ T → f a = 0)
    (k : Hem P T q g)
    (h : ∀ r, ∃ t, ∀ a ∈ (P.cut T).s, Price t (g a) → Price r (f a)) :
    Hem P T p f where
  lift := by
    classical
    refine liftsOn_of_guard l.lift k.lift (fun _ => k.vanish) fun r => ?_
    obtain ⟨t,ht⟩ := h r
    exact ⟨t, fun a ha h => if hn : a ∈ T then ht a ⟨ha,hn⟩ h else
      (z a ha hn).symm ▸ Price.zero⟩
  price {a} ha := by
    by_cases hn : a ∈ T
    · exact l.price ⟨ha,hn⟩
    · exact (z a ha hn).symm ▸ Price.zero
  arc {j} hj := by
    by_cases hn : j 0 ∈ T
    · exact l.arc (hs.cut hj hn)
    · exact (Arc.const 0).congr fun _ ht => (z _ (hj.maps ht) (mt (hs hj ht).mp hn)).symm
  vanish := z _

end Guard

section Restricted

variable [Ring C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀] {c c' : A → C}

section
variable [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [Module C B] [IsScalarTower K C B] [SMulCommClass K C B] [PriceSMul C B]

theorem Hem.smul_cut (h : Hem P T p c) (k : Fringe (P.cut T) q f)
    (hs : P.Still T) :
    Hem P T (p+q) (fun a => c a • f a) := by
  refine .of_guard (h.toFringe.cut.smul k) hs ?_ h (fun r => ⟨r-q, fun _ ha hp => ?_⟩)
  · intro _ ha hn
    rw [h.vanish ha hn, zero_smul]
  · exact sub_add_cancel r q ▸ hp.smul (k.price ha)

theorem Fringe.smul_cut (h : Fringe (P.cut T) p c) (k : Hem P T q f)
    (hs : P.Still T) :
    Hem P T (p+q) (fun a => c a • f a) := by
  refine .of_guard (h.smul k.toFringe.cut) hs ?_ k (fun r => ⟨r-p, fun _ ha hp => ?_⟩)
  · intro _ ha hn
    rw [k.vanish ha hn, smul_zero]
  · exact add_sub_cancel p r ▸ (h.price ha).smul hp

end

variable [IsScalarTower K C C] [SMulCommClass K C C] [PriceMul C]

theorem Hem.mul_cut (h : Hem P T p c) (k : Fringe (P.cut T) q c')
    (hs : P.Still T) :
    Hem P T (p+q) (fun a => c a * c' a) :=
  h.smul_cut k hs

theorem Fringe.mul_cut (h : Fringe (P.cut T) p c) (k : Hem P T q c')
    (hs : P.Still T) :
    Hem P T (p+q) (fun a => c a * c' a) :=
  h.smul_cut k hs

end Restricted

/-! ## Limits and gluing -/

section Approx
variable [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

theorem Fringe.limit
    (h : ∀ q, ∃ g, Fringe P p g ∧ ∀ a ∈ P.s, Price q (g a - f a)) :
    Fringe P p f where
  lift := LiftsOn.limit fun q =>
    let ⟨_, k, t⟩ := h q
    ⟨_, k.lift, t⟩
  price ha :=
    let ⟨_, k, t⟩ := h p
    by simpa only [sub_sub_cancel] using (k.price ha).sub (t _ ha)
  arc hi := arc_of_approx fun _ hr q =>
    let ⟨_, k, t⟩ := h q
    ⟨_, k.arc hi, fun _ ht => (t _ (hi.maps (ht.high hr))).sub_symm⟩

theorem Hem.limit
    (h : ∀ q, ∃ g, Hem P T p g ∧ ∀ a ∈ P.s, Price q (g a - f a)) :
    Hem P T p f where
  toFringe := Fringe.limit fun q =>
    let ⟨_, k, t⟩ := h q
    ⟨_, k.toFringe, t⟩
  vanish ha hn := zero_of_price fun q =>
    let ⟨_, k, t⟩ := h q
    by simpa only [k.vanish ha hn, sub_zero] using (t _ ha).sub_symm

end Approx

theorem Fringe.glue {ι : Type*} [Nonempty ι] [Countable ι] {U : ι → Set A}
    (d : ∀ i, DetectOn P.s (fun x => x ∈ U i))
    (c : ∀ ⦃g⦄, P.Path g → ∃ i, MapsTo g delta (U i))
    (h : ∀ i, Fringe (P.cut (U i)) p f) :
    Fringe P p f where
  lift := LiftsOn.glue _ d (fun _ ha =>
    let ⟨i, hi⟩ := c (.const ha)
    ⟨i, hi zero_mem_delta⟩) fun i => (h i).lift
  price ha :=
    let ⟨i, hi⟩ := c (.const ha)
    (h i).price ⟨ha, hi zero_mem_delta⟩
  arc hg :=
    let ⟨i, hi⟩ := c hg
    (h i).arc (hg.cut hi)

theorem Fringe.glue₂
    (d : DetectOn P.s (fun x => x ∈ S)) (e : DetectOn P.s (fun x => x ∈ T))
    (c : ∀ ⦃g⦄, P.Path g → MapsTo g delta S ∨ MapsTo g delta T)
    (h : Fringe (P.cut S) p f) (k : Fringe (P.cut T) p f) :
    Fringe P p f := by
  refine Fringe.glue (U := fun b : Bool => cond b S T) ?_ ?_ ?_
  · exact fun | .false => e | .true => d
  · exact fun _ hg => (c hg).elim (fun a => ⟨true,a⟩) (fun a => ⟨false,a⟩)
  · exact fun | .false => k | .true => h

/-! ## Complexification -/

section KC

open scoped ComplexConjugate

variable {r s : A → K} {g : A → KC}

namespace Fringe

theorem ofK (h : Fringe P p r) : Fringe P p (fun a => KC.ofK (r a)) :=
  ⟨h.lift.ofK, fun ha => (h.price ha).ofK, fun hs => (h.arc hs).ofK⟩

theorem mkKC (h : Fringe P p r) (k : Fringe P p s) :
    Fringe P p (fun a => KC.mk (r a) (s a)) :=
  ⟨h.lift.mk k.lift, fun ha => (h.price ha).mk (k.price ha),
    fun hs => (h.arc hs).mk (k.arc hs)⟩

theorem re (h : Fringe P p g) : Fringe P p (fun a => (g a).re) :=
  ⟨h.lift.re, fun ha => (h.price ha).re, fun hs => (h.arc hs).re⟩

theorem im (h : Fringe P p g) : Fringe P p (fun a => (g a).im) :=
  ⟨h.lift.im, fun ha => (h.price ha).im, fun hs => (h.arc hs).im⟩

theorem «conj» (h : Fringe P p g) : Fringe P p (fun a => conj (g a)) :=
  (h.re.mkKC h.im.neg).congr fun _ _ => KC.ext (by simp) (by simp)

end Fringe

namespace Hem

theorem ofK (h : Hem P T p r) : Hem P T p (fun a => KC.ofK (r a)) :=
  ⟨h.toFringe.ofK, fun ha hn => by rw [h.vanish ha hn, KC.ofK_zero]⟩

theorem mkKC (h : Hem P T p r) (k : Hem P T p s) :
    Hem P T p (fun a => KC.mk (r a) (s a)) :=
  ⟨h.toFringe.mkKC k.toFringe, fun ha hn => by
    rw [h.vanish ha hn, k.vanish ha hn]
    exact KC.ext (by simp) (by simp)⟩

theorem re (h : Hem P T p g) : Hem P T p (fun a => (g a).re) :=
  ⟨h.toFringe.re, fun ha hn => by simp [h.vanish ha hn]⟩

theorem im (h : Hem P T p g) : Hem P T p (fun a => (g a).im) :=
  ⟨h.toFringe.im, fun ha hn => by simp [h.vanish ha hn]⟩

theorem «conj» (h : Hem P T p g) : Hem P T p (fun a => conj (g a)) :=
  ⟨h.toFringe.conj, fun ha hn => by rw [h.vanish ha hn, map_zero]⟩

end Hem
end KC

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
