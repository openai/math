module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Sew
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrandAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Grade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec

/-!
# Field spaces for the monochromatic response

Reflecting proof (ADS G-end). We solve for amplitudes using an algebra of
fields, on domains in either the core or the wall chart, uniformly in
several parameters. Depending on the algebra there may be complicated
regularity conditions (e.g. wire localization on legs). Here we put
together ingredients for the solves, notably Neumann series, so we can
incorporate the regularity conditions throughout.

We develop one of the algebras here: sweeps on legs, based on
the strand theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Unary

open ZoomCalc Filter
open scoped Matrix
open scoped FastAdd

variable [Zoom]

abbrev X := KV 4

/-- Fields over an event variable; `Z` is a set of parameters. -/
abbrev Plant (Z A : Type) := Z → X → A

local macro "∀ᶜ " a:ident ", " t:term : term =>
  `(∀ {$a : Type} [AddCommGroup $a] [Module K $a] [Prices $a] [Arcs $a] [Cart $a], $t)

structure Garden (Z : Type) where
  /-- Domain where we need the fields. -/
  patch : Z → X → Prop
  rate : ℝ
  width {z : Z} {x : X} : patch z x → disc rate x ⊆ {y | patch z y}

  /-- The algebra of fields. -/
  Rich : ∀ᶜ A, Plant Z A → Prop
  hol : ∀ᶜ A, ∀ {f : Plant Z A}, Rich f →
    ∀ {z x}, patch z x → Hol (f z) (disc rate x)
  rich_congr : ∀ᶜ A, ∀ {f g : Plant Z A}, Rich f →
    (∀ {z x}, patch z x → f z x = g z x) → Rich g
  rich_const (a : K) : Rich (fun _ _ => a)
  rich_coord : ∀ᶜ A, ∀ {f : Plant Z A}, Rich f ↔ ∀ i, Rich (fun z x => Cart.coord (f z x) i)
  rich_add {f g : Plant Z K} : Rich f → Rich g → Rich (fun z x => f z x + g z x)
  rich_mul {f g : Plant Z K} : Rich f → Rich g → Rich (fun z x => f z x * g z x)
  rich_dif {f : Plant Z K} : Rich f → ∀ v, Rich (fun z x => difZ (f z) x v)

namespace Garden

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable {Z : Type} (D : Garden Z)

/-- Field regular and at a given price. Main predicate to use for estimates. -/
structure Crop (p : ℝ) (f : Plant Z A) : Prop where
  rich : D.Rich f
  price {z x} : D.patch z x → Price p (f z x)

variable {D} {p q : ℝ} {f f' : Plant Z A} {g : Plant Z B} {z : Z} {x : X}

theorem patch_near (hx : D.patch z x) : ∀ᶠ y in nhdsZ x, D.patch z y :=
  mem_of_superset (disc_mem_nhdsZ D.rate) (D.width hx)

namespace Rich

theorem hol (h : D.Rich f) (hx : D.patch z x) : Hol (f z) (disc D.rate x) :=
  D.hol h hx

theorem holAt (h : D.Rich f) (hx : D.patch z x) : HolAt (f z) x :=
  ⟨_, h.hol hx⟩

theorem congr (h : D.Rich f) (e : ∀ {z x}, D.patch z x → f z x = f' z x) : D.Rich f' :=
  D.rich_congr h e

theorem coord (h : D.Rich f) (i : Cart.Index A) :
    D.Rich (fun z x => Cart.coord (f z x) i) :=
  D.rich_coord.mp h i

theorem of_coord (h : ∀ i, D.Rich (fun z x => Cart.coord (f z x) i)) : D.Rich f :=
  D.rich_coord.mpr h

theorem const (a : A) : D.Rich (fun _ _ => a) := of_coord fun _ => D.rich_const _

theorem pair (h : D.Rich f) (k : D.Rich g) : D.Rich (fun z x => (f z x,g z x)) :=
  of_coord (by rintro (i|i); exact h.coord i; exact k.coord i)

theorem add (h : D.Rich f) (k : D.Rich f') : D.Rich (fun z x => f z x + f' z x) :=
  of_coord fun i => by simp only [map_add]; exact D.rich_add (h.coord i) (k.coord i)

theorem smul {s : Plant Z K} (hs : D.Rich s) (h : D.Rich f) :
    D.Rich (fun z x => s z x • f z x) :=
  of_coord fun i => by simp only [map_smul]; exact D.rich_mul hs (h.coord i)

theorem sum {ι : Type} {s : Finset ι} {u : ι → Plant Z A}
    (hu : ∀ i, D.Rich (u i)) :
    D.Rich (fun z x => ∑ i ∈ s, u i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hu i).add ih

theorem linear_fam (h : D.Rich f) (L : Plant Z (A →ₗ[K] B))
    (hL : ∀ a, D.Rich (fun z x => L z x a)) : D.Rich (fun z x => L z x (f z x)) := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  have : D.Rich (fun z x => ∑ i, Cart.coord (f z x) i • L z x (Cart.unit i)) :=
    sum (fun i => (h.coord i).smul (hL _))
  simpa only [← map_smul, ← map_sum, Cart.sum_coord] using this

theorem linear (h : D.Rich f) (L : A →ₗ[K] B) : D.Rich (fun z x => L (f z x)) :=
  h.linear_fam (fun _ _ => L) fun _ => const _

theorem bilinear (h : D.Rich f) (k : D.Rich g) (L : A →ₗ[K] B →ₗ[K] C) :
    D.Rich (fun z x => L (f z x) (g z x)) :=
  k.linear_fam (fun z x => L (f z x)) fun b => h.linear (L.flip b)

theorem neg (h : D.Rich f) : D.Rich (fun z x => -f z x) := h.linear (-LinearMap.id)

theorem sub (h : D.Rich f) (k : D.Rich f') : D.Rich (fun z x => f z x - f' z x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem dif [ArcTheory] (h : D.Rich f) (v : X) : D.Rich (fun z x => difZ (f z) x v) :=
  of_coord fun i =>
    (D.rich_dif (h.coord i) v).congr fun hx =>
      (h.holAt hx).difZ_linear ((LinearMap.proj i).comp Cart.coord.toLinearMap) v

end Rich

namespace Crop

theorem hol (h : D.Crop p f) (hx : D.patch z x) : Hol (f z) (disc D.rate x) :=
  h.rich.hol hx

theorem holAt (h : D.Crop p f) (hx : D.patch z x) : HolAt (f z) x :=
  h.rich.holAt hx

theorem congr (h : D.Crop p f) (e : ∀ {z x}, D.patch z x → f z x = f' z x) : D.Crop p f' :=
  ⟨h.rich.congr e, fun hx => e hx ▸ h.price hx⟩

theorem mono (h : D.Crop p f) (le : q ≤ p) : D.Crop q f :=
  ⟨h.rich, fun hx => (h.price hx).mono le⟩

theorem const {a : A} (ha : Price p a) : D.Crop p (fun _ _ => a) :=
  ⟨.const a, fun _ => ha⟩

theorem zero : D.Crop p (fun _ _ => (0:A)) := .const .zero

theorem pair (h : D.Crop p f) (k : D.Crop p g) : D.Crop p (fun z x => (f z x,g z x)) :=
  ⟨h.rich.pair k.rich, fun hx => .pair (h.price hx) (k.price hx)⟩

theorem linear (h : D.Crop p f) (L : A →ₗ[K] B) (hp : ∀ a, Price p a → Price q (L a)) :
    D.Crop q (fun z x => L (f z x)) :=
  ⟨h.rich.linear L, fun hx => hp _ (h.price hx)⟩

theorem bilinear {r : ℝ} (h : D.Crop p f) (k : D.Crop q g) (L : A →ₗ[K] B →ₗ[K] C)
    (hp : ∀ a b, Price p a → Price q b → Price r (L a b)) :
    D.Crop r (fun z x => L (f z x) (g z x)) :=
  ⟨h.rich.bilinear k.rich L, fun hx => hp _ _ (h.price hx) (k.price hx)⟩

theorem neg (h : D.Crop p f) : D.Crop p (fun z x => -f z x) :=
  ⟨h.rich.neg, fun hx => .neg (h.price hx)⟩

theorem add (h : D.Crop p f) (k : D.Crop p f') : D.Crop p (fun z x => f z x + f' z x) :=
  ⟨h.rich.add k.rich, fun hx => .add (h.price hx) (k.price hx)⟩

theorem sub (h : D.Crop p f) (k : D.Crop p f') : D.Crop p (fun z x => f z x - f' z x) :=
  ⟨h.rich.sub k.rich, fun hx => .sub (h.price hx) (k.price hx)⟩

theorem smul {s : Plant Z K} (hs : D.Crop p s) (h : D.Crop q f) :
    D.Crop (p+q) (fun z x => s z x • f z x) :=
  ⟨hs.rich.smul h.rich, fun hx => .smul (hs.price hx) (h.price hx)⟩

theorem dif [ArcTheory] (h : D.Crop p f) {v : X} (hv : Price q v) :
    D.Crop (p+q-D.rate) (fun z x => difZ (f z) x v) :=
  ⟨h.rich.dif v, fun hx => (h.hol hx).price_difZ_disc
    (fun _ hy => h.price (D.width hx hy)) mem_disc_self hv⟩

theorem coord (h : D.Crop p f) (i : Cart.Index A) :
    D.Crop p (fun z x => Cart.coord (f z x) i) :=
  ⟨h.rich.coord i, fun hx => Cart.price_coord.mpr (h.price hx) i⟩

theorem of_coord (h : ∀ i, D.Crop p (fun z x => Cart.coord (f z x) i)) :
    D.Crop p f :=
  ⟨Rich.of_coord (fun i => (h i).rich),
    fun hx => Cart.price_coord.mp (fun i => (h i).price hx)⟩

end Crop

/-! ## Restriction -/

/-- A smaller domain at the same width. -/
structure Plot (D : Garden Z) where
  patch : Z → X → Prop
  incl {z : Z} {x : X} : patch z x → D.patch z x
  width {z : Z} {x : X} : patch z x → disc D.rate x ⊆ {y | patch z y}

namespace Plot

variable (S : Plot D)

theorem near (hx : S.patch z x) : ∀ᶠ y in nhdsZ x, S.patch z y :=
  mem_of_superset (disc_mem_nhdsZ D.rate) (S.width hx)

def extendsRich (f : Plant Z A) : Prop :=
  ∃ g, D.Rich g ∧ ∀ {z x}, S.patch z x → f z x = g z x

/-- Restrict to a plot, requiring only that rich fields have some
rich extension (the price estimates are not part of this condition). -/
def garden : Garden Z where
  patch := S.patch
  rate := D.rate
  width := S.width
  Rich := @fun T a b c d e => @extendsRich _ T a b c d e _ _ S
  hol h _ _ hx := by
    obtain ⟨g,hg,e⟩ := h
    exact (hg.hol (S.incl hx)).congr fun _ hy => (e (S.width hx hy)).symm
  rich_congr h i :=
    let ⟨g,hg,e⟩ := h
    ⟨g, hg, fun hx => (i hx).symm.trans (e hx)⟩
  rich_const a := ⟨_, .const a, fun _ => rfl⟩
  rich_add h k :=
    let ⟨_,hg,e⟩ := h
    let ⟨_,hg',e'⟩ := k
    ⟨_, D.rich_add hg hg', fun hx => congrArg₂ _ (e hx) (e' hx)⟩
  rich_mul h k :=
    let ⟨_,hg,e⟩ := h
    let ⟨_,hg',e'⟩ := k
    ⟨_, D.rich_mul hg hg', fun hx => congrArg₂ _ (e hx) (e' hx)⟩
  rich_coord := by
    intros
    constructor
    · rintro ⟨_,hg,e⟩ i; exact ⟨_, hg.coord i, fun hx => by dsimp only; rw [e hx]⟩
    intro h
    choose g hg e using h
    refine ⟨fun z x => Cart.coord.symm (fun i => g i z x), Rich.of_coord (fun i => ?_), fun hx => ?_⟩
    · simpa only [LinearEquiv.apply_symm_apply] using hg i
    · dsimp only; rw [← funext (fun i => e i hx), LinearEquiv.symm_apply_apply]
  rich_dif h v :=
    let ⟨_,hg,e⟩ := h
    ⟨_, D.rich_dif hg v, fun hx => difZ_congr ((S.near hx).mono fun _ hy => e hy) v⟩

end Plot

theorem Rich.plot (h : D.Rich f) (S : D.Plot) : S.garden.Rich f :=
  ⟨f, h, fun _ => rfl⟩

theorem Crop.plot (h : D.Crop p f) (S : D.Plot) : S.garden.Crop p f :=
  ⟨h.rich.plot S, fun hx => h.price (S.incl hx)⟩

/-! ## Neumann series -/

/-- Support restriction (zero on this open set). -/
structure Weed (D : Garden Z) where
  has : Z → X → Prop
  near {z : Z} {x : X} : D.patch z x → has z x → ∀ᶠ y in nhdsZ x, has z y

def noWeed (D : Garden Z) : D.Weed := ⟨fun _ _ => False, fun _ h => h.elim⟩

/-- With price and support. -/
structure Seed (W : D.Weed) (p : ℝ) (f : Plant Z A) : Prop extends D.Crop p f where
  off {z : Z} {x : X} (hx : D.patch z x) (ho : W.has z x) : f z x = 0

variable {W : D.Weed}

theorem Seed.off_near (h : Seed W p f) (hx : D.patch z x) (ho : W.has z x) :
    f z =ᶠ[nhdsZ x] 0 :=
  ((patch_near hx).and (W.near hx ho)).mono fun _ hy => h.off hy.1 hy.2

theorem Seed.mono (h : Seed W p f) (le : q ≤ p) : Seed W q f :=
  ⟨h.toCrop.mono le, h.off⟩

theorem Seed.zero : Seed W p (0 : Plant Z A) := ⟨.zero, fun _ _ => rfl⟩

theorem Seed.sub (h : Seed W p f) (k : Seed W p f') : Seed W p (f - f') :=
  ⟨h.toCrop.sub k.toCrop, fun hx ho =>
    sub_eq_zero.mpr ((h.off hx ho).trans (k.off hx ho).symm)⟩

def Weed.grade (W : D.Weed) : Grade (Plant Z A) where
  fits := Seed W
  zero := .zero
  sub := Seed.sub
  mono := Seed.mono

theorem Seed.congr (h : Seed W p f)
    (e : ∀ {z x}, D.patch z x → f z x = f' z x) :
    Seed W p f' :=
  ⟨h.toCrop.congr e, fun hx ho => (e hx).symm.trans (h.off hx ho)⟩

theorem eq_of_seed (h : ∀ p, Seed W p (f - f')) (hx : D.patch z x) : f z x = f' z x :=
  eq_of_price fun p => (h p).price hx

/-- Closed for the topology of uniform approximation. -/
def Complete (D : Garden Z) : Prop :=
  ∀ᶜ A, ∀ {f : Plant Z A}, (∀ p, ∃ g, D.Rich g ∧
    ∀ {z x}, D.patch z x → Price p (f z x - g z x)) → D.Rich f

theorem Complete.grade (full : D.Complete) : (W.grade (A:=A)).Complete := by
  apply Grade.complete_fields {zx : Z × X | D.patch zx.1 zx.2} Function.uncurry
  · intros; rfl
  · exact fun g => ⟨Function.curry g, rfl⟩
  · exact fun p f (h : Seed _ _ _) zx hx => h.price hx

  intro p f h
  have approx (q : ℝ) : ∃ g, Seed W p g ∧
      ∀ {z x}, D.patch z x → Price q (f z x - g z x) := by
    obtain ⟨g,hg,e⟩ := h q
    exact ⟨g,hg,fun hx => .sub_symm (e (_,_) hx)⟩
  refine ⟨⟨full ?_, ?_⟩, ?_⟩
  · intro q; obtain ⟨g,hg,e⟩ := approx q; exact ⟨g,hg.rich,e⟩
  · intro z x hx; obtain ⟨g,hg,e⟩ := approx p
    simpa only [sub_add_cancel] using (e hx).add (hg.price hx)
  · intro z x hx ho
    apply eq_of_price
    intro q; obtain ⟨g,hg,e⟩ := approx q
    rw [← hg.off hx ho]; exact e hx

/-- An additive operator gaining in the supported grade. -/
structure Gains (W : D.Weed) (gap : ℝ) (F : Plant Z A → Plant Z A) : Prop where
  hits {p : ℝ} {f : Plant Z A} (hf : Seed W p f) : Seed W (p+gap) (F f)
  sub {p : ℝ} {f g : Plant Z A} (hf : Seed W p f) (hg : Seed W p g)
    {z : Z} {x : X} (hx : D.patch z x) : F (f - g) z x = F f z x - F g z x

namespace Gains

variable {gap : ℝ} {F : Plant Z A → Plant Z A}

theorem pulls (h : Gains W gap F) (b : Plant Z A) :
    Pulls W.grade (fun g => b + F g) p gap := by
  intro q _ f g hf hg e
  rw [add_sub_add_left_eq_sub]
  exact (h.hits e).congr fun hx => h.sub hf hg hx

/-- The Neumann equation. -/
theorem solve (h : Gains W gap F) (pos : 0 < gap)
    (full : D.Complete) {b : Plant Z A} (hb : Seed W p b) :
    ∃ f, Seed W p f ∧
      ∀ {z x}, D.patch z x → f z x = b z x + F f z x := by
  have h₀ : Seed W p (F 0) := (h.hits (.zero (p:=p))).mono
    (le_add_of_nonneg_right pos.le)
  obtain ⟨f,hf,e⟩ := (h.pulls b).fix pos full.grade (W.grade.add hb h₀)
  exact ⟨f,hf,fun hx => eq_of_seed e hx⟩

/-- A homogeneous solution vanishes. -/
theorem null (h : Gains W gap F) (pos : 0 < gap) (hf : Seed W p f)
    (e : ∀ {z x}, D.patch z x → f z x = F f z x)
    (hx : D.patch z x) :
    f z x = 0 := by
  have hu (n : ℕ) : Seed W (p + n * gap) f := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (h.hits ih).congr fun hx => (e hx).symm
  apply eq_of_price
  intro q
  obtain ⟨n, hn⟩ := Archimedean.arch (q-p) pos
  rw [nsmul_eq_mul, sub_le_iff_le_add'] at hn
  rw [sub_zero]; exact ((hu n).mono hn).price hx

end Gains

/-! ## More closure properties -/

namespace Crop

theorem fst {u : Plant Z (A × B)} (hu : D.Crop p u) : D.Crop p (fun z x => (u z x).1) :=
  hu.linear (LinearMap.fst K A B) fun _ ha => ha.1

theorem snd {u : Plant Z (A × B)} (hu : D.Crop p u) : D.Crop p (fun z x => (u z x).2) :=
  hu.linear (LinearMap.snd K A B) fun _ ha => ha.2

theorem sum {ι : Type} {s : Finset ι} {u : ι → Plant Z A}
    (hu : ∀ i, D.Crop p (u i)) :
    D.Crop p (fun z x => ∑ i ∈ s, u i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hu i).add ih

theorem total {ι : Type} [Fintype ι] {u : ι → Plant Z A}
    (hu : ∀ i, D.Crop p (u i)) :
    D.Crop p (fun z x => ∑ i, u i z x) := sum hu

variable {l m n : Type}

section
variable [Finite m] [Finite n]

theorem node {u : Plant Z (n → A)} (hu : D.Crop p u) (i : n) :
    D.Crop p (fun z x => u z x i) :=
  hu.linear (LinearMap.proj i) fun _ ha => ha i

theorem pi {u : Plant Z (n → A)} (hu : ∀ i, D.Crop p (fun z x => u z x i)) :
    D.Crop p u := of_coord fun i => (hu i.1).coord i.2

variable {M : Plant Z (Matrix m n A)}

theorem row (h : D.Crop p M) (i) : D.Crop p (fun z x => M z x i) :=
  node (show D.Crop p (fun z x i => M z x i) from h) i

theorem at₂ (h : D.Crop p M) (i j) : D.Crop p (fun z x => M z x i j) :=
  (h.row i).node j

theorem matrix (h : ∀ i j, D.Crop p (fun z x => M z x i j)) : D.Crop p M :=
  show D.Crop p (fun z x i => M z x i) from pi fun i => pi (h i)

theorem transpose (h : D.Crop p M) : D.Crop p (fun z x => (M z x)ᵀ) :=
  matrix fun i j => h.at₂ j i

end

section

variable {R : Type} [Ring R] [Algebra K R] [Prices R] [Arcs R] [Cart R] [PriceMul R]

theorem mul {a b : Plant Z R} (ha : D.Crop p a) (hb : D.Crop q b) :
    D.Crop (p+q) (fun z x => a z x * b z x) :=
  ha.bilinear hb (LinearMap.mul K R) fun _ _ ha hb => ha.mul hb

theorem dot [Fintype n] {a b : Plant Z (n → R)} (ha : D.Crop p a) (hb : D.Crop q b) :
    D.Crop (p+q) (fun z x => a z x ⬝ᵥ b z x) :=
  total fun i => (ha.node i).mul (hb.node i)

theorem mulVec [Finite m] [Fintype n] {a : Plant Z (Matrix m n R)} {b : Plant Z (n → R)}
    (ha : D.Crop p a) (hb : D.Crop q b) :
    D.Crop (p+q) (fun z x => a z x *ᵥ b z x) :=
  pi fun i => (ha.row i).dot hb

theorem vecMul [Fintype m] [Finite n] {a : Plant Z (m → R)} {b : Plant Z (Matrix m n R)}
    (ha : D.Crop p a) (hb : D.Crop q b) :
    D.Crop (p+q) (fun z x => a z x ᵥ* b z x) :=
  pi fun i => ha.dot (hb.transpose.row i)

theorem mm [Finite l] [Fintype m] [Finite n] {a : Plant Z (Matrix l m R)} {b : Plant Z (Matrix m n R)}
    (ha : D.Crop p a) (hb : D.Crop q b) :
    D.Crop (p+q) (fun z x => a z x * b z x) :=
  matrix fun i j => (ha.row i).dot (hb.transpose.row j)

end

section
open scoped ComplexConjugate

theorem ofK {s : Plant Z K} (hs : D.Crop p s) :
    D.Crop p (fun z x => (s z x : KC)) :=
  hs.linear (Algebra.linearMap K KC) fun _ hs => hs.ofK

variable {a : Plant Z KC}

theorem re (h : D.Crop p a) : D.Crop p (fun z x => (a z x).re) :=
  h.linear KC.reₗ fun _ ha => ha.re

theorem im (h : D.Crop p a) : D.Crop p (fun z x => (a z x).im) :=
  h.linear KC.imₗ fun _ ha => ha.im

theorem of_re_im (hr : D.Crop p (fun z x => (a z x).re))
    (hi : D.Crop p (fun z x => (a z x).im)) :
    D.Crop p a := of_coord (by rintro (_|_) <;> assumption)

theorem «conj» (h : D.Crop p a) : D.Crop p (fun z x => conj (a z x)) :=
  of_re_im (by simpa using h.re) (by simpa using h.im.neg)

variable [Module KC A] [IsScalarTower K KC A] [PriceSMul KC A]

theorem csmul (h : D.Crop p a) (k : D.Crop q f) :
    D.Crop (p+q) (fun z x => a z x • f z x) :=
  h.bilinear k ((LinearMap.lsmul KC A).restrictScalars₁₂ K K) fun _ _ ha hb => ha.smul hb

end

theorem addm (h : D.Crop p f) (k : D.Crop q f') :
    D.Crop (min p q) (fun z x => f z x + f' z x) :=
  (h.mono (min_le_left _ _)).add (k.mono (min_le_right _ _))

theorem subm (h : D.Crop p f) (k : D.Crop q f') :
    D.Crop (min p q) (fun z x => f z x - f' z x) :=
  (h.mono (min_le_left _ _)).sub (k.mono (min_le_right _ _))

end Crop

/-- Without support conditions. -/
theorem Complete.solve (full : D.Complete) {F : Plant Z A → Plant Z A}
    (hit : ∀ {p} {f : Plant Z A}, D.Crop p f → D.Crop (p+q) (F f))
    (sub : ∀ {p} {f g : Plant Z A}, D.Crop p f → D.Crop p g →
      ∀ {z x}, D.patch z x → F (f-g) z x = F f z x - F g z x)
    (pos : 0 < q) {b} (hb : D.Crop p b) :
    ∃ f, D.Crop p f ∧
      ∀ {z x}, D.patch z x → f z x = b z x + F f z x := by
  have h : Gains D.noWeed q F :=
    ⟨fun hf => ⟨hit hf.toCrop, fun _ h => h.elim⟩, fun hf hg => sub hf.toCrop hg.toCrop⟩
  obtain ⟨f,hf,e⟩ := h.solve pos full ⟨hb, fun _ h => h.elim⟩
  exact ⟨f,hf.toCrop,e⟩

variable {R : Type} [Ring R] [Algebra K R] [Prices R] [Arcs R] [Cart R] [PriceMul R]

/-- Approximate inverse suffices. -/
theorem Complete.inverse (full : D.Complete) {a b : Plant Z R} (one : Price 0 (1:R))
    (hb : D.Crop p b) (e : D.Crop q (fun z x => 1 - a z x * b z x)) (pos : 0 < q) :
    ∃ g, D.Crop p g ∧ ∀ {z x}, D.patch z x → a z x * g z x = 1 := by
  let F (f : Plant Z R) := fun z x => (1 - a z x * b z x) * f z x
  obtain ⟨f,hf,eq⟩ := full.solve (F:=F)
    (fun hf => (e.mul hf).mono (add_comm ..).le)
    (fun _ _ _ _ _ => mul_sub ..) pos (.const one)
  refine ⟨_, (hb.mul hf).mono (add_zero _).ge, fun {z x} hx => ?_⟩
  have t : f z x = 1 + (1 - a z x * b z x) * f z x := eq hx
  rw [sub_mul, one_mul, ← add_sub_assoc, eq_sub_iff_add_eq, add_comm 1, add_right_inj,
    mul_assoc] at t
  exact t

theorem Complete.inv (full : D.Complete) {a b : Plant Z K}
    (hb : D.Crop p b) (e : D.Crop q (fun z x => 1 - a z x * b z x)) (pos : 0 < q) :
    D.Crop p (fun z x => (a z x)⁻¹) :=
  let ⟨_,hg,t⟩ := full.inverse .one hb e pos
  hg.congr fun hx => (inv_eq_of_mul_eq_one_right (t hx)).symm

variable [ArcTheory]

theorem Crop.der (h : D.Crop p f) (i : Fin 4) :
    D.Crop (p-D.rate) (fun z x => difZ (f z) x (Pi.single i 1)) := by
  have hi : Price 0 (Pi.single i 1 : X) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  simpa only [add_zero] using h.dif hi

theorem Crop.along (h : D.Crop p f) {v : Plant Z X} (hv : D.Crop q v) :
    D.Crop (q+(p-D.rate)) (fun z x => difZ (f z) x (v z x)) := by
  refine (Crop.total fun i => (hv.node i).smul (h.der i)).congr fun {z x} hx => ?_
  let L := (h.holAt hx).difZLinear
  change ∑ i, (v z x i) • L (Pi.single i 1) = L (v z x)
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end Garden
end Unary
end

/-!
# Calculus on sweeps

Respecting the leg localization while varying the recipe. We use
the strand theory and its individual cell coordinates.
See `Sew`, as well as the graded version `Stitch`; in garden
notation (parameters bundled) these correspond to `Rich` and
`Crop` for a complete `Garden`, called `row`.
-/

section
namespace Unary

open ZoomCalc Filter
open scoped Matrix
open scoped FastAdd

section Auxiliary
open scoped RealArith

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Holomorphic functions closed under uniform approximation. -/
theorem hol_limit {P : Type} [Arcs P] {S : Set P} {f : P → A}
    (h : ∀ p, ∃ g, Hol g S ∧ ∀ y ∈ S, Price p (f y - g y)) : Hol f S := by
  intro c hc d
  apply arc_of_approx
  intro r hr p
  obtain ⟨g,hg,e⟩ := h p
  exact ⟨_, hg.arc hc d, fun t ht => e _ (d (ht.high hr))⟩

/-- One stencil for the derivative uniformly in parameters. -/
theorem stencil [ArcTheory] (r p a : ℝ) (v : X) :
    ∃ (c : K) (u : X), High r u ∧
      ∀ {f : X → A} {x}, Hol f (disc r x) → (∀ y ∈ disc r x, Price p (f y)) →
        Price a (c • (f (x+u) - f x) - difZ f x v) := by
  obtain ⟨q, hq⟩ := PriceFinite.exists_price v
  obtain ⟨t, h₀, h₁⟩ : ∃ t, r < t + q ∧ a ≤ -t + (p + 2 * (t + q - r)) := by
    obtain ⟨t, ht⟩ := exists_gt (max (r-q) (a-p-2*(q-r)))
    rw [max_lt_iff] at ht
    exact ⟨t, sub_lt_iff_lt_add.mp ht.1, by rarith [ht.2]⟩

  have hu := (Price.mon t).smul hq
  refine ⟨mon (-t), _, hu.high h₀, fun {f x} hf hp => ?_⟩
  have hd : Price (t+q) (x + mon t • v - x) := by simpa only [add_sub_cancel_left]
  have h := hf.price_sub_difZ_disc hp (mem_disc.mpr (hd.high h₀)) hd
  have hfx : HolAt f x := ⟨_, hf⟩
  have eq : difZ f x (mon t • v) = _ := map_smul hfx.difZLinear _ _
  have hh := (Price.mon (-t)).smul h
  rw [add_sub_cancel_left, eq, smul_sub, smul_smul, ← mon_add, neg_add_cancel, mon_zero,
    one_smul] at hh
  exact hh.mono h₁

omit [Zoom] in
/-- Cart coordinates with individually bounded price get a joint bound,
by finiteness. -/
theorem common_bound {ι : Type} [Finite ι] {T : ι → ℝ → Prop}
    (mono : ∀ {i p q}, T i p → q ≤ p → T i q)
    (h : ∀ i, ∃ p, T i p) : ∃ p, ∀ i, T i p := by
  choose g hg using h
  obtain ⟨p, hp⟩ := (Set.finite_range g).bddBelow
  exact ⟨p, fun i => mono (hg i) (hp ⟨_,rfl⟩)⟩

end Auxiliary

end Unary
end

open ZoomCalc Wave Wave.Pr Screen Filter
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

open Unary

/-! ## Sweeping -/

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable {σ k : Bool} {f g : Band A}

namespace Sew

variable [StrandTheory]

theorem congr (h : Sew σ k f)
    (e : ∀ {ξ}, Vol ξ → ∀ {R}, R ∈ Boll → ∀ {θ x}, (θ,x) ∈ rect σ k ξ → f ξ R θ x = g ξ R θ x) :
    Sew σ k g where
  bound :=
    let ⟨p, hp⟩ := h.bound
    ⟨p, fun _ hξ _ hR _ _ hx => e hξ hR hx ▸ hp _ hξ _ hR _ _ hx⟩
  lifts hξ i := (h.lifts hξ i).congr fun _ hz =>
    congrArg (fun a => Cart.coord a i) (e hξ hz.1 hz.2)
  hol hξ _ hR _ _ hx := (h.hol hξ hR hx).congr fun _ hy => e hξ (Recipe.disc_subset hR hy) hx
  strung hR := (h.strung hR).congr fun _ hξ _ _ hx => e hξ hR hx

/-- Turn an ordinary strand into a recipe-independent sweep. -/
theorem of_strung {u : Cell A} (h : Strung σ k u) :
    Sew σ k (fun ξ _ => u ξ) where
  bound :=
    let ⟨p, hp⟩ := h.bound
    ⟨p, fun ξ hξ _ _ => hp ξ hξ⟩
  lifts hξ i := (h.lifts_coord hξ i).comp (.snd .id) fun _ hz => hz.2
  hol _ _ _ _ _ _ := .const _
  strung _ := h

theorem const (a : A) : Sew σ k (fun _ _ _ _ => a) :=
  .of_strung (Strung.const _)

theorem of_recipe {p : ℝ} {B : Type} [AddCommGroup B] [Module ℝ B] [Reps A B] [RepsCart A B]
    {v : Recipe → A} (hv : LiftsOn v Boll)
    (hh : ∀ R ∈ Boll, Hol v (disc 0 R)) (hp : ∀ R ∈ Boll, Price p (v R)) :
    Sew σ k (fun _ R _ _ => v R) where
  bound := ⟨p, fun _ _ _ hR _ _ _ => hp _ hR⟩
  lifts _ i := (hv.coord.apply i).comp (.fst .id) fun _ hz => hz.1
  hol _ _ hR _ _ _ := hh _ hR
  strung _ := .const _

theorem coord (h : Sew σ k f) (i : Cart.Index A) :
    Sew σ k (fun ξ R θ x => Cart.coord (f ξ R θ x) i) where
  bound :=
    let ⟨p, hp⟩ := h.bound
    ⟨p, fun _ hξ _ hR _ _ hx => Cart.price_coord.mpr (hp _ hξ _ hR _ _ hx) i⟩
  lifts hξ _ := h.lifts hξ i
  hol hξ _ hR _ _ hx _ hc d := Cart.arc_iff.mp ((h.hol hξ hR hx).arc hc d) i
  strung hR := (h.strung hR).coord i

theorem of_coord (h : ∀ i, Sew σ k (fun ξ R θ x => Cart.coord (f ξ R θ x) i)) :
    Sew σ k f where
  bound := by
    obtain ⟨p, hp⟩ := common_bound
      (T:=fun i p => Cost σ k p (fun ξ R θ x => Cart.coord (f ξ R θ x) i))
      (fun hi le _ hξ _ hR _ _ hx => (hi _ hξ _ hR _ _ hx).mono le)
      (fun i => (h i).bound)
    exact ⟨p, fun _ hξ _ hR _ _ hx => Cart.price_coord.mp (fun i => hp i _ hξ _ hR _ _ hx)⟩
  lifts hξ i := (h i).lifts hξ ()
  hol hξ _ hR _ _ hx _ hc d := Cart.arc_iff.mpr fun i => ((h i).hol hξ hR hx).arc hc d
  strung hR := .of_coord fun i => (h i).strung hR

section
variable {u v : Band K}

theorem plus (hu : Sew σ k u) (hv : Sew σ k v) :
    Sew σ k (fun ξ R θ x => u ξ R θ x + v ξ R θ x) where
  bound :=
    let ⟨p, hp⟩ := hu.bound
    let ⟨q, hq⟩ := hv.bound
    ⟨min p q, fun _ hξ _ hR _ _ hx =>
      .add ((hp _ hξ _ hR _ _ hx).mono (min_le_left ..))
        ((hq _ hξ _ hR _ _ hx).mono (min_le_right ..))⟩
  lifts hξ _ := (hu.lifts hξ ()).add (hv.lifts hξ ())
  hol hξ _ hR _ _ hx := (hu.hol hξ hR hx).add (hv.hol hξ hR hx)
  strung hR := (hu.strung hR).add (hv.strung hR)

theorem mul (hu : Sew σ k u) (hv : Sew σ k v) :
    Sew σ k (fun ξ R θ x => u ξ R θ x * v ξ R θ x) where
  bound :=
    let ⟨p, hp⟩ := hu.bound
    let ⟨q, hq⟩ := hv.bound
    ⟨p+q, fun _ hξ _ hR _ _ hx => .mul (hp _ hξ _ hR _ _ hx) (hq _ hξ _ hR _ _ hx)⟩
  lifts hξ _ := (hu.lifts hξ ()).mul (hv.lifts hξ ())
  hol hξ _ hR _ _ hx := (hu.hol hξ hR hx).mul (hv.hol hξ hR hx)
  strung hR := (hu.strung hR).mul (hv.strung hR)

end

theorem limit (h : ∀ p, ∃ g : Band A, Sew σ k g ∧ Cost σ k p (f - g)) :
    Sew σ k f where
  bound := by
    obtain ⟨g,hg,e⟩ := h 0
    obtain ⟨p,hp⟩ := hg.bound
    refine ⟨min 0 p, fun ξ hξ R hR θ x hx => ?_⟩
    have : Price (min 0 p) ((f ξ R θ x - g ξ R θ x) + g ξ R θ x) :=
      .add ((e _ hξ _ hR _ _ hx).mono (min_le_left ..))
        ((hp _ hξ _ hR _ _ hx).mono (min_le_right ..))
    rwa [sub_add_cancel] at this
  lifts hξ i := .limit fun p =>
    let ⟨_,hg,e⟩ := h p
    ⟨_,hg.lifts hξ i, fun w hw => .sub_symm <| by
      have hp := Cart.price_coord.mpr (e _ hξ _ hw.1 _ _ hw.2)
      rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, map_sub] at hp
      exact hp i⟩
  hol hξ _ hR _ _ hx := hol_limit fun p =>
    let ⟨_,hg,e⟩ := h p
    ⟨_,hg.hol hξ hR hx, fun _ hy => e _ hξ _ (Recipe.disc_subset hR hy) _ _ hx⟩
  strung hR := .limit fun p =>
    let ⟨_,hg,e⟩ := h p
    ⟨_,hg.strung hR, fun _ hξ => e _ hξ _ hR⟩

variable {ξ : Dial} {R : Recipe} {θ : Phase} {x : X}

omit [Dress] [Beacon] [Lens] [Shade] [StrandTheory] in
private theorem in_ball {y} (hy : y ∈ disc (s 840) x) :
    (θ,y) ∈ kBall (s 840) (θ,x) := by
  rw [kBall_eq_disc, mem_disc, high_prod_iff]
  exact ⟨by simp, hy⟩

theorem enlarge (hξ : Vol ξ) (hx : (θ,x) ∈ rect σ k ξ) {y}
    (hy : y ∈ disc (s 840) x) : (θ,y) ∈ rect σ k ξ :=
  StrandTheory.rect_width hξ hx (in_ball hy)

theorem hol_space (h : Sew σ k f) (hξ : Vol ξ) (hR : R ∈ Boll) (hx : (θ,x) ∈ rect σ k ξ) :
    Hol (f ξ R θ) (disc (s 840) x) :=
  ((h.strung hR).hol hξ hx).comp (.pair (.const θ) .id) (fun _ hy => in_ball hy)

variable [ArcTheory]

theorem deriv {f : Band K} (h : Sew σ k f) (v : X) :
    Sew σ k (fun ξ R θ x => difZ (f ξ R θ) x v) := by
  obtain ⟨p,hp⟩ := h.bound
  have he a : ∃ (c : K) (u : X), High (s 840) u ∧
      ∀ {ξ}, Vol ξ → ∀ {R}, R ∈ Boll → ∀ {θ x}, (θ,x) ∈ rect σ k ξ →
        Price a (c • (f ξ R θ (x+u) - f ξ R θ x) - difZ (f ξ R θ) x v) := by
    obtain ⟨c,u,hu,e⟩ := stencil (A:=K) (s 840) p a v
    exact ⟨c,u,hu,fun hξ _ hR _ _ hx => e (h.hol_space hξ hR hx)
      (fun _ hy => hp _ hξ _ hR _ _ (enlarge hξ hx hy))⟩
  constructor
  · obtain ⟨q,hq⟩ := PriceFinite.exists_price v
    exact ⟨_, fun ξ hξ R hR θ x hx => (h.hol_space hξ hR hx).price_difZ_disc
      (fun _ hy => hp _ hξ _ hR _ _ (enlarge hξ hx hy)) mem_disc_self hq⟩
  · intro ξ hξ i
    change LiftsOn (fun w : Recipe × Phase × X => difZ (f ξ w.1 w.2.1) w.2.2 v) _
    apply LiftsOn.limit
    intro a
    obtain ⟨c,u,hu,e⟩ := he a
    refine ⟨fun w => c • (f ξ w.1 w.2.1 (w.2.2+u) - f ξ w.1 w.2.1 w.2.2),
      .smul (.const c) (.sub ?_ (h.lifts hξ ())), fun _ hw => e hξ hw.1 hw.2⟩
    exact (h.lifts hξ ()).comp
      (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd.fst (.add LiftsOn.id.snd.snd (.const u))))
      (fun w hw => ⟨hw.1, enlarge hξ hw.2 (by
        rw [mem_disc, add_sub_cancel_left]; exact hu)⟩)
  · intro ξ hξ R hR θ x hx
    apply hol_limit; intro a
    obtain ⟨c,u,hu,e⟩ := he a
    have hx' : (θ,x+u) ∈ rect σ k ξ := enlarge hξ hx (by
      rw [mem_disc, add_sub_cancel_left]; exact hu)
    exact ⟨_, .smul (.const c) ((h.hol hξ hR hx').sub (h.hol hξ hR hx)),
      fun _ hy => .sub_symm (e hξ (Recipe.disc_subset hR hy) hx)⟩
  · intro R hR; exact (h.strung hR).dif v

end Sew

namespace Unary

variable [StrandTheory] [ArcTheory]

/-- All the parameters collected. -/
structure Bobbin where
  dial : Dial
  recp : Recipe
  angle : Phase

abbrev wind (f : Band A) : Plant Bobbin A := fun t => f t.dial t.recp t.angle

abbrev unwind (f : Plant Bobbin A) : Band A := fun ξ R θ => f ⟨ξ,R,θ⟩

/-- Algebra of sweeps, one choice of leg (`σ`) and of
event/label coordinates (`k`). -/
def row (σ k : Bool) : Garden Bobbin where
  patch z x := Vol z.dial ∧ z.recp ∈ Boll ∧ (z.angle,x) ∈ rect σ k z.dial
  rate := s 840
  width hx := fun _ hy => ⟨hx.1,hx.2.1,Sew.enlarge hx.1 hx.2.2 hy⟩
  Rich f := Sew σ k (unwind f)
  hol h _ _ hx := h.hol_space hx.1 hx.2.1 hx.2.2
  rich_congr h e := h.congr fun hξ _ hR _ _ hx => e ⟨hξ,hR,hx⟩
  rich_const := Sew.const
  rich_coord := by intros; exact ⟨Sew.coord,Sew.of_coord⟩
  rich_add := Sew.plus
  rich_mul := Sew.mul
  rich_dif := Sew.deriv

theorem row_complete : (row σ k).Complete := by
  intro _ _ _ _ _ _ f h
  exact Sew.limit fun p =>
    let ⟨g,hg,e⟩ := h p
    ⟨unwind g,hg,fun _ hξ _ hR _ _ hx => e ⟨hξ,hR,hx⟩⟩

end Unary

variable [StrandTheory] [ArcTheory]

theorem Sew.wind (h : Sew σ k f) : (row σ k).Rich (Unary.wind f) := h

theorem Stitch.wind {p} (h : Stitch σ k p f) : (row σ k).Crop p (Unary.wind f) :=
  ⟨h.toSew, fun hx => h.cost _ hx.1 _ hx.2.1 _ _ hx.2.2⟩

theorem Unary.stitch {p} {F : Plant Bobbin A} (h : (row σ k).Crop p F) :
    Stitch σ k p (unwind F) :=
  ⟨h.rich, fun ξ hξ R hR θ _ hx => h.price (z:=⟨ξ,R,θ⟩) ⟨hξ,hR,hx⟩⟩

namespace Sew

theorem linear (h : Sew σ k f) (L : A →ₗ[K] B) :
    Sew σ k (fun ξ R θ x => L (f ξ R θ x)) :=
  h.wind.linear L

theorem bilinear {u : Band B} (h : Sew σ k f) (g : Sew σ k u)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Sew σ k (fun ξ R θ x => L (f ξ R θ x) (u ξ R θ x)) :=
  h.wind.bilinear g.wind L

theorem pair {u : Band B} (h : Sew σ k f) (g : Sew σ k u) :
    Sew σ k (fun ξ R θ x => (f ξ R θ x, u ξ R θ x)) :=
  h.wind.pair g.wind

theorem add (h : Sew σ k f) (h' : Sew σ k g) :
    Sew σ k (fun ξ R θ x => f ξ R θ x + g ξ R θ x) :=
  h.wind.add h'.wind

theorem smul {u : Band K} (hs : Sew σ k u) (h : Sew σ k f) :
    Sew σ k (fun ξ R θ x => u ξ R θ x • f ξ R θ x) :=
  hs.wind.smul h.wind

theorem dif (h : Sew σ k f) (v : X) :
    Sew σ k (fun ξ R θ x => difZ (f ξ R θ) x v) :=
  h.wind.dif v

end Sew

namespace Unary

/-- Input independent of recipe. -/
theorem from_cell {p} {f : Cell A} (h : Strung σ k f) (hp : Cell.Due σ k p f) :
    (row σ k).Crop p (fun z x => f z.dial z.angle x) :=
  ⟨Sew.of_strung h, fun hx => hp _ hx.1 _ _ hx.2.2⟩

theorem from_recipe {p : ℝ} {E : Type} [AddCommGroup E] [Module ℝ E] [Reps A E] [RepsCart A E]
    {v : Recipe → A} (hv : LiftsOn v Boll)
    (hh : ∀ R ∈ Boll, Hol v (disc 0 R)) (hp : ∀ R ∈ Boll, Price p (v R)) :
    (row σ k).Crop p (fun z _ => v z.recp) :=
  ⟨Sew.of_recipe hv hh hp, fun hx => hp _ hx.2.1⟩

theorem recipe_crop : (row σ k).Crop 0 (fun z _ => z.recp) :=
  from_recipe .id (fun _ _ => .id) fun _ => Recipe.price

theorem recipe_inv : (row σ k).Crop 0 (fun z _ => z.recp.b⁻¹) := by
  apply from_recipe (v:=fun R => R.b⁻¹)
  · exact LiftsOn.id.fst.fst.inv fun _ hR => hR.1.ne_zero
  · intro R hR
    exact Hol.id.fst.fst.inv fun _ hy => (Recipe.disc_subset hR hy).1
  · intro R hR
    simpa only [neg_zero] using hR.1.inv.price

end Unary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
