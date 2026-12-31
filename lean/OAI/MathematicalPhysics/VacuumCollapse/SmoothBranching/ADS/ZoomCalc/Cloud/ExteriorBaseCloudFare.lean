module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseRGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Calculating to first order at a specified precision

Suppose two geometric formulas differ in their parameters, and we
wish to compare their values *and first derivatives*. Here is a
way to do it when the parameters are at most polynomial in some
large quantity `1/p`, the error is polynomial times some very small
quantity `ε`, and we want to see that this scale of error persists.
We use a ring specifying the bounds, and an ideal specifying the
errors. All in a cloud; `p` needn't be infinitesimal within each
drop for instance.

* `Fare`, `Fare.Good`, `Fare.Small`, `Fare.Pair`
* `Fare.Bill`: for maps, including comparison of first derivatives
* closure under elementary arithmetic
* `Fare.poly`: polynomial bounds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped RGrow
open Cart

variable [Overcast]

/-- Convex subgroup specified by a downward closed subset on orders of growth. -/
structure FareCut where
  raw : HK → Prop
  zero' : raw 0
  down {x y : HK} : x ≲ᶜ y → raw y → raw x

/-- Convex subring and ideal. -/
structure Fare where
  ring : FareCut
  ideal : FareCut
  one' : ring.raw 1
  proper : ¬ ideal.raw 1
  mul {x y : HK} : ring.raw x → ring.raw y → ring.raw (x*y)
  absorb {x y : HK} : ring.raw x → ideal.raw y → ideal.raw (x*y)

variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
variable {B : [Drop] → Type} [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
  [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
variable {C : [Drop] → Type} [∀ [Drop], AddCommGroup C] [∀ [Drop], Module K C]
  [∀ [Drop], Prices C] [∀ [Drop], Arcs C] [∀ [Drop], Cart C]

/-- Size is in the cut. -/
def FareCut.Fits (I : FareCut) (x : [Drop] → A) : Prop :=
  I.raw (size x)

namespace Fare

variable (R : Fare)

/-- Size in the ring. -/
abbrev Good (x : [Drop] → A) := R.ring.Fits x

/-- Error bound. -/
abbrev Small (x : [Drop] → A) := R.ideal.Fits x

/-- A pair agreeing at the given precision. -/
structure Pair (x y : [Drop] → A) : Prop where
  left : R.Good x
  sub_small : R.Small (x-y)

/-- Compare through first order. Points as well as maps can differ.
No size restriction on the input points. -/
structure Bill (x y : [Drop] → A) (f g : [Drop] → A → B) : Prop where
  hol : Fell (HolAt f x)
  hol' : Fell (HolAt g y)
  val : R.Pair (f x) (g y)
  dif {u v : [Drop] → A} : R.Pair u v → R.Pair (difZ f x u) (difZ g y v)

/-- Suitable denominator. Only the lower bound: no upper bound included. -/
structure Base (a : HK) : Prop where
  ne : Fell (a ≠ 0)
  inv : R.Good a⁻¹

end Fare

namespace FareCut

variable {I : FareCut} {x y : [Drop] → A} {a b : HK}

/-! ## Scalar test and congruence -/

theorem Fits.mono (h : I.Fits x) (g : size y ≲ᶜ size x) : I.Fits y :=
  I.down g h

theorem Fits.congr (h : I.Fits x) (g : Fell (x = y)) : I.Fits y :=
  h.mono (by rgrow [g.mono (q:=size x = size y) (fun h => congrArg _ h)])

variable [GenericAPI.SizeTheory]

theorem fits_k : I.Fits a ↔ I.raw a := by
  have e : Fell (size a = |a|) := .of_forall (size_k _)
  exact ⟨I.down (by rgrow [e]), I.down (by rgrow [e])⟩

theorem Fits.down (h : I.Fits a) (g : b ≲ᶜ a) : I.Fits b :=
  fits_k.mpr (I.down g (fits_k.mp h))

theorem fits_size : I.Fits (size x) ↔ I.Fits x :=
  fits_k

theorem Fits.sz (h : I.Fits x) : I.Fits (size x) :=
  fits_size.mpr h

theorem Fits.zero : I.Fits (A:=A) 0 :=
  I.down (by rgrow [show Fell (size (0:A) = 0) from .of_forall size_zero]) I.zero'

theorem Fits.neg (h : I.Fits x) : I.Fits (-x) :=
  h.mono (by rgrow [show Fell (Cart.size (-x) = Cart.size x) from .of_forall (size_neg _)])

theorem Fits.add (h : I.Fits x) (g : I.Fits y) : I.Fits (x+y) := by
  have e : Fell (0 ≤ size (x+y) ∧ size (x+y) ≤ size x + size y) :=
    .of_forall ⟨size_nonneg _,size_add_le _ _⟩
  have : size (x+y) ≲ᶜ size x ∨ size (x+y) ≲ᶜ size y := by rgrow [e]
  exact this.elim h.mono g.mono

theorem Fits.sub (h : I.Fits x) (g : I.Fits y) : I.Fits (x-y) :=
  (h.add g.neg).congr (.of_forall (sub_eq_add_neg x y).symm)

/-! ## Arrays and products -/

private theorem component {z : [Drop] → B} (h : I.Fits x)
    (g : ∀ [Drop] (j : Index B), ∃ i, coord z j = coord x i) : I.Fits z := by
  have e : Fell (0 ≤ size z ∧ size z ≤ size x) := .of_forall (by
    refine ⟨size_nonneg _, size_le_iff.mpr ⟨size_nonneg _,fun j => ?_⟩⟩
    obtain ⟨i, eq⟩ := g j
    rw [eq]
    exact abs_coord_le_size x i)
  exact I.down (by rgrow [e]) h

theorem Fits.fst {z : [Drop] → A × B} (h : I.Fits z) : I.Fits z.1 :=
  component h (fun j => ⟨.inl j,rfl⟩)

theorem Fits.snd {z : [Drop] → A × B} (h : I.Fits z) : I.Fits z.2 :=
  component h (fun j => ⟨.inr j,rfl⟩)

theorem Fits.prodMk {z : [Drop] → B} (h : I.Fits x) (k : I.Fits z) : I.Fits (x,z) := by
  have e : Fell (0 ≤ size (x,z) ∧ size (x,z) ≤ size x + size z) := .of_forall (by
    refine ⟨size_nonneg _, size_le_iff.mpr ⟨add_nonneg (size_nonneg _) (size_nonneg _),?_⟩⟩
    rintro (i|i)
    · exact (abs_coord_le_size x i).trans (le_add_of_nonneg_right (size_nonneg _))
    · exact (abs_coord_le_size z i).trans (le_add_of_nonneg_left (size_nonneg _)))
  exact I.down (by rgrow [e]) (fits_k.mp (h.sz.add k.sz))

variable {ι : Type}

theorem Fits.sum {s : Finset ι} {f : [Drop] → ι → A} (h : ∀ i ∈ s, I.Fits (f i)) :
    I.Fits (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Fits.zero.congr (.of_forall (Finset.sum_empty ..).symm)
  | @insert i s hi ih =>
    exact ((h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr
      (.of_forall (Finset.sum_insert hi).symm)

variable [Finite ι]

theorem Fits.apply {f : [Drop] → ι → A} (h : I.Fits f) (i : ι) : I.Fits (f i) :=
  component h (fun j => ⟨⟨i,j⟩,rfl⟩)

theorem Fits.pi {f : [Drop] → ι → A} (h : ∀ i, I.Fits (f i)) : I.Fits f := by
  cases nonempty_fintype ι
  have e : Fell (0 ≤ size f ∧ size f ≤ ∑ i, size (f i)) := .of_forall (by
    refine ⟨size_nonneg _, size_le_iff.mpr ⟨Finset.sum_nonneg (fun _ _ => size_nonneg _),?_⟩⟩
    rintro ⟨i,j⟩
    exact (abs_coord_le_size (f i) j).trans
      (Finset.single_le_sum (fun _ _ => size_nonneg _) (Finset.mem_univ i)))
  exact I.down (by rgrow [e]) (fits_k.mp (Fits.sum (s:=Finset.univ) fun i _ => (h i).sz))

variable {κ : Type} [Finite κ] {M : [Drop] → Matrix ι κ A}

theorem Fits.entry (h : I.Fits M) (i : ι) (j : κ) : I.Fits (M i j) :=
  (Fits.apply h i).apply j

theorem Fits.matrix (h : ∀ i j, I.Fits (M i j)) : I.Fits M :=
  Fits.pi fun i => .pi (h i)

end FareCut

namespace Fare

open FareCut

variable {R : Fare} {x y x' y' : [Drop] → A} {a b a' b' : HK}

theorem Small.tiny (h : R.Small x) : size x ≺ᶜ 1 :=
  fun f => R.proper (R.ideal.down f h)

theorem Small.good (h : R.Small x) : R.Good x :=
  R.ring.down (by rgrow [h.tiny]) R.one'

variable [GenericAPI.SizeTheory]

theorem Small.strict (h : R.Small a) : a ≺ᶜ 1 :=
  fun f => R.proper (R.ideal.down f (fits_k.mp h))

theorem Good.of_bound (h : a ≲ᶜ 1) : R.Good a :=
  fits_k.mpr (R.ring.down h R.one')

theorem Good.one : R.Good (A:=fun [_] => K) 1 :=
  .of_bound (by rgrow [])

theorem Good.real (r : ℝ) : R.Good (K.real r) :=
  .of_bound (by rgrow [])

private theorem fits_smul {I : FareCut} (h : I.raw (a * size x)) : I.Fits (a • x) :=
  I.down (by rgrow [show Fell (size (a • x) = |a| * size x) from .of_forall (size_smul ..)]) h

theorem Good.smul (h : R.Good a) (k : R.Good x) : R.Good (a • x) :=
  fits_smul (R.mul (fits_k.mp h) k)

theorem Good.smul_small (h : R.Good a) (k : R.Small x) : R.Small (a • x) :=
  fits_smul (R.absorb (fits_k.mp h) k)

theorem Small.smul_good (h : R.Small a) (k : R.Good x) : R.Small (a • x) :=
  fits_smul (R.ideal.down (by rgrow []) (R.absorb k (fits_k.mp h)))

theorem Good.mul (h : R.Good a) (k : R.Good b) : R.Good (a*b) :=
  h.smul k

theorem Good.mul_small (h : R.Good a) (k : R.Small b) : R.Small (a*b) :=
  h.smul_small k

theorem Small.mul_good (h : R.Small a) (k : R.Good b) : R.Small (a*b) :=
  h.smul_good k

theorem Good.sqrt (h : R.Good a) : R.Good (K.sqrt a) := by
  have : K.sqrt a ≲ᶜ 1 ∨ K.sqrt a ≲ᶜ a := by rgrow []
  exact this.elim Good.of_bound h.down

theorem Good.div (h : R.Good a) (k : R.Base b) : R.Good (a/b) :=
  (h.mul k.inv).congr (.of_forall (div_eq_mul_inv ..).symm)

theorem Small.div_base (h : R.Small a) (k : R.Base b) : R.Small (a/b) :=
  (h.mul_good k.inv).congr (.of_forall (div_eq_mul_inv ..).symm)

theorem Good.pair (h : R.Good x) : R.Pair x x :=
  ⟨h,Fits.zero.congr (.of_forall (sub_self _).symm)⟩

end Fare

namespace FareCut.Fits
export Fare.Small (good tiny strict smul_good mul_good div_base)
export Fare.Good (smul smul_small mul mul_small sqrt div pair)
end FareCut.Fits

namespace Fare

variable [GenericAPI.SizeTheory] {R : Fare} {x y x' y' : [Drop] → A} {a b a' b' : HK}

/-! ## Denominators -/

theorem Base.up (h : R.Base a) (k : a ≲ᶜ b) : R.Base b :=
  ⟨by rgrow [k,h.ne], h.inv.down (by rgrow [k,h.ne])⟩

theorem Base.of_bound (h : 1 ≲ᶜ a) : R.Base a :=
  ⟨by rgrow [h], .of_bound (by rgrow [h])⟩

theorem Base.strict (h : R.Base a) (k : R.Small b) : b ≺ᶜ a := by
  rgrow [h.ne, (k.div_base h).strict]

theorem Base.mul (h : R.Base a) (k : R.Base b) : R.Base (a*b) :=
  ⟨by rgrow [h.ne,k.ne], (h.inv.mul k.inv).down (by rgrow [])⟩

theorem Base.sqrt (h : R.Base a) (k : Fell (0 ≤ a)) : R.Base (K.sqrt a) :=
  ⟨by rgrow [h.ne,k], h.inv.sqrt.down (by rgrow [k])⟩

/-! ## Pairs -/

namespace Pair

theorem right (h : R.Pair x y) : R.Good y :=
  (h.left.sub h.sub_small.good).congr (.of_forall (by intro; abel))

theorem symm (h : R.Pair x y) : R.Pair y x :=
  ⟨h.right,h.sub_small.neg.congr (.of_forall (neg_sub ..))⟩

theorem trans (h : R.Pair x y) (k : R.Pair y x') : R.Pair x x' :=
  ⟨h.left,(h.sub_small.add k.sub_small).congr (.of_forall (sub_add_sub_cancel ..))⟩

omit [GenericAPI.SizeTheory] in
theorem congr (h : R.Pair x y) (l : Fell (x = x')) (r : Fell (y = y')) : R.Pair x' y' :=
  ⟨h.left.congr l,h.sub_small.congr ((l.and r).mono fun h => congrArg₂ _ h.1 h.2)⟩

theorem of_small (h : R.Small x) (k : R.Small y) : R.Pair x y :=
  ⟨h.good,h.sub k⟩

theorem zero : R.Pair (A:=A) 0 0 :=
  Good.pair .zero

theorem one : R.Pair (A:=fun [_] => K) 1 1 :=
  Good.one.pair

theorem real (r : ℝ) : R.Pair (K.real r) (K.real r) :=
  (Good.real r).pair

theorem neg (h : R.Pair x y) : R.Pair (-x) (-y) :=
  ⟨h.left.neg,h.sub_small.neg.congr (.of_forall (by intro; abel))⟩

theorem add (h : R.Pair x y) (k : R.Pair x' y') : R.Pair (x+x') (y+y') :=
  ⟨h.left.add k.left,(h.sub_small.add k.sub_small).congr (.of_forall (by intro; abel))⟩

theorem sub (h : R.Pair x y) (k : R.Pair x' y') : R.Pair (x-x') (y-y') :=
  (h.add k.neg).congr (.of_forall (sub_eq_add_neg ..).symm)
    (.of_forall (sub_eq_add_neg ..).symm)

theorem smul (h : R.Pair a b) (k : R.Pair x y) : R.Pair (a • x) (b • y) := by
  refine ⟨h.left.smul k.left, ?_⟩
  refine ((h.left.smul_small k.sub_small).add
    (h.sub_small.smul_good k.right)).congr (.of_forall ?_)
  intro
  rw [smul_sub, sub_smul, sub_add_sub_cancel]

theorem mul (h : R.Pair a b) (k : R.Pair a' b') : R.Pair (a*a') (b*b') :=
  h.smul k

theorem pow (h : R.Pair a b) (n : ℕ) : R.Pair (a^n) (b^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem base (h : R.Pair a b) (k : R.Base b) : R.Base a :=
  k.up (by rgrow [k.strict h.sub_small])

theorem pos (h : R.Pair a b) (k : R.Base b) (l : Fell (0 ≤ b)) : Fell (0 < a) := by
  rgrow [k.strict h.sub_small,l]

theorem inv (h : R.Pair a b) (k : R.Base b) : R.Pair a⁻¹ b⁻¹ := by
  have g := h.base k
  refine ⟨g.inv, (h.symm.sub_small.div_base (g.mul k)).congr ?_⟩
  refine (g.ne.and k.ne).mono ?_
  rintro _ ⟨ha,hb⟩
  field_simp

theorem div (h : R.Pair a b) (k : R.Pair a' b') (l : R.Base b') :
    R.Pair (a/a') (b/b') := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv l)

theorem sqrt (h : R.Pair a b) (k : R.Base b) (l : Fell (0 ≤ b)) :
    R.Pair (K.sqrt a) (K.sqrt b) := by
  have d : R.Base (K.sqrt a + K.sqrt b) := (k.sqrt l).up (by rgrow [])
  refine ⟨h.left.sqrt, (h.sub_small.div_base d).congr ?_⟩
  refine ((h.pos k l).and (l.and d.ne)).mono ?_
  rintro _ ⟨ha,hb,ne⟩
  rw [div_eq_iff ne]
  linear_combination K.sq_sqrt hb - K.sq_sqrt ha.le

theorem sin_of_small (h : R.Small (a-b)) : R.Pair (K.sin a) (K.sin b) := by
  have e : Fell (|K.sin a - K.sin b| ≤ |a-b|) := .of_forall (K.abs_sin_sub_sin_le ..)
  exact ⟨.of_bound (by rgrow []), h.down (by rgrow [e])⟩

theorem sin (h : R.Pair a b) : R.Pair (K.sin a) (K.sin b) :=
  sin_of_small h.sub_small

theorem cos_of_small (h : R.Small (a-b)) : R.Pair (K.cos a) (K.cos b) := by
  have e : Fell (|K.cos a - K.cos b| ≤ |a-b|) := .of_forall (K.abs_cos_sub_cos_le ..)
  exact ⟨.of_bound (by rgrow []), h.down (by rgrow [e])⟩

theorem cos (h : R.Pair a b) : R.Pair (K.cos a) (K.cos b) :=
  cos_of_small h.sub_small

theorem prodMk (h : R.Pair x y) {u v : [Drop] → B} (k : R.Pair u v) :
    R.Pair (x,u) (y,v) :=
  ⟨h.left.prodMk k.left,h.sub_small.prodMk k.sub_small⟩

theorem fst {u v : [Drop] → A × B} (h : R.Pair u v) : R.Pair u.1 v.1 :=
  ⟨h.left.fst,h.sub_small.fst⟩

theorem snd {u v : [Drop] → A × B} (h : R.Pair u v) : R.Pair u.2 v.2 :=
  ⟨h.left.snd,h.sub_small.snd⟩

variable {ι κ : Type} {u v : [Drop] → ι → A}

theorem sum {s : Finset ι} (h : ∀ i ∈ s, R.Pair (u i) (v i)) :
    R.Pair (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  refine ⟨.sum fun i m => (h i m).left, ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact .sum fun i m => (h i m).sub_small

variable [Finite ι] [Finite κ] {M N : [Drop] → Matrix ι κ A}

theorem apply (h : R.Pair u v) (i : ι) : R.Pair (u i) (v i) :=
  ⟨h.left.apply i,h.sub_small.apply i⟩

theorem pi (h : ∀ i, R.Pair (u i) (v i)) : R.Pair u v :=
  ⟨.pi fun i => (h i).left,.pi fun i => (h i).sub_small⟩

theorem entry (h : R.Pair M N) (i : ι) (j : κ) : R.Pair (M i j) (N i j) :=
  (apply h i).apply j

theorem matrix (h : ∀ i j, R.Pair (M i j) (N i j)) : R.Pair M N :=
  pi fun i => pi (h i)

end Pair

/-! ## First derivatives -/

namespace Bill

open Filter

variable {f g f' g' : [Drop] → A → B} {s t s' t' : [Drop] → A → K}

theorem symm (h : R.Bill x y f g) : R.Bill y x g f :=
  ⟨h.hol',h.hol,h.val.symm,fun k => (h.dif k.symm).symm⟩

theorem trans (h : R.Bill x y f g) (k : R.Bill y x' g f') : R.Bill x x' f f' :=
  ⟨h.hol,k.hol',h.val.trans k.val,fun g => (h.dif g).trans (k.dif g.right.pair)⟩

omit [GenericAPI.SizeTheory] in
theorem congr (h : R.Bill x y f g) (l : Fell (f =ᶠ[nhdsZ x] f')) (r : Fell (g =ᶠ[nhdsZ y] g')) :
    R.Bill x y f' g' where
  hol := (h.hol.and l).mono fun p => p.1.congr p.2
  hol' := (h.hol'.and r).mono fun p => p.1.congr p.2
  val := h.val.congr (l.mono fun p => (mem_nhdsZ.mp p).mem) (r.mono fun p => (mem_nhdsZ.mp p).mem)
  dif k := (h.dif k).congr (l.mono fun p => difZ_congr p _) (r.mono fun p => difZ_congr p _)

omit [GenericAPI.SizeTheory] in
theorem id (h : R.Pair x y) : R.Bill x y (fun u => u) (fun u => u) where
  hol := .of_forall .id
  hol' := .of_forall .id
  val := h
  dif k := by simpa only [difZ_id] using k

theorem const {u v : [Drop] → B} (h : R.Pair u v) : R.Bill x y (fun _ => u) (fun _ => v) where
  hol := .of_forall (.const _)
  hol' := .of_forall (.const _)
  val := h
  dif _ := by simp only [difZ_const]; exact .zero

theorem zero : R.Bill (B:=B) x y (fun _ => 0) (fun _ => 0) :=
  .const .zero

theorem one : R.Bill x y (fun _ => (1:K)) (fun _ => 1) :=
  .const .one

theorem real (r : ℝ) : R.Bill x y (fun _ => K.real r) (fun _ => K.real r) :=
  .const (.real r)

variable [ArcTheory]

omit [GenericAPI.SizeTheory] in
/-- Precompose without size or error bounds for the intermediate points. -/
theorem pull {f' g' : [Drop] → B → C} (h : R.Bill (f x) (g y) f' g')
    (l : Fell (HolAt f x)) (r : Fell (HolAt g y))
    (k : ∀ {u v : [Drop] → A}, R.Pair u v → R.Pair (difZ f x u) (difZ g y v)) :
    R.Bill x y (fun u => f' (f u)) (fun u => g' (g u)) where
  hol := (h.hol.and l).mono fun p => p.1.comp p.2
  hol' := (h.hol'.and r).mono fun p => p.1.comp p.2
  val := h.val
  dif d := (h.dif (k d)).congr
    ((h.hol.and l).mono fun p => (p.1.difZ_comp p.2 _).symm)
    ((h.hol'.and r).mono fun p => (p.1.difZ_comp p.2 _).symm)

omit [GenericAPI.SizeTheory] in
theorem comp {f' g' : [Drop] → B → C}
    (h : R.Bill (f x) (g y) f' g') (k : R.Bill x y f g) :
    R.Bill x y (fun u => f' (f u)) (fun u => g' (g u)) :=
  h.pull k.hol k.hol' k.dif

theorem neg (h : R.Bill x y f g) :
    R.Bill x y (fun u => -f u) (fun u => -g u) where
  hol := h.hol.mono fun p => p.neg
  hol' := h.hol'.mono fun p => p.neg
  val := h.val.neg
  dif d := (h.dif d).neg.congr
    (h.hol.mono fun p => (p.difZ_neg _).symm)
    (h.hol'.mono fun p => (p.difZ_neg _).symm)

theorem add (h : R.Bill x y f g) (k : R.Bill x y f' g') :
    R.Bill x y (fun u => f u + f' u) (fun u => g u + g' u) where
  hol := (h.hol.and k.hol).mono fun p => p.1.add p.2
  hol' := (h.hol'.and k.hol').mono fun p => p.1.add p.2
  val := h.val.add k.val
  dif d := ((h.dif d).add (k.dif d)).congr
    ((h.hol.and k.hol).mono fun p => (p.1.difZ_add p.2 _).symm)
    ((h.hol'.and k.hol').mono fun p => (p.1.difZ_add p.2 _).symm)

theorem sub (h : R.Bill x y f g) (k : R.Bill x y f' g') :
    R.Bill x y (fun u => f u - f' u) (fun u => g u - g' u) where
  hol := (h.hol.and k.hol).mono fun p => p.1.sub p.2
  hol' := (h.hol'.and k.hol').mono fun p => p.1.sub p.2
  val := h.val.sub k.val
  dif d := ((h.dif d).sub (k.dif d)).congr
    ((h.hol.and k.hol).mono fun p => (p.1.difZ_sub p.2 _).symm)
    ((h.hol'.and k.hol').mono fun p => (p.1.difZ_sub p.2 _).symm)

theorem prodMk {f' g' : [Drop] → A → C}
    (h : R.Bill x y f g) (k : R.Bill x y f' g') :
    R.Bill x y (fun u => (f u, f' u)) (fun u => (g u, g' u)) where
  hol := (h.hol.and k.hol).mono fun p => p.1.pair p.2
  hol' := (h.hol'.and k.hol').mono fun p => p.1.pair p.2
  val := h.val.prodMk k.val
  dif d := ((h.dif d).prodMk (k.dif d)).congr
    ((h.hol.and k.hol).mono fun p => (p.1.difZ_pair p.2 _).symm)
    ((h.hol'.and k.hol').mono fun p => (p.1.difZ_pair p.2 _).symm)

theorem fst {f g : [Drop] → A → B × C} (h : R.Bill x y f g) :
    R.Bill x y (fun u => (f u).1) (fun u => (g u).1) where
  hol := h.hol.mono fun p => p.fst
  hol' := h.hol'.mono fun p => p.fst
  val := h.val.fst
  dif d := (h.dif d).fst.congr
    (h.hol.mono fun p => (p.difZ_fst _).symm)
    (h.hol'.mono fun p => (p.difZ_fst _).symm)

theorem snd {f g : [Drop] → A → B × C} (h : R.Bill x y f g) :
    R.Bill x y (fun u => (f u).2) (fun u => (g u).2) where
  hol := h.hol.mono fun p => p.snd
  hol' := h.hol'.mono fun p => p.snd
  val := h.val.snd
  dif d := (h.dif d).snd.congr
    (h.hol.mono fun p => (p.difZ_snd _).symm)
    (h.hol'.mono fun p => (p.difZ_snd _).symm)

theorem smul (h : R.Bill x y s t) (k : R.Bill x y f g) :
    R.Bill x y (fun u => s u • f u) (fun u => t u • g u) where
  hol := (h.hol.and k.hol).mono fun p => p.1.smul p.2
  hol' := (h.hol'.and k.hol').mono fun p => p.1.smul p.2
  val := h.val.smul k.val
  dif d := (((h.dif d).smul k.val).add (h.val.smul (k.dif d))).congr
    ((h.hol.and k.hol).mono fun p => (p.1.difZ_smul p.2 _).symm)
    ((h.hol'.and k.hol').mono fun p => (p.1.difZ_smul p.2 _).symm)

theorem mul (h : R.Bill x y s t) (k : R.Bill x y s' t') :
    R.Bill x y (fun u => s u * s' u) (fun u => t u * t' u) :=
  h.smul k

theorem pow (h : R.Bill x y s t) (n : ℕ) :
    R.Bill x y (fun u => s u ^ n) (fun u => t u ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem inv (h : R.Bill x y s t) (k : R.Base (t y)) :
    R.Bill x y (fun u => (s u)⁻¹) (fun u => (t u)⁻¹) := by
  have l := h.hol.and (h.val.base k).ne
  have r := h.hol'.and k.ne
  refine ⟨l.mono (fun p => p.1.inv p.2), r.mono (fun p => p.1.inv p.2), h.val.inv k, ?_⟩
  have d : R.Base (t y ^ 2) := by simp only [sq]; exact k.mul k
  intro u v g
  exact ((h.dif g).neg.div (h.val.pow 2) d).congr
    (l.mono fun p => (p.1.difZ_inv p.2 _).symm)
    (r.mono fun p => (p.1.difZ_inv p.2 _).symm)

theorem div (h : R.Bill x y s t) (k : R.Bill x y s' t') (l : R.Base (t' y)) :
    R.Bill x y (fun u => s u / s' u) (fun u => t u / t' u) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv l)

section

variable [ElemTheory]

omit [ArcTheory] in
theorem sqrt_map (h : R.Pair a b) (k : R.Base b) (l : Fell (0 ≤ b)) :
    R.Bill a b K.sqrt K.sqrt := by
  have A := h.pos k l
  have B : Fell (0 < b) := by rgrow [k.ne,l]
  have hol {z : HK} (hz : Fell (0 < z)) : Fell (HolAt K.sqrt z) :=
    hz.mono fun g => (exists_low g.ne').imp (fun _ => hol_sqrt)
  have v := h.sqrt k l
  refine ⟨hol A,hol B,v,?_⟩
  intro u w d
  have t : R.Good (A:=fun [_] => K) 2 := .of_bound (by rgrow [])
  have r : R.Base 2 := .of_bound (by rgrow [])
  exact (d.div (t.pair.mul v) (r.mul (k.sqrt l))).congr
    (A.mono fun g => (hasDifZ_sqrt g _).difZ.symm)
    (B.mono fun g => (hasDifZ_sqrt g _).difZ.symm)

theorem sqrt (h : R.Bill x y s t) (k : R.Base (t y)) (l : Fell (0 ≤ t y)) :
    R.Bill x y (fun u => K.sqrt (s u)) (fun u => K.sqrt (t u)) :=
  (sqrt_map h.val k l).comp h

omit [ArcTheory] in
theorem sin_map (h : R.Small (a-b)) : R.Bill a b K.sin K.sin where
  hol := .of_forall ⟨_,hol_sin _⟩
  hol' := .of_forall ⟨_,hol_sin _⟩
  val := .sin_of_small h
  dif d := ((Pair.cos_of_small h).mul d).congr
    (.of_forall (hasDifZ_sin _ _).difZ.symm)
    (.of_forall (hasDifZ_sin _ _).difZ.symm)

theorem sin (h : R.Bill x y s t) :
    R.Bill x y (fun u => K.sin (s u)) (fun u => K.sin (t u)) :=
  (sin_map h.val.sub_small).comp h

omit [ArcTheory] in
theorem cos_map (h : R.Small (a-b)) : R.Bill a b K.cos K.cos where
  hol := .of_forall ⟨_,hol_cos _⟩
  hol' := .of_forall ⟨_,hol_cos _⟩
  val := .cos_of_small h
  dif d := ((Pair.sin_of_small h).neg.mul d).congr
    (.of_forall (hasDifZ_cos _ _).difZ.symm)
    (.of_forall (hasDifZ_cos _ _).difZ.symm)

theorem cos (h : R.Bill x y s t) :
    R.Bill x y (fun u => K.cos (s u)) (fun u => K.cos (t u)) :=
  (cos_map h.val.sub_small).comp h

end

/-! ### Arrays -/

variable {ι κ : Type}

theorem sum {s : Finset ι} {F G : [Drop] → A → ι → B}
    (h : ∀ i ∈ s, R.Bill x y (fun u => F u i) (fun u => G u i)) :
    R.Bill x y (fun u => ∑ i ∈ s, F u i) (fun u => ∑ i ∈ s, G u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j g => h j (Finset.mem_insert_of_mem g))

variable [Finite ι] [Finite κ] {F G : [Drop] → A → ι → B}

theorem apply (h : R.Bill x y F G) (i : ι) :
    R.Bill x y (fun u => F u i) (fun u => G u i) where
  hol := h.hol.mono fun p => p.apply i
  hol' := h.hol'.mono fun p => p.apply i
  val := h.val.apply i
  dif d := ((h.dif d).apply i).congr
    (h.hol.mono fun p => (p.difZ_apply i _).symm)
    (h.hol'.mono fun p => (p.difZ_apply i _).symm)

theorem pi (h : ∀ i, R.Bill x y (fun u => F u i) (fun u => G u i)) :
    R.Bill x y F G := by
  have hol {F : [Drop] → A → ι → B} {x : [Drop] → A}
      (g : ∀ i, Fell (HolAt (fun u => F u i) x)) : Fell (HolAt F x) := by
    have w : Fell (∀ i, HolAt (fun u => F u i) x) := eventually_all.mpr g
    exact w.mono holAt_pi_iff.mpr
  have l := hol (fun i => (h i).hol)
  have r := hol (fun i => (h i).hol')
  refine ⟨l,r,.pi (fun i => (h i).val),?_⟩
  intro u v d
  exact .pi fun i => ((h i).dif d).congr (l.mono fun p => p.difZ_apply i _)
    (r.mono fun p => p.difZ_apply i _)

variable {M N : [Drop] → A → Matrix ι κ B}

theorem entry (h : R.Bill x y M N) (i : ι) (j : κ) :
    R.Bill x y (fun u => M u i j) (fun u => N u i j) :=
  (apply h i).apply j

theorem matrix (h : ∀ i j, R.Bill x y (fun u => M u i j) (fun u => N u i j)) :
    R.Bill x y M N :=
  pi fun i => pi (h i)

end Bill

/-! ## Matrix calculations -/

open scoped Matrix

namespace Pair

variable {ι κ θ : Type} [Finite ι] [Finite θ] [Fintype κ]
  {u v : [Drop] → κ → K}
  {M N : [Drop] → Matrix ι κ K}
  {P Q : [Drop] → Matrix κ θ K}

theorem transpose (h : R.Pair M N) :
    R.Pair (M.transpose) (N.transpose) :=
  .matrix fun i j => h.entry j i

theorem dotProduct {w t : [Drop] → κ → K} (h : R.Pair u v) (k : R.Pair w t) :
    R.Pair (u ⬝ᵥ w) (v ⬝ᵥ t) :=
  .sum fun i _ => (h.apply i).mul (k.apply i)

theorem mulVec (h : R.Pair M N) (k : R.Pair u v) :
    R.Pair (M.mulVec u) (N.mulVec v) :=
  .pi fun i => .sum fun j _ => (h.entry i j).mul (k.apply j)

theorem mat_mul (h : R.Pair M N) (k : R.Pair P Q) :
    R.Pair (M * P) (N * Q) :=
  .matrix fun i j => .sum fun l _ => (h.entry i l).mul (k.entry l j)

end Pair

namespace Bill

variable [ArcTheory] {ι κ θ : Type} [Finite ι] [Finite θ] [Fintype κ]
  {u v : [Drop] → A → κ → K}
  {M N : [Drop] → A → Matrix ι κ K}
  {P Q : [Drop] → A → Matrix κ θ K}

theorem transpose (h : R.Bill x y M N) :
    R.Bill x y (fun z => (M z).transpose) (fun z => (N z).transpose) :=
  .matrix fun i j => h.entry j i

theorem dotProduct {w t : [Drop] → A → κ → K} (h : R.Bill x y u v) (k : R.Bill x y w t) :
    R.Bill x y (fun z => (u z) ⬝ᵥ w z) (fun z => (v z) ⬝ᵥ t z) :=
  .sum fun i _ => (h.apply i).mul (k.apply i)

theorem mulVec (h : R.Bill x y M N) (k : R.Bill x y u v) :
    R.Bill x y (fun z => (M z).mulVec (u z)) (fun z => (N z).mulVec (v z)) :=
  .pi fun i => .sum fun j _ => (h.entry i j).mul (k.apply j)

theorem mat_mul (h : R.Bill x y M N) (k : R.Bill x y P Q) :
    R.Bill x y (fun z => (M z) * (P z)) (fun z => (N z) * (Q z)) :=
  .matrix fun i j => .sum fun l _ => (h.entry i l).mul (k.entry l j)

end Bill

end Fare

/-! ## Examples -/

namespace Fare

/-- Finiteness and agreement to infinitesimals. -/
def finite : Fare where
  ring := {
    raw := fun a => a ≲ᶜ 1
    zero' := by rgrow []
    down := fun h k => by rgrow [h,k] }
  ideal := {
    raw := fun a => a ≺ᶜ 1
    zero' := by rgrow []
    down := fun h k => by rgrow [h,k] }
  one' := show 1 ≲ᶜ 1 by rgrow []
  proper := show ¬1 ≺ᶜ 1 by rgrow []
  mul {x y} := show x ≲ᶜ 1 → y ≲ᶜ 1 → x*y ≲ᶜ 1 by rgrow []
  absorb {x y} := show x ≲ᶜ 1 → y ≺ᶜ 1 → x*y ≺ᶜ 1 by rgrow []

/-- Polynomial in `1/p`, times a factor. -/
def polyCut (p ε : HK) : FareCut where
  raw a := ∃ n : ℕ, a ≲ᶜ ε / p^n
  zero' := ⟨0,by rgrow []⟩
  down h := Exists.imp fun _ k => by rgrow [h,k]

variable {p ε a b : HK}

theorem polyCut.basic (h : a ≲ᶜ ε) : (polyCut p ε).raw a :=
  ⟨0,by rgrow [h]⟩

theorem polyCut.mul (h : (polyCut p 1).raw a) (k : (polyCut p ε).raw b) :
    (polyCut p ε).raw (a*b) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,k⟩ := k
  refine ⟨m+n,?_⟩
  simp only [pow_add]
  rgrow [h,k]

/-- Estimates may lose arbitrary (standard) polynomial factors. Intended
for a positive infinitesimal `p`. -/
def poly (p ε : HK) (h : ∀ n : ℕ, ε ≺ᶜ p^n) : Fare where
  ring := polyCut p 1
  ideal := polyCut p ε
  one' := polyCut.basic (by rgrow [])
  proper := by rintro ⟨n,k⟩; rgrow [k,h n]
  mul := polyCut.mul
  absorb := polyCut.mul

variable [GenericAPI.SizeTheory] {h : ∀ n : ℕ, ε ≺ᶜ p^n}

theorem poly_good : (poly p ε h).Good a ↔ ∃ n : ℕ, a ≲ᶜ 1 / p^n :=
  FareCut.fits_k

theorem poly_small : (poly p ε h).Small a ↔ ∃ n : ℕ, a ≲ᶜ ε / p^n :=
  FareCut.fits_k

theorem poly_base : (poly p ε h).Base a ↔ ∃ n : ℕ, p^n ≲ᶜ a := by
  constructor
  · intro k
    obtain ⟨n,g⟩ := poly_good.mp k.inv
    exact ⟨n,by rgrow [k.ne,g]⟩
  · rintro ⟨n,k⟩
    exact ⟨by rgrow [k,h n], poly_good.mpr ⟨n,by rgrow [k,h n]⟩⟩

end Fare

end

/-! ## Vector and matrix limits -/

open Cart
open scoped Matrix
variable [Overcast]

variable {ι κ μ : Type}

def CVLim (u : [Drop] → ι → K) (v : ι → ℝ) := ∀ i, u i ➝ᶜ v i

def CMLim (M : [Drop] → Matrix ι κ K) (N : Matrix ι κ ℝ) := ∀ i j, M i j ➝ᶜ N i j

scoped infix:50 " ➝ᶜᵛ " => CVLim
scoped infix:50 " ➝ᶜᵐ " => CMLim

theorem CLim.sum {s : Finset ι} {x : [Drop] → ι → K} {y : ι → ℝ}
    (h : ∀ i ∈ s, x i ➝ᶜ y i) : ∑ i ∈ s, x i ➝ᶜ ∑ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem CLim.prod {s : Finset ι} {x : [Drop] → ι → K} {y : ι → ℝ}
    (h : ∀ i ∈ s, x i ➝ᶜ y i) : ∏ i ∈ s, x i ➝ᶜ ∏ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

namespace CVLim

variable {x y : [Drop] → ι → K} {v w : ι → ℝ}

theorem congr (h : x ➝ᶜᵛ v) (k : Fell (x = y)) : y ➝ᶜᵛ v :=
  fun _ => (h _).congr (k.mono fun k => congrFun k _)

theorem change (h : x ➝ᶜᵛ v) (e : v = w) : x ➝ᶜᵛ w := e ▸ h

theorem uniq (h : x ➝ᶜᵛ v) (k : x ➝ᶜᵛ w) : v = w :=
  funext fun i => (h i).uniq (k i)

theorem zero : 0 ➝ᶜᵛ (0 : ι → ℝ) :=
  fun _ => .zero

theorem add (h : x ➝ᶜᵛ v) (k : y ➝ᶜᵛ w) : x+y ➝ᶜᵛ v+w :=
  fun i => (h i).add (k i)

theorem sub (h : x ➝ᶜᵛ v) (k : y ➝ᶜᵛ w) : x-y ➝ᶜᵛ v-w :=
  fun i => (h i).sub (k i)

theorem const_mul {a : HK} {b : ℝ} (h : a ➝ᶜ b) (k : x ➝ᶜᵛ v) :
    a • x ➝ᶜᵛ b • v :=
  fun i => h.mul (k i)

theorem dotProduct [Fintype ι] (h : x ➝ᶜᵛ v) (k : y ➝ᶜᵛ w) :
    x ⬝ᵥ y ➝ᶜ v ⬝ᵥ w :=
  .sum fun i _ => (h i).mul (k i)

variable [GenericAPI.SizeTheory] [Finite ι]

theorem bound (h : x ➝ᶜᵛ v) : size x ≲ᶜ 1 :=
  show Fare.finite.Good x from .pi fun i => FareCut.fits_k.mpr (h i).bound

theorem lim_zero : x ➝ᶜᵛ 0 ↔ size x ≺ᶜ 1 :=
  show _ ↔ Fare.finite.Small x from
    ⟨fun h => .pi fun i => FareCut.fits_k.mpr (Cloud.lim_zero.mp (h i)),
     fun h i => Cloud.lim_zero.mpr (FareCut.fits_k.mp (h.apply i))⟩

theorem error (h : y ➝ᶜᵛ v) (k : size (x-y) ≺ᶜ 1) : x ➝ᶜᵛ v := by
  simpa only [sub_add_cancel,zero_add] using (lim_zero.mpr k).add h

theorem exists_lim (h : size x ≲ᶜ 1) : ∃ v, x ➝ᶜᵛ v :=
  Classical.axiomOfChoice fun i =>
    (show x i ≲ᶜ 1 from FareCut.fits_k.mp ((show Fare.finite.Good x from h).apply i)).limit

end CVLim

namespace CMLim
variable {x y : [Drop] → Matrix ι κ K} {v w : Matrix ι κ ℝ}

theorem congr (h : x ➝ᶜᵐ v) (k : Fell (x = y)) : y ➝ᶜᵐ v :=
  fun i j => (h _ _).congr (k.mono fun k => Matrix.ext_iff.mpr k i j)

theorem change (h : x ➝ᶜᵐ v) (e : v = w) : x ➝ᶜᵐ w := e ▸ h

theorem uniq (h : x ➝ᶜᵐ v) (k : x ➝ᶜᵐ w) : v = w :=
  Matrix.ext fun i j => (h i j).uniq (k i j)

theorem zero : 0 ➝ᶜᵐ (0 : Matrix ι κ ℝ) :=
  fun _ _ => .zero

theorem one [DecidableEq ι] : 1 ➝ᶜᵐ (1 : Matrix ι ι ℝ) := by
  intro i j
  simp only [Matrix.one_apply]
  by_cases h : i=j
  · simp only [ite_eq_left h]; exact .one
  · simp only [ite_eq_right h]; exact .zero

theorem add (h : x ➝ᶜᵐ v) (k : y ➝ᶜᵐ w) : x+y ➝ᶜᵐ v+w :=
  fun i j => (h i j).add (k i j)

theorem sub (h : x ➝ᶜᵐ v) (k : y ➝ᶜᵐ w) : x-y ➝ᶜᵐ v-w :=
  fun i j => (h i j).sub (k i j)

theorem const_mul {a : HK} {b : ℝ} (h : a ➝ᶜ b) (k : x ➝ᶜᵐ v) :
    a • x ➝ᶜᵐ b • v :=
  fun i j => h.mul (k i j)

theorem transpose (h : x ➝ᶜᵐ v) : xᵀ ➝ᶜᵐ vᵀ :=
  fun i j => h j i

theorem mulVec [Fintype κ] {u : [Drop] → κ → K} {s : κ → ℝ}
    (h : x ➝ᶜᵐ v) (k : u ➝ᶜᵛ s) : x *ᵥ u ➝ᶜᵛ v *ᵥ s :=
  fun i => .sum fun j _ => (h i j).mul (k j)

theorem mul [Fintype κ] {u : [Drop] → Matrix κ μ K} {s : Matrix κ μ ℝ}
    (h : x ➝ᶜᵐ v) (k : u ➝ᶜᵐ s) : x*u ➝ᶜᵐ v*s :=
  fun i j => .sum fun l _ => (h i l).mul (k l j)

variable [GenericAPI.SizeTheory] [Finite ι] [Finite κ]

theorem bound (h : x ➝ᶜᵐ v) : size x ≲ᶜ 1 :=
  show Fare.finite.Good x from .matrix fun i j => FareCut.fits_k.mpr (h i j).bound

theorem lim_zero : x ➝ᶜᵐ 0 ↔ size x ≺ᶜ 1 :=
  show _ ↔ Fare.finite.Small x from
    ⟨fun h => .matrix fun i j => FareCut.fits_k.mpr (Cloud.lim_zero.mp (h i j)),
     fun h i j => Cloud.lim_zero.mpr (FareCut.fits_k.mp (h.entry i j))⟩

theorem error (h : y ➝ᶜᵐ v) (k : size (x-y) ≺ᶜ 1) : x ➝ᶜᵐ v := by
  simpa only [sub_add_cancel,zero_add] using (lim_zero.mpr k).add h

theorem exists_lim (h : size x ≲ᶜ 1) : ∃ v, x ➝ᶜᵐ v := by
  choose f hf using fun i j =>
    (show x i j ≲ᶜ 1 from FareCut.fits_k.mp ((show Fare.finite.Good x from h).entry i j)).limit
  exact ⟨Matrix.of f,hf⟩

end CMLim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud
