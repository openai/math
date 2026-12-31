module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Jets of round errors

At a cloud point, measure particular mixed derivatives, also those
with any subset of the directions. An algebra of finite-order errors.

`Tiny` measures a smooth jet at given order along particular
directions. `Like` records two bounded jets differing by a tiny jet:
this is preserved by operations like addition and
multiplication, and (under appropriate hypotheses) by inversion
or taking a square root. `Split` is a calculation aid when
doing spin expansions modulo quadratic errors (also through jets).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

section

open Filter

section

variable [Zoom]

theorem near_nonzero {x : K} (h : x ≠ 0) : ∀ᶠ y in nhdsZ x, y ≠ 0 :=
  let ⟨p, l⟩ := exists_low h
  (eventually_high_nhdsZ p).mono fun _ hy e => by
    simpa [e] using hy.abs_lt l

theorem near_pos {x : K} (h : 0 < x) : ∀ᶠ y in nhdsZ x, 0 < y :=
  let ⟨p, l⟩ := exists_low h.ne'
  (eventually_high_nhdsZ p).mono fun _ hy => by
    simpa [abs_of_pos h] using (abs_lt.mp (hy.abs_lt l)).1

theorem exp_slope {x y : K} (hx : ExpOK x) (hy : ExpOK y) :
    K.exp x - K.exp y ≤ K.exp x * |x - y| := by
  rcases le_total x y with h|h
  · exact (sub_nonpos.mpr (K.exp_le_exp hy h)).trans
      (mul_nonneg (K.exp_nonneg hx) (abs_nonneg _))
  have p := ExpOK.of_nonpos (sub_nonpos.mpr h)
  have le := mul_le_mul_of_nonneg_left (K.add_one_le_exp p) (K.exp_nonneg hx)
  rw [← K.exp_add hx p, add_sub_cancel] at le
  rw [abs_of_nonneg (sub_nonneg.mpr h), ← neg_sub y, mul_neg]
  rwa [le_neg, neg_sub, le_sub_iff_add_le, ← mul_add_one]

end

section

variable {A : [Drop] → Type} [∀ [Drop], Prices A] [∀ [Drop], AddCommGroup A]

def Local (x : [Drop] → A) (P : [Drop] → A → Prop) : Prop :=
  Fell (∀ᶠ y in nhdsZ x, P y)

namespace Local

variable {x : [Drop] → A} {P Q : [Drop] → A → Prop}

theorem of_forall (h : ∀ [Drop] (y), P y) : Local x P :=
  Fell.of_forall (Eventually.of_forall h)

theorem mp (h : Local x P) (k : Local x (fun y => P y → Q y)) : Local x Q :=
  (Fell.and h k).mono fun e => e.1.mp e.2

theorem of_fell {q : [Drop] → Prop} (h : Fell q) : Local x (fun _ => q) :=
  h.mono fun h => Eventually.of_forall fun _ => h

variable [Overcast] [∀ [Drop], Module K A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]

theorem self (h : Local x P) : Fell (P x) := Fell.mono h fun h => of_eventually_nhdsZ h

theorem again (h : Local x P) : Local x (fun y => ∀ᶠ z in nhdsZ y, P z) :=
  Fell.mono h fun h => eventually_eventually_nhdsZ h

end Local

end

/-- Combine local facts to prove another. -/
scoped macro "hereof " "[" hs:term,* "]" : tactic => do
  let mut proof : Lean.Term ← `(Local.of_forall ?_)
  for h in hs.getElems do
    proof ← `(Local.mp $h $proof)
  `(tactic| refine $proof)

/-- A point together with directions for zoom differentiation.
First entry = innermost derivative. -/
structure Spot (A : [Drop] → Type) where
  x : [Drop] → A
  dirs : List ([Drop] → A)

namespace Spot

variable {A : [Drop] → Type}

def atPt (x : [Drop] → A) : Spot A := ⟨x, []⟩

def plus (w : Spot A) (v : [Drop] → A) : Spot A := ⟨w.x, v :: w.dirs⟩

@[elab_as_elim]
theorem induction {P : Spot A → Prop} (w)
    (zero : ∀ x, P (atPt x)) (step : ∀ w v, P w → P (plus w v)) : P w := by
  obtain ⟨x, d⟩ := w
  induction d with
  | nil => exact zero x
  | cons v d ih => exact step _ v ih

end Spot

variable [Overcast]
variable {A B : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A]
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]

/-- All mixed derivatives for sublists, including empty, are O(r).
Bundles local holomorphy in the zoom sense. Neither the directions
nor r need be bounded. -/
def Tiny (w : Spot A) (r : HK) (f : [Drop] → A → B) : Prop :=
  go w.x r w.dirs f
where
  go (x : [Drop] → A) (r : HK) :
      List ([Drop] → A) → ([Drop] → A → B) → Prop
  | [], f => Fell (HolAt f x) ∧ size (f x) ≲ᶜ r
  | v :: d, f => go x r d f ∧ go x r d (fun y => difZ f y v)

abbrev Tame (w : Spot A) := Tiny (B := B) w 1

variable {w : Spot A} {x v : [Drop] → A} {r s : HK} {f g : [Drop] → A → B}

theorem tiny_pt : Tiny (.atPt x) r f ↔ Fell (HolAt f x) ∧ size (f x) ≲ᶜ r := .rfl

theorem tiny_plus : Tiny (w.plus v) r f ↔ Tiny w r f ∧ Tiny w r (fun y => difZ f y v) := .rfl

attribute [irreducible] Tiny

namespace Tiny

theorem down (h : Tiny (w.plus v) r f) : Tiny w r f := (tiny_plus.mp h).1

theorem dif (h : Tiny (w.plus v) r f) : Tiny w r (fun y => difZ f y v) := (tiny_plus.mp h).2

theorem pt (h : Tiny w r f) : Tiny (.atPt w.x) r f := by
  induction w using Spot.induction with
  | zero => exact h
  | step _ _ ih => exact ih h.down

theorem bound (h : Tiny w r f) : size (f w.x) ≲ᶜ r := (tiny_pt.mp h.pt).2

theorem hol (h : Tiny w r f) : Fell (HolAt f w.x) := (tiny_pt.mp h.pt).1

theorem mono (h : Tiny w r f) (k : r ≲ᶜ s) : Tiny w s f := by
  induction w using Spot.induction generalizing f with
  | zero => exact tiny_pt.mpr ⟨h.hol, h.bound.trans k⟩
  | step w v ih => exact tiny_plus.mpr ⟨ih h.down, ih h.dif⟩

variable [∀ [Drop], Cart A]

theorem germ (h : Tiny w r f) : Local w.x (HolAt f) := h.hol.mono fun a => a.eventually

theorem congr (h : Tiny w r f) (e : Local w.x (fun y => f y = g y)) : Tiny w r g := by
  induction w using Spot.induction generalizing f g with
  | zero =>
    rw [tiny_pt]
    refine ⟨(h.hol.and e).mono (fun p => p.1.congr p.2), CBound.trans (.of_le ?_) h.bound⟩
    exact e.self.mono fun eq => le_of_eq (congrArg (fun a => |size a|) eq.symm)
  | step w v ih =>
    rw [tiny_plus]
    refine ⟨ih h.down e, ih h.dif ?_⟩
    hereof [e.again]
    exact fun _ eq => difZ_congr eq _

variable [GenericTheory]

theorem const {b : [Drop] → B} (h : size b ≲ᶜ r) : Tiny w r (fun _ => b) := by
  induction w using Spot.induction generalizing b with
  | zero => exact tiny_pt.mpr ⟨.of_forall (HolAt.const _), h⟩
  | step w v ih =>
    refine tiny_plus.mpr ⟨ih h, (ih (b := 0) ?_).congr (Local.of_forall ?_)⟩
    · simp only [Cart.size_zero]
      cost []
    · exact fun _ => (difZ_const ..).symm

theorem zero : Tiny w r (fun _ => (0 : B)) := .const (by simp only [Cart.size_zero]; cost [])

variable [ArcTheory]

theorem add (h : Tiny w r f) (k : Tiny w r g) :
    Tiny w r (fun y => f y + g y) := by
  induction w using Spot.induction generalizing f g with
  | zero x =>
    refine tiny_pt.mpr ⟨(h.hol.and k.hol).mono (fun p => p.1.add p.2), ?_⟩
    have e : Fell (0 ≤ size (f x + g x) ∧ size (f x + g x) ≤ size (f x) + size (g x)) :=
      .of_forall ⟨Cart.size_nonneg _, Cart.size_add_le _ _⟩
    have h₁ := (tiny_pt.mp h).2
    have h₂ := (tiny_pt.mp k).2
    cost [h₁, h₂, e]
  | step w v ih =>
    refine tiny_plus.mpr ⟨ih h.down k.down, (ih h.dif k.dif).congr ?_⟩
    hereof [h.germ, k.germ]
    exact fun _ a b => (a.difZ_add b v).symm

theorem smul {a : [Drop] → A → K} (h : Tiny w r a) (k : Tiny w s f) :
    Tiny w (r * s) (fun y => a y • f y) := by
  induction w using Spot.induction generalizing a f with
  | zero x =>
    refine tiny_pt.mpr ⟨(h.hol.and k.hol).mono (fun p => p.1.smul p.2), ?_⟩
    have h₁ := (tiny_pt.mp h).2
    have h₂ := (tiny_pt.mp k).2
    simp only [Cart.size_k] at h₁
    simp only [Cart.size_smul]
    cost [h₁, h₂]
  | step w v ih =>
    refine tiny_plus.mpr ⟨ih h.down k.down,
      ((ih h.dif k.down).add (ih h.down k.dif)).congr ?_⟩
    hereof [h.germ, k.germ]
    exact fun _ a b => (a.difZ_smul b v).symm

theorem neg (h : Tiny w r f) : Tiny w r (fun y => -f y) := by
  have c : Tiny w 1 (fun _ => (-1 : K)) :=
    .const (by simp only [Cart.size_k]; cost [])
  simpa only [one_mul, neg_smul, one_smul] using c.smul h

theorem sub (h : Tiny w r f) (k : Tiny w r g) : Tiny w r (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

variable {ι : Type}

theorem sums {u : Finset ι} {b : [Drop] → A → ι → B}
    (h : ∀ i, Tiny w r (fun y => b y i)) : Tiny w r (fun y => ∑ i ∈ u, b y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i u ni ih => simpa only [Finset.sum_insert ni] using (h i).add ih

variable {C : [Drop] → Type}
    [∀ [Drop], AddCommGroup C] [∀ [Drop], Module K C]
    [∀ [Drop], Prices C] [∀ [Drop], Arcs C] [∀ [Drop], Cart C]

theorem linear (h : Tiny w r f) (L : [Drop] → B →ₗ[K] C)
    (bound : ∀ [Drop] b, size (L b) ≤ size b) : Tiny w r (fun y => L (f y)) := by
  induction w using Spot.induction generalizing f with
  | zero x =>
    refine tiny_pt.mpr ⟨h.hol.mono (fun c => c.linear L),
      CBound.trans (.of_le ?_) (tiny_pt.mp h).2⟩
    exact .of_forall ((abs_of_nonneg (Cart.size_nonneg _)).trans_le
      ((bound _).trans (le_abs_self _)))
  | step w v ih =>
    refine tiny_plus.mpr ⟨ih h.down, (ih h.dif).congr ?_⟩
    hereof [h.germ]
    exact fun _ a => (a.difZ_linear L v).symm

theorem fst {b : [Drop] → A → B × C} (h : Tiny w r b) :
    Tiny w r (fun y => (b y).1) :=
  h.linear (LinearMap.fst K B C) fun _ => BigZ.size_fst_le _

theorem snd {b : [Drop] → A → B × C} (h : Tiny w r b) :
    Tiny w r (fun y => (b y).2) :=
  h.linear (LinearMap.snd K B C) fun _ => BigZ.size_snd_le _

theorem pair {g : [Drop] → A → C} (h : Tiny w r f) (k : Tiny w r g) :
    Tiny w r (fun y => (f y, g y)) := by
  have a := h.linear (LinearMap.inl K B C) fun _ =>
    BigZ.size_prod_le le_rfl (Cart.size_zero.trans_le (Cart.size_nonneg _))
  have b := k.linear (LinearMap.inr K B C) fun _ =>
    BigZ.size_prod_le (Cart.size_zero.trans_le (Cart.size_nonneg _)) le_rfl
  refine (a.add b).congr (.of_forall ?_)
  intro _ _
  simp

variable [Finite ι]

theorem apply {b : [Drop] → A → ι → B} (h : Tiny w r b) (i : [Drop] → ι) :
    Tiny w r (fun y => b y i) :=
  h.linear (LinearMap.proj i) fun x => BigZ.size_apply_le x i

theorem pi {b : [Drop] → A → ι → B}
    (h : ∀ i, Tiny w r (fun y => b y i)) : Tiny w r b := by
  classical
  let _ := Fintype.ofFinite ι
  refine (sums (u := Finset.univ) (fun i =>
    (h i).linear (LinearMap.single K (fun _ => B) i)
      (fun _ => (BigZ.size_single ..).le))).congr (.of_forall ?_)
  intro _ _
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end Tiny

/-! ## Pairs of neighboring jets -/

/-- Two tame jets that differ by order r. -/
structure Like (w : Spot A) (r : HK) (f g : [Drop] → A → B) : Prop where
  fstT : Tame w f
  sndT : Tame w g
  diff : Tiny w r (fun y => f y - g y)

theorem Like.down (h : Like (w.plus v) r f g) : Like w r f g :=
  ⟨h.fstT.down, h.sndT.down, h.diff.down⟩

theorem Like.mono (h : Like w r f g) (k : r ≲ᶜ s) : Like w s f g :=
  ⟨h.fstT, h.sndT, h.diff.mono k⟩

theorem like_pt : Like (.atPt x) r f g ↔
    Fell (HolAt f x) ∧ Fell (HolAt g x) ∧ size (f x) ≲ᶜ 1 ∧ size (g x) ≲ᶜ 1 ∧
      size (f x - g x) ≲ᶜ r := by
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨a.hol, b.hol, a.bound, b.bound, c.bound⟩
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨tiny_pt.mpr ⟨a, c⟩, tiny_pt.mpr ⟨b, d⟩,
      tiny_pt.mpr ⟨(a.and b).mono (fun p => p.1.sub p.2), e⟩⟩

variable [∀ [Drop], Cart A] {a b : [Drop] → A → K}

theorem Like.congr {f' g' : [Drop] → A → B} (h : Like w r f g)
    (e : Local w.x (fun y => f y = f' y))
    (d : Local w.x (fun y => g y = g' y)) : Like w r f' g' := by
  refine ⟨h.fstT.congr e, h.sndT.congr d, h.diff.congr ?_⟩
  hereof [e, d]
  exact fun _ => congrArg₂ _

theorem Like.congrRight {g' : [Drop] → A → B} (h : Like w s f g) (e : ∀ [Drop] y, g y = g' y) :
    Like w s f g' := h.congr (.of_forall fun _ => rfl) (.of_forall e)

theorem Like.congrLeft {f' : [Drop] → A → B} (h : Like w s f g) (e : ∀ [Drop] y, f y = f' y) :
    Like w s f' g := h.congr (.of_forall e) (.of_forall fun _ => rfl)

theorem Like.dif [ArcTheory] (h : Like (w.plus v) r f g) :
    Like w r (fun y => difZ f y v) (fun y => difZ g y v) := by
  refine ⟨h.fstT.dif, h.sndT.dif, h.diff.dif.congr ?_⟩
  hereof [h.fstT.germ, h.sndT.germ]
  exact fun _ p q => p.difZ_sub q v

theorem like_plus [ArcTheory] : Like (w.plus v) r f g ↔
    Like w r f g ∧ Like w r (fun y => difZ f y v) (fun y => difZ g y v) := by
  refine ⟨fun h => ⟨h.down, h.dif⟩, ?_⟩
  rintro ⟨h, d⟩
  refine ⟨tiny_plus.mpr ⟨h.fstT, d.fstT⟩, tiny_plus.mpr ⟨h.sndT, d.sndT⟩,
    tiny_plus.mpr ⟨h.diff, d.diff.congr ?_⟩⟩
  hereof [h.fstT.germ, h.sndT.germ]
  exact fun _ p q => (p.difZ_sub q v).symm

variable [GenericTheory]

theorem Tiny.like (h : Tame w f) (r : HK) : Like w r f f :=
  ⟨h, h, by simp only [sub_self]; exact Tiny.zero⟩

theorem Like.const {b : [Drop] → B} (h : size b ≲ᶜ 1) :
    Like w r (fun _ => b) (fun _ => b) := (Tiny.const h).like r

theorem Like.constK (c : HK) (h : c ≲ᶜ 1) :
    Like w r (fun _ => c) (fun _ => c) :=
  .const (by simp only [Cart.size_k]; cost [h])

theorem Tiny.constK (c : HK) (h : c ≲ᶜ 1) : Tame w (fun _ => c) :=
  (Like.constK (r := 1) c h).fstT

namespace Like

theorem zero : Like w s (fun _ => (0 : B)) (fun _ => (0 : B)) := Tiny.zero.like s

theorem one : Like w s (fun _ => (1 : K)) (fun _ => (1 : K)) := .constK 1 (by cost [])

theorem two : Like w r (fun _ => (2 : K)) (fun _ => 2) :=
  .constK _ (by cost [])

theorem three : Like w r (fun _ => (3 : K)) (fun _ => 3) :=
  .constK _ (by cost [])

theorem sqrt3 : Like w r (fun _ => K.sqrt 3) (fun _ => K.sqrt 3) :=
  .constK _ (by cost [])

theorem sqrt27 : Like w r (fun _ => K.sqrt 27) (fun _ => K.sqrt 27) :=
  .constK _ (by cost [])

end Like

variable [ArcTheory]

theorem Tiny.smulR (h : Tiny w r a) (k : Tame w f) :
    Tiny w r (fun y => a y • f y) :=
  (h.smul k).mono (by cost [])

theorem Tiny.smulL (h : Tame w a) (k : Tiny w r f) :
    Tiny w r (fun y => a y • f y) :=
  (h.smul k).mono (by cost [])

theorem Tiny.times (h : Tiny w r f) (c : HK) :
    Tiny w (c * r) (fun y => c • f y) :=
  .smul (.const (by simp only [Cart.size_k]; cost [])) h

theorem Tiny.scale (h : Tame w f) (c : HK) : Tiny w c (fun y => c • f y) :=
  (h.times c).mono (by cost [])

theorem Like.of_left (hr : r ≲ᶜ 1) (h : Tame w f) (e : Tiny w r (fun y => f y - g y)) :
    Like w r f g :=
  ⟨h, (h.sub (e.mono hr)).congr (.of_forall fun _ => sub_sub_cancel ..), e⟩

theorem Like.of_right (hr : r ≲ᶜ 1) (h : Tame w g) (e : Tiny w r (fun y => f y - g y)) :
    Like w r f g :=
  ⟨((e.mono hr).add h).congr (.of_forall fun _ => sub_add_cancel ..), h, e⟩

namespace Like

theorem symm (h : Like w r f g) : Like w r g f :=
  ⟨h.sndT, h.fstT, by simpa only [neg_sub] using h.diff.neg⟩

theorem trans {i : [Drop] → A → B} (h : Like w r f g) (k : Like w r g i) :
    Like w r f i :=
  ⟨h.fstT, k.sndT, by simpa only [sub_add_sub_cancel] using h.diff.add k.diff⟩

theorem add {f' g' : [Drop] → A → B} (h : Like w r f g) (k : Like w r f' g') :
    Like w r (fun y => f y + f' y) (fun y => g y + g' y) :=
  ⟨h.fstT.add k.fstT, h.sndT.add k.sndT,
    (h.diff.add k.diff).congr (.of_forall fun _ => sub_add_sub_comm ..)⟩

theorem smul (h : Like w r a b) (k : Like w r f g) :
    Like w r (fun y => a y • f y) (fun y => b y • g y) := by
  refine ⟨h.fstT.smulR k.fstT, h.sndT.smulR k.sndT, ?_⟩
  simpa only [sub_smul, smul_sub, sub_add_sub_cancel] using
    (h.diff.smulR k.fstT).add (h.sndT.smulL k.diff)

theorem mul {a' b' : [Drop] → A → K} (h : Like w r a b) (k : Like w r a' b') :
    Like w r (fun y => a y * a' y) (fun y => b y * b' y) :=
  h.smul k

theorem neg (h : Like w r f g) : Like w r (fun y => -f y) (fun y => -g y) :=
  ⟨h.fstT.neg, h.sndT.neg, h.diff.neg.congr (.of_forall fun _ => by abel)⟩

theorem sub {f' g' : [Drop] → A → B} (h : Like w r f g) (k : Like w r f' g') :
    Like w r (fun y => f y - f' y) (fun y => g y - g' y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

variable {C : [Drop] → Type}
    [∀ [Drop], AddCommGroup C] [∀ [Drop], Module K C]
    [∀ [Drop], Prices C] [∀ [Drop], Arcs C] [∀ [Drop], Cart C]

theorem fst {f g : [Drop] → A → B × C} (h : Like w r f g) :
    Like w r (fun y => (f y).1) (fun y => (g y).1) :=
  ⟨h.fstT.fst, h.sndT.fst, h.diff.fst⟩

theorem snd {f g : [Drop] → A → B × C} (h : Like w r f g) :
    Like w r (fun y => (f y).2) (fun y => (g y).2) :=
  ⟨h.fstT.snd, h.sndT.snd, h.diff.snd⟩

theorem pair {f' g' : [Drop] → A → C} (h : Like w r f g) (k : Like w r f' g') :
    Like w r (fun y => (f y, f' y)) (fun y => (g y, g' y)) :=
  ⟨h.fstT.pair k.fstT, h.sndT.pair k.sndT, h.diff.pair k.diff⟩

variable {ι : Type} {u v : [Drop] → A → ι → B}

theorem apply [Finite ι] (h : Like w r u v) (i : [Drop] → ι) :
    Like w r (fun y => u y i) (fun y => v y i) :=
  ⟨h.fstT.apply i, h.sndT.apply i, h.diff.apply i⟩

theorem pi [Finite ι] (h : ∀ i, Like w r (fun y => u y i) (fun y => v y i)) : Like w r u v :=
  ⟨Tiny.pi (fun i => (h i).fstT), Tiny.pi (fun i => (h i).sndT), Tiny.pi (fun i => (h i).diff)⟩

theorem sum [Fintype ι] (h : ∀ i, Like w r (fun y => u y i) (fun y => v y i)) :
    Like w r (fun y => ∑ i, u y i) (fun y => ∑ i, v y i) :=
  ⟨Tiny.sums (fun i => (h i).fstT), Tiny.sums (fun i => (h i).sndT),
    by simp only [← Finset.sum_sub_distrib]; exact Tiny.sums (fun i => (h i).diff)⟩

end Like

/-! ## Elementary scalar functions -/

omit [∀ [Drop], Cart A] [ArcTheory] in
theorem tiny_k : Tiny (.atPt x) r a ↔ Fell (HolAt a x) ∧ a x ≲ᶜ r := by
  rw [tiny_pt]
  simp only [Cart.size_k]
  exact and_congr_right' (by cost! [])

omit [∀ [Drop], Cart A] [ArcTheory] in
theorem Tiny.val (h : Tiny w r a) : a w.x ≲ᶜ r := (tiny_k.mp h.pt).2

omit [∀ [Drop], Cart A] [ArcTheory] in
theorem like_k : Like (.atPt x) r a b ↔
    Fell (HolAt a x) ∧ Fell (HolAt b x) ∧ a x ≲ᶜ 1 ∧ b x ≲ᶜ 1 ∧ a x - b x ≲ᶜ r := by
  rw [like_pt]
  simp only [Cart.size_k]
  exact and_congr_right' (and_congr_right' (by cost! []))

omit [GenericTheory] in
theorem Tiny.nz (h : Tiny w r a) (lo : 1 ≲ᶜ a w.x) :
    Local w.x (fun y => a y ≠ 0) :=
  let nz : Fell (a w.x ≠ 0) := by cost [lo]
  (h.hol.and nz).mono fun p => p.1.contAtZ.tendsto.eventually (near_nonzero p.2)

theorem Like.inv (h : Like w r a b) (la : 1 ≲ᶜ a w.x) (lb : 1 ≲ᶜ b w.x) :
    Like w r (fun y => (a y)⁻¹) (fun y => (b y)⁻¹) := by
  have ea := h.fstT.nz la
  have eb := h.sndT.nz lb
  induction w using Spot.induction with
  | zero x =>
    obtain ⟨ha, hb, _, _, d⟩ := like_k.mp h
    change 1 ≲ᶜ a x at la
    change 1 ≲ᶜ b x at lb
    refine like_k.mpr ⟨(ha.and ea.self).mono (fun p => p.1.inv p.2),
      (hb.and eb.self).mono (fun p => p.1.inv p.2), ?_⟩
    have e : Fell ((a x)⁻¹ - (b x)⁻¹ = (-(a x - b x)) / (a x * b x)) :=
      (ea.self.and eb.self).mono fun p => by rw [neg_sub]; exact inv_sub_inv p.1 p.2
    cost [e, d, la, lb]
  | step w v ih =>
    have j := ih h.down la lb ea eb
    refine like_plus.mpr ⟨j, (h.dif.neg.mul (j.mul j)).congr ?_ ?_⟩
    · hereof [h.fstT.germ, ea]
      intro _ y p q
      rw [p.difZ_inv q]
      simp only [div_eq_mul_inv, mul_inv_rev, sq]
    · hereof [h.sndT.germ, eb]
      intro _ y p q
      rw [p.difZ_inv q]
      simp only [div_eq_mul_inv, mul_inv_rev, sq]

omit [GenericTheory] in
theorem Tiny.pos (h : Tiny w r a) (pos : Fell (0 < a w.x)) : Local w.x (fun y => 0 < a y) :=
  (h.hol.and pos).mono fun p => p.1.contAtZ.tendsto.eventually (near_pos p.2)

theorem Like.div {a' b' : [Drop] → A → K} (h : Like w r a b) (k : Like w r a' b')
    (la : 1 ≲ᶜ a' w.x) (lb : 1 ≲ᶜ b' w.x) :
    Like w r (fun y => a y / a' y) (fun y => b y / b' y) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv la lb)

variable [ElemTheory]

theorem Like.sqrt (h : Like w r a b) (pa : Fell (0 < a w.x)) (pb : Fell (0 < b w.x))
    (la : 1 ≲ᶜ a w.x) (lb : 1 ≲ᶜ b w.x) :
    Like w r (fun y => K.sqrt (a y)) (fun y => K.sqrt (b y)) := by
  induction w using Spot.induction with
  | zero x =>
    obtain ⟨ha, hb, sa, sb, d⟩ := like_k.mp h
    rw [like_k]
    refine ⟨(ha.and pa).mono ?_, (hb.and pb).mono ?_, ?_⟩
    · rintro _ ⟨a, p⟩
      obtain ⟨_, l⟩ := exists_low p.ne'
      exact ((hol_sqrt l).at_disc mem_disc_self).comp a
    · rintro _ ⟨b, p⟩
      obtain ⟨_, l⟩ := exists_low p.ne'
      exact ((hol_sqrt l).at_disc mem_disc_self).comp b
    · simp only [Spot.atPt] at pa pb la lb
      have e : Fell ((K.sqrt (a x) - K.sqrt (b x)) * (K.sqrt (a x) + K.sqrt (b x)) = a x - b x) :=
        (pa.and pb).mono fun p => by rw [mul_comm, ← sq_sub_sq, K.sq_sqrt p.1.le, K.sq_sqrt p.2.le]
      exact ⟨by cost [pa, sa], by cost [pb, sb], by cost [pa, pb, la, e, d]⟩
  | step w v ih =>
    simp only [Spot.plus] at pa pb la lb
    have j := ih h.down pa pb la lb
    refine like_plus.mpr ⟨j, (h.dif.div ((constK 2 (by cost [])).mul j)
      (by cost [pa, la]) (by cost [pb, lb])).congr ?_ ?_⟩
    · hereof [h.fstT.germ, h.fstT.pos pa]
      exact fun _ p q => ((p.hasDifZ v).sqrt q).difZ.symm
    · hereof [h.sndT.germ, h.sndT.pos pb]
      exact fun _ p q => ((p.hasDifZ v).sqrt q).difZ.symm

theorem Like.trig (h : Like w r a b) :
    Like w r (fun y => K.cos (a y)) (fun y => K.cos (b y)) ∧
    Like w r (fun y => K.sin (a y)) (fun y => K.sin (b y)) := by
  induction w using Spot.induction with
  | zero x =>
    obtain ⟨ha, hb, _, _, d⟩ := like_k.mp h
    constructor
    · exact like_k.mpr ⟨ha.mono (fun p => ((hol_cos _).at_disc mem_disc_self).comp p),
        hb.mono (fun p => ((hol_cos _).at_disc mem_disc_self).comp p),
        by cost! [], by cost! [],
        (CBound.of_le (.of_forall (K.abs_cos_sub_cos_le ..))).trans d⟩
    · exact like_k.mpr ⟨ha.mono (fun p => ((hol_sin _).at_disc mem_disc_self).comp p),
        hb.mono (fun p => ((hol_sin _).at_disc mem_disc_self).comp p),
        by cost! [], by cost! [],
        (CBound.of_le (.of_forall (K.abs_sin_sub_sin_le ..))).trans d⟩
  | step w v ih =>
    obtain ⟨c, s⟩ := ih h.down
    refine ⟨like_plus.mpr ⟨c, (s.neg.mul h.dif).congr ?_ ?_⟩,
      like_plus.mpr ⟨s, (c.mul h.dif).congr ?_ ?_⟩⟩
    · hereof [h.fstT.germ]; exact fun _ p => (p.hasDifZ v).cos.difZ.symm
    · hereof [h.sndT.germ]; exact fun _ p => (p.hasDifZ v).cos.difZ.symm
    · hereof [h.fstT.germ]; exact fun _ p => (p.hasDifZ v).sin.difZ.symm
    · hereof [h.sndT.germ]; exact fun _ p => (p.hasDifZ v).sin.difZ.symm

omit [ArcTheory] [GenericTheory] [ElemTheory] in
theorem exp_bound {z : HK} (h : z ≲ᶜ 1) : Fell (ExpOK z) ∧ K.exp z ≲ᶜ 1 := by
  obtain ⟨c, _, l⟩ := h
  have e : Fell (z ≤ K.real c) := l.mono fun p => (le_abs_self _).trans (by simpa using p)
  refine ⟨e.mono (fun q => (ExpOK.real c).of_le q),
    Real.exp c, Real.exp_pos c, e.mono ?_⟩
  intro _ q
  simpa only [abs_of_nonneg (K.exp_nonneg ((ExpOK.real c).of_le q)),
    K.exp_real, abs_one, mul_one] using K.exp_le_exp (.real c) q

omit [GenericTheory] [ElemTheory] in
theorem ex_germ (h : Fell (HolAt a x)) (k : a x ≲ᶜ 1) :
    Local x (fun y => ExpOK (a y)) :=
  (h.and (exp_bound k).1).mono fun p =>
    p.1.contAtZ.tendsto.eventually
      ((eventually_high_nhdsZ 0).mono fun _ q => p.2.disc q)

theorem Like.exp (h : Like w r a b) :
    Like w r (fun y => K.exp (a y)) (fun y => K.exp (b y)) := by
  induction w using Spot.induction with
  | zero x =>
    obtain ⟨ha, hb, sa, sb, d⟩ := like_k.mp h
    obtain ⟨ea, la⟩ := exp_bound sa
    obtain ⟨eb, lb⟩ := exp_bound sb
    refine like_k.mpr ⟨(ha.and ea).mono (fun p => ((hol_exp p.2).at_disc mem_disc_self).comp p.1),
      (hb.and eb).mono (fun p => ((hol_exp p.2).at_disc mem_disc_self).comp p.1), la, lb, ?_⟩
    have e : Fell (
      K.exp (a x) - K.exp (b x) ≤ K.exp (a x) * |a x - b x| ∧
      K.exp (b x) - K.exp (a x) ≤ K.exp (b x) * |a x - b x|) :=
        (ea.and eb).mono fun p => ⟨exp_slope p.1 p.2, by rw [abs_sub_comm]; exact exp_slope p.2 p.1⟩
    cost [e, d, la, lb]
  | step w v ih =>
    have j := ih h.down
    refine like_plus.mpr ⟨j, (j.mul h.dif).congr ?_ ?_⟩
    · hereof [h.fstT.germ, ex_germ h.fstT.hol h.fstT.val]
      exact fun _ p q => ((p.hasDifZ v).exp q).difZ.symm
    · hereof [h.sndT.germ, ex_germ h.sndT.hol h.sndT.val]
      exact fun _ p q => ((p.hasDifZ v).exp q).difZ.symm

/-! ## Affine pullback to a new Spot -/

omit [ElemTheory] [GenericTheory]
variable {X : [Drop] → Type}
    [∀ [Drop], AddCommGroup X] [∀ [Drop], Module K X]
    [∀ [Drop], Prices X] [∀ [Drop], Arcs X] [∀ [Drop], Cart X]

def Spot.map (i : Spot X) (φ φ' : [Drop] → X → A) : Spot A :=
  ⟨φ i.x, i.dirs.map (fun v [d : Drop] => φ' (@v d))⟩

theorem Tiny.pull {φ φ' : [Drop] → X → A}
    (hol : ∀ [Drop] y, HolAt φ y)
    (der : ∀ [Drop] y v, HasDifZ φ y v (φ' v))
    {i : Spot X} (h : Tiny (i.map φ φ') r f) :
    Tiny i r (fun y => f (φ y)) := by
  induction i using Spot.induction generalizing f with
  | zero => exact tiny_pt.mpr ⟨h.hol.mono (fun p => p.comp (hol _)), h.bound⟩
  | step i v ih =>
    change Tiny ((i.map φ φ').plus (φ' v)) r f at h
    refine tiny_plus.mpr ⟨ih h.down, (ih h.dif).congr ?_⟩
    refine h.hol.mono fun p =>
      ((hol i.x).contAtZ.tendsto.eventually p.eventually).mono fun y g =>
        ((der y v).comp g).difZ.symm

theorem Like.pull {φ φ' : [Drop] → X → A}
    (hol : ∀ [Drop] y, HolAt φ y)
    (der : ∀ [Drop] y v, HasDifZ φ y v (φ' v))
    {i : Spot X} (h : Like (i.map φ φ') r f g) :
    Like i r (fun y => f (φ y)) (fun y => g (φ y)) :=
  ⟨h.fstT.pull hol der, h.sndT.pull hol der, h.diff.pull hol der⟩

end

/-!
## First-order jet expansion
-/

variable [Overcast]
variable {A B : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]

/-- First-order expansion in the spin. Store tameness, but don't
require an explicit bound on s (the product of s and the first-order
coefficient must be tame anyway). -/
structure Split (w : Spot A) (s : HK) (x f g : [Drop] → A → B) : Prop where
  base : Tame w f
  lin : Tame w g
  like : Like w (s^2) x (fun y => f y + s • g y)

variable {w : Spot A} {s : HK} {x x' f f' g g' : [Drop] → A → B}

theorem Split.congr (h : Split w s x f g)
    (e : Local w.x fun y => x y = x' y ∧ f y = f' y ∧ g y = g' y) :
    Split w s x' f' g' := by
  refine ⟨h.base.congr ?_, h.lin.congr ?_, h.like.congr ?_ ?_⟩ <;> hereof [e]
  · exact fun _ => And.left ∘ And.right
  · exact fun _ => And.right ∘ And.right
  · exact fun _ => And.left
  intro _ y p
  rw [p.2.1, p.2.2]

theorem Split.coeffs (h : Split w s x f g)
    (e : Local w.x fun y => f y = f' y ∧ g y = g' y) :
    Split w s x f' g' := by
  apply h.congr
  hereof [e]
  exact fun _ a => ⟨rfl, a⟩

variable [GenericTheory]

theorem Tiny.split (h : Tame w f) (s : HK) : Split w s f f (fun _ => 0) :=
  ⟨h, Tiny.zero, by simp only [smul_zero, add_zero]; exact h.like _⟩

theorem Split.constK (c : HK) (h : c ≲ᶜ 1) :
    Split w s (fun _ => c) (fun _ => c) (fun _ => 0) :=
  (Tiny.constK c h).split s

variable [ArcTheory]

theorem Split.constant (h : Split w s x f g) (hr : s ≲ᶜ 1) : Like w s x f := by
  refine (h.like.mono (by cost [hr])).trans (.of_right hr h.base ?_)
  simp only [add_sub_cancel_left]
  exact h.lin.scale _

namespace Split
open scoped ZoomCalc.KRing KArith.Vector

theorem step (h : Split w s x f g) : Tame w (fun y => s • g y) :=
  (h.like.sndT.sub h.base).congr (.of_forall fun _ => add_sub_cancel_left ..)

theorem add (h : Split w s x f g) (k : Split w s x' f' g') :
    Split w s (fun y => x y + x' y) (fun y => f y + f' y) (fun y => g y + g' y) :=
  ⟨h.base.add k.base, h.lin.add k.lin, (h.like.add k.like).congrRight fun _ => by kmodule K⟩

theorem sub (h : Split w s x f g) (k : Split w s x' f' g') :
    Split w s (fun y => x y - x' y) (fun y => f y - f' y) (fun y => g y - g' y) :=
  ⟨h.base.sub k.base, h.lin.sub k.lin, (h.like.sub k.like).congrRight fun _ => by kmodule K⟩

theorem neg (h : Split w s x f g) :
    Split w s (fun y => -x y) (fun y => -f y) (fun y => -g y) :=
  ⟨h.base.neg, h.lin.neg, h.like.neg.congrRight fun _ => by kmodule K⟩

variable {z z' a a' b b' : [Drop] → A → K}

theorem smul (h : Split w s z a b) (k : Split w s x f g) :
    Split w s (fun y => z y • x y) (fun y => a y • f y)
      (fun y => b y • f y + a y • g y) := by
  refine ⟨h.base.smulL k.base, (h.lin.smulL k.base).add (h.base.smulL k.lin),
    (h.like.smul k.like).trans ⟨h.like.sndT.smulL k.like.sndT, ?_, ?_⟩⟩
  · refine ((h.base.smulL k.base).add ((h.step.smulL k.base).add
      (h.base.smulL k.step))).congr (.of_forall fun _ => ?_)
    rw [smul_eq_mul]; kmodule K
  · have t : Tiny w (s^2) (fun _ => (s^2 : K)) :=
      .const (by simp only [Cart.size_k]; cost [])
    exact (t.smulR (h.lin.smulL k.lin)).congr (.of_forall fun _ => by rw [smul_eq_mul]; kmodule K)

theorem mul (h : Split w s z a b) (k : Split w s z' a' b') :
    Split w s (fun y => z y * z' y) (fun y => a y * a' y)
      (fun y => b y * a' y + a y * b' y) := h.smul k

variable {ι : Type}
    {u v j : [Drop] → A → ι → B}

theorem apply [Finite ι] (h : Split w s u v j) (i : [Drop] → ι) :
    Split w s (fun y => u y i) (fun y => v y i) (fun y => j y i) :=
  ⟨h.base.apply i, h.lin.apply i, h.like.apply i⟩

theorem pi [Finite ι] (h : ∀ i, Split w s (fun y => u y i) (fun y => v y i) (fun y => j y i)) :
    Split w s u v j :=
  ⟨Tiny.pi (fun i => (h i).base), Tiny.pi (fun i => (h i).lin), Like.pi fun i => (h i).like⟩

theorem sum [Fintype ι] (h : ∀ i, Split w s (fun y => u y i) (fun y => v y i) (fun y => j y i)) :
    Split w s (fun y => ∑ i, u y i) (fun y => ∑ i, v y i) (fun y => ∑ i, j y i) := by
  refine ⟨.sums fun i => (h i).base, .sums fun i => (h i).lin, ?_⟩
  exact (Like.sum fun i => (h i).like).congrRight fun _ => by
    rw [Finset.sum_add_distrib, Finset.smul_sum]

omit [ArcTheory] in
theorem self (hs : s ≲ᶜ 1) :
    Split w s (fun _ => s) (fun _ => 0) (fun _ => 1) := by
  refine ⟨.zero, .const (by simp only [Cart.size_k]; cost []), ?_⟩
  simp only [smul_eq_mul, mul_one, zero_add]
  exact Like.constK _ hs

theorem inv (h : Split w s z a b) (lz : 1 ≲ᶜ z w.x) (la : 1 ≲ᶜ a w.x) :
    Split w s (fun y => (z y)⁻¹) (fun y => (a y)⁻¹) (fun y => -(a y)⁻¹^2 * b y) := by
  have i := (h.base.like s).inv la la |>.fstT
  have k : Split w s (fun y => (a y)⁻¹ + s * (-(a y)⁻¹^2 * b y))
       (fun y => (a y)⁻¹) (fun y => -(a y)⁻¹^2 * b y) := by
    have d : Tame w (fun y => -(a y)⁻¹^2) := by
      simp only [pow_two]
      exact (i.smulL i).neg
    have e := i.add (d.smulL h.step)
    refine ⟨i, d.smulL h.lin, Tiny.like (e.congr (.of_forall ?_)) _⟩
    exact fun _ => by kring
  have j := ((h.like.fstT.like (s^2)).inv lz lz).mul (h.mul k).like.symm
  refine ⟨k.base, k.lin, j.congr ?_ ?_⟩
  · hereof [h.base.nz la]
    intro _ y hy
    kring [hy]
  · hereof [h.like.fstT.nz lz]
    intro _ y hy
    kring [hy]

theorem div (h : Split w s z a b) (k : Split w s z' a' b')
    (lz : 1 ≲ᶜ z' w.x) (la : 1 ≲ᶜ a' w.x) :
    Split w s (fun y => z y / z' y) (fun y => a y / a' y)
      (fun y => b y / a' y + a y * (-(a' y)⁻¹^2 * b' y)) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv lz la)

variable {a'' : [Drop] → A → K}

theorem square (h : Split w s a a' a'') :
    Split w s (fun z => a z^2) (fun z => a' z^2) (fun z => 2 * a' z * a'' z) :=
  (h.mul h).congr (.of_forall fun _ => by constructor; kring; constructor <;> kring)

theorem div_const (h : Split w s a a' a'') (c : HK) (hc : c⁻¹ ≲ᶜ 1) :
    Split w s (fun z => a z / c) (fun z => a' z / c) (fun z => a'' z / c) := by
  simpa only [div_eq_mul_inv, mul_zero, add_zero] using h.mul (.constK _ hc)

end Split

/-! ## Matrix and vector operations -/

open Matrix (vecMulVec)

variable {n : ℕ}
  {a b c : [Drop] → A → K} {p q r : [Drop] → A → KV (n + 1)}
  {u v j u' v' j' : [Drop] → A → KV n}
  {m l d m' l' d' : [Drop] → A → KMat n n}

namespace Split

theorem tx (h : Split w s a b c) (k : Split w s u v j) :
    Split w s (fun y => ktx (a y) (u y)) (fun y => ktx (b y) (v y))
      (fun y => ktx (c y) (j y)) := by
  apply pi
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => simp only [ktx_succ]; exact k.apply i

theorem sp (h : Split w s p q r) :
    Split w s (fun y => ksp (p y)) (fun y => ksp (q y)) (fun y => ksp (r y)) :=
  .pi fun i => h.apply i.succ

theorem dot (h : Split w s u v j) (k : Split w s u' v' j') :
    Split w s (fun y => u y ⬝ᵥ u' y) (fun y => v y ⬝ᵥ v' y)
      (fun y => j y ⬝ᵥ v' y + v y ⬝ᵥ j' y) := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact .sum fun i => (h.apply i).mul (k.apply i)

theorem row (h : Split w s m l d) (i : [Drop] → Fin n) :
    Split w s (fun y => m y i) (fun y => l y i) (fun y => d y i) :=
  h.apply i

theorem matrix (h : ∀ i, Split w s (fun y => m y i) (fun y => l y i) (fun y => d y i)) :
    Split w s m l d :=
  pi h

theorem tr (h : Split w s m l d) :
    Split w s (fun y => (m y)ᵀ) (fun y => (l y)ᵀ) (fun y => (d y)ᵀ) :=
  matrix fun i => pi fun j => (h.row j).apply i

theorem dyad (h : Split w s u v j) (k : Split w s u' v' j') :
    Split w s (fun y => vecMulVec (u y) (u' y)) (fun y => vecMulVec (v y) (v' y))
      (fun y => vecMulVec (j y) (v' y) + vecMulVec (v y) (j' y)) :=
  matrix fun i => pi fun b => (h.apply i).mul (k.apply b)

theorem mm (h : Split w s m l d) (k : Split w s m' l' d') :
    Split w s (fun y => m y * m' y) (fun y => l y * l' y)
      (fun y => d y * l' y + l y * d' y) :=
  matrix fun i => pi fun j => (h.row i).dot (k.tr.row j)

theorem mv (h : Split w s m l d) (k : Split w s u v j) :
    Split w s (fun y => m y *ᵥ u y) (fun y => l y *ᵥ v y)
      (fun y => d y *ᵥ v y + l y *ᵥ j y) :=
  pi fun i => (h.row i).dot k

end Split

namespace Like

theorem tx (h : Like w s a b) (k : Like w s u v) :
    Like w s (fun y => ktx (a y) (u y)) (fun y => ktx (b y) (v y)) := by
  apply pi
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => simp only [ktx_succ]; exact k.apply i

theorem sp (h : Like w s p q) :
    Like w s (fun y => ksp (p y)) (fun y => ksp (q y)) :=
  .pi fun i => h.apply i.succ

theorem dot (h : Like w s u v) (k : Like w s u' v') :
    Like w s (fun y => u y ⬝ᵥ u' y) (fun y => v y ⬝ᵥ v' y) := by
  exact .sum fun i => (h.apply i).mul (k.apply i)

theorem row (h : Like w s m l) (i : [Drop] → Fin n) :
    Like w s (fun y => m y i) (fun y => l y i) :=
  h.apply i

theorem matrix (h : ∀ i, Like w s (fun y => m y i) (fun y => l y i)) :
    Like w s m l :=
  pi h

theorem tr (h : Like w s m l) :
    Like w s (fun y => (m y)ᵀ) (fun y => (l y)ᵀ) :=
  matrix fun i => pi fun j => (h.row j).apply i

theorem dyad (h : Like w s u v) (k : Like w s u' v') :
    Like w s (fun y => vecMulVec (u y) (u' y)) (fun y => vecMulVec (v y) (v' y)) :=
  matrix fun i => pi fun b => (h.apply i).mul (k.apply b)

theorem mm (h : Like w s m l) (k : Like w s m' l') :
    Like w s (fun y => m y * m' y) (fun y => l y * l' y) :=
  matrix fun i => pi fun j => (h.row i).dot (k.tr.row j)

theorem mv (h : Like w s m l) (k : Like w s u v) :
    Like w s (fun y => m y *ᵥ u y) (fun y => l y *ᵥ v y) :=
  pi fun i => (h.row i).dot k

theorem prod {ι : Type} {a b : [Drop] → A → ι → K} {t : Finset ι}
    (h : ∀ i, Like w s (fun y => a y i) (fun y => b y i)) :
    Like w s (fun y => ∏ i ∈ t, a y i) (fun y => ∏ i ∈ t, b y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | @insert i t hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem pow (h : Like w s a b) (i : ℕ) :
    Like w s (fun y => a y^i) (fun y => b y^i) := by
  induction i with
  | zero => simp only [pow_zero]; exact one
  | succ i ih => simp only [pow_succ]; exact ih.mul h

theorem det (h : Like w s m l) :
    Like w s (fun y => (m y).det) (fun y => (l y).det) := by
  simp only [Matrix.det_apply']
  refine sum fun σ => mul ?_ (prod fun i => (h.row (σ i)).apply i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
    simp [h]
  · exact one
  · exact one.neg

theorem single (i : Fin n) :
    Like w s (fun _ => (Pi.single i 1 : KV n)) (fun _ => (Pi.single i 1 : KV n)) := by
  apply pi
  intro j
  by_cases h : j = i
  · subst j; simp only [Pi.single_eq_same]; exact one
  · simp only [Pi.single_eq_of_ne h]; exact zero

theorem adj (h : Like w s m l) :
    Like w s (fun y => (m y).adjugate) (fun y => (l y).adjugate) := by
  refine matrix fun i => pi fun j => ?_
  simp only [Matrix.adjugate_apply]
  refine det (matrix fun k => ?_)
  by_cases e : k = j
  · subst k; simp only [Matrix.updateRow_self]; exact single i
  · simp only [Matrix.updateRow_ne e]; exact h.row k

theorem mi (h : Like w s m l) (hm : 1 ≲ᶜ (m w.x).det) (hl : 1 ≲ᶜ (l w.x).det) :
    Like w s (fun y => (m y)⁻¹) (fun y => (l y)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.det.inv hm hl).smul h.adj

theorem idmat : Like w s (fun _ => (1 : KMat n n)) (fun _ => 1) := by
  refine matrix fun i => pi fun j => ?_
  simp only [Matrix.one_apply]
  by_cases e : i = j
  · simp only [ite_eq_left e]; exact one
  · simp only [ite_eq_right e]; exact zero

end Like

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
