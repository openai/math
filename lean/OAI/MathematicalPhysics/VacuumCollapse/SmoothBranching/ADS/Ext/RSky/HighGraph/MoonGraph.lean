module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSkyCart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus

/-!
# Photon graph: the high-inclination parametric argument

This file works in K. `Film` is the invariant manifold in parametric
form, `Packet` the invariant graph; the invariance is up to high-price
errors. The parametrization uses a near-identity map on polar phase.
It will come from the canonical changes of variables in the
construction. We prove:

* `Film.packet` — graph presentation by near-identity inversion,
  preserving the approximate characteristic identity.
* `Contact.drift` etc. — obtain the characteristic identities,
  assuming the map is canonical and takes the Hamiltonian to toric
  normal form through first jet, up to errors.

Background and quantitative setting:

## Absolute size bounds

For coarse estimates on finite vectors in the zoom field, also near
graph inversion.

* `Box`, `Regular` — absolute and price estimates compatible with
  realization.
* `Near.inverse` — regular inversion if there is a collar. Use one fixed-point
  problem on a widened set, restricting to balls for existence.
* `Probe` — combinators for comparing scalar formulas through one
  derivative at pairs of points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HighGraph

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KSolve ZoomCalc.KGrow
section
open ZoomCalc Set Filter

variable [Zoom]

open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
section

variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {d e : K} {x y z : A} {a : K}

/-- Componentwise finite bound. -/
structure Box (d : K) (x : A) : Prop where
  nonneg : 0 ≤ d
  coord (i) : |Cart.coord x i| ≤ d

namespace Box

lemma mono (h : Box d x) (le : d ≤ e) : Box e x := ⟨h.nonneg.trans le, fun i => (h.coord i).trans le⟩

lemma zero (le : 0 ≤ d) : Box d (0 : A) := ⟨le, fun _ => by simpa⟩

lemma add (h : Box d x) (g : Box e y) : Box (d+e) (x+y) :=
  ⟨add_nonneg h.nonneg g.nonneg, fun i => by
    rw [map_add]; exact (abs_add_le ..).trans (add_le_add (h.coord i) (g.coord i))⟩

lemma neg (h : Box d x) : Box d (-x) :=
  ⟨h.nonneg, fun i => by rw [map_neg, Pi.neg_apply, abs_neg]; exact h.coord i⟩

lemma sub (h : Box d x) (g : Box e y) : Box (d+e) (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma symm (h : Box d (x-y)) : Box d (y-x) := neg_sub x y ▸ h.neg

lemma trans (h : Box d (x-y)) (g : Box e (y-z)) : Box (d+e) (x-z) :=
  sub_add_sub_cancel x y z ▸ h.add g

lemma of_sub (h : Box d (x-y)) (g : Box e y) : Box (d+e) x := sub_add_cancel x y ▸ h.add g

lemma scalar (h : |a| ≤ d) : Box d a := ⟨(abs_nonneg _).trans h, fun _ => h⟩

lemma k (h : Box d a) : |a| ≤ d := h.coord ()

lemma fst {p : A × B} (h : Box d p) : Box d p.1 := ⟨h.nonneg, fun i => h.coord (.inl i)⟩

lemma snd {p : A × B} (h : Box d p) : Box d p.2 := ⟨h.nonneg, fun i => h.coord (.inr i)⟩

lemma pair {y : B} (h : Box d x) (g : Box d y) : Box d (x, y) :=
  ⟨h.nonneg, fun i => match i with
    | .inl i => h.coord i
    | .inr i => g.coord i⟩

variable {ι : Type} [Finite ι] {p : ι → A}

lemma apply (h : Box d p) (i : ι) : Box d (p i) := ⟨h.nonneg, fun j => h.coord ⟨i, j⟩⟩

lemma pi [Nonempty ι] (h : ∀ i, Box d (p i)) : Box d p :=
  ⟨(h (Classical.ofNonempty)).nonneg, fun i => (h i.1).coord i.2⟩

lemma entry {v : ι → K} (h : Box d v) (i : ι) : |v i| ≤ d := (h.apply i).k

open ZoomCalc.Cart

variable [GenericTheory]

lemma bound (h : Box d x) : size x ≤ d := size_le_iff.mpr ⟨h.nonneg,h.coord⟩

lemma of_le (h : size x ≤ d) : Box d x := ⟨(size_le_iff.mp h).1,(size_le_iff.mp h).2⟩

lemma smul (h : Box d x) (g : |a| ≤ e) : Box (d*e) (a • x) :=
  of_le (by rw [size_smul, mul_comm d]; exact mul_le_mul g h.bound (size_nonneg _) ((abs_nonneg _).trans g))

lemma price {r : ℝ} (h : Box d x) (p : Price r d) : Price r x :=
  price_size.mp (p.of_le (size_nonneg _) h.bound)

lemma cheap (h : Box 1 x) : Price 0 x := h.price Price.one

lemma own (x : A) : Box (size x) x := of_le le_rfl

end Box
open ZoomCalc.Cart

section
variable [GenericTheory]

lemma by_unit (x : A) : ∃ v : A, size v ≤ 1 ∧ x = size x • v := by
  rcases (size_nonneg x).eq_or_lt with h|h
  · rw [size_eq_zero.mp h.symm]
    exact ⟨0, by rw [size_zero]; exact zero_le_one, (smul_zero _).symm⟩
  refine ⟨(size x)⁻¹ • x, ?_, (smul_inv_smul₀ h.ne' _).symm⟩
  rw [size_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

lemma box_map (L : A →ₗ[K] B) (hL : ∀ v, Box 1 v → Box d (L v))
    (hx : Box e x) : Box (d*e) (L x) := by
  obtain ⟨v, hv, he⟩ := by_unit x
  rw [he, L.map_smul]
  exact (hL v (.of_le hv)).smul (by rw [abs_of_nonneg (size_nonneg _)]; exact hx.bound)

lemma map_price (L : A →ₗ[K] B) (hL : ∀ v, Box 1 v → Price 0 (L v)) {r}
    (hx : Price r x) : Price r (L x) := by
  obtain ⟨v, hv, he⟩ := by_unit x
  rw [he, L.map_smul]
  exact add_zero r ▸ (price_size.mpr hx).smul (hL v (.of_le hv))

end

variable {U : Set A}
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable {R S T : Type} [Reps A R] [Reps B S] [Reps C T]

/-- Uniform regularity for realization coupled with price-preserving derivative. -/
structure Regular (f : A → B) (U : Set A) : Prop where
  lifts : LiftsOn f U
  hol : ∃ w, ∀ x ∈ U, disc w x ⊆ U ∧ Hol f (disc w x)
  slope {x : A} : x ∈ U → ∀ v, Price 0 v → Price 0 (difZ f x v)

namespace Regular

variable {f : A → B} {g : B → C}

omit [Cart A] [Cart B] in
lemma restrict {V} (h : Regular f U) (hv : WideZ V) (ss : V ⊆ U) : Regular f V := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨u, hu⟩ := h.hol
  exact ⟨h.lifts.mono ss, ⟨max v u, fun x hx =>
    ⟨(disc_anti (le_max_left ..)).trans (hv x hx),
      (hu x (ss hx)).2.mono (disc_anti (le_max_right ..))⟩⟩, fun hx => h.slope (ss hx)⟩

omit [Cart A] [Cart B] in
lemma holAt (h : Regular f U) (hx : x ∈ U) : HolAt f x :=
  let ⟨_, hh⟩ := h.hol
  ⟨_, (hh _ hx).2⟩

lemma id (hu : WideZ U) : Regular (fun x => x) U := by
  obtain ⟨w, h⟩ := hu
  exact ⟨.id, ⟨w, fun x hx => ⟨h _ hx, .id⟩⟩, fun _ v hv => by rw [difZ_id]; exact hv⟩

variable [ArcTheory] [GenericTheory]

lemma price (h : Regular f U) (hx : x ∈ U) {v : A} {p} (hv : Price p v) :
    Price p (difZ f x v) :=
  map_price (h.holAt hx).difZLinear (fun _ hv => h.slope hx _ hv.cheap) hv

lemma post (h : Regular f U) (hl : LiftsOn g (f '' U))
    (hh : ∃ w, ∀ x ∈ U, Hol g (disc w (f x)))
    (hs : ∀ x ∈ U, ∀ v, Price 0 v → Price 0 (difZ g (f x) v)) :
    Regular (fun x => g (f x)) U := by
  obtain ⟨v, hv⟩ := h.hol
  obtain ⟨w, hw⟩ := hh
  refine ⟨hl.comp h.lifts (mapsTo_image f U), ⟨max v w, fun x hx => ?_⟩, fun {x} hx u hu => ?_⟩
  · obtain ⟨hv1, hv2⟩ := hv x hx
    refine ⟨(disc_anti (le_max_left ..)).trans hv1,
      (hw x hx).comp (hv2.mono (disc_anti (le_max_left ..))) fun y hy => ?_⟩
    have hyw : y ∈ disc w x := disc_anti (le_max_right ..) hy
    rw [← zero_add w]
    exact hv2.high_sub_of_difZ (fun _ hz _ => h.price (hv1 hz))
      (disc_anti (le_max_left ..) hy) mem_disc_self hyw
  · have ha : HolAt g (f x) := ⟨_, hw x hx⟩
    rw [ha.difZ_comp (h.holAt hx)]
    exact hs x hx _ (h.slope hx u hu)

lemma comp {V : Set B} (g' : Regular g V) (h : Regular f U) (hm : MapsTo f U V) :
    Regular (fun x => g (f x)) U :=
  h.post (g'.lifts.mono hm.image_subset)
    (g'.hol.imp fun _ hh _ hx => (hh _ (hm hx)).2)
    (fun _ hx => g'.slope (hm hx))

omit [GenericTheory] in
lemma pair {g : A → C} (h : Regular f U) (j : Regular g U) :
    Regular (fun x => (f x, g x)) U := by
  obtain ⟨v, hv⟩ := h.hol
  obtain ⟨w, hw⟩ := j.hol
  refine ⟨h.lifts.pair j.lifts, ⟨max v w, fun x hx =>
    ⟨(disc_anti (le_max_left ..)).trans (hv x hx).1,
      ((hv x hx).2.mono (disc_anti (le_max_left ..))).pair
        ((hw x hx).2.mono (disc_anti (le_max_right ..)))⟩⟩, fun {x} hx u hu => ?_⟩
  rw [(((h.holAt hx).hasDifZ u).pair ((j.holAt hx).hasDifZ u)).difZ]
  exact (h.slope hx _ hu).pair (j.slope hx _ hu)

end Regular

/-! ### Inversion on a halo -/

/-- A small C¹ displacement of the identity. -/
structure Near (e : K) (f : A → A) (U : Set A) : Prop extends Regular f U where
  move {x : A} : x ∈ U → Box e (f x - x)
  jet {x : A} : x ∈ U → ∀ v, Box 1 v → Box e (difZ f x v - v)

/-- Two collars; the inverse will be used on W. -/
structure Space (U V W : Set A) (d e : K) : Prop where
  ball : 0 < d
  le : d ≤ 1
  small : 4*e ≤ d
  outer {x y : A} : x ∈ V → Box d (y-x) → y ∈ U
  inner {x y : A} : x ∈ W → Box d (y-x) → y ∈ V
  wide : WideZ V
  wide' : WideZ W

variable {V W : Set A}

lemma Space.sub (r : Space U V W d e) : V ⊆ U :=
  fun _ hx => r.outer hx (by rw [sub_self]; exact .zero r.ball.le)

namespace Near

variable {f : A → A} [GenericTheory] [ArcTheory] (h : Near e f U) (r : Space U V W d e)
include h

lemma jet_any (hx : x ∈ U) (hy : Box d y) :
    Box (e*d) (difZ f x y - y) :=
  box_map ((h.holAt hx).difZLinear - LinearMap.id) (h.jet hx) hy

include r

lemma soft (hx : x ∈ U) (v : A) : size (difZ f x v - v) ≤ 1/2 * size v :=
  (h.jet_any hx (.own v)).bound.trans
    (mul_le_mul_of_nonneg_right (by ksolve [r.small,r.le]) (size_nonneg _))

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R] [IntegrationTheory]

lemma lip : SizeLip (1/2) (fun x => f x - x) V := by
  intro x hx y hy
  by_cases hyx : size (x-y) ≤ d
  · let p (t : K) := y + t • (x-y)
    have hp : MapsTo p (Icc 0 1) U := by
      intro t ht
      refine r.outer hy (.of_le ?_)
      unfold p
      rw [add_sub_cancel_left, size_smul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (size_nonneg _) ht.2).trans hyx
    have lp : LiftsOn p (Icc 0 1) := .add (.const _) (.smul .id (.const _))
    have dp (t) : HasDifZ p t 1 (x-y) := by
      simpa using (HasDifZ.const y (x := t) (v := 1)).add (.smul .id (.const (x-y)))
    refine size_le_iff.mpr ⟨mul_nonneg (by norm_num) (size_nonneg _), fun i => ?_⟩
    let L : A →ₗ[K] K := (LinearMap.proj i).comp coord.toLinearMap
    obtain ⟨t, ht, eq⟩ := mean_valueZ (f := fun t => L (f (p t)-p t))
      (f' := fun t => L (difZ f (p t) (x-y) - (x-y))) zero_lt_one
      (((h.lifts.sub .id).comp lp hp).linear L) fun t ht =>
        (((dp t).comp (h.holAt (hp (Ioo_subset_Icc_self ht)))).sub (dp t)).linear L
    rw [show p 1 = x by simp [p], show p 0 = y by simp [p], sub_zero, mul_one] at eq
    change |L _| ≤ _
    rw [map_sub, eq]
    exact (abs_coord_le_size _ i).trans (h.soft r (hp (Ioo_subset_Icc_self ht)) _)
  · refine ((h.move (r.sub hx)).sub (h.move (r.sub hy))).bound.trans ?_
    ksolve [hyx,r.small]

lemma inverse : ∃ g : A → A, Near (e*2) g W ∧ MapsTo g W V ∧ LeftInvOn g f V ∧ LeftInvOn f g W := by
  have hreg := h.toRegular.restrict r.wide r.sub
  let F x y := x - (f y - y)
  have fix (x y) : F x y = y ↔ f y = x := by
    unfold F; rw [sub_sub_eq_add_sub, sub_eq_iff_eq_add, add_comm, add_right_inj, eq_comm]
  have hl (x) : SizeLip (1/2) (F x) V := by
    intro y hy z hz
    unfold F
    rw [sub_sub_sub_cancel_left, ← size_neg, neg_sub]
    exact h.lip r y hy z hz
  have hs (x) := (hl x).shrinks (by norm_num)
  let g x := fixedZ (F x) V
  obtain ⟨f', mf⟩ := hreg.lifts
  have inv {x} (hx : x ∈ W) {a : Ultra.Hy R} (ha : Reads x a) :
      g x ∈ V ∧ f (g x) = x ∧ Reads (g x) (Render.fixed (fun y => a - (f' y - y)) a) := by
    let T := {y | size (y-x) ≤ d}
    have xt : x ∈ T := by simpa only [T, mem_ofPred, sub_self, size_zero] using r.ball.le
    have tu : T ⊆ V := fun _ hy => r.inner hx (.of_le hy)
    have ball : GuardZ (F x '' T) T := by
      refine (GuardZ.ball x d).mono_left ?_
      rintro _ ⟨y, hy, rfl⟩
      change size (x - (f y - y) - x) < d
      rw [sub_right_comm, sub_self, zero_sub, size_neg]
      exact (h.move (r.sub (tu hy))).bound.trans_lt (by ksolve [r.small,r.ball])
    obtain ⟨hm, hf, hg⟩ := (hs x).spec_render (g := fun y => a - (f' y - y)) tu ball
      (fun _ hy _ hb => ha.sub ((mf (tu hy) hb).sub hb)) xt ha
    exact ⟨tu hm, (fix ..).mp hf, hg⟩
  have gu : MapsTo g W V := fun x hx => (inv hx (Reads.rep x)).1
  have right : LeftInvOn f g W := fun x hx => (inv hx (Reads.rep x)).2.1
  have left : LeftInvOn g f V := fun x hx => (hs _).eq hx ((fix ..).mpr rfl)

  obtain ⟨w, ww⟩ := hreg.hol
  have hol (x) (hx : x ∈ W) : Hol g (disc w x) := by
    obtain ⟨ss, hf⟩ := ww _ (gu hx)
    have weak (y) (hy : y ∈ disc w x) : WeakDisc w (F y) (g x) := by
      refine .of_real (((LiftsOn.const y).sub (hreg.lifts.sub .id)).mono ss)
        (d := 1/2) ?_ (by norm_num) (by norm_num) ?_
      · rw [map_div₀, map_one, map_ofNat]
        exact (hl y).mono ss
      · unfold F
        rw [right hx, mem_disc, sub_sub_eq_add_sub, sub_right_comm, add_sub_cancel_right]
        exact hy
    refine (WeakDisc.hol_fixedZ weak (.const _) ?_).congr ?_
    · exact Hol.id.fst.sub ((hf.comp Hol.id.snd (fun _ hz => hz.2)).sub Hol.id.snd)
    · intro y hy
      obtain ⟨hm, he⟩ := (weak y hy).spec
      exact ((hs y).eq (ss hm) he).symm

  obtain ⟨b,bw⟩ := r.wide'
  have eq (x) (hx : x ∈ W) (v) : difZ f (g x) (difZ g x v) = v := by
    rw [← (hreg.holAt (gu hx)).difZ_comp ⟨_,hol x hx⟩ v]
    exact (HasDifZ.id.congr ((disc_mem_nhdsZ b).mono fun _ hy => (right (bw x hx hy)).symm)).difZ
  have unit {x} (hx : x ∈ W) (v) (hv : Box 1 v) : Box 2 (difZ g x v) := by
    have hs := h.soft r (r.sub (gu hx)) (difZ g x v)
    rw [eq x hx, ← size_neg, neg_sub] at hs
    have ht := size_add_le (difZ g x v - v) v
    rw [sub_add_cancel] at ht
    apply Box.of_le
    ksolve [hs,ht,hv.bound]
  have lifts : LiftsOn g W :=
    ⟨fun a => Render.fixed (fun y => a - (f' y - y)) a, fun _ hx _ ha => (inv hx ha).2.2⟩
  refine ⟨g, ⟨⟨lifts, ⟨max b w, fun x hx =>
    ⟨(disc_anti (le_max_left ..)).trans (bw x hx),
      (hol x hx).mono (disc_anti (le_max_right ..))⟩⟩, ?_⟩, ?_, ?_⟩, gu, left, right⟩
  · intro x hx v hv
    have a : HolAt g x := ⟨_,hol _ hx⟩
    exact map_price a.difZLinear (fun _ ht => (unit hx _ ht).price (by kgrow [])) hv
  · intro x hx
    have m := (h.move (r.sub (gu hx))).symm
    rw [right hx] at m
    exact m.mono (by ksolve [m.nonneg])
  · intro x hx v hv
    simpa only [eq x hx] using (h.jet_any (r.sub (gu hx)) (unit hx v hv)).symm

end Near

end

/-! ### Two-point jet estimates for scalar formulas

Assign very generous numerical costs to avoid estimating the final
Lipschitz constant separately. Addition also adds costs.
-/

def cost (n : ℕ) : K := 10 ^ n

lemma cost_add (n m) : cost (n+m) = cost n * cost m := pow_add ..

lemma one_cost (n) : 1 ≤ cost n := one_le_pow₀ (by norm_num)

lemma cost_nn (n) : 0 ≤ cost n := zero_le_one.trans (one_cost n)

lemma cost_mono {n m} (h : n ≤ m) : cost n ≤ cost m :=
  pow_le_pow_right₀ (by norm_num) h

lemma cost_sum (n m) : cost n + cost m ≤ cost (n+m+1) := by
  rw [cost_add, show cost 1 = 10 by simp [cost]]
  ksolve [cost_nn (n+m), cost_mono (Nat.le_add_right n m), cost_mono (Nat.le_add_left m n)]

lemma cost_cheap (n) : Price 0 (cost n) := by
  have eq : cost n = K.real (10^n) := by rw [map_pow, map_ofNat]; rfl
  rw [eq]
  exact Price.real _

def cap : ℕ := 10^10
/-- One envelope for formula Lipschitz losses (use as an atom, not a numeral). -/
def large : K := cost cap

lemma one_large : 1 ≤ large := one_cost _
lemma large_cheap : Price 0 large := cost_cheap _

attribute [local irreducible] large

variable {A : Type} {n m : ℕ}

structure Probe (A : Type) where
  d : K
  nonneg : 0 ≤ d
  room : large * d ≤ 1e-6
  x : A
  y : A
  v : A
  w : A

namespace Probe

structure Pair (p : Probe A) (n : ℕ) (a b : K) : Prop where
  bound : |a| ≤ cost n
  change : |b-a| ≤ cost n*p.d

lemma error_mono (p : Probe A) (le : n ≤ m) : cost n*p.d ≤ cost m*p.d :=
  mul_le_mul_of_nonneg_right (cost_mono le) p.nonneg

lemma small (p : Probe A) (le : n ≤ cap) : cost n*p.d ≤ 1e-6 :=
  (p.error_mono le).trans (by simpa only [large] using p.room)

lemma error_add (p : Probe A) (n m) : cost n*p.d + cost m*p.d ≤ cost (n+m+1)*p.d := by
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (cost_sum n m) p.nonneg

namespace Pair
variable {p : Probe A} {a b c e : K}

lemma mono (h : p.Pair n a b) (le : n ≤ m) : p.Pair m a b :=
  ⟨h.bound.trans (cost_mono le), h.change.trans (p.error_mono le)⟩

lemma refl (h : |a| ≤ cost n) : p.Pair n a a :=
  ⟨h, by rw [sub_self, abs_zero]; exact mul_nonneg (cost_nn _) p.nonneg⟩

lemma neg (h : p.Pair n a b) : p.Pair n (-a) (-b) :=
  ⟨by rw [abs_neg]; exact h.bound, by rw [neg_sub_neg, abs_sub_comm]; exact h.change⟩

lemma add (h : p.Pair n a b) (g : p.Pair m c e) : p.Pair (n+m+1) (a+c) (b+e) :=
  ⟨(abs_add_le ..).trans ((add_le_add h.bound g.bound).trans (cost_sum n m)), by
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans ((add_le_add h.change g.change).trans (p.error_add n m))⟩

lemma sum (h : p.Pair n a b) (g : p.Pair n c e) : p.Pair (n+1) (a+c) (b+e) := by
  apply Pair.mk <;> rw [cost_add, show cost 1 = 10 by simp [cost]]
  · ksolve [abs_add_le a c,h.bound,g.bound,cost_nn n]
  · rw [add_sub_add_comm]
    ksolve [abs_add_le (b-a) (e-c),h.change,g.change,mul_nonneg (cost_nn n) p.nonneg]

lemma right (h : p.Pair n a b) : |b| ≤ 2 * cost n := by
  have t : p.d ≤ 1 :=
    (le_mul_of_one_le_left p.nonneg one_large).trans (p.room.trans (by norm_num))
  ksolve [abs_sub_abs_le_abs_sub b a,h.change,h.bound,mul_le_of_le_one_right (cost_nn n) t]

lemma mul (h : p.Pair n a b) (g : p.Pair m c e) : p.Pair (n+m+1) (a*c) (b*e) := by
  have cn := cost_nn n
  have cm := cost_nn m
  apply Pair.mk <;> rw [cost_add, cost_add, show cost 1 = 10 by simp [cost]]
  · rw [abs_mul]
    exact (mul_le_mul h.bound g.bound (abs_nonneg _) cn).trans
      (le_mul_of_one_le_right (mul_nonneg cn cm) (by norm_num))
  · rw [show b*e-a*c = (b-a)*e+a*(e-c) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul h.change g.right (abs_nonneg _) (mul_nonneg cn p.nonneg))
      (mul_le_mul h.bound g.change (abs_nonneg _) cn)).trans ?_
    ksolve [mul_nonneg (mul_nonneg cn cm) p.nonneg]

lemma inv (h : p.Pair n a b) (ha : 0.01 ≤ |a|) (le : n ≤ cap) :
    p.Pair (n+5) a⁻¹ b⁻¹ ∧ a ≠ 0 ∧ b ≠ 0 := by
  have hb : 0.005 ≤ |b| := by ksolve [ha, h.change.trans (p.small le)]
  have na : a ≠ 0 := by ksolve [ha]
  have nb : b ≠ 0 := by ksolve [hb]
  refine ⟨⟨?_, ?_⟩, na, nb⟩
  · rw [cost_add, show cost 5 = 100000 by norm_num [cost], abs_inv]
    ksolve [ha, one_cost n]
  · rw [show b⁻¹ - a⁻¹ = (a-b)/(a*b) by field_simp,
      cost_add, show cost 5 = 100000 by norm_num [cost], abs_div, abs_sub_comm, abs_mul]
    have lo : 0.01*0.005 ≤ |a| * |b| := mul_le_mul ha hb (by norm_num) (abs_nonneg _)
    exact (div_le_div₀ (mul_nonneg (cost_nn n) p.nonneg) h.change (by norm_num) lo).trans (by
      rw [div_le_iff₀ (by norm_num)]
      ksolve [mul_nonneg (cost_nn n) p.nonneg])

lemma sqrt (h : p.Pair n a b) (ha : 0.001 ≤ a) (le : n ≤ cap) :
    p.Pair (n+2) a.sqrt b.sqrt ∧ 0 < a ∧ 0 < b := by
  have pa : 0 < a := by ksolve [ha]
  have pb : 0 < b := by ksolve [ha, h.change.trans (p.small le)]
  refine ⟨⟨?_, ?_⟩, pa, pb⟩
  · rw [cost_add, show cost 2 = 100 by norm_num [cost]]
    ksolve [h.bound, one_cost n]
  · have lo : 0.01 ≤ b.sqrt + a.sqrt := by ksolve [ha]
    have h1 : |b.sqrt - a.sqrt| * 0.01 ≤ cost n * p.d := by
      refine (mul_le_mul_of_nonneg_left (lo.trans (le_abs_self _)) (abs_nonneg _)).trans ?_
      rw [← abs_mul, mul_comm, ← sq_sub_sq, K.sq_sqrt pa.le, K.sq_sqrt pb.le]
      exact h.change
    rw [cost_add, show cost 2 = 100 by norm_num [cost]]
    ksolve [h1]

end Pair

variable [Add A] [SMul K A]

structure Twin (p : Probe A) (n : ℕ) (f : A → K) : Prop where
  change : |f p.y - f p.x| ≤ cost n*p.d
  jets : ∃ a b, HasDifZ f p.x p.v a ∧ HasDifZ f p.y p.w b ∧ p.Pair n a b

structure Fit (p : Probe A) (n : ℕ) (f : A → K) : Prop extends Twin p n f where
  bound : |f p.x| ≤ cost n

variable {p : Probe A} {f g : A → K}

lemma Twin.makeFit (h : p.Twin n f) (b : |f p.x| ≤ cost n) : p.Fit n f := ⟨h, b⟩

lemma Fit.values (h : p.Fit n f) : p.Pair n (f p.x) (f p.y) := ⟨h.bound, h.change⟩

lemma Twin.mono (h : p.Twin n f) (le : n ≤ m) : p.Twin m f :=
  let ⟨_, _, dx, dy, r⟩ := h.jets
  ⟨h.change.trans (p.error_mono le), _, _, dx, dy, r.mono le⟩

lemma Fit.mono (h : p.Fit n f) (le : n ≤ m) : p.Fit m f :=
  ⟨h.toTwin.mono le, h.bound.trans (cost_mono le)⟩

lemma Twin.dif (h : p.Twin n f) : p.Pair n (difZ f p.x p.v) (difZ f p.y p.w) := by
  obtain ⟨_, _, dx, dy, r⟩ := h.jets
  rwa [dx.difZ, dy.difZ]

lemma Fit.const {a} (ha : |a| ≤ cost n) : p.Fit n (fun _ => a) :=
  ⟨⟨(Pair.refl (p := p) ha).change, 0, 0, .const _, .const _, .refl (by rw [abs_zero]; exact cost_nn _)⟩, ha⟩

lemma Twin.neg (h : p.Twin n f) : p.Twin n (fun a => -f a) := by
  obtain ⟨_, _, dx, dy, r⟩ := h.jets
  refine ⟨?_, _, _, dx.neg, dy.neg, r.neg⟩
  rw [neg_sub_neg, abs_sub_comm]; exact h.change

lemma Twin.add (h : p.Twin n f) (k : p.Twin m g) : p.Twin (n+m+1) (fun a => f a + g a) := by
  obtain ⟨_, _, dx, dy, r⟩ := h.jets
  obtain ⟨_, _, ex, ey, s⟩ := k.jets
  refine ⟨?_, _, _, dx.add ex, dy.add ey, r.add s⟩
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add h.change k.change).trans (p.error_add n m))

namespace Fit

lemma zero : p.Fit n (fun _ => 0) := .const (by rw [abs_zero]; exact cost_nn _)

lemma one : p.Fit n (fun _ => 1) := .const (by rw [abs_one]; exact one_cost _)

lemma neg (h : p.Fit n f) : p.Fit n (fun a => -f a) :=
  ⟨h.toTwin.neg, h.values.neg.bound⟩

lemma add (h : p.Fit n f) (k : p.Fit m g) : p.Fit (n+m+1) (fun a => f a + g a) :=
  ⟨h.toTwin.add k.toTwin, (h.values.add k.values).bound⟩

lemma sub (h : p.Fit n f) (k : p.Fit m g) : p.Fit (n+m+1) (fun a => f a - g a) := by
  simp only [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : p.Fit n f) (k : p.Fit m g) : p.Fit (n+m+2) (fun a => f a * g a) := by
  obtain ⟨_, _, dx, dy, r⟩ := h.jets
  obtain ⟨_, _, ex, ey, s⟩ := k.jets
  have t := (h.values.mul k.values).mono (Nat.le_succ _)
  exact ⟨⟨t.change, _, _, dx.mul ex, dy.mul ey,
    (r.mul k.values).sum (h.values.mul s)⟩, t.bound⟩

lemma square (h : p.Fit n f) : p.Fit (n+n+2) (fun a => f a ^ 2) := by
  simp only [sq]; exact h.mul h

lemma inv (h : p.Fit n f) (ha : 0.01 ≤ |f p.x|) (le : n ≤ cap) :
    p.Fit (3*n+12) (fun a => (f a)⁻¹) := by
  obtain ⟨_, _, dx, dy, r⟩ := h.jets
  obtain ⟨t, ax, ay⟩ := h.values.inv ha le
  have s := t.mono (m := 3*n+12) (by omega)
  refine ⟨⟨s.change, _, _, dx.inv ax, dy.inv ay, ?_⟩, s.bound⟩
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, sq, sq]
  exact (r.neg.mul (t.mul t)).mono (by omega)

lemma div (h : p.Fit n f) (k : p.Fit m g) (ha : 0.01 ≤ g p.x) (le : m ≤ cap) :
    p.Fit (n+(3*m+12)+2) (fun a => f a / g a) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv (ha.trans (le_abs_self _)) le)

lemma sqrt [ElemTheory] (h : p.Fit n f) (ha : 0.001 ≤ f p.x) (le : n+4 ≤ cap) :
    p.Fit (2*n+10) (fun a => (f a).sqrt) := by
  obtain ⟨_, _, dx, dy, r⟩ := h.jets
  obtain ⟨t, ax, ay⟩ := h.values.sqrt ha (by omega)
  have s := t.mono (m := 2*n+10) (by omega)
  refine ⟨⟨s.change, _, _, dx.sqrt ax, dy.sqrt ay, ?_⟩, s.bound⟩
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have u : p.Pair 1 2 2 := .refl (by norm_num [cost])
  exact (r.mul ((u.mul t).inv (by ksolve [ha]) (by omega)).1).mono (by omega)

end Fit

lemma Twin.sin_cos [ElemTheory] (h : p.Twin n f) :
    p.Fit (n+n+1) (fun a => (f a).sin) ∧ p.Fit (n+n+1) (fun a => (f a).cos) := by
  obtain ⟨_, _, dx, dy, r⟩ := h.jets
  have s : p.Pair n (f p.x).sin (f p.y).sin :=
    ⟨(K.abs_sin_le_one _).trans (one_cost _), (K.abs_sin_sub_sin_le ..).trans h.change⟩
  have c : p.Pair n (f p.x).cos (f p.y).cos :=
    ⟨(K.abs_cos_le_one _).trans (one_cost _), (K.abs_cos_sub_cos_le ..).trans h.change⟩
  have le : n ≤ n+n+1 := by omega
  exact ⟨⟨⟨(s.mono le).change, _, _, dx.sin, dy.sin, c.mul r⟩, (s.mono le).bound⟩,
    ⟨⟨(c.mono le).change, _, _, dx.cos, dy.cos, s.neg.mul r⟩, (c.mono le).bound⟩⟩

/-- Input projection onto any one coordinate. -/
lemma coord {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {p : Probe B} (hx : Box (cost n*p.d) (p.y - p.x)) (hv : Box (cost n) p.v)
    (hw : Box (cost n*p.d) (p.w - p.v)) (i : Cart.Index B) :
    p.Twin n (fun x => Cart.coord x i) := by
  let L : B →ₗ[K] K := (LinearMap.proj i).comp Cart.coord.toLinearMap
  refine ⟨?_, _, _, HasDifZ.id.linear L, HasDifZ.id.linear L, hv.coord i, ?_⟩
  · change |L _ - L _| ≤ _
    rw [← map_sub]; exact hx.coord i
  · rw [← map_sub]; exact hw.coord i

end Probe

end

/-!
## From a parametric invariant to an angular graph

Let `φ` be a near-identity map on physical polar phase coordinates.
Suppose that the image of the unit sphere trapping manifold is
invariant to high order, carrying the transported unit-sphere action
as an approximate first integral. Put this image into graph form
by near-identity inversion in just the angular (and time) variables.
This file works entirely in K.
-/

section
open ZoomCalc Set Filter

variable [Zoom]

attribute [local irreducible] large
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
open Plate (Pt toTS)

/-! ### Inclination and the foot -/

abbrev Phase := Pt K

def J (z : Phase) := (toTS z).I

def incl (z : Phase) := (toTS z).c

def over (z : Phase) (r p : K) : Phase :=
  (vec4 (z.1 0) (z.1 1) r (z.1 3), vec3 (z.2 0) p (z.2 2))

def foot (z : Phase) := over z 3 0

def horiz (z : Phase) := over z 0 0

def euler (z : Phase) : Phase := (0, z.2)

variable {z y : Phase} {r p d : K}

lemma J_eq (z : Phase) :
    J z = K.sqrt ((z.2 0 / (z.1 3).cos) ^ 2 + z.2 2 ^ 2) := rfl

lemma J_sq (z : Phase) :
    J z ^ 2 = (z.2 0 / (z.1 3).cos) ^ 2 + z.2 2 ^ 2 :=
  K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma incl_eq (z : Phase) : incl z = -z.2 0 / J z := rfl

lemma over_eta (z : Phase) : over z (z.1 2) (z.2 1) = z := by simp [over]

def replaceLin : Phase × K × K →ₗ[K] Phase where
  toFun x := over x.1 x.2.1 x.2.2
  map_add' _ _ := by ext i <;> fin_cases i <;> rfl
  map_smul' _ _ := by ext i <;> fin_cases i <;> rfl

def triple : K × K × K →ₗ[K] KV 3 where
  toFun x := vec3 x.1 x.2.1 x.2.2
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

lemma over_sub (z y : Phase) (a b c e : K) :
    over z a b - over y c e = over (z-y) (a-c) (b-e) :=
  (map_sub replaceLin (z, a, b) (y, c, e)).symm

lemma vec3_sub (a b c e f g : K) :
    vec3 a b c - vec3 e f g = vec3 (a-e) (b-f) (c-g) :=
  (map_sub triple (a, b, c) (e, f, g)).symm

lemma over_gap (z y : Phase) :
    over z (y.1 2) (y.2 1) - y = horiz (z - foot y) := by
  calc
    _ = _ - over y (y.1 2) (y.2 1) := by rw [over_eta]
    _ = _ := by rw [over_sub, sub_self, sub_self]; rfl

lemma Box.triple {a b c : K} (ha : Box d a) (hb : Box d b) (hc : Box d c) :
    Box d (vec3 a b c) := by
  apply Box.pi
  intro i; fin_cases i
  exact ha
  exact hb
  exact hc

lemma Box.replace (h : Box d z) (hr : Box d r) (hp : Box d p) : Box d (over z r p) := by
  refine .pair (.pi ?_) (.triple (h.snd.apply 0) hp (h.snd.apply 2))
  intro i; fin_cases i
  exact h.fst.apply 0
  exact h.fst.apply 1
  exact hr
  exact h.fst.apply 3

lemma Box.horz (h : Box d z) : Box d (horiz z) := h.replace (.zero h.nonneg) (.zero h.nonneg)

lemma foot_diff (z v : Phase) : HasDifZ foot z v (horiz v) :=
  ((HasDifZ.id (x := z) (v := v)).pair ((HasDifZ.const (3:K)).pair (.const (0:K)))).linear replaceLin

lemma replace_price [GenericTheory] {w : ℝ} (hz : Price w z) (hr : Price w r) (hp : Price w p) :
    Price w (over z r p) :=
  map_price replaceLin (fun _ t => (t.fst.replace t.snd.fst t.snd.snd).cheap)
    (hz.pair (hr.pair hp))

lemma foot_regular [GenericTheory] {U} (hu : WideZ U) : Regular foot U := by
  obtain ⟨w, hw⟩ := hu
  exact ⟨(LiftsOn.id.pair ((LiftsOn.const (3:K)).pair (.const (0:K)))).linear replaceLin,
    ⟨w, fun _ hx => ⟨hw _ hx, (Hol.id.pair ((Hol.const (3:K)).pair (.const (0:K)))).linear replaceLin⟩⟩,
    fun hx v hv => by rw [(foot_diff _ _).difZ]; exact replace_price hv .zero .zero⟩

/-- The testing slice of the polar action manifold. -/
structure Test (z : Phase) : Prop where
  fixed : foot z = z
  lat : |z.1 3| ≤ 1.5
  cos : 0.097 ≤ (z.1 3).cos
  action : J z = 1
  axial : z.2 0 ≤ -0.097
  mom : ∀ i, |z.2 i| ≤ 1

lemma Test.radius (h : Test z) : z.1 2 = 3 := by rw [← h.fixed]; rfl

lemma Test.pr (h : Test z) : z.2 1 = 0 := by rw [← h.fixed]; rfl

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {a b : A} {e f : K}

/-- Radius d/2 up to infinitesimal relative error, ensuring uniform disc room. -/
def Soft (d : K) (a : A) : Prop :=
  0 < d ∧ ∃ h, h ≺ₖ d ∧ Box (d/2+h) a

lemma Soft.of_box (hd : 0 < d) (h : Box (d/2) a) : Soft d a :=
  ⟨hd, 0, by kgrow [hd], by rwa [add_zero]⟩

lemma Soft.box (h : Soft d a) : Box d a :=
  let ⟨hd, _, hw, b⟩ := h
  b.mono (by kgrow [hd,hw])

lemma Soft.widen (h : Soft d a) (g : Box f (b-a)) (le : d+2*f ≤ e) : Soft e b := by
  obtain ⟨hd,w,hw,t⟩ := h
  have l : d ≤ e := by ksolve [g.nonneg,le]
  exact ⟨hd.trans_le l, w, hw.trans_bound (.of_le hd.le l), (g.of_sub t).mono (by ksolve [le])⟩

lemma Soft.stays [GenericTheory] {w} (h : Soft d a) (g : High w (b-a)) (l : Low w d) :
    Soft d b := by
  obtain ⟨hd,v,hv,t⟩ := h
  have hg : Cart.size (b-a) ≺ₖ d :=
    ((high_iff_kstrict.mp (Cart.high_size.mpr g)).trans_bound (low_iff_kbound.mp l)).down
  exact ⟨hd, _, hg.add hv, ((Box.own _).of_sub t).mono (by rw [add_left_comm])⟩

end

def halo (d : K) := {y | ∃ z, Test z ∧ Soft d (y-z)}

lemma Test.halo (h : Test z) (hd : 0 < d) : z ∈ halo d :=
  ⟨z,h,.of_box hd (by rw [sub_self]; exact .zero (by positivity))⟩

lemma halo_widen {e f} (h : z ∈ halo d) (g : Box f (y-z)) (le : d+2*f ≤ e) : y ∈ halo e :=
  let ⟨_,hz,t⟩ := h
  ⟨_,hz,t.widen (by rwa [sub_sub_sub_cancel_right]) le⟩

lemma halo_foot (d) : MapsTo foot (halo d) (halo d) := by
  rintro y ⟨z,h,hd,w,hw,t⟩
  refine ⟨_,h,hd,w,hw,?_⟩
  rw [← h.fixed, foot, foot, over_sub, sub_self, sub_self]
  exact t.horz

structure Radius (d : K) : Prop where
  pos : 0 < d
  tiny : large * d ≤ 1e-6

def Radius.width (hd : Radius d) : ℝ := max 0 (exists_low hd.pos.ne').choose

lemma Radius.low (hd : Radius d) : Low hd.width d :=
  (exists_low hd.pos.ne').choose_spec.mono (le_max_right ..)

lemma Radius.nonneg (hd : Radius d) : 0 ≤ hd.width := le_max_left ..

lemma Radius.small (hd : Radius d) : d ≤ 1e-6 :=
  (le_mul_of_one_le_left hd.pos.le one_large).trans hd.tiny

lemma Radius.mono {e} (hd : Radius d) (pos : 0 < e) (le : e ≤ d) : Radius e :=
  ⟨pos, (mul_le_mul_of_nonneg_left le (zero_le_one.trans one_large)).trans hd.tiny⟩

lemma Radius.room [GenericTheory] (hd : Radius d) (h : z ∈ halo d) :
    disc hd.width z ⊆ halo d :=
  fun _ he =>
    let ⟨_,t,s⟩ := h
    ⟨_,t,s.stays (by rw [sub_sub_sub_cancel_right]; exact he) hd.low⟩

lemma Radius.wide [GenericTheory] (hd : Radius d) : WideZ (halo d) :=
  ⟨_, fun _ => hd.room⟩

/-! ### Extending the inequalities to the halo -/

section
variable [ElemTheory]

private lemma fitJ (q : Probe Phase) (hz : Test q.x)
    (hx : Box q.d (q.y - q.x)) (hv : Box 1 q.v) (hw : Box q.d (q.w - q.v)) :
    q.Fit cap J ∧ q.Fit cap incl := by
  have tw (i) : q.Twin 0 (fun z => Cart.coord z i) :=
    Probe.coord (by simpa [cost]) (by simpa [cost]) (by simpa [cost]) i
  have p (i : Fin 3) : q.Fit 0 (fun z => z.2 i) :=
    ⟨tw (.inr ⟨i, ()⟩), (hz.mom _).trans (one_cost _)⟩
  have t : q.Twin 0 (fun z => z.1 3) := tw (.inl ⟨3, ()⟩)
  have m := (p 0).div t.sin_cos.2 (le_trans (by norm_num) hz.cos) (by decide)
  have j : q.Fit 1000 J :=
    ((m.square.add (p 2).square).sqrt (by rw [← J_sq,hz.action]; norm_num) (by decide)).mono (by decide)
  exact ⟨j.mono (by decide),
    ((p 0).neg.div j (by rw [hz.action]; norm_num) (by decide)).mono (by decide)⟩

structure ActionPair (d : K) (z y : Phase) : Prop where
  value : |J y - J z| ≤ large*d
  angle : |incl y - incl z| ≤ large*d
  jet {v w : Phase} : Box 1 v → Box d (w-v) →
    |difZ J y w| ≤ 2*large ∧ |difZ J y w - difZ J z v| ≤ large*d

lemma Radius.pair (hd : Radius d) (hz : Test z) (hx : Box d (y-z)) : ActionPair d z y := by
  obtain ⟨j,i⟩ := fitJ ⟨d,hd.pos.le,hd.tiny,z,y,0,0⟩ hz hx (.zero zero_le_one)
    (by dsimp; rw [sub_self]; exact .zero hd.pos.le)
  constructor
  · rw [large]; exact j.change
  · rw [large]; exact i.change
  · intro v w hv hw
    have k := (fitJ ⟨d,hd.pos.le,hd.tiny,z,y,v,w⟩ hz hx hv hw).1
    rw [large]
    exact ⟨k.dif.right,k.dif.change⟩

structure Mild (y : Phase) : Prop where
  lat : |y.1 3| ≤ 1.51
  cos : 0.096 ≤ (y.1 3).cos
  radius : |y.1 2 - 3| ≤ 0.001
  mom : ∀ i, |y.2 i| ≤ 1.01
  axial : y.2 0 ≤ -0.096
  pr : |y.2 1| ≤ 0.001
  action : |J y - 1| ≤ 0.001
  angle : incl y ∈ Icc 0.096 1.01

lemma Radius.mild (hd : Radius d) (hy : y ∈ halo d) : Mild y := by
  obtain ⟨z, hz, hx⟩ := hy
  have j := hd.pair hz hx.box
  have small : (1e-6:K) ≤ 0.001 := by norm_num
  have b := hx.box.mono (hd.small.trans small)
  have hm (k : Fin 3) : |y.2 k - z.2 k| ≤ 0.001 := b.snd.entry k
  have lt : |y.1 3 - z.1 3| ≤ 0.001 := b.fst.entry 3
  constructor
  · kgrow [lt, hz.lat]
  · kgrow [hz.cos, (K.abs_cos_sub_cos_le _ _).trans lt]
  · rw [← hz.radius]; exact b.fst.entry 2
  · intro k; kgrow [hm k, hz.mom k]
  · kgrow [hm 0, hz.axial]
  · kgrow [hm 1, hz.pr]
  · rw [← hz.action]; exact j.value.trans (hd.tiny.trans small)
  · have h : |incl y - incl z| ≤ 0.001 := j.angle.trans (hd.tiny.trans small)
    rw [incl_eq z, hz.action, div_one] at h
    constructor
    · kgrow [h, hz.axial]
    · kgrow [h, hz.mom 0]

end

lemma Mild.cos_pos (h : Mild y) : 0 < (y.1 3).cos := lt_of_lt_of_le (by norm_num) h.cos

lemma Mild.action_price (h : Mild y) : ExactPrice 0 (J y) := by kgrow [h.action]

section
variable [GenericTheory] [ElemTheory] [ArcTheory]

lemma Radius.regular (hd : Radius d) : Regular J (halo d) := by
  have hol (y) (hy : y ∈ halo d) : Hol J (disc hd.width y) := by
    intro f a u
    have m {t} (ht : t ∈ delta) := hd.mild (hd.room hy (u ht))
    have m0 := m zero_mem_delta
    have c := (a.fst.apply 3).cos (fun t ht =>
      ((High.sub_trans (u ht) (High.sub_symm (u zero_mem_delta))).mono hd.nonneg).price.fst.apply 3)
    have l : Low 0 ((f 0).1 3).cos := by kgrow [m0.cos]
    have b := (a.snd.apply 0).div c (fun _ _ => .cos _) l
    have e {t} (ht : t ∈ delta) : ExactPrice 0 (J (f t)^2) := by kgrow [(m ht).action_price]
    refine ((b.pow 2).add ((a.snd.apply 2).pow 2)).sqrt (p := 0) ?_ ?_
    · rw [← J_sq]; exact (e zero_mem_delta).low
    · intro t ht
      rw [← J_sq, ← J_sq]
      exact (e ht).price.sub (e zero_mem_delta).price
  refine ⟨?_, ⟨hd.width, fun y hy => ⟨hd.room hy, hol y hy⟩⟩, ?_⟩
  · have l : LiftsOn (fun z => z) (halo d) := .id
    exact ((((l.snd.apply 0).div (l.fst.apply 3).cos
      (fun _ hy => (hd.mild hy).cos_pos.ne')).pow 2).add ((l.snd.apply 2).pow 2)).sqrt
  · intro y hy v hv
    have a : HolAt J y := ⟨_,hol y hy⟩
    refine map_price a.difZLinear (fun u hu => ?_) hv
    obtain ⟨z,hz,hx⟩ := hy
    have r := (hd.pair hz hx.box).jet (w := u) hu (by rw [sub_self]; exact .zero hd.pos.le)
    have p : Price 0 (2*large) := by kgrow [large_cheap]
    exact (Box.scalar r.1).price p

lemma Radius.holAt_incl (hd : Radius d) (hy : y ∈ halo d) : HolAt incl y :=
  (HolAt.id.snd.apply 0).neg.div (hd.regular.holAt hy) (hd.mild hy).action_price.low.ne_zero

end

/-! ### Interfaces -/

def round (z : Phase) : KV 3 := vec3 3 0 (J z)

def point (G : Phase → KV 3) (z) := over z (G z 0) (G z 1)

structure Packet (flow : Phase → Phase) (good : Phase → Prop)
    (d : K) (p : ℝ) (G : Phase → KV 3) : Prop extends Regular G (halo (d/4)) where
  room : 0 < d/4
  sits {z : Phase} : Test z → good (point G z)
  close {z : Phase} : Test z → Box (large*d) (G z - round z)
  first {z : Phase} : Test z → ∀ v, Box 1 v → Box (large*d) (difZ G z v - difZ round z v)
  euler_eq {z : Phase} : Test z → difZ G z (euler z) = vec3 0 (G z 1) (G z 2)
  drift {z : Phase} : Test z →
    let v := flow (point G z)
    Price p (difZ G z (horiz v) - vec3 (v.1 2) (v.2 1) 0)

/-- Parametric version, with full characteristic vector. -/
structure Film (flow : Phase → Phase) (good : Phase → Prop)
    (d e : K) (p : ℝ) (φ : Phase → Phase) (V : Set Phase) : Prop extends Near e φ V where
  foot_mem : MapsTo foot (halo d) V
  sits : ∀ z ∈ V, foot z = z → good (φ z)
  euler_eq : ∀ z ∈ V, foot z = z →
    difZ J z (euler z) = J z ∧ difZ φ z (euler z) = euler (φ z)
  drift : ∀ z ∈ V, foot z = z → ∃ v, difZ φ z v = flow (φ z) ∧
    Price p (difZ J z v) ∧ Price p (horiz v - v)

def data (z : Phase × Phase) : Phase := over z.1 (z.2.1 2) (z.2.2 1)

def row (z : Phase × K) : KV 3 := vec3 (z.1.1 2) (z.1.2 1) z.2

def angular (φ : Phase → Phase) (z : Phase) := data (φ (foot z), z)

def target (φ : Phase → Phase) (z : Phase) := row (φ (foot z), J z)

def dataLin : Phase × Phase →ₗ[K] Phase where
  toFun := data
  map_add' _ _ := by ext i <;> fin_cases i <;> rfl
  map_smul' _ _ := by ext i <;> fin_cases i <;> rfl

def rowLin : Phase × K →ₗ[K] KV 3 where
  toFun := row
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

lemma data_price [GenericTheory] {r : ℝ} {v : Phase × Phase} (h : Price r v) : Price r (dataLin v) :=
  replace_price h.fst (h.snd.fst.apply 2) (h.snd.snd.apply 1)

lemma row_price {r : ℝ} {v : Phase × K} (h : Price r v) : Price r (rowLin v) := by
  intro i; fin_cases i
  exact h.fst.fst.apply 2
  exact h.fst.snd.apply 1
  exact h.snd

namespace Film

variable [ArcTheory] [GenericTheory]
variable {flow : Phase → Phase} {good} {d e : K} {p : ℝ}
variable {φ : Phase → Phase} {V} (h : Film flow good d e p φ V)
include h

omit [GenericTheory] in
lemma diff (hy : y ∈ halo d) (v : Phase) :
    HasDifZ (angular φ) y v (data (difZ φ (foot y) (horiz v), v)) :=
  (((foot_diff y v).comp (h.holAt (h.foot_mem hy))).pair .id).linear dataLin

lemma angular_near (hd : Radius d) : Near e (angular φ) (halo d) := by
  refine ⟨?_, fun {z} hz => ?_, fun {z} hz v hv => ?_⟩
  · have r := h.toRegular.comp (foot_regular hd.wide) h.foot_mem
    refine (r.pair (.id hd.wide)).post (g := dataLin) (.linear .id dataLin)
      ⟨0, fun _ _ => Hol.id.linear dataLin⟩ (fun z _ v hv => ?_)
    rw [((HasDifZ.id (x := _) (v := v)).linear dataLin).difZ]
    exact data_price hv
  · rw [angular, data, over_gap]
    exact (h.move (h.foot_mem hz)).horz
  · rw [(h.diff hz v).difZ, data, over_gap]
    exact (h.jet (h.foot_mem hz) _ hv.horz).horz

variable [ElemTheory]
variable (hd : Radius d)
include hd

lemma target_regular : Regular (target φ) (halo d) := by
  have r := h.toRegular.comp (foot_regular hd.wide) h.foot_mem
  refine (r.pair hd.regular).post (g := rowLin) (.linear .id rowLin)
    ⟨0, fun _ _ => Hol.id.linear rowLin⟩ (fun z _ v hv => ?_)
  rw [((HasDifZ.id (x := _) (v := v)).linear rowLin).difZ]
  exact row_price hv

lemma target_diff (hy : y ∈ halo d) (v : Phase) :
    HasDifZ (target φ) y v (row (difZ φ (foot y) (horiz v), difZ J y v)) :=
  (((foot_diff y v).comp (h.holAt (h.foot_mem hy))).pair
    ((hd.regular.holAt hy).hasDifZ v)).linear rowLin

/-- The two characteristic identities on the graph. `link` is
the identity between the graph and parametric presentations
(also on a neighborhood so that we can differentiate it).
The angular projection `angular φ` actually has two auxiliary
outputs: the unchanged radius and radial momentum. This keeps
the phase space fixed. -/
lemma motion {G : Phase → KV 3} {W : Set Phase} (hz : z ∈ W) (gr : Regular G W)
    (hy : y ∈ halo d) (fy : foot y = y) (m : angular φ y = z)
    (at_y : G (angular φ y) = target φ y)
    (link : ∀ᶠ u in nhdsZ y, G (angular φ u) = target φ u) :
    difZ G z (euler z) = vec3 0 (G z 1) (G z 2) ∧
    Price p (difZ G z (horiz (flow (φ y))) - row (flow (φ y), 0)) := by
  subst z
  have fy' := h.foot_mem hy
  rw [fy] at fy'
  have jet (v) :
      difZ G (angular φ y) (data (difZ φ y (horiz v), v)) =
        row (difZ φ y (horiz v), difZ J y v) := by
    have a := (h.diff hy v).comp (gr.holAt hz)
    have b := (h.target_diff hd hy v)
    rw [fy] at a b
    exact (a.congr link).difZ.symm.trans b.difZ
  constructor
  · obtain ⟨j, f⟩ := h.euler_eq _ fy' fy
    have ev : horiz (euler y) = euler y := by
      conv_rhs => rw [← fy]
      refine Prod.ext ?_ rfl
      ext i; fin_cases i <;> rfl
    have a := jet (euler y)
    rw [ev, f, j] at a
    have de : data (euler (φ y), euler y) = euler (angular φ y) := by
      rw [angular, fy]
      refine Prod.ext ?_ rfl
      ext i; fin_cases i <;> rfl
    rw [at_y, target, fy, ← de]
    exact a
  · obtain ⟨v, hv, hj, hp⟩ := h.drift _ fy' fy
    rw [← hv]
    have a : Price p (difZ φ y (horiz v) - difZ φ y v) := by
      rw [← (h.holAt fy').difZ_dir_sub]
      exact h.price fy' hp
    apply Price.sub_trans (b := difZ G (angular φ y) (data (difZ φ y (horiz v), v)))
    · rw [← (gr.holAt hz).difZ_dir_sub]
      apply gr.price hz
      change Price p (dataLin (difZ φ y v, horiz v) - dataLin (difZ φ y (horiz v), v))
      rw [← map_sub]
      exact data_price (a.sub_symm.pair hp)
    · rw [jet]
      change Price p (rowLin (difZ φ y (horiz v), difZ J y v) - rowLin (difZ φ y v, 0))
      rw [← map_sub]
      exact row_price (a.pair (hj.sub .zero))

omit [ElemTheory] [ArcTheory] h in
lemma space (small : 32*e ≤ d) : Space (halo d) (halo (d/2)) (halo (d/4)) (d/8) e := by
  have h0 := hd.pos
  exact ⟨by positivity, by ksolve [hd.small], by ksolve [small],
    fun hz hy => halo_widen hz hy (by ksolve [h0]),
    fun hz hy => halo_widen hz hy (by ksolve [h0]),
    (hd.mono (by positivity) (by ksolve [h0])).wide,
    (hd.mono (by positivity) (by ksolve [h0])).wide⟩

theorem packet [IntegrationTheory] (small : 32*e ≤ d) :
    ∃ G, Packet flow good d p G := by
  have pad := space hd small
  obtain ⟨g,r,gu,left,right⟩ := (h.angular_near hd).inverse pad
  let G z := target φ (g z)
  have gr : Regular G (halo (d/4)) :=
    (h.target_regular hd).comp r.toRegular (fun _ hx => pad.sub (gu hx))
  have link (u) (hu : u ∈ halo (d/2)) : G (angular φ u) = target φ u := by unfold G; rw [left hu]
  have pos : 0 < d/4 := div_pos hd.pos (by norm_num)
  have iy {z} (hz : Test z) : g z ∈ halo d := pad.sub (gu (hz.halo pos))
  have fy {z} (hz : Test z) : foot (g z) = g z := by
    have er : (g z).1 2 = 3 :=
      (congrArg (fun u => u.1 2) (right (hz.halo pos))).trans hz.radius
    have ep : (g z).2 1 = 0 :=
      (congrArg (fun u => u.2 1) (right (hz.halo pos))).trans hz.pr
    have a := over_eta (g z)
    rw [er, ep] at a
    exact a
  have po {z} (hz : Test z) : point G z = φ (g z) := by
    unfold point G target
    rw [fy hz]
    calc
      _ = over (angular φ (g z)) ((φ (g z)).1 2) ((φ (g z)).2 1) := by rw [right (hz.halo pos)]; rfl
      _ = _ := by rw [angular, fy hz]; exact over_eta (φ (g z))
  have mo {z} (hz : Test z) :=
    h.motion hd (hz.halo pos) gr (iy hz) (fy hz) (right (hz.halo pos)) (link _ (gu (hz.halo pos)))
      (let ⟨w, hw⟩ := pad.wide
       (disc_mem_nhdsZ w).mono fun _ hx => link _ (hw _ (gu (hz.halo pos)) hx))
  have le : d ≤ large*d := le_mul_of_one_le_left hd.pos.le one_large
  have ed : e*2 ≤ d := by ksolve [small,hd.pos]
  have ee : e ≤ large*d := by ksolve [small,hd.pos,le]
  have a {z} (hz : Test z) := hd.pair hz ((r.move (hz.halo pos)).mono ed)
  refine ⟨G, gr, pos, fun {z} hz => ?_, fun {z} hz => ?_, fun {z} hz v hv => ?_,
    fun hz => (mo hz).1, fun hz => ?_⟩
  · rw [po hz]
    exact h.sits _ (fy hz ▸ h.foot_mem (iy hz)) (fy hz)
  · have mv := (h.move (h.foot_mem (iy hz))).mono ee
    unfold G target round row
    rw [vec3_sub]
    refine .triple (mv.fst.apply 2) (mv.snd.apply 1) ?_
    exact .scalar (a hz).value
  · have diff : HasDifZ round z v (vec3 0 0 (difZ J z v)) :=
      ((HasDifZ.const (3:K)).pair ((HasDifZ.const (0:K)).pair
        ((hd.regular.holAt (hz.halo hd.pos)).hasDifZ v))).linear triple
    unfold G
    rw [diff.difZ, ((h.target_regular hd).holAt (iy hz)).difZ_comp (r.holAt (hz.halo pos)),
      (h.target_diff hd (iy hz) _).difZ, row, vec3_sub]
    have du := (r.jet (hz.halo pos) v hv).mono ed
    have u : Box 2 (difZ g z v) := (du.of_sub hv).mono (by ksolve [hd.small])
    have b := (h.toNear.jet_any (h.foot_mem (iy hz)) u.horz).mono (ed.trans le)
    exact .triple (b.fst.apply 2) (b.snd.apply 1) (.scalar ((a hz).jet hv du).2)
  · dsimp only; rw [po hz]; exact (mo hz).2

end Film
end

/-!
## Invariance from a contact map

Here is the pointwise reasoning that leads to approximate invariance of
the graph. Use genuine canonical maps and an approximate target
Hamiltonian.
-/

open ZoomCalc Set Filter

variable [Zoom]

open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
open Plate
attribute [local irreducible] Hol
variable [ArcTheory]

/-! ### Exact contact -/

def oneForm (z v : Phase) : K := z.2 ⬝ᵥ ksp v.1

structure Exact (φ : Phase → Phase) (z : Phase) (s : K) : Prop where
  hol : HolAt φ z
  time (v) : (difZ φ z v).1 0 = v.1 0
  form (v) : oneForm (φ z) (difZ φ z v) = oneForm z v + s * v.1 0

variable {φ : Phase → Phase} {z : Phase}

lemma Exact.comp {ψ s t} (h : Exact φ z s) (g : Exact ψ (φ z) t) :
    Exact (fun y => ψ (φ y)) z (s + t) where
  hol := g.hol.comp h.hol
  time v := by rw [g.hol.difZ_comp h.hol, g.time, h.time]
  form v := by rw [g.hol.difZ_comp h.hol, g.form, h.form, h.time, add_mul, add_assoc]

structure Contact (φ : Phase → Phase) (σ : Fn K) (z : Phase) : Prop where
  gauge : HolAt σ z
  germ : ∀ᶠ y in nhdsZ z, Exact φ y (σ y)

/-- Extend off shell by translating temporal momentum. -/
def suspension (φ : Phase → Phase) (σ : Fn K) (u : Full K) :=
  hang (φ (drop u)) (u.2 0 - σ (drop u))

def pulled (φ : Phase → Phase) (σ H : Fn K) (z : Phase) := H (φ z) - σ z

variable {σ H : Fn K} {u : Full K}

omit [ArcTheory] in
lemma liouville (z : Phase) (p) (v : Full K) :
    OpticK.liouville (hang z p) v = p * v.1 0 + oneForm z (drop v) := by
  unfold OpticK.liouville dotProduct
  rw [Fin.sum_univ_succ, hang_zero]
  simp only [hang_succ]
  rfl

lemma dif_suspension (hf : HolAt φ (drop u)) (hg : HolAt σ (drop u)) (v) :
    difZ (suspension φ σ) u v = hang (difZ φ (drop u) (drop v))
      (v.2 0 - difZ σ (drop u) (drop v)) :=
  have a := hasDifZ_drop u v
  (((a.comp hf).pair (((HasDifZ.id (x := u) (v := v)).snd.apply 0).sub (a.comp hg))).linear hangLin).difZ

omit [ArcTheory] in
lemma Contact.hol (h : Contact φ σ z) : HolAt φ z :=
  (of_eventually_nhdsZ h.germ).hol

lemma Contact.canonical (h : Contact φ σ (drop u)) :
    OpticK.HCanonAt (suspension φ σ) u := by
  apply OpticK.HCanonAt.of_liouville
  · exact ((h.hol.comp holAt_drop).pair
      ((HolAt.id.snd.apply 0).sub (h.gauge.comp holAt_drop))).linear hangLin
  filter_upwards [holAt_drop.contAtZ.tendsto.eventually (h.germ.and h.gauge.eventually)]
    with y ⟨hy, hg⟩ v
  have a := liouville (drop y) (y.2 0) v
  rw [hang_drop] at a
  rw [dif_suspension hy.hol hg, suspension, liouville, drop_hang, hy.form, a]
  change _ * (difZ φ _ _).1 0 + _ = _
  rw [hy.time]; unfold drop; dsimp only; ring

lemma Contact.euler_deriv (h : Contact φ σ z) : difZ φ z (euler z) = euler (φ z) := by
  suffices ∀ y, Contact φ σ (drop y) → difZ φ (drop y) (euler (drop y)) = euler (φ (drop y)) by
    simpa using this (hang z 0) (by rwa [drop_hang])
  intro y hy
  have a := congrArg drop hy.canonical.maps_euler
  rw [dif_suspension hy.hol hy.gauge, drop_hang] at a
  have eq (v : Full K) : drop (OpticK.euler v) = euler (drop v) := rfl
  rwa [eq, eq, suspension, drop_hang] at a

lemma Contact.char (h : Contact φ σ z) (hH : HolAt H (φ z)) :
    difZ φ z (charVec (pulled φ σ H) z) = charVec H (φ z) := by
  let F := pulled φ σ H
  have he : (fun y => Plate.over H (suspension φ σ y)) = Plate.over F := by
    funext y; unfold Plate.over F pulled suspension
    rw [drop_hang, hang_zero]
    ring
  let u := hang z 0
  have dz : drop u = z := drop_hang ..
  have dp : drop (suspension φ σ u) = φ z := by rw [suspension, drop_hang, dz]
  have c : Contact φ σ (drop u) := dz.symm ▸ h
  have hF : HolAt F (drop u) := by rw [dz]; exact (hH.comp h.hol).sub h.gauge
  have ha : HolAt H (drop (suspension φ σ u)) := by rwa [dp]
  have a := congrArg drop (c.canonical.X_comp (holAt_over ha))
  rwa [he, drop_X_over ha, dp, dif_suspension c.hol c.gauge, drop_hang, drop_X_over hF, dz] at a

/-! ### Toric first integral -/

def tor (f : K × K → K) (z : Phase) := J z * f (z.1 0, incl z)

def instant (f : Fn K) (z : Phase) : Phase := (ktx 0 (dp f z), -dx f z)

omit [ArcTheory] in
private lemma kspCons (t : K) (x : KV 3) : ksp (Fin.cons t x) = x := by
  ext i; simp [ksp]

lemma instant_dot (F : Fn K) (hH : HolAt H z) :
    difZ H z (instant F z) = dx H z ⬝ᵥ dp F z - dp H z ⬝ᵥ dx F z := by
  rw [dif_eq_dot hH, instant]
  simp [ktx, kspCons, sub_eq_add_neg]

lemma action_char (hj : HolAt J z) (hH : HolAt H z) (ht : Plate.dt J z = 0) :
    difZ J z (charVec H z) = -difZ H z (instant J z) := by
  rw [dif_eq_dot hj, instant_dot J hH, ht, zero_mul, zero_add, neg_sub,
      dotProduct_comm (dx H z), dotProduct_comm (dp H z)]
  simp [charVec, kspCons, sub_eq_add_neg]

lemma euler_J (hj : HolAt J z) (hz : z ∈ Plate.slit) :
    difZ J z (euler z) = J z := by
  apply Conic.euler _ hz hj
  intro y _ r hr
  rw [J_eq, J_eq]
  calc
    _ = K.sqrt (r^2 * ((y.2 0 / (y.1 3).cos)^2 + y.2 2^2)) := by
      congr 1
      simp [Plate.zoom]
      ring
    _ = _ := by rw [K.sqrt_mul (sq_nonneg _), K.sqrt_sq hr.le]

omit [ArcTheory] in
lemma J_zero {v : Phase} (h : v.1 3 = 0) (a : v.2 0 = 0) (b : v.2 2 = 0) :
    difZ J z v = 0 := by
  have e (t : K) : J (z+t • v) = J z := by simp [J_eq, h, a, b]
  apply HasDifZ.difZ
  intro p
  refine ⟨0, fun t _ _ => ?_⟩
  rw [e, sub_self, smul_zero, sub_self]
  exact .zero

variable {f : K × K → K}

lemma tor_zero (hj : HolAt J z) (jn : J z ≠ 0) (hf : HolAt f (z.1 0, incl z))
    {v : Phase} (h0 : v.1 0 = 0) (ha : v.2 0 = 0) (hd : difZ J z v = 0) :
    difZ (tor f) z v = 0 := by
  let M (q : K × K × K) := q.1 * f (q.2.1, -q.2.2 / q.1)
  let i := (J z, z.1 0, z.2 0)
  let ch (q : K × K × K) := (q.2.1, -q.2.2 / q.1)
  have proj : HolAt ch i :=
    HolAt.id.snd.fst.pair (HolAt.id.snd.snd.neg.div HolAt.id.fst jn)
  rw [incl_eq] at hf
  have hM : HolAt M i := HolAt.id.fst.mul (HolAt.comp (f := ch) (x := i) hf proj)
  let n (x : Phase) := (J x, x.1 0, x.2 0)
  have jet : HasDifZ n z v 0 := by
    have a := HasDifZ.id (x := z) (v := v)
    have e := (hj.hasDifZ v).pair ((a.fst.apply 0).pair (a.snd.apply 0))
    rw [hd, h0, ha] at e
    exact e
  have ee : tor f = fun x => M (n x) := by ext; rw [tor, incl_eq]
  rw [ee, (jet.comp hM).difZ, difZ_dir_zero]

lemma tor_instant (hj : HolAt J z) (jn : J z ≠ 0) (hf : HolAt f (z.1 0, incl z)) :
    difZ (tor f) z (instant J z) = 0 := by
  apply tor_zero hj jn hf
  · rfl
  · change -dx J z 0 = 0
    rw [neg_eq_zero]
    apply J_zero <;> rfl
  · rw [instant_dot J hj, dotProduct_comm, sub_self]

omit [ArcTheory] in
lemma unit_price {n : ℕ} (i : Fin n) : Price 0 (Pi.single i 1 : Fin n → K) := by
  intro j
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]
    exact Price.one
  · rw [Pi.single_eq_of_ne h]
    exact .zero

variable [GenericTheory] [ElemTheory]
variable {d : K} {p : ℝ}

lemma approx_tor (hd : Radius d) (hz : z ∈ halo d) (hH : HolAt H z)
    (hf : HolAt f (z.1 0, incl z))
    (err : ∀ v, Price 0 v → Price p (difZ (fun y => H y - tor f y) z v)) :
    Price p (difZ J z (charVec H z)) ∧ Price p (horiz (charVec H z) - charVec H z) := by
  have hj := hd.regular.holAt hz
  have jn := (hd.mild hz).action_price.low.ne_zero
  have ht : HolAt (tor f) z :=
    hj.mul (hf.comp (f := fun z : Phase => (z.1 0, incl z)) ((HolAt.id.fst.apply 0).pair (hd.holAt_incl hz)))
  have a {v} (hv : Price 0 v) (eq : difZ (tor f) z v = 0) : Price p (difZ H z v) := by
    simpa only [((hH.hasDifZ v).sub (ht.hasDifZ v)).difZ, eq, sub_zero] using err v hv
  constructor
  · have ht0 : dt J z = 0 := J_zero (by rfl) (by rfl) (by rfl)
    rw [action_char hj hH ht0]
    refine (a ?_ (tor_instant hj jn hf)).neg
    refine .pair ?_ (Price.neg (fun i => hd.regular.slope hz _ (.pair (unit_price _) .zero)))
    intro i
    cases i using Fin.cases with
    | zero => exact .zero
    | succ i =>
      simp only [ktx, Fin.cons_succ]
      exact hd.regular.slope hz _ (.pair .zero (unit_price _))
  · have x : Price p (dx H z 1) := a (.pair (unit_price _) .zero)
      (tor_zero hj jn hf (by rfl) (by rfl) (J_zero (by rfl) (by rfl) (by rfl)))
    have b : Price p (dp H z 1) := a (.pair .zero (unit_price _))
      (tor_zero hj jn hf (by rfl) (by rfl) (J_zero (by rfl) (by rfl) (by rfl)))
    let v := charVec H z
    have e : v.1 2 = dp H z 1 := rfl
    have k : v.2 1 = -dx H z 1 := rfl
    change Price p (HighGraph.over v 0 0 - v)
    nth_rw 2 [← over_eta v]
    rw [over_sub, sub_self, e, k, zero_sub, zero_sub, neg_neg]
    refine .pair ?_ ?_
    · intro i; fin_cases i
      exact .zero
      exact .zero
      exact b.neg
      exact .zero
    · intro i; fin_cases i
      exact .zero
      exact x
      exact .zero

lemma Contact.action (h : Contact φ σ z) (hd : Radius d) (hz : z ∈ halo d) :
    difZ J z (euler z) = J z ∧ difZ φ z (euler z) = euler (φ z) := by
  refine ⟨euler_J (hd.regular.holAt hz) ?_, h.euler_deriv⟩
  intro ez
  have a := (hd.mild hz).axial
  rw [ez, Pi.zero_apply] at a
  norm_num at a

lemma Contact.drift (h : Contact φ σ z) (hd : Radius d) (hz : z ∈ halo d)
    (hH : HolAt H (φ z)) (hf : HolAt f (z.1 0, incl z))
    (err : ∀ v, Price 0 v → Price p (difZ (fun y => pulled φ σ H y - tor f y) z v)) :
    ∃ v, difZ φ z v = charVec H (φ z) ∧
      Price p (difZ J z v) ∧ Price p (horiz v - v) :=
  ⟨_, h.char hH, approx_tor hd hz ((hH.comp h.hol).sub h.gauge) hf err⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HighGraph
