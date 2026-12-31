module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Uniform prices over families of apertures

Internal to the compact transaction expansion.

Over all patches with specified expansion premises, we will extract
a single expansion with a remainder estimate costing finitely many
powers of the generic width. No bound on this finite number is
needed: it will participate in gates for the menus. We must find it
*before* specialization to any particular patch and zoom.

Here we set up this bookkeeping.

* Ground scalar profiles over a family. Price functions on the family.
* `Err`: holomorphic at the stated widths and within finitely many fees.
  Stable by differentiation.
* Absorbing an unknown using price improvement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix
open Oven Place

structure Family [FrameTheory] where
  Case : Zoom → Type
  scene {z : Zoom} (i : Case z) : Scene
  sound {z : Zoom} (i : Case z) : (scene i).Sound

namespace Family
variable [FrameTheory] (F : Family)

/-- Scalar profile. -/
abbrev Gas := ∀ z : Zoom, F.Case z → Pnt → KC
abbrev Fee := ∀ z : Zoom, F.Case z → ℝ
abbrev Breeze := ∀ z : Zoom, F.Case z → Wave

def w {z : Zoom} (i : F.Case z) := (F.scene i).w
/-- Price of one figure. -/
def d {z : Zoom} (i : F.Case z) := (F.scene i).d/5
def step : F.Fee := fun _ i => F.d i

/-- For sufficiently strong separation. -/
def Ev (P : ∀ z : Zoom, F.Case z → Prop) :=
  ∃ c : ℝ, ∀ z i, c * F.w i < F.d i → P z i

lemma wn {z : Zoom} (i : F.Case z) : 0 ≤ F.w i := (F.sound i).width

variable {F}
namespace Ev
variable {P Q R : ∀ z : Zoom, F.Case z → Prop}

theorem all (hp : ∀ z i, P z i) : F.Ev P := ⟨0, fun z i _ => hp z i⟩
theorem mp (p : F.Ev P) (h : ∀ z i, P z i → Q z i) : F.Ev Q := by
  obtain ⟨c,hc⟩ := p
  exact ⟨c, fun z i l => h z i (hc z i l)⟩
theorem and (p : F.Ev P) (q : F.Ev Q) : F.Ev fun z i => P z i ∧ Q z i := by
  obtain ⟨c,hc⟩ := p; obtain ⟨c',hc'⟩ := q
  refine ⟨max c c', fun z i l => ⟨hc z i (lt_of_le_of_lt ?_ l), hc' z i (lt_of_le_of_lt ?_ l)⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left ..) (F.wn i)
  · exact mul_le_mul_of_nonneg_right (le_max_right ..) (F.wn i)

theorem pair (p : F.Ev P) (q : F.Ev Q) (h : ∀ z i, P z i → Q z i → R z i) : F.Ev R :=
  (p.and q).mp fun z i ⟨p,q⟩ => h z i p q

end Ev

theorem ev_finite {ι : Type*} [Finite ι] {p : ι → ∀ z, F.Case z → Prop}
    (hp : ∀ j, F.Ev (p j)) : F.Ev fun z i => ∀ j, p j z i := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : F.Ev fun z i => ∀ j ∈ s, p j z i := by
    induction s using Finset.induction_on with
    | empty => exact .all (by simp)
    | @insert j s _ ih =>
      refine (hp j).pair ih ?_
      intro z i h k x hx
      rcases Finset.mem_insert.mp hx with rfl|g
      · exact h
      · exact k x g
  simpa only [Finset.mem_univ, forall_true_left] using aux Finset.univ

variable (F)
theorem sep (c : ℝ) : F.Ev fun _ i => c * F.w i < F.d i :=
  ⟨c, fun _ _ => id⟩

theorem dp : F.Ev fun _ i => 0 < F.d i := by simpa only [zero_mul] using F.sep 0

def Area (P : ∀ (z : Zoom), F.Case z → Pnt → Prop) :=
  F.Ev fun z i => ∀ x ∈ (F.scene i).area, P z i x

/-- Holomorphic profiles. -/
def Warm (f : F.Gas) :=
  F.Area fun z i x => Hol (f z i) (disc (F.w i) x)

/-- Price on the aperture, allowed any fixed number of fees. -/
def Bound (q : F.Fee) (f : F.Gas) :=
  ∃ c : ℝ, F.Area fun z i x => Price (q z i - c * F.w i) (f z i x)

structure Err (q : F.Fee) (f : F.Gas) : Prop where
  warm : F.Warm f
  bound : F.Bound q f

def Holds (q : F.Fee) (f : F.Gas) :=
  F.Area fun z i x => Price (q z i) (f z i x)

/-- Exact agreement on germs. -/
def Agree (f g : F.Gas) := F.Area fun z i x => f z i x = g z i x

abbrev Law := ∀ z : Zoom, F.Case z → Pnt → Prop

variable {F}
namespace Area
variable {P Q R : F.Law}

theorem of_all (h : ∀ (z : Zoom) (i : F.Case z) x, x ∈ (F.scene i).area → P z i x) : F.Area P := Ev.all h

theorem and (p : F.Area P) (q : F.Area Q) : F.Area fun z i x => P z i x ∧ Q z i x :=
  Ev.pair p q fun _ _ hp hq x hx => ⟨hp x hx, hq x hx⟩

theorem of_ev {S : ∀ z, F.Case z → Prop} (p : F.Ev S) :
    F.Area fun z i _ => S z i :=
  p.mp fun _ _ hp _ _ => hp

theorem mp (p : F.Area P) (h : ∀ z i x, P z i x → Q z i x) : F.Area Q :=
  Ev.mp p fun z i hp x hx => h z i x (hp x hx)

theorem pair (p : F.Area P) (q : F.Area Q) (h : ∀ z i x, P z i x → Q z i x → R z i x) :
    F.Area R :=
  (p.and q).mp fun z i x ⟨p,q⟩ => h z i x p q

end Area

variable {q r : F.Fee} {f g : F.Gas}

namespace Err

theorem zero : F.Err q 0 :=
  ⟨Area.of_all fun _ _ _ _ => Hol.const 0,
    0, Area.of_all fun _ _ _ _ => Price.zero⟩

theorem of_holds (w : F.Warm f) (h : F.Holds q f) : F.Err q f :=
  ⟨w, 0, Area.mp h fun _ _ _ => by simp only [zero_mul, sub_zero]; exact id⟩

theorem congr (hf : F.Err q f) (e : F.Agree f g) : F.Err q g := by
  obtain ⟨w,c,h⟩ := hf
  refine ⟨Ev.pair w e ?_, c, h.pair e fun _ _ _ p h => h ▸ p⟩
  intro z i hw he x hx
  exact (hw x hx).congr fun y hy => he y ((F.sound i).wide x hx hy)

theorem mono (hf : F.Err q f) (h : F.Ev fun z i => r z i ≤ q z i) : F.Err r f := by
  obtain ⟨w,c,hc⟩ := hf
  exact ⟨w,c,hc.pair (.of_ev h) fun _ _ _ p h => p.mono (by gcongr)⟩

theorem neg (hf : F.Err q f) : F.Err q (-f) := by
  obtain ⟨w,c,h⟩ := hf
  exact ⟨Area.mp w fun _ _ _ a => a.neg, c, h.mp fun _ _ _ a => a.neg⟩

theorem add (hf : F.Err q f) (hg : F.Err q g) : F.Err q (f+g) := by
  obtain ⟨w,c,h⟩ := hf
  obtain ⟨w',c',h'⟩ := hg
  refine ⟨Area.pair w w' fun _ _ _ => Hol.add, max c c', h.pair h' ?_⟩
  intro z i x p r
  have := F.wn i
  exact (p.mono (by gcongr; exact le_max_left ..)).add
    (r.mono (by gcongr; exact le_max_right ..))

theorem sub (hf : F.Err q f) (hg : F.Err q g) : F.Err q (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem mul (hf : F.Err q f) (hg : F.Err r g) : F.Err (q+r) (f*g) := by
  obtain ⟨w,c,h⟩ := hf
  obtain ⟨w',c',h'⟩ := hg
  refine ⟨Area.pair w w' fun _ _ _ => Hol.mul, c+c', h.pair h' ?_⟩
  intro z i x p r
  exact (p.mul r).mono (by simp only [Pi.add_apply]; exact le_of_eq (by ring))

theorem act (hf : F.Err 0 f) (hg : F.Err q g) : F.Err q (f*g) := by
  simpa only [zero_add] using hf.mul hg

/-- Spending any fraction turns the price into a strict price. -/
theorem high (hf : F.Err q f) (a : ℝ) (ha : 0 < a) :
    F.Area fun z i x => High (q z i - a * F.d i) (f z i x) := by
  obtain ⟨c,h⟩ := hf.bound
  refine h.pair (.of_ev (F.sep (c/a))) fun z i x p h => p.high ?_
  rw [div_mul_eq_mul_div] at h
  simpa only [sub_lt_sub_iff_left, mul_comm _ a] using (div_lt_iff₀ ha).mp h

end Err

/-- The small parameter. -/
def tau (F : Family) : F.Gas := fun _ i _ => (F.scene i).τ

theorem tau_err : F.Err F.step F.tau := by
  refine .of_holds (Area.of_all fun _ _ _ _ => .const _) (Area.of_all fun z i x _ => ?_)
  exact (F.sound i).tau.price.ofK

/-- Active partial derivative. -/
def part (j : Fin 3) (f : F.Gas) : F.Gas :=
  fun z i x => difZ (f z i) x (Pi.single j 1)

omit [FrameTheory] in
theorem price_unit [Zoom] {n : ℕ} (i : Fin n) : Price 0 (Pi.single i 1 : KV n) := by
  intro j
  rcases eq_or_ne j i with rfl|h
  · rw [Pi.single_eq_same]; exact .one
  · rw [Pi.single_eq_of_ne h]; exact .zero

section
variable [ArcTheory]

theorem Err.part (hf : F.Err q f) (j : Fin 3) : F.Err q (part j f) := by
  obtain ⟨w,c,h⟩ := hf
  refine ⟨Area.mp w fun _ _ _ a => a.hol_difZ_const (WideZ.disc _ _) _,
    c+1, Ev.pair w h ?_⟩
  intro z i hw hp x hx
  exact ((hw x hx).price_difZ_disc
    (fun y hy => hp y ((F.sound i).wide x hx hy))
    mem_disc_self (price_unit j)).mono
      (le_of_eq (by ring))

omit [ArcTheory] in
theorem Warm.at (hw : F.Warm f) : F.Area fun z i x => HolAt (f z i) x :=
  Area.mp hw fun _ _ _ a => a.at_disc mem_disc_self

theorem part_sub (hf : F.Warm f) (hg : F.Warm g) (j : Fin 3) :
    F.Agree (part j (f - g)) (part j f - part j g) :=
  hf.at.pair hg.at fun _ _ _ a b => a.difZ_sub b _

theorem part_mul (hf : F.Warm f) (hg : F.Warm g) (j : Fin 3) :
    F.Agree (part j (f*g)) (part j f * g + f * part j g) :=
  hf.at.pair hg.at fun _ _ _ a b => a.difZ_mul b _

end

/-- Ordinary boundedness; not necessarily at any fixed price. -/
structure Regular (F : Family) (f : F.Gas) : Prop where
  warm : F.Warm f
  bound : F.Ev fun z i => ∃ q, ∀ x ∈ (F.scene i).area, Price q (f z i x)

theorem Err.regular (h : F.Err q f) : F.Regular f :=
  ⟨h.warm, by obtain ⟨_,p⟩ := h.bound; exact Ev.mp p fun _ _ a => ⟨_,a⟩⟩

theorem Regular.sub (hf : F.Regular f) (hg : F.Regular g) : F.Regular (f-g) :=
  ⟨Area.pair hf.1 hg.1 fun _ _ _ => Hol.sub,
    hf.2.pair hg.2 fun _ _ ⟨p,h⟩ ⟨q,k⟩ =>
      ⟨min p q, fun x hx =>
        ((h x hx).mono (min_le_left ..)).sub ((k x hx).mono (min_le_right ..))⟩⟩

section Peak
variable {ι : Type*} [Finite ι] {v : ι → F.Gas}

/-- Uniformize the fee in a finite family. -/
theorem uniform (h : ∀ j, F.Bound q (v j)) :
    ∃ c : ℝ, 0 ≤ c ∧ F.Area fun z i x => ∀ j, Price (q z i - c * F.w i) (v j z i x) := by
  choose a ha using h
  obtain ⟨b,hb⟩ := (Set.finite_range a).bddAbove
  refine ⟨max b 0, le_max_right .., (ev_finite ha).mp fun z i h x hx j => (h j x hx).mono ?_⟩
  have := F.wn i
  gcongr
  exact le_trans (hb (Set.mem_range_self j)) (le_max_left ..)

/-- Absorption. -/
theorem peak (reg : ∀ j, F.Regular (v j))
    (improve : ∀ r, (∀ j, F.Err r (v j)) → ∀ j, F.Err (q ⊓ (r+F.step)) (v j)) :
    ∀ j, F.Err q (v j) := by
  let S (z : Zoom) (i : F.Case z) :=
    {s : ℝ | s ≤ q z i ∧ ∀ x ∈ (F.scene i).area, ∀ j, Price s (v j z i x)}
  let r : F.Fee := fun z i => sSup (S z i)
  have maxr : F.Ev fun z i => IsGreatest (S z i) (r z i) := by
    refine (ev_finite fun j => (reg j).bound).mp fun z i h => ?_
    have bd : q z i ∈ upperBounds (S z i) := fun _ ht => ht.1
    choose a ha using h
    obtain ⟨b,hb⟩ := (Set.finite_range a).bddBelow
    have ne : (S z i).Nonempty := ⟨min (q z i) b, min_le_left .., fun x hx j =>
      (ha j x hx).mono ((min_le_right ..).trans (hb (Set.mem_range_self j)))⟩
    refine ⟨⟨csSup_le ne bd, fun x hx j => .close fun p hp => ?_⟩,
      fun s hs => le_csSup ⟨_,bd⟩ hs⟩
    obtain ⟨s,hs,hp⟩ := exists_lt_of_lt_csSup ne hp
    exact (hs.2 x hx j).mono hp.le
  have start j : F.Err r (v j) :=
    .of_holds (reg j).warm (maxr.mp fun _ _ h x hx => h.1.2 x hx j)
  obtain ⟨c,hc,h⟩ := uniform fun j => (improve r start j).bound
  suffices F.Ev fun z i => q z i ≤ min (q z i) (r z i + F.d i) from
    fun j => (improve r start j).mono this
  refine (maxr.and (F.sep c)).pair h fun z i ⟨hi,l⟩ h => ?_
  have mem : min (q z i) (r z i + F.d i) - c * F.w i ∈ S z i :=
    ⟨(sub_le_self _ (mul_nonneg hc (F.wn i))).trans (min_le_left ..), h⟩
  have p := hi.2 mem
  rcases min_choice (q z i) (r z i + F.d i) with e|e
  · exact le_of_eq e.symm
  · rw [e] at p
    exact False.elim (by linarith only [l,p])

end Peak

theorem Err.one : F.Err 0 1 :=
  .of_holds (Area.of_all fun _ _ _ _ => Hol.const 1) (Area.of_all fun _ _ _ _ => Price.one)

theorem Err.pow (h : F.Err q f) (n : ℕ) : F.Err (n • q) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact .one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h

abbrev digits (F : Family) (n : ℕ) := n • F.step

theorem digits_mono {m n : ℕ} (h : m ≤ n) :
    F.Ev fun z i => F.digits m z i ≤ F.digits n z i := by
  refine F.dp.mp fun z i p => ?_
  simpa only [digits, step, Pi.smul_apply, nsmul_eq_mul] using
    mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h) p.le

theorem Err.digits {n m : ℕ} (h : F.Err (F.digits n) f) (hm : m ≤ n) : F.Err (F.digits m) f :=
  h.mono (digits_mono hm)

theorem Err.ofDigits {n : ℕ} (h : F.Err (F.digits n) f) : F.Err 0 f := by
  simpa only [Family.digits, zero_smul] using h.digits (Nat.zero_le _)

def cplx (F : Family) (a : ℂ) : F.Gas := fun _ _ _ => KC.complex a

end Family
open Family
variable [FrameTheory]

/-! ## Expansion grades

`Rack` supplies the class of polynomials for a family (stencils),
graded by a set of tokens (input function factors). Coefficients
thus use each token exactly once.

A scalar profile is good of mask grade if, to the cut accuracy, it is such
a stencil times the indicated power of τ.  We run mask grades together with
price bounds as a second kind of grade; the same algebra will be used for
expanding responses (mask grades) and proving contraction (price grades).
-/

structure Rack (F : Family) (T : Type) where
  cut : ℕ
  pos : 0 < cut
  ink : Set T → F.Gas → Prop
  cost {i f} : ink i f → F.Err 0 f
  zero {i} : ink i 0
  neg {i f} : ink i f → ink i (-f)
  add {i f g} : ink i f → ink i g → ink i (f+g)
  mul {i j f g} : ink i f → ink j g → Disjoint i j → ink (i ∪ j) (f*g)
  cplx (a) : ink ∅ (F.cplx a)
  tau : ink ∅ F.tau
  partials {i f} : ink i f → ∀ k, ink i (part k f)
  congr {i f g} : ink i f → F.Agree f g → ink i g

inductive Grade (F : Family) (T : Type)
  | mask (i : Set T) (n : ℕ)
  | price (q : F.Fee)

namespace Grade
variable {F : Family} {T : Type}
def up : Grade F T → Grade F T
  | .mask i n => .mask i (n+1)
  | .price q => .price (q + F.step)

abbrev base : Grade F T := .mask ∅ 0
end Grade

namespace Rack
variable {F : Family} {T : Type} (R : Rack F T)
  {i j : Set T} {f g f' g' : F.Gas} {m n : ℕ} {s : Grade F T}

abbrev cap := F.digits R.cut

def Good : Grade F T → F.Gas → Prop
  | .mask i n, f => ∃ u, R.ink i u ∧ F.Err R.cap (f - F.tau^n * u)
  | .price q, f => F.Err q f

variable {R}

namespace Good

theorem of_cap (h : F.Err R.cap f) : R.Good (.mask i n) f :=
  ⟨0,R.zero,by simpa only [mul_zero, sub_zero]⟩

theorem zero : R.Good s 0 := by
  cases s
  · exact of_cap .zero
  · exact Err.zero

theorem of_ink (h : R.ink i f) : R.Good (.mask i 0) f :=
  ⟨f,h,by rw [pow_zero, one_mul, sub_self]; exact Err.zero⟩

theorem congr (h : R.Good s f) (e : F.Agree f g) : R.Good s g := by
  cases s with
  | price => exact Err.congr h e
  | mask =>
      obtain ⟨u,h,p⟩ := h
      exact ⟨u,h,p.congr (Area.mp e fun _ _ _ a => congrArg (· - _) a)⟩

theorem neg (h : R.Good s f) : R.Good s (-f) := by
  cases s with
  | price => exact Err.neg h
  | mask =>
      obtain ⟨u,h,p⟩ := h
      exact ⟨-u,R.neg h,by simpa only [mul_neg, neg_sub_neg, neg_sub] using p.neg⟩

theorem add (hf : R.Good s f) (hg : R.Good s g) : R.Good s (f+g) := by
  cases s with
  | price => exact Err.add hf hg
  | mask =>
      obtain ⟨u,h,p⟩ := hf
      obtain ⟨v,k,q⟩ := hg
      exact ⟨u+v,R.add h k,by rw [mul_add, ← sub_add_sub_comm]; exact p.add q⟩

theorem sub (hf : R.Good s f) (hg : R.Good s g) : R.Good s (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

private theorem cost_ink (h : R.ink i f) (n : ℕ) :
    F.Err (F.digits n) (F.tau ^ n * f) := by
  rw [mul_comm]
  exact (R.cost h).act (tau_err.pow _)

theorem cost_digits (hf : R.Good (.mask i n) f) (hm : m ≤ n) (h : m ≤ R.cut) :
    F.Err (F.digits m) f := by
  obtain ⟨_,u,p⟩ := hf
  simpa only [sub_add_cancel] using (p.digits h).add ((cost_ink u n).digits hm)

theorem cost (hf : R.Good (.mask i n) f) : F.Err 0 f :=
  (hf.cost_digits (Nat.zero_le _) (Nat.zero_le _)).ofDigits

theorem step (hf : R.Good (.mask i (n+1)) f) : F.Err F.step f := by
  simpa only [digits, one_smul] using hf.cost_digits (m:=1) (Nat.succ_pos n) R.pos

theorem regular (hf : R.Good s f) : F.Regular f := by
  cases s
  · exact hf.cost.regular
  · exact Err.regular hf

theorem mul (hf : R.Good (.mask i m) f) (hg : R.Good (.mask j n) g) (h : Disjoint i j) :
    R.Good (.mask (i∪j) (m+n)) (f*g) := by
  have pf := hf.cost
  obtain ⟨u,hu,p⟩ := hf
  obtain ⟨v,hv,q⟩ := hg
  refine ⟨u*v,R.mul hu hv h, ?_⟩
  have a := (pf.act q).add ((cost_ink hv n).ofDigits.act p)
  rw [pow_add]
  convert a using 1
  ring

theorem act (hf : R.Good .base f) (hg : R.Good s g) : R.Good s (f*g) := by
  cases s
  · simpa only [Set.empty_union, zero_add] using hf.mul hg (by simp)
  · exact hf.cost.act hg

theorem boost (hf : R.Good (.mask ∅ 1) f) (hg : R.Good s g) : R.Good s.up (f*g) := by
  cases s with
  | mask i n =>
      simpa only [Set.empty_union, add_comm 1 n, Grade.up] using hf.mul hg (by simp)
  | price =>
      rw [mul_comm]
      exact Err.mul hg hf.step

theorem down (hf : R.Good s.up f) : R.Good s f := by
  cases s with
  | price =>
      exact Err.mono hf (F.dp.mp fun _ _ p => le_add_of_nonneg_right p.le)
  | mask =>
      obtain ⟨u,hu,p⟩ := hf
      refine ⟨F.tau * u, ?_, ?_⟩
      · simpa only [Set.empty_union] using R.mul R.tau hu (by simp)
      · rw [← mul_assoc, ← pow_succ]
        exact p

theorem part [ArcTheory] (hf : R.Good s f) (k : Fin 3) : R.Good s (part k f) := by
  cases s with
  | price => exact Err.part hf k
  | mask i n =>
      have wf := hf.regular.warm
      obtain ⟨u,h,p⟩ := hf
      refine ⟨Family.part k u,R.partials h k,(p.part k).congr ?_⟩
      refine wf.at.pair (R.cost h).warm.at ?_
      intro z a x wf wu
      let c : KC := ((F.scene a).τ : KC)^n
      change difZ (fun y => f z a y - c * u z a y) x _
        = difZ _ _ _ - c * difZ _ _ _
      rw [wf.difZ_sub ((HolAt.const c).mul wu), (HolAt.const c).difZ_mul wu,
        difZ_const, zero_mul, zero_add]

end Good

/-- `f` leads with `f'` in grade `s`. -/
structure Diff (R : Rack F T) (s : Grade F T) (f f' : F.Gas) : Prop where
  right : R.Good s f'
  tail : R.Good s.up (f - f')

namespace Diff

theorem left (h : R.Diff s f f') : R.Good s f := by
  simpa only [sub_add_cancel] using h.tail.down.add h.right

theorem same (h : R.Good s f) : R.Diff s f f :=
  ⟨h, sub_self f ▸ Good.zero⟩

theorem small (h : R.Good s.up f) : R.Diff s f 0 :=
  ⟨Good.zero, by rw [sub_zero]; exact h⟩

theorem gain (h : R.Diff s f 0) : R.Good s.up f := sub_zero f ▸ h.tail

theorem zero : R.Diff s 0 0 := .same Good.zero

theorem neg (h : R.Diff s f f') : R.Diff s (-f) (-f') :=
  ⟨h.1.neg, by simpa only [neg_sub_neg, neg_sub] using h.2.neg⟩

theorem add (h : R.Diff s f f') (k : R.Diff s g g') : R.Diff s (f+g) (f'+g') :=
  ⟨h.1.add k.1, by rw [← sub_add_sub_comm]; exact h.2.add k.2⟩

theorem sub (h : R.Diff s f f') (k : R.Diff s g g') : R.Diff s (f-g) (f'-g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg f']
  exact h.add k.neg

theorem congr (h : R.Diff s f f') (l : F.Agree f g) (r : F.Agree f' g') : R.Diff s g g' :=
  ⟨h.1.congr r,h.2.congr (Area.pair l r fun _ _ _ => congrArg₂ _ )⟩

theorem part [ArcTheory] (h : R.Diff s f f') (k : Fin 3) :
    R.Diff s (part k f) (part k f') :=
  ⟨h.1.part _, (h.2.part k).congr (part_sub h.left.regular.warm h.right.regular.warm k)⟩

theorem act (h : R.Diff .base f f') (k : R.Diff s g g') : R.Diff s (f*g) (f'*g') := by
  refine ⟨h.1.act k.1, ?_⟩
  rw [show f*g - f'*g' = f'*(g-g')+(f-f')*g by ring]
  exact (h.right.act k.tail).add (h.tail.boost k.left)

theorem mul (h : R.Diff (.mask i 0) f f') (k : R.Diff (.mask j 0) g g')
    (d : Disjoint i j) : R.Diff (.mask (i∪j) 0) (f*g) (f'*g') := by
  refine ⟨h.1.mul k.1 d, ?_⟩
  rw [show f*g - f'*g' = f'*(g-g')+(f-f')*g by ring]
  exact (h.right.mul k.tail d).add (h.tail.mul k.left d)

theorem cplx (a : ℂ) : R.Diff .base (F.cplx a) (F.cplx a) :=
  .same (.of_ink (R.cplx a))

theorem one : R.Diff .base 1 1 := by
  rw [show (1 : F.Gas) = F.cplx 1 from funext fun _ => funext fun _ => funext fun _ =>
    (map_one KC.complex).symm]
  exact cplx _

theorem tau : R.Diff .base F.tau 0 := by
  apply small
  refine ⟨F.cplx 1,R.cplx _,?_⟩
  rw [show F.cplx 1 = 1 from funext fun _ => funext fun _ => funext fun _ =>
    map_one KC.complex, pow_one, mul_one, sub_self]
  exact .zero

theorem pow (h : R.Diff .base f f') (n : ℕ) : R.Diff .base (f^n) (f'^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.act h

end Diff

/-- Expansion bootstrap. Given good approximant plus error,
produce a good approximant with improved error. No uniform
lower price on the family as a whole needs to be given. -/
theorem close {ι : Type*} [Finite ι] {v : ι → F.Gas}
    (reg : ∀ j, F.Regular (v j))
    (lift : ∀ q (a : ι → F.Gas), (∀ j, R.Good (.mask i n) (a j)) →
      (∀ j, F.Err q (v j - a j)) →
      ∃ b : ι → F.Gas, (∀ j, R.Good (.mask i n) (b j)) ∧
        ∀ j, F.Err (q + F.step) (v j - b j)) :
    ∀ j, R.Good (.mask i n) (v j) := by
  have z : ∀ j, F.Err 0 (v j) := by
    refine peak reg fun q h j => ?_
    obtain ⟨b,g,k⟩ := lift q (fun _ => 0) (fun _ => Good.zero)
      (by simpa only [sub_zero])
    rw [← sub_add_cancel (v j) (b j)]
    exact ((k j).mono (.all fun _ _ => inf_le_right)).add
      ((g j).cost.mono (.all fun _ _ => inf_le_left))
  have a (m : ℕ) : ∃ b : ι → F.Gas, (∀ j, R.Good (.mask i n) (b j)) ∧
      ∀ j, F.Err (F.digits m) (v j - b j) := by
    induction m with
    | zero =>
        exact ⟨fun _ => 0, fun _ => Good.zero, by simpa only [sub_zero, digits, zero_smul]⟩
    | succ m ih =>
        obtain ⟨b,g,k⟩ := ih
        rw [digits, succ_nsmul]
        exact lift _ b g k
  obtain ⟨b,g,k⟩ := a R.cut
  intro j
  rw [← sub_add_cancel (v j) (b j)]
  exact (Good.of_cap (k j)).add (g j)

theorem close_one (reg : F.Regular f)
    (lift : ∀ q a, R.Good (.mask i n) a → F.Err q (f-a) →
      ∃ b, R.Good (.mask i n) b ∧ F.Err (q + F.step) (f-b)) :
    R.Good (.mask i n) f := by
  refine close (v := fun _ : Unit => f) (fun _ => reg) ?_ ()
  intro q a g h
  obtain ⟨b,p,k⟩ := lift q _ (g ()) (h ())
  exact ⟨fun _ => b, fun _ => p, fun _ => k⟩

namespace Diff

/-! ### Inversion and roots -/

theorem near_one (h : R.Diff .base f 1) :
    F.Area fun z i x => High 0 (f z i x - 1) :=
  (h.tail.step.high 1 zero_lt_one).mp fun z i x k =>
    by simpa only [Family.step, one_mul, sub_self] using! k

theorem unit_cost (h : R.Diff .base f 1) :
    F.Area fun z i x => ExactPrice 0 (f z i x) := by
  refine h.near_one.mp fun z i x k => ?_
  simpa using ExactPrice.one.add k

theorem reciprocal [ArcTheory] (h : R.Diff .base f 1) : R.Diff .base (f⁻¹) 1 := by
  have reg : F.Regular f⁻¹ := by
    refine Err.regular (q:=0) (.of_holds (Ev.pair h.left.regular.warm h.unit_cost ?_)
      (h.unit_cost.mp fun _ _ _ k => by simpa using k.low.inv))
    intro z i w c x hx
    exact (w x hx).inv fun y hy => c y ((F.sound i).wide x hx hy)
  have g : R.Good .base f⁻¹ := by
    refine close_one reg fun q a ga e =>
      ⟨1 - (f - 1)*a, Good.sub Diff.one.left (h.tail.down.act ga), ?_⟩
    refine (e.mul h.tail.step).neg.congr (h.unit_cost.mp fun z i x u => ?_)
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, Pi.one_apply]
    linear_combination -(mul_inv_cancel₀ u.ne_zero)
  refine ⟨one.left, (h.tail.boost g).neg.congr (h.unit_cost.mp fun z i x u => ?_)⟩
  change -((f z i x - 1)* (f z i x)⁻¹) = (f z i x)⁻¹ - 1
  rw [sub_mul, mul_inv_cancel₀ u.ne_zero, one_mul, neg_sub]

theorem inv_of [ArcTheory] (h : R.Diff .base f f') (k : R.Good .base g)
    (e : F.Agree (f'*g) 1) : R.Diff .base f⁻¹ g := by
  have m : R.Diff .base (f*g) 1 :=
    (h.act (same k)).congr (Area.of_all fun _ _ _ _ => rfl) e
  refine (m.reciprocal.act (same k)).congr ?_ (by rw [one_mul]; exact Area.of_all fun _ _ _ _ => rfl)
  refine m.unit_cost.mp fun z i x u => ?_
  have p : g z i x ≠ 0 := right_ne_zero_of_mul u.ne_zero
  change (f z i x * g z i x)⁻¹ * g z i x = (f z i x)⁻¹
  rw [mul_inv, inv_mul_cancel_right₀ p]

/-- A square root known to be near one. -/
private theorem root (h : R.Diff .base f 1) (u : F.Err F.step (g-1))
    (e : F.Agree (g*g) f) : R.Diff .base g 1 := by
  refine ⟨one.left, close_one u.regular fun q a ha err => ?_⟩
  -- y=g-1=(f−1−y²)/2
  let b := F.cplx 2⁻¹
  have hb : R.Good .base b := (Diff.cplx _).left
  change R.Good (.mask ∅ 1) _ at ha
  refine ⟨b*((f - 1)-a*a), hb.act (h.tail.sub (ha.down.act ha)), ?_⟩
  have v := u.add ha.step
  refine ((hb.cost.act (err.mul v)).neg).congr (Area.mp e fun z i x p => ?_)
  change g z i x * g z i x = _ at p
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply,
    b, Family.cplx, map_inv₀, map_ofNat, ← p]
  ring

theorem sqrt [ElemTheory] {a : ∀ z : Zoom, F.Case z → Pnt → K}
    (h : R.Diff .base (fun z i x => (a z i x : KC)) 1) :
    R.Diff .base (fun z i x => (K.sqrt (a z i x) : KC)) 1 := by
  have near : F.Area fun z i x => High 0 (a z i x - 1) := by
    refine h.near_one.mp fun z i x p => high_ofK_iff.mp ?_
    simpa using p
  have pos := near.mp (Q:=fun z i x => 0 ≤ a z i x) fun z i x p => by
    have := (abs_lt.mp p.abs_lt_mon).1
    rw [mon_zero] at this
    linarith
  apply root h
  · obtain ⟨c,k⟩ := h.tail.step.bound
    refine ⟨Ev.pair h.left.regular.warm near ?_, c, k.pair pos ?_⟩
    · intro z i hw hn x hx
      have ha : Hol (a z i) (disc (F.w i) x) := fun _ p q =>
        by simpa using (hw x hx p q).re
      have hs := (hol_sqrt ExactPrice.one.low).comp ha fun y hy =>
        hn y ((F.sound i).wide x hx hy)
      have hc : Hol (fun y => (K.sqrt (a z i y) : KC)) (disc (F.w i) x) :=
        fun _ p q => (hs p q).ofK
      exact hc.sub (.const _)
    · intro z i x hp ha
      simp only [Pi.sub_apply, Pi.one_apply] at hp ⊢
      rw [← KC.ofK_one, ← KC.ofK_sub, price_ofK_iff] at hp ⊢
      refine hp.of_abs_le ?_
      have p : a z i x - 1 = ((a z i x).sqrt - 1) * ((a z i x).sqrt + 1) := by
        linear_combination -(K.sq_sqrt ha)
      rw [p, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_left
        (K.sqrt_nonneg _)).trans (le_abs_self _))
  · refine pos.mp fun z i x p => ?_
    change ((K.sqrt (a z i x) : KC)) * _ = _
    rw [← KC.ofK_mul, ← pow_two, K.sq_sqrt p]

end Diff

end Rack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor
