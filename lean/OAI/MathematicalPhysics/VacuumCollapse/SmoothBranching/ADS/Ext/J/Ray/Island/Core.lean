module

import Mathlib.Topology.Algebra.Order.Floor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Arc widths and a durable implicit-function test

Tools for checking station island receipts. In particular, at late Zoom the price
of the old budget may be zero. We need analytic width *also* at that borderline.

For navigating station islands (incl. manuscript locators).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc
open ZoomCalc.Cart (size size_nonneg price_size high_size size_add_le)
open Set

variable [Zoom]

variable {A B ι : Type} {w a b p q r : ℝ} {s t : K}

/-- Arc whose nonconstant part has price `p`; no control of the center value. -/
structure Flutter [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] (p : ℝ) (f : K → A) : Prop where
  arc : Arc f
  change : ∀ {t}, t ∈ delta → Price p (f t - f 0)

/-- Arc with budget `a` and an additional gain `w` on the nonconstant part. -/
structure Wave [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] (w a : ℝ) (f : K → A) : Prop
    extends Flutter (w-a) f where
  price : ∀ {t}, t ∈ delta → Price (-a) (f t)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

variable {f g : K → A} {u v : K → K}

namespace Flutter

theorem mono (h : Flutter p f) (l : q ≤ p) : Flutter q f :=
  ⟨h.arc, fun ht => (h.change ht).mono l⟩

theorem congr (h : Flutter p f) (e : EqOn f g delta) : Flutter p g := by
  refine ⟨h.arc.congr e, fun {t} ht => ?_⟩
  rw [← e ht, ← e zero_mem_delta]
  exact h.change ht

theorem const (x : A) : Flutter p (fun _ => x) :=
  ⟨.const _, fun _ => by rw [sub_self]; exact .zero⟩

theorem add (hf : Flutter p f) (hg : Flutter p g) : Flutter p (fun t => f t + g t) := by
  refine ⟨hf.arc.add hg.arc, fun ht => ?_⟩
  rw [add_sub_add_comm]
  exact (hf.change ht).add (hg.change ht)

theorem neg (hf : Flutter p f) : Flutter p (fun t => -f t) := by
  refine ⟨hf.arc.neg, fun ht => ?_⟩
  rw [neg_sub_neg]
  exact (hf.change ht).sub_symm

theorem sub (hf : Flutter p f) (hg : Flutter p g) : Flutter p (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pair {g : K → B} (hf : Flutter p f) (hg : Flutter p g) :
    Flutter p (fun t => (f t, g t)) :=
  ⟨hf.arc.pair hg.arc, fun ht => ⟨hf.change ht, hg.change ht⟩⟩

theorem fst {f : K → A × B} (h : Flutter p f) : Flutter p (fun t => (f t).1) :=
  ⟨h.arc.fst, fun ht => (h.change ht).fst⟩

theorem snd {f : K → A × B} (h : Flutter p f) : Flutter p (fun t => (f t).2) :=
  ⟨h.arc.snd, fun ht => (h.change ht).snd⟩

theorem pi [Finite ι] {f : K → ι → A} (h : ∀ i, Flutter p (fun t => f t i)) :
    Flutter p f :=
  ⟨arc_pi_iff.mpr fun i => (h i).arc, fun ht i => (h i).change ht⟩

theorem apply [Finite ι] {f : K → ι → A} (h : Flutter p f) (i : ι) :
    Flutter p (fun t => f t i) :=
  ⟨h.arc.apply i, fun ht => (h.change ht).apply i⟩

theorem wave (h : Flutter p f) (e : Price (-a) (f 0)) (l : w-a ≤ p) (m : -a ≤ p) :
    Wave w a f := by
  refine ⟨h.mono l, fun {t} ht => ?_⟩
  simpa only [sub_add_cancel] using ((h.change ht).mono m).add e

theorem of_disc {x : A} (h : Arc f) (e : MapsTo f delta (disc p x)) :
    Flutter p f :=
  ⟨h, fun ht => ((mem_disc.mp (e ht)).sub_trans
    (mem_disc.mp (e zero_mem_delta)).sub_symm).price⟩

variable [ArcTheory]

theorem gain (h : Flutter p f) (ht : t ∈ delta) (hq : Price q t) :
    Price (p+q) (f t - f 0) := by
  have d := (h.arc.sub (Arc.const (f 0))).price_sub (fun _ i => h.change i)
    ht zero_mem_delta (by simpa only [sub_zero] using hq)
  simpa only [sub_self, sub_zero] using d

theorem high (h : Flutter p f) (ht : t ∈ delta) : High p (f t - f 0) :=
  let ⟨_, hp, e⟩ := mem_delta.mp ht
  ⟨_, lt_add_of_pos_right _ hp, h.gain ht e⟩

theorem low (h : Flutter p f) (l : Low q (f 0)) (k : q ≤ p) (ht : t ∈ delta) :
    Low q (f t) := by
  have := l.sub (((h.high ht).mono k).sub_symm)
  simpa only [sub_sub_cancel] using this

theorem maps (h : Flutter p f) (k : q ≤ p) : MapsTo f delta (disc q (f 0)) :=
  fun _ ht => (h.high ht).mono k

theorem post (h : Flutter p f) {g : A → B} (hol : Hol g (disc r (f 0)))
    (e : ∀ x ∈ disc r (f 0), Price q (g x))
    (d : r ≤ p) (k : -a ≤ q) (l : w-a ≤ q+p-r) :
    Wave w a (fun t => g (f t)) :=
  let m := h.maps d
  ⟨⟨hol h.arc m, fun ht => (hol.price_sub_disc e (m ht) mem_disc_self (h.change ht)).mono l⟩,
    fun ht => (e _ (m ht)).mono k⟩

theorem inv (h : Flutter p u) (l : Low q (u 0))
    (d : q ≤ p) (k : q ≤ a) (e : w-a ≤ p-(q+q)) :
    Wave w a (fun t => (u t)⁻¹) := by
  refine ⟨⟨h.arc.inv_of_price_sub (fun _ ht => (h.change ht).mono d) l,
    fun {t} ht => ?_⟩, fun ht => (h.low l d ht).inv.mono (neg_le_neg k)⟩
  have b := h.low l d ht
  rw [inv_sub_inv b.ne_zero l.ne_zero]
  exact ((h.change ht).sub_symm.div (b.mul l)).mono e

end Flutter

namespace Wave

theorem center (h : Wave w a f) : Price (-a) (f 0) := h.price zero_mem_delta

theorem weaken (h : Wave w a f) (k : a ≤ b) (l : r - b ≤ w - a) :
    Wave r b f :=
  ⟨h.toFlutter.mono l, fun ht => (h.price ht).mono (neg_le_neg k)⟩

theorem mono (h : Wave w a f) (k : a ≤ b) : Wave w b f :=
  h.weaken k (sub_le_sub_left k _)

theorem congr (h : Wave w a f) (e : EqOn f g delta) : Wave w a g :=
  ⟨h.toFlutter.congr e, fun ht => e ht ▸ h.price ht⟩

theorem const {x : A} (hx : Price (-a) x) : Wave w a (fun _ => x) :=
  ⟨.const _, fun _ => hx⟩

theorem zero : Wave w a (fun _ => (0:A)) := .const .zero

theorem c {x : A} (hx : Price 0 x) : Wave w 0 (fun _ => x) := .const (by rwa [neg_zero])

theorem one : Wave w 0 (fun _ => (1:K)) := .c .one

theorem add (hf : Wave w a f) (hg : Wave w a g) : Wave w a (fun t => f t + g t) :=
  ⟨hf.toFlutter.add hg.toFlutter, fun ht => (hf.price ht).add (hg.price ht)⟩

theorem sub (hf : Wave w a f) (hg : Wave w a g) : Wave w a (fun t => f t - g t) :=
  ⟨hf.toFlutter.sub hg.toFlutter, fun ht => (hf.price ht).sub (hg.price ht)⟩

theorem neg (h : Wave w a f) : Wave w a (fun t => -f t) :=
  ⟨h.toFlutter.neg, fun ht => (h.price ht).neg⟩

theorem smul (h : Wave w a u) (k : Wave w b f) : Wave w (a+b) (fun t => u t • f t) := by
  refine ⟨⟨h.arc.smul k.arc, fun {t} ht => ?_⟩, fun ht => ?_⟩
  · rw [← sub_add_sub_cancel (u t • f t) (u t • f 0), ← smul_sub, ← sub_smul]
    exact (((h.price ht).smul (k.change ht)).mono (by linarith only)).add
      (((h.change ht).smul k.center).mono (by linarith only))
  · rw [neg_add]
    exact (h.price ht).smul (k.price ht)

theorem mul (h : Wave w a u) (k : Wave w b v) : Wave w (a+b) (fun t => u t * v t) :=
  h.smul k

theorem cmul (h : Wave w a u) {c : K} (k : Price 0 c) : Wave w a (fun t => c * u t) :=
  ((Wave.c k).mul h).mono (zero_add _).le

theorem pair {g : K → B} (h : Wave w a f) (k : Wave w a g) : Wave w a (fun t => (f t, g t)) :=
  ⟨h.toFlutter.pair k.toFlutter, fun ht => ⟨h.price ht, k.price ht⟩⟩

theorem fst {f : K → A × B} (h : Wave w a f) : Wave w a (fun t => (f t).1) :=
  ⟨h.toFlutter.fst, fun ht => (h.price ht).fst⟩

theorem snd {f : K → A × B} (h : Wave w a f) : Wave w a (fun t => (f t).2) :=
  ⟨h.toFlutter.snd, fun ht => (h.price ht).snd⟩

theorem pi [Finite ι] {f : K → ι → A} (h : ∀ i, Wave w a (fun t => f t i)) :
    Wave w a f :=
  ⟨.pi fun i => (h i).toFlutter, fun ht i => (h i).price ht⟩

theorem apply [Finite ι] {f : K → ι → A} (h : Wave w a f) (i : ι) :
    Wave w a (fun t => f t i) :=
  ⟨h.toFlutter.apply i, fun ht => (h.price ht).apply i⟩

theorem sum {s : Finset ι} {f : K → ι → A} (h : ∀ i ∈ s, Wave w a (fun t => f t i)) :
    Wave w a (fun t => ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Wave.zero (w:=w) (a:=a) (A:=A))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

variable [ArcTheory]

theorem inv (h : Wave w a u) (l : Low 0 (u 0)) (ha : 0 ≤ a) (hw : a ≤ w) :
    Wave w a (fun t => (u t)⁻¹) :=
  h.toFlutter.inv l (sub_nonneg.mpr hw) ha (by rw [add_zero, sub_zero])

omit [ArcTheory] in
theorem sq (h : Wave w a u) : Wave w (a+a) (fun t => u t ^ 2) := by
  simp only [pow_two]
  exact h.mul h

variable [ElemTheory]

theorem sin (h : Wave w a u) (ha : 0 ≤ a) (hw : a ≤ w) :
    Wave w a (fun t => (u t).sin) :=
  h.post (hol_sin _) (fun _ _ => .sin _) (sub_nonneg.mpr hw)
    (neg_nonpos.mpr ha) (by rw [zero_add, sub_zero])

theorem cos (h : Wave w a u) (ha : 0 ≤ a) (hw : a ≤ w) :
    Wave w a (fun t => (u t).cos) :=
  h.post (hol_cos _) (fun _ _ => .cos _) (sub_nonneg.mpr hw)
    (neg_nonpos.mpr ha) (by rw [zero_add, sub_zero])

theorem smoothTransition (h : Wave w a u) (ha : 0 ≤ a) (hw : a ≤ w) :
    Wave w a (fun t => (u t).smoothTransition) :=
  h.post (hol_smoothTransition _) (fun _ _ => .smoothTransition _) (sub_nonneg.mpr hw)
    (neg_nonpos.mpr ha) (by rw [zero_add, sub_zero])

end Wave

section Integral
variable {α U S : Type} [Reps α U]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [IntegrationTheory] [GenericTheory]
  {μ : MeasureZ α} [μ.Finite]

theorem Wave.integral {f : K → α → B} (h : ∀ x ∈ μ.set, Wave w a (fun t => f t x))
    (hl : ∀ t ∈ delta, LiftsOn (f t) μ.set)
    (m : Price 0 μ.mass) : Wave w a (fun t => integralZ μ (f t)) := by
  refine ⟨⟨arc_integralZ_finite (fun x hx => (h x hx).arc) hl, fun {t} ht => ?_⟩,
    fun {t} ht => ?_⟩
  · rw [← integralZ_sub, ← zero_add (w-a)]
    exact price_integralZ_finite m ((hl _ ht).sub (hl _ zero_mem_delta))
      fun x hx => (h x hx).change ht
  · rw [← zero_add (-a)]
    exact price_integralZ_finite m (hl _ ht) fun x hx => (h x hx).price ht

omit [GenericTheory] in
theorem dif_integral_disc [ArcTheory] {f : A → α → B} {x : A}
    (h : ∀ i ∈ μ.set, Hol (fun y => f y i) (disc r x))
    (hl : ∀ y ∈ disc r x, LiftsOn (f y) μ.set) (v : A) :
    difZ (fun y => integralZ μ (f y)) x v = ∫ᶻ i, difZ (fun y => f y i) x v ∂μ := by
  have hol : Hol (fun y => integralZ μ (f y)) (disc r x) :=
    fun _ a m => arc_integralZ_finite (fun i hi => h i hi a m) (fun _ ht => hl _ (m ht))
  obtain ⟨p, hp⟩ := exists_price v
  let c := mon (r-p)
  have d : Price r (c • v) := by
    simpa only [sub_add_cancel] using (Price.mon (r-p)).smul hp
  have m : ∀ t ∈ delta, x + t • (c • v) ∈ disc r x := by
    intro t ht
    simpa only [mem_disc, add_sub_cancel_left, zero_add] using
      (mem_delta.mp ht).smul_price d
  have e := hasDifZ_integralZ_arc (μ:=μ) (f:=fun t => f (x + t • (c • v))) 1
    (fun i hi => (h i hi).line d) (fun t ht => (hl _ (m t ht)).integrableZ) zero_mem_delta
  apply smul_right_injective B (show c ≠ 0 from (mon_pos _).ne')
  dsimp only
  rw [← (hol.at_disc mem_disc_self).difZ_dir_smul, ← integralZ_smul, ← difZ_line, e.difZ]
  refine integralZ_congr fun i hi => ?_
  rw [difZ_line (f:=fun y => f y i), ((h i hi).at_disc mem_disc_self).difZ_dir_smul]

end Integral

/-! ## Root receipt

We contract in ordinary `K` size (not valuation), witnessed by an inverse
preconditioner and estimates on derivatives. -/

namespace Root

def tube (x : A) (ρ : K) := {y | size (y-x) ≤ ρ}

/-- Fixed-point map. -/
def step (F : A → A) (L : A →ₗ[K] A) (y : A) := y - L (F y)

/-- The only radius is `ρ`. Constants deliberately leave room for real receipt
checks to pass to K. -/
structure Pass (F : A → A) (x : A) (ρ : K) (p : ℝ) (L : A →ₗ[K] A) : Prop where
  pos : 0 < ρ
  cheap : ∀ {q : ℝ} {v}, Price q v → Price (q-p) (L v)
  center : size (L (F x)) ≤ ρ / 4
  derivative : ∀ y ∈ tube x ρ, ∀ v,
    size (v - L (difZ F y v)) ≤ 1/4 * size v

/-- Our implicit function has a root selected by this prescription. -/
def pick (F : A → A) (x : A) (ρ : K) :=
  Classical.epsilon fun y => y ∈ tube x ρ ∧ F y = 0

variable {R : Type} [Reps A R]

structure Ticket (F : A → A) (x : A) (ρ : K) (p : ℝ) : Prop where
  pass : ∃ L, Pass F x ρ p L
  lifts : LiftsOn F (tube x ρ)
  hol : ∀ y ∈ tube x ρ, HolAt F y

variable {F : A → A} {x y : A} {ρ : K} {L : A →ₗ[K] A}

theorem Ticket.pos (h : Ticket F x ρ p) : 0 < ρ :=
  let ⟨_, hL⟩ := h.pass
  hL.pos

variable [GenericTheory]

omit [Reps A R] in
theorem mem_self (h : 0 < ρ) : x ∈ tube x ρ := by
  show size (x-x) ≤ _
  rw [sub_self, Cart.size_zero]
  exact h.le

omit [Reps A R] in
theorem segment {z : A} (hy : y ∈ tube x ρ) (hz : z ∈ tube x ρ) (ht : t ∈ Icc 0 1) :
    z + t • (y-z) ∈ tube x ρ := by
  have e : z + t • (y-z) - x = t • (y-x) + (1-t) • (z-x) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  show size (_ - x) ≤ _
  rw [e]
  apply (size_add_le ..).trans
  rw [Cart.size_smul, Cart.size_smul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  calc
    _ ≤ t * ρ + (1-t) * ρ :=
      add_le_add (mul_le_mul_of_nonneg_left hy ht.1)
        (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2))
    _ = ρ := by ring

variable [ArcTheory]

theorem Ticket.nondeg (h : Ticket F x ρ p) (l : Pass F x ρ p L)
    (hy : y ∈ tube x ρ) :
    Function.Injective L ∧ Function.Bijective (difZ F y) := by
  let D := (h.hol _ hy).difZLinear
  have : FiniteDimensional K A :=
    FiniteDimensional.of_injective Cart.coord.toLinearMap Cart.coord.injective
  have ih : Function.Injective (L.comp D) := by
    intro a b e
    have z : (L.comp D) (a-b) = 0 := by rw [map_sub, e, sub_self]
    change L (difZ F y (a-b)) = 0 at z
    have q := l.derivative y hy (a-b)
    rw [z, sub_zero] at q
    exact sub_eq_zero.mp (Cart.size_eq_zero.mp (by linarith only [q, size_nonneg (a-b)]))
  have di : Function.Injective D := fun _ _ e => ih (congrArg L e)
  refine ⟨LinearMap.injective_iff_surjective.mpr (fun a => ?_), di,
    LinearMap.surjective_of_injective di⟩
  obtain ⟨b, e⟩ := LinearMap.surjective_of_injective ih a
  exact ⟨_, e⟩

theorem Ticket.fixed_iff (h : Ticket F x ρ p) (l : Pass F x ρ p L) :
    step F L y = y ↔ F y = 0 := by
  have hi := (h.nondeg l (mem_self h.pos)).1
  simp only [step, sub_eq_self]
  rw [← map_zero L, hi.eq_iff, map_zero]

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

omit [ArcTheory] [GenericTheory] in
theorem Ticket.lifts_step (h : Ticket F x ρ p) :
    LiftsOn (step F L) (tube x ρ) :=
  LiftsOn.id.sub (h.lifts.linear L)

variable [IntegrationTheory]

theorem Ticket.lip (h : Ticket F x ρ p) (l : Pass F x ρ p L) :
    SizeLip (1/4) (step F L) (tube x ρ) := by
  intro y hy z hz
  refine Cart.size_le_iff.mpr ⟨mul_nonneg (by norm_num) (size_nonneg _), fun i => ?_⟩
  let k : K → A := fun t => z + t • (y-z)
  have m : MapsTo k (Icc 0 1) (tube x ρ) := fun _ => segment hy hz
  let D (t : K) := (y-z) - L (difZ F (k t) (y-z))
  have b := (h.lifts_step (L:=L)).comp
    ((LiftsOn.const _).add (.smul .id (.const _))) m
  obtain ⟨t, ht, e⟩ := mean_valueZ (f':=fun t => Cart.coord (D t) i) zero_lt_one
    (b.coord.apply i) (by
      intro t ht
      have d : HasDifZ k t 1 (y-z) := by
        simpa using (HasDifZ.const z).add
          ((HasDifZ.id (x:=t) (v:=1)).smul (.const (y-z)))
      have g := h.hol _ (m (Ioo_subset_Icc_self ht))
      exact ((d.sub ((d.comp g).linear L)).linear Cart.coord.toLinearMap).apply i)
  simp at e
  rw [map_sub, Pi.sub_apply, e]
  exact (Cart.abs_coord_le_size ..).trans (l.derivative _ (m (Ioo_subset_Icc_self ht)) _)

theorem Ticket.half (h : Ticket F x ρ p) (l : Pass F x ρ p L) (hy : y ∈ tube x ρ) :
    size (step F L y - x) ≤ ρ / 2 := by
  rw [← sub_add_sub_cancel (step F L y) (step F L x)]
  calc
    _ ≤ _ := size_add_le ..
    _ ≤ 1/4 * ρ + ρ/4 := by
      refine add_le_add (((h.lip l).bound hy (mem_self h.pos)).trans
        (mul_le_mul_of_nonneg_left hy (by norm_num))) ?_
      rw [step, sub_right_comm, sub_self, zero_sub, Cart.size_neg]
      exact l.center
    _ = _ := by ring

theorem Ticket.exists (h : Ticket F x ρ p) :
    ∃! y, y ∈ tube x ρ ∧ F y = 0 := by
  obtain ⟨L, l⟩ := h.pass
  have g : GuardZ (step F L '' tube x ρ) (tube x ρ) :=
    (GuardZ.ball x ρ).mono_left (image_subset_iff.mpr
      fun _ hy => (h.half l hy).trans_lt (half_lt_self h.pos))
  have s := (h.lip l).shrinks (by norm_num)
  obtain ⟨hy, e⟩ := s.spec_guard ⟨_, mem_self h.pos⟩ g h.lifts_step
  exact ⟨_, ⟨hy, (h.fixed_iff l).mp e⟩, fun z hz =>
    s.uniq hz.1 hy ((h.fixed_iff l).mpr hz.2) e⟩

theorem Ticket.spec (h : Ticket F x ρ p) :
    pick F x ρ ∈ tube x ρ ∧ F (pick F x ρ) = 0 :=
  Classical.epsilon_spec h.exists.exists

theorem Ticket.eq (h : Ticket F x ρ p) (hy : y ∈ tube x ρ) (e : F y = 0) :
    pick F x ρ = y :=
  h.exists.unique h.spec ⟨hy, e⟩

theorem Ticket.room (h : Ticket F x ρ p) :
    size (pick F x ρ - x) ≤ ρ / 2 :=
  let ⟨_, l⟩ := h.pass
  ((h.fixed_iff l).mpr h.spec.2) ▸ h.half l h.spec.1

theorem Ticket.simple (h : Ticket F x ρ p) :
    Function.Bijective (difZ F (pick F x ρ)) :=
  let ⟨_, l⟩ := h.pass
  (h.nondeg l h.spec.1).2

/-! ## Analytic width even at zero-cost scale

Along an input arc we keep the preconditioner of its center fixed. On the chosen
valuation-disc at the center's root, suppose the residual has controlled variation
with the arc parameter. For each point on the arc, the difference from the center-step
is then a valuation contraction. The step itself is still an ordinary size
contraction on the disc. Weak analytic implicit-function theorem applies.

Bounds are on open valuation-discs, with no room required to enlarge them. -/

omit [ArcTheory] [IntegrationTheory] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
private theorem lip_add {f g : A → A} {S : Set A} {c d : K}
    (h : SizeLip c g S) (l : SizeLip d (fun y => f y - g y) S) :
    SizeLip (c+d) f S := by
  intro y hy z hz
  rw [show f y - f z = (g y - g z) + ((f y - g y) - (f z - g z)) from by abel, add_mul]
  exact (size_add_le ..).trans (add_le_add (h.bound hy hz) (l.bound hy hz))

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] [IntegrationTheory] in
private theorem weak {f g : A → A} (h : SizeLip (1/4) g (disc r x))
    (e : g x = x)
    (hl : LiftsOn f (disc r x))
    (hol : Hol (fun y => f y - g y) (disc r x))
    (hq : r < q)
    (hu : ∀ y ∈ disc r x, Price q (f y - g y)) : WeakDisc r f x := by
  have lc : Low 0 (1/4 : K) := by
    have := (ExactPrice.real (by norm_num : (1:ℝ)/4 ≠ 0)).low
    simpa only [map_div₀, map_one, map_ofNat] using this
  have a := lip_add h ((hol.priceLip_disc hu).sizeLip (sub_pos.mpr hq) (by norm_num) lc)
  refine .of_real (d:=1/4+1/4) hl ?_ (by norm_num) (by norm_num) ?_
  · simpa only [map_add, map_div₀, map_one, map_ofNat] using a
  · exact mem_disc.mpr (by simpa only [e] using (hu _ mem_disc_self).high hq)

theorem Ticket.disc_sub (h : Ticket F x ρ p) (hr : Low r ρ) (hy : y ∈ disc r x) :
    disc r (pick F x ρ) ⊆ tube y ρ := by
  intro z hz
  have b : High r ((z-y) - (pick F x ρ - x)) := by
    rw [sub_sub_sub_comm]
    exact (mem_disc.mp hz).sub (mem_disc.mp hy)
  have lc : Low r (ρ/2) := by
    simpa only [sub_zero] using hr.div (Price.ofNat 2) (by norm_num)
  have d := (high_size.mpr b).abs_lt lc
  rw [abs_of_pos (half_pos h.pos), abs_of_nonneg (size_nonneg _)] at d
  show size (z-y) ≤ ρ
  calc
    _ ≤ _ := by
      simpa only [sub_add_cancel] using
        size_add_le ((z-y) - (pick F x ρ - x)) (pick F x ρ - x)
    _ ≤ ρ/2 + ρ/2 := add_le_add d.le h.room
    _ = ρ := add_halves _

theorem flutter_pick {x : K → A} {F : K → A → A}
    (pass : ∀ t ∈ delta, Ticket (F t) (x t) ρ p)
    (hr : Low r ρ) (hx : MapsTo x delta (disc r (x 0)))
    (hol : ∀ t ∈ delta, Hol (F t) (disc r (pick (F 0) (x 0) ρ)))
    (fl : ∀ y ∈ disc r (pick (F 0) (x 0) ρ), Flutter (r+p) (fun t => F t y)) :
    Flutter r (fun t => pick (F t) (x t) ρ) := by
  have h := pass 0 zero_mem_delta
  let c := pick (F 0) (x 0) ρ
  have sub {t} (ht : t ∈ delta) : disc r c ⊆ tube (x t) ρ := h.disc_sub hr (hx ht)
  obtain ⟨L, l⟩ := h.pass
  let f (t : K) := step (F t) L
  have hf (t : K) (ht : t ∈ delta) : WeakDisc r (f t) c := by
    obtain ⟨q, hq, hp⟩ := mem_delta.mp ht
    apply weak ((h.lip l).mono (sub zero_mem_delta)) ((h.fixed_iff l).mpr h.spec.2)
      ((pass t ht).lifts_step.mono (sub ht))
      ((Hol.id.sub ((hol t ht).linear L)).sub
        (Hol.id.sub ((hol 0 zero_mem_delta).linear L))) (lt_add_of_pos_right r hq)
    intro y hy
    dsimp only [f, step]
    rw [sub_sub_sub_cancel_left, ← map_sub]
    exact (l.cheap ((fl y hy).gain ht hp).sub_symm).mono (by linarith only)
  have arc := WeakDisc.arc_fixedZ hf (Arc.const c) fun v hv m => by
    have ha := arc_diag (fun t u => F t (v u))
      (fun t ht => hol t ht hv (fun _ => m _))
      (fun u hu => (fl _ (m u hu)).arc)
    exact hv.sub (ha.linear L)
  refine (Flutter.of_disc arc (fun t ht => (hf t ht).mem)).congr ?_
  intro t ht
  refine ((pass t ht).eq (sub ht (hf t ht).mem) ?_).symm
  have i := (h.nondeg l (mem_self h.pos)).1
  apply i
  rw [map_zero]
  exact sub_eq_self.mp (hf t ht).fixed

end Root

/-! ## Root renderer and bidirectional certificate transfer -/

open Ultra

section
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [Reps A R] [RepsCart A R]

/-- Any norm bounded by a readable scalar is enough. -/
theorem readable {x : Hy R} {u : Hy ℝ} (A : Type) [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [Reps A R] [RepsCart A R]
    {a : K} (h : Reads a u) (l : Ev (‖x‖ ≤ u)) : ∃ y : A, Reads y x := by
  have m : Moderate ‖x‖ :=
    h.moderate.of_bound (.of_abs_le (l.mono fun h =>
      (abs_of_nonneg (norm_nonneg _)).trans_le (h.trans (le_abs_self _))))
  exact m.exists_norm_value

variable [HasSupNorm A R]

namespace Root

theorem read_tube {x : A} {ρ : K} {z y : Hy R} {r : Hy ℝ}
    (hx : Reads x z) (hr : Reads ρ r) (hy : Ev (‖y-z‖ ≤ r)) :
    ∃ a ∈ tube x ρ, Reads a y := by
  obtain ⟨b, hb⟩ := readable A hr hy
  refine ⟨b+x, ?_, (hb.add hx).congr (.of_forall (sub_add_cancel ..))⟩
  show size _ ≤ _
  rw [add_sub_cancel_right]
  exact hb.size.le hr hy

/-- `h` supplied positive flat, needn't know activation or the preconditioner. -/
def render (h : ℝ) (F : R → R) (x : R) (ρ : ℝ) : R :=
  Classical.epsilon fun y =>
    ‖y-x‖ ≤ ρ ∧ ∀ z, ‖z-x‖ ≤ ρ → ‖F y‖ < ‖F z‖ + h

omit [Zoom] [NormedSpace ℝ R] in
theorem render_spec {h : ℝ} (F : R → R) (x : R) {ρ : ℝ}
    (hr : 0 ≤ ρ) (hh : 0 < h) :
    ‖render h F x ρ - x‖ ≤ ρ ∧ ∀ z, ‖z-x‖ ≤ ρ → ‖F (render h F x ρ)‖ < ‖F z‖ + h := by
  let s := (fun y => ‖F y‖) '' {y | ‖y-x‖ ≤ ρ}
  have n : s.Nonempty := ⟨_, x, by simpa using hr, rfl⟩
  have b : BddBelow s := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := exists_lt_of_csInf_lt n (lt_add_of_pos_right _ hh)
  have ex : ∃ y, ‖y-x‖ ≤ ρ ∧ ∀ z, ‖z-x‖ ≤ ρ → ‖F y‖ < ‖F z‖ + h :=
    ⟨y, hy, fun z hz => e.trans_le (add_le_add_left (csInf_le b ⟨z, hz, rfl⟩) _)⟩
  exact Classical.epsilon_spec ex

variable [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem Ticket.render_reads {h r : Hy ℝ} {F : A → A} {G : Hy (R → R)} {x : A} {z : Hy R}
    {ρ : K} (t : Ticket F x ρ p)
    (hx : Reads x z) (hr : Reads ρ r)
    (hh : Ev (0 < h)) (hh' : Reads (0:K) h)
    (m : ModelsOn F G (tube x ρ)) :
    Reads (pick F x ρ) (render h G z r) := by
  obtain ⟨u, hu⟩ := exists_reads (pick F x ρ)
  have he := (hu.sub hx).size.ev_lt hr (t.room.trans_lt (half_lt_self t.pos))
  have hs : Ev (‖render h G z r - z‖ ≤ r ∧ ‖G (render h G z r)‖ ≤ ‖G u‖ + h) := by
    filter_upwards [he, hr.ev_pos t.pos, hh] with i he hr hh
    have spec := render_spec G z hr.le hh
    exact ⟨spec.1, (spec.2 u he.le).le⟩
  obtain ⟨y, hy, hy'⟩ := read_tube hx hr (y:=render h G z r) (hs.mono fun h => h.1)
  have l := (m hy hy').size.le ((m t.spec.1 hu).size.add hh') (hs.mono fun h => h.2)
  rw [add_zero, t.spec.2, Cart.size_zero] at l
  rw [t.eq hy (Cart.size_eq_zero.mp (le_antisymm l (size_nonneg _)))]
  exact hy'

end Root
end

namespace Root

abbrev V (ι : Type) := ι → K
abbrev R (ι : Type) := ι → ℝ

variable [Fintype ι]

/-- Inverse Jacobian stored by columns, also for K. -/
def comb {k : Type} [Field k] (a : ι → ι → k) (v : ι → k) : ι → k := ∑ i, v i • a i

def lin (a : ι → V ι) : V ι →ₗ[K] V ι where
  toFun := comb a
  map_add' := by simp [comb, add_smul, Finset.sum_add_distrib]
  map_smul' := by simp [comb, Finset.smul_sum, mul_smul]

theorem read_comb {a : ι → V ι} {b : Hy (ι → R ι)} {v : V ι} {u : Hy (R ι)}
    (ha : Reads a b) (hv : Reads v u) : Reads (lin a v) (comb b u) :=
  Reads.sum (fun i _ => (hv.apply i).smul (ha.apply i))

/-- Raw root test. No regularity of raw residual needed; supply
a separate raw renderer for the desired Jacobian. -/
def Check (G : R ι → R ι) (J : R ι → R ι → R ι) (z : R ι) (r M : ℝ) : Prop :=
  ∃ a : ι → R ι, ‖a‖ ≤ M ∧ ‖comb a (G z)‖ ≤ r/4 ∧
    ∀ y, ‖y-z‖ ≤ r+r → ∀ v, ‖v‖ ≤ 2 → ‖v - comb a (J y v)‖ ≤ 1/4

variable [GenericTheory]
  {x : V ι} {z : Hy (R ι)} {ρ M : K} {d N : Hy ℝ}
  {F : V ι → V ι} {G : Hy (R ι → R ι)} {J : Hy (R ι → R ι → R ι)}

private theorem norm_err (D L : A →ₗ[K] A)
    (h : ∀ v, size v ≤ 1 → size (v - L (D v)) ≤ 1/4) (v : A) :
    size (v - L (D v)) ≤ 1/4 * size v := by
  rcases (size_nonneg v).eq_or_lt with e|e
  · rw [Cart.size_eq_zero.mp e.symm, map_zero, map_zero, sub_self, Cart.size_zero, mul_zero]
  have t := h ((size v)⁻¹ • v)
  rw [Cart.size_smul, map_smul, map_smul, ← smul_sub, Cart.size_smul,
    abs_of_pos (inv_pos.mpr e), inv_mul_cancel₀ e.ne', inv_mul_le_iff₀ e] at t
  rw [mul_comm]
  exact t le_rfl

theorem ticket_of_check [ArcTheory] (hx : Reads x z) (hr : Reads ρ d) (hm : Reads M N)
    (pos : 0 < ρ) (pm : Price (-p) M)
    (c : Ev (Check G J z d N))
    (hol : ∀ y ∈ tube x ρ, HolAt F y)
    (mod : ModelsOn F G (tube x ρ))
    (jac : ∀ y ∈ tube x ρ, ∀ {v} {w u : Hy (R ι)}, Reads y w → Reads v u →
      Reads (difZ F y v) (J w u)) :
    Ticket F x ρ p := by
  obtain ⟨b, hb⟩ := ev_exists.mp c
  have l : Ev (‖b‖ ≤ N) := hb.mono fun h => h.1
  obtain ⟨a, ha⟩ := readable (ι → V ι) hm l
  have pa : Price (-p) a :=
    price_size.mp (pm.of_le (size_nonneg _) (ha.size.le hm l))
  refine ⟨⟨lin a, pos, ?_, ?_, ?_⟩, mod.lifts, hol⟩
  · intro q v hv
    rw [sub_eq_add_neg]
    exact Price.sum fun i _ => (hv.apply i).smul (pa.apply i)
  · exact (read_comb ha (mod (mem_self pos) hx)).size.le
      (hr.div (.ofNat 4) (by norm_num)) (hb.mono fun h => h.2.1)
  · intro y hy
    refine norm_err (hol y hy).difZLinear (lin a) ?_
    intro v hv
    obtain ⟨w, hw⟩ := exists_reads y
    obtain ⟨u, hu⟩ := exists_reads v
    refine (hu.sub (read_comb ha (jac y hy hw hu))).size.le
      (Reads.one.div (.ofNat 4) (by norm_num)) ?_
    have dw := (hw.sub hx).size.ev_lt (hr.add hr) (lt_of_le_of_lt hy (lt_add_of_pos_right _ pos))
    have du := hu.size.ev_lt (.ofNat 2) (hv.trans_lt (by norm_num))
    filter_upwards [hb, dw, du] with i hb dw du
    exact hb.2.2 _ dw.le _ du.le

variable [ArcTheory]

omit [GenericTheory] in
/-- At birth it suffices to bound solutions of the linearized problem on unit
right hand sides. -/
private theorem precondition {F : V ι → V ι} {x : V ι} (h : HolAt F x)
    (k : ∀ y : V ι, Price 0 y → ∃ v, Price (-p) v ∧ difZ F x v = y) :
    ∃ a : ι → V ι, Price (-p) a ∧ ∀ v, lin a (difZ F x v) = v := by
  classical
  have s (i : ι) : Price 0 (Pi.single i 1 : V ι) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  choose a ha e using fun i => k _ (s i)
  have r (y : V ι) : difZ F x (lin a y) = y := by
    change difZ F x (∑ i, y i • a i) = y
    simp only [h.difZ_dir_sum, h.difZ_dir_smul, e, ← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single _
  have inj : Function.Injective h.difZLinear :=
    LinearMap.injective_iff_surjective.mpr fun y => ⟨_, r y⟩
  exact ⟨a, ha, fun v => inj (r _)⟩

/-- At birth: cost of the preconditioner and data is `p`.
Test column magnitude budget `M` (lower exponent `-q`) with `q > p`.
Probe at tube radius `ρ` having exponent `r > 4p`. -/
theorem check_birth (hx : Reads x z) (hr : Reads ρ d) (hm : Reads M N)
    (pos : 0 < ρ) (pm : 0 < M)
    (hp : 0 ≤ p) (hq : p < q) (hv : 4*p < r) (pr : Price r ρ) (mn : Low (-q) M)
    (hol : Hol F (disc p x))
    (price : ∀ y ∈ disc p x, Price (-p) (F y))
    (root : F x = 0)
    (inv : ∀ y, Price 0 y → ∃ v, Price (-p) v ∧ difZ F x v = y)
    (cen : Reads (F x) (G z))
    (jac : ∀ y ∈ disc p x, ∀ {v} {w u : Hy (R ι)}, Reads y w → Reads v u →
      Reads (difZ F y v) (J w u)) :
    Ev (Check G J z d N) := by
  obtain ⟨a, pa, e⟩ := precondition (hol.at_disc mem_disc_self) inv
  obtain ⟨b, hb⟩ := exists_reads a
  refine ev_exists.mpr ⟨b, ev_and.mpr ⟨?_, ev_and.mpr ⟨?_, ?_⟩⟩⟩
  · have h := ((price_size.mpr pa).high (neg_lt_neg hq)).abs_lt mn
    rw [abs_of_pos pm, abs_of_nonneg (size_nonneg _)] at h
    exact (hb.size.ev_lt hm h).mono le_of_lt
  · refine ((read_comb hb cen).size.ev_lt (hr.div (.ofNat 4) (by norm_num)) ?_).mono le_of_lt
    rw [root, map_zero, Cart.size_zero]
    positivity
  refine ev_forall.mpr fun w => ev_imp.mpr fun dw => ev_forall.mpr fun u => ev_imp.mpr fun du => ?_
  obtain ⟨y, dy, hy⟩ := read_tube hx (hr.add hr) dw
  obtain ⟨v, hv'⟩ := readable (V ι) (.ofNat 2) du
  have pv : Price 0 v :=
    price_size.mp ((Price.ofNat 2).of_le (size_nonneg _) (hv'.size.le (.ofNat 2) du))
  have ds := price_size.mp ((pr.add pr).of_le (size_nonneg _) dy)
  have m : y ∈ disc p x := ds.high (by linarith only [hp, hv])
  refine ((hv'.sub (read_comb hb (jac y m hy hv'))).size.ev_lt
    (Reads.one.div (.ofNat 4) (by norm_num)) ?_).mono le_of_lt
  conv_lhs => arg 1; lhs; rw [← e v]
  rw [← map_sub]
  have pd := (hol.hol_difZ_const (.disc ..) v).price_sub_disc
    (fun _ i => hol.price_difZ_disc price i pv) mem_disc_self m ds.sub_symm
  have pl : Price (-p+0-p+r-p + -p) (lin a (difZ F x v - difZ F y v)) :=
    Price.sum fun i _ => (pd.apply i).smul (pa.apply i)
  have lc : Low 0 (1/4 : K) := by
    have := (ExactPrice.real (by norm_num : (1:ℝ)/4 ≠ 0)).low
    simpa only [map_div₀, map_one, map_ofNat] using this
  have l := ((price_size.mpr pl).high (by linarith only [hv])).abs_lt lc
  simpa [abs_of_nonneg (size_nonneg _)] using l

end Root

end

/-! ## The durable input fields

The ingredients of the exact equations of the decoder are flexible fields, which we
want reconstructed exactly at birth and sufficiently controlled through the
reusable receipt. We filter these fields at birth and store their inputs. Tools
for persistent bounds and faithful encoding. -/

namespace Shelf

open ZoomCalc Ultra Set

/-- Canonical coordinates in which the filter works. Mirroring the choices
of `RepsCart` but at the real level. -/
class Chart (R : Type) [AddCommGroup R] [Module ℝ R] where
  Index : Type
  finite : Finite Index
  coord : R ≃ₗ[ℝ] Index → ℝ

attribute [instance] Chart.finite

instance : Chart ℝ where
  Index := Unit
  finite := inferInstance
  coord := {
    toFun := fun a _ => a
    invFun := fun f => f ()
    left_inv := fun _ => rfl
    right_inv := fun _ => funext fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

variable {ι R S : Type}

section
variable [AddCommGroup R] [Module ℝ R] [Chart R]
variable [AddCommGroup S] [Module ℝ S] [Chart S]

instance [Finite ι] : Chart (ι → R) where
  Index := (_ : ι) × Chart.Index R
  finite := inferInstance
  coord := (LinearEquiv.piCongrRight (fun _ => Chart.coord)).trans
    (LinearEquiv.piCurry ℝ (fun _ _ => ℝ)).symm

instance : Chart (R × S) where
  Index := Chart.Index R ⊕ Chart.Index S
  finite := inferInstance
  coord := (LinearEquiv.prodCongr Chart.coord Chart.coord).trans
    (LinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm

end

variable [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

def keep [c : Chart R] (M : ℝ) (f : R → S) (x : R) : S :=
  letI := Fintype.ofFinite c.Index
  filterRaw M (fun _ => M⁻¹) (fun y => f (c.coord.symm y)) (c.coord x)

/-- Storage condition at budget `M`. -/
def Stored [Chart R] (M : ℝ) (g : R → S) : Prop :=
  ∃ f, Continuous f ∧ (∀ x, ‖f x‖ ≤ M) ∧ g = keep M f

/-- A period of the encoding persists as an exact period of the ingredients. -/
theorem keep_periodic [FilterTheory] [FiniteDimensional ℝ S]
    [c : Chart R] {f : R → S} (hf : Continuous f)
    {u : R} (hp : Function.Periodic f u) (M : ℝ) :
    Function.Periodic (keep M f) u := by
  let := Fintype.ofFinite c.Index
  have h := hf.comp c.coord.symm.toLinearMap.continuous_of_finiteDimensional
  intro x
  exact filterRaw_covariant M (.refl ..) LinearMap.id
    (x:=c.coord x) (y:=c.coord (x+u)) (fun _ => rfl) h h (by
      intro v _
      simpa [add_right_comm _ u] using hp (x + c.coord.symm ((fun _ => M⁻¹) * v)))

section
variable [Zoom] {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [RepsCart B S]
  {p : ℝ} {M : K} {N : Hy ℝ}

/-- This agrees by construction with the `Chart` instance on all shapes we use. -/
abbrev chosen (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [RepsCart A R] : Chart R where
  Index := Cart.Index A
  finite := inferInstance
  coord := RepsCart.coord (A:=A)

/-- Global K fields as read from storage. -/
structure Ink (p : ℝ) (f : A → B) (g : Hy (R → S)) : Prop where
  hol (x) : Hol f (disc p x)
  price (x) : Price (-p) (f x)
  draws (x) : DrawsAt f g x

variable {f : A → B} {g : Hy (R → S)}

omit [AddCommGroup B] [Module K B] [Cart B]
  [RepsCart A R] [RepsCart B S] in
theorem Ink.models (h : Ink p f g) : ModelsOn f g univ :=
  fun _ _ _ hx => (h.draws _).reads hx

omit [RepsCart A R] [RepsCart B S] in
theorem Ink.val {w a : ℝ} [ArcTheory] (h : Ink p f g)
    {x : K → A} (hx : Flutter a x) (l : p ≤ a)
    {b : ℝ} (lp : p ≤ b) (lw : w-b ≤ -p+a-p) :
    Wave w b (fun t => f (x t)) :=
  hx.post (h.hol _) (fun _ _ => h.price _) l (neg_le_neg lp) lw

variable [FilterTheory]

theorem ink [TransferTheory] [c : Chart R] (hc : c = chosen A)
    (hm : Reads M N) (pos : 0 < M) (hp : Price (-p) M)
    (s : Ev (Stored N g)) : Ink p (shadowZ A B g) g := by
  subst c
  let := Fintype.ofFinite (Cart.Index A)
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  obtain ⟨v, hv⟩ := ev_exists.mp s
  let e := RepsCart.coord (A:=A) (R:=R)
  let t : Hy ((Cart.Index A → ℝ) → S) := filterRaw N (fun _ => N⁻¹) (fun y => v (e.symm y))
  have ln : stepR p ≲[thin] N⁻¹ := by
    apply (hm.inv pos.ne').low_iff.mp
    simpa only [neg_neg] using hp.inv pos.ne'
  have rt : RateZ t (univ : Set (Cart.Index A → K)) (-p) p := by
    apply boxRateZ_const_iff.mp
    refine filterRaw_boxRate hm.moderate ((hm.ev_pos pos).mono fun h _ => inv_pos.mpr h)
      (hv.mono fun h => h.1.comp e.symm.toLinearMap.continuous_of_finiteDimensional)
      (fun _ => ln) ?_
    intro _ _ _ _ _ _
    refine .trans (.of_abs_le (hv.mono fun h => ?_)) (hm.price_iff.mp hp)
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (h.2.1 _).trans (le_abs_self _)
  let u := shadowZ (Cart.Index A → K) B t
  have inc : Ink p (fun x => u (Cart.coord x)) g := by
    refine ⟨?_, fun x => rt.price_shadowZ (mem_univ _), ?_⟩
    · intro x
      apply ((rt.mono (subset_univ (disc p (Cart.coord x)))).hol_shadowZ).comp
        (Hol.id.linear Cart.coord.toLinearMap)
      intro y hy
      change High _ (Cart.coord y - Cart.coord x)
      rw [← map_sub, Cart.high_coord]
      exact hy
    · intro x
      have d : DrawsAt (fun z => Cart.coord z) (fun z => e z) x :=
        DrawsAt.id.map _ e.toContinuousLinearEquiv.toContinuousLinearMap fun _ _ h =>
          RepsCart.reads_iff.mp h
      have du : DrawsAt u t (Cart.coord x) :=
        rt.tame.models_shadowZ.drawsAt rt.tame .univ
      exact (du.comp d).congr_raw fun _ _ => hv.mono fun h => congrFun h.2.2 _
  rw [show shadowZ A B g = _ from funext fun _ => inc.models.shadowZ_eq (mem_univ _)]
  exact inc

/-- Filter restoration on a chosen disc at birth. No need for global hol on input. -/
theorem restore [c : Chart R] (hc : c = chosen A)
    (hm : Reads M N) (pos : 0 < M) {q : ℝ} (hq : max 0 p < q) (hp : Low (-q) M)
    (co : Ev (Continuous g)) {x : A} (hol : Hol f (disc p x)) (m : ModelsOn f g (disc p x)) :
    ModelsOn f (keep N g) (disc p x) := by
  subst c
  let := Fintype.ofFinite (Cart.Index A)
  let e := RepsCart.coord (A:=A) (R:=R)
  let d := Cart.coord (A:=A)
  have map (y) : y ∈ disc p x ↔ d y ∈ disc p (d x) := by
    rw [mem_disc, mem_disc, ← map_sub, Cart.high_coord]
  have ms : MapsTo d.symm (box (fun _ => p) (d x)) (disc p x) := by
    rw [box_const]
    intro y hy
    rwa [map, d.apply_symm_apply]
  have mt : ModelsOn (fun y => f (d.symm y)) (fun y => g (e.symm y))
      (box (fun _ => p) (d x)) := by
    intro y hy z hz
    apply m (ms hy)
    apply RepsCart.reads_iff.mpr
    change ∀ i, Reads (d (d.symm y) i) (e (e.symm z) i)
    simpa only [LinearEquiv.apply_symm_apply]
  obtain ⟨hq0, hqp⟩ := max_lt_iff.mp hq
  have huge (t : ℝ) : Ev (t < N) := by
    have h := ((Price.real t).high (neg_lt_zero.mpr hq0)).abs_lt hp
    rw [abs_of_pos pos] at h
    exact (Reads.real t).ev_lt hm ((le_abs_self _).trans_lt h)
  have tiny := (hm.inv pos.ne').high_iff.mp
    (hp.inv.high (show p < - -q by rwa [neg_neg]))
  have mf := mt.filtered (σ:=fun _ => N⁻¹)
    (hol.comp (Hol.id.linear d.symm.toLinearMap) ms)
    (co.mono fun h => h.comp e.symm.toLinearMap.continuous_of_finiteDimensional)
    huge (fun _ => tiny)
  rw [box_const] at mf
  intro y hy z hz
  have t := mf ((map y).mp hy) (RepsCart.reads_coord.mpr hz)
  simp only [LinearEquiv.symm_apply_apply] at t
  exact t

end

/-! ## Periodization

At birth, first continuousize arbitrary models. Force exact raw periods by cutting
down to bounded angle coordinates with interpolation near the seam. Clip to a storable
range, then filter. The procedure takes raw models to durable fields.
-/

/-- Wrap a single coordinate, interpolating near seam. -/
def wrap (u : R) (a : R → ℝ) (f : R → S) (x : R) : S :=
  let t := Int.fract (a x)
  (1-t) • f (x + (t - a x) • u) + t • f (x + (t-1 - a x) • u)

def wraps (u : ι → R) (a : ι → R → ℝ) : List ι → (R → S) → R → S
  | [], f => f
  | i :: l, f => wrap (u i) (a i) (wraps u a l f)

/-- Clip output norm to `M`. -/
def clip (M : ℝ) (y : S) : S := (M / max M ‖y‖) • y

def pre [Fintype ι] (M h : ℝ) (u : ι → R) (a : ι → R → ℝ) (g : R → S) :=
  clip M ∘ wraps u a Finset.univ.toList (continuousizeRaw h g)

/-- Durable raw encoding procedure for one field. -/
def encode [Chart R] [Fintype ι] (M h : ℝ) (u : ι → R) (a : ι → R → ℝ) (g : R → S) :=
  keep M (pre M h u a g)

theorem wrap_continuous {u : R} {a : R → ℝ} {f : R → S}
    (ha : Continuous a) (hf : Continuous f) :
    Continuous (wrap u a f) := by
  refine ContinuousOn.comp_fract
    (f:=fun x t => (1-t) • f (x + (t - a x) • u) + t • f (x + (t-1 - a x) • u)) ?_ ha ?_
  · unfold Function.uncurry
    exact Continuous.continuousOn (by fun_prop)
  · intro x
    simp

theorem wrap_periodic {u : R} {a : R → ℝ} {f : R → S}
    (ha : ∀ x, a (x+u) = a x + 1) : Function.Periodic (wrap u a f) u := by
  intro x
  have e (t : ℝ) : x+u + (t - (a x + 1)) • u = x + (t - a x) • u := by
    rw [← sub_sub, sub_smul, one_smul]
    abel
  simp only [wrap, ha, Int.fract_add_one, e]

theorem wraps_periodic {u : ι → R} {a : ι → R → ℝ}
    (self : ∀ i x, a i (x + u i) = a i x + 1)
    (orth : ∀ i j, i ≠ j → ∀ x, a i (x + u j) = a i x)
    (f : R → S) (i : ι) (l : List ι) (h : i ∈ l) :
    Function.Periodic (wraps u a l f) (u i) := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [wraps]
    by_cases e : j = i
    · subst j; exact wrap_periodic (self i)
    intro x
    specialize ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    simp only [wrap, orth j i e, add_right_comm x (u i)]
    rw [ih, ih]

theorem wraps_continuous {u : ι → R} {a : ι → R → ℝ} {f : R → S}
    (ha : ∀ i, Continuous (a i)) (hf : Continuous f) (l : List ι) :
    Continuous (wraps u a l f) := by
  induction l with
  | nil => exact hf
  | cons i _ ih => exact wrap_continuous (ha i) ih

theorem clip_continuous {M : ℝ} (h : 0 < M) : Continuous (clip M : S → S) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (lt_of_lt_of_le h (le_max_left ..)).ne')).smul continuous_id'

theorem clip_bound {M : ℝ} (h : 0 < M) (x : S) : ‖clip M x‖ ≤ M := by
  have p : 0 < max M ‖x‖ := h.trans_le (le_max_left ..)
  rw [clip, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h p), div_mul_eq_mul_div,
    div_le_iff₀ p]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) h.le

theorem clip_eq {M : ℝ} {x : S} (h : ‖x‖ < M) : clip M x = x := by
  rw [clip, max_eq_left h.le, div_self ((norm_nonneg _).trans_lt h).ne', one_smul]

/-- Raw wrapping axes, one period `u i` and (typically linear)
readout `a i` with `a i x` measured in periods. -/
structure Axes (ι R : Type) where
  u : ι → R
  a : ι → R → ℝ

structure Axes.Good (A : Axes ι R) : Prop where
  continuous (i) : Continuous (A.a i)
  self (i) (x) : A.a i (x + A.u i) = A.a i x + 1
  orth (i j) : i ≠ j → ∀ x, A.a i (x + A.u j) = A.a i x

section
variable [FilterTheory]
  [FiniteDimensional ℝ R] [FiniteDimensional ℝ S]
  [Fintype ι]
  {M h : ℝ} {A : Axes ι R}

theorem Axes.Good.pre (e : A.Good)
    (m : 0 < M) (p : 0 < h) (f : R → S) : Continuous (Shelf.pre M h A.u A.a f) :=
  (clip_continuous m).comp
    (wraps_continuous e.continuous (continuousizeRaw_spec p f).1 _)

theorem Axes.Good.stored [Chart R] (e : A.Good) (m : 0 < M) (p : 0 < h) (f : R → S) :
    Stored M (encode M h A.u A.a f) ∧
    (∀ i, Function.Periodic (encode M h A.u A.a f) (A.u i)) :=
  ⟨⟨_, e.pre m p f, fun _ => clip_bound m _, rfl⟩, fun i =>
    keep_periodic (e.pre m p f)
      ((wraps_periodic e.self e.orth _ i Finset.univ.toList (by simp)).comp (clip M)) M⟩

end

variable [Zoom] {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [RepsCart B S]
  {U : Set A} {f : A → B} {g : Hy (R → S)}

/-- Periodicity including the region of interest. -/
def Period (f : A → B) (U : Set A) (u : A) :=
  ∀ x ∈ U, ∀ t : K, IntK t → x + t • u ∈ U ∧ f (x + t • u) = f x

theorem wrap_models {u : A} {v : Hy R} {a : Hy (R → ℝ)}
    (hu : Reads u v) (ha : ∀ {x : A} {y : Hy R}, Reads x y → Moderate (a y))
    (p : Period f U u)
    (m : ModelsOn f g U) :
    ModelsOn f (wrap v a g) U := by
  intro x hx y hy
  obtain ⟨s, hs⟩ := (ha hy).exists_value
  obtain ⟨t, ht⟩ := readable K Reads.one (x:=Int.fract (a y)) (.of_forall (by
    intro
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le))
  have j : IntK (t-s) :=
    ⟨-⌊a y⌋, (ht.sub hs).congr (.of_forall (by intro; rw [Int.fract, Int.cast_neg]; abel))⟩
  have k : IntK (t-1-s) := by rw [sub_right_comm]; exact j.sub .one
  obtain ⟨pj, ej⟩ := p x hx _ j
  obtain ⟨pk, ek⟩ := p x hx _ k
  have rj := m pj (hy.add ((ht.sub hs).smul hu))
  have rk := m pk (hy.add (((ht.sub .one).sub hs).smul hu))
  have r := ((Reads.one.sub ht).smul rj).add (ht.smul rk)
  rw [ej, ek, ← add_smul, sub_add_cancel, one_smul] at r
  exact r

structure Axes.Tied (u : ι → A) (b : Hy (Axes ι R)) : Prop where
  good : Ev b.Good
  reads (i) : Reads (u i) (b.u i)
  moderate (i) {x : A} {y : Hy R} : Reads x y → Moderate (b.a i y)

variable {u : ι → A} {b : Hy (Axes ι R)}

theorem Axes.Tied.wraps (h : Axes.Tied u b) (p : ∀ i, Period f U (u i))
    (l : List ι) (m : ModelsOn f g U) : ModelsOn f (Shelf.wraps b.u b.a l g) U := by
  induction l with
  | nil => exact m
  | cons i _ ih => exact wrap_models (h.reads i) (h.moderate i) (p i) ih

omit [AddCommGroup B] [Module K B] [Cart B] [RepsCart B S] in
theorem Ink.periodic {p : ℝ} (h : Ink p f g) {u : A} {v : Hy R} (hu : Reads u v)
    (e : Ev (Function.Periodic g v)) (t : K) (j : IntK t) (x : A) :
    f (x + t • u) = f x := by
  obtain ⟨n, hn⟩ := j
  obtain ⟨y, hy⟩ := exists_reads x
  apply (h.models (mem_univ _) (hy.add (hn.smul hu))).eq (h.models (mem_univ _) hy)
  filter_upwards [e] with i hi
  rw [Int.cast_smul_eq_zsmul]
  exact hi.zsmul n y

variable [Fintype ι] [FilterTheory]

/-- Birth requirements on the fields. -/
structure Fresh (p : ℝ) (U : Set A) (f : A → B) (g : Hy (R → S)) : Prop where
  hol : ∀ x ∈ U, Hol f (disc p x)
  wide : ∀ x ∈ U, disc p x ⊆ U
  price : ∀ x ∈ U, Price (-p) (f x)
  models : ModelsOn f g U

variable [GenericTheory] [HasSupNorm B S]
  {p : ℝ} {M : K} {N h : Hy ℝ}

theorem Fresh.encode [c : Chart R] (hc : c = chosen A)
    (fresh : Fresh p U f g) (per : ∀ i, Period f U (u i)) (tie : Axes.Tied u b)
    (hm : Reads M N) (pos : 0 < M) {q : ℝ} (hq : max 0 p < q) (hp : Low (-q) M)
    (hh : Ev (0 < h)) (hh' : Flat h) :
    EqOn (shadowZ A B (Shelf.encode N h b.u b.a g)) f U := by
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  have mod : ModelsOn f (pre N h b.u b.a g) U := by
    intro x hx y hy
    have r := tie.wraps per Finset.univ.toList (fresh.models.continuousized hh hh') hx hy
    refine r.congr ((r.size.ev_lt hm ?_).mono fun l => (clip_eq l).symm)
    have k := ((Cart.price_size.mpr (fresh.price x hx)).high
      (neg_lt_neg (max_lt_iff.mp hq).2)).abs_lt hp
    rwa [abs_of_nonneg (Cart.size_nonneg _), abs_of_pos pos] at k
  have co : Ev (Continuous (pre N h b.u b.a g)) := by
    filter_upwards [tie.good, hm.ev_pos pos, hh] with i hg hm hh
    exact hg.pre hm hh g
  intro x hx
  exact (restore hc hm pos hq hp co (fresh.hol _ hx)
    (mod.mono (fresh.wide _ hx))).shadowZ_eq mem_disc_self

end Shelf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island
