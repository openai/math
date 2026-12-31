module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolRunes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra

/-!
# Transverse prices

Reflecting proof; membrane perturbation.
We estimate tickets (`Runes`) on analytic trajectories — ultimately tours,
but also some other arcs, including displacements in the slice variables.
We make the estimates with a rough transverse band b (it can be zero:
then we need the exact prices). Also consider families indexed by
longitude and track a second price for Lipschitz estimates.

* `Sash`: tickets on a trajectory, with a price; uses `Silk` for orbital
  tails and `Dart` for coefficients. With longitude: `Sail` (tickets),
  `Coast` (coefficients), `Trot` (other variables, or simply ignoring
  transverse regularity).
* Reading a ticket (`Brim.Firm.score`, `Sail.score`), on test trajectories
  in the mold. Some care with changing dilation.
* Application to tours: reading at a carrier (`Tour.heard`); estimates
  including for the change from the center to the solution variables
  (`heard_shift`), spin estimates. In `heard_shift` we amplify the
  displacement according to its **sup** price, letting speeds grow.
* Transverse action estimates for tours, applicable also to harmonics
  (`On.act`, `On.unwrap_bound`).
* Estimates for the longitudinal part of a symbol (`flash`). On carriers
  we get an extra power for the sup estimate (and vertical discount
  in both sup and Lipschitz estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc Pack
open scoped ComplexConjugate

section
variable [Zoom]

/-- Larger ball to state coefficient regularity (buffer for liftability
through the boundary of transverse support). -/
def yard (b : ℝ) : Set Y := {y | Price (-b - 1 / 4) y}

/-- Priced coefficient arc with transverse regularity. Prices and arcs
are only needed on our support ball. -/
structure Dart {A R : Type} [Prices A] [Arcs A] [Reps A R] (b p : ℝ) (f : K → Y → A) : Prop where
  reg {t : K} : t ∈ delta → RegularZ b (f t) (yard b)
  eval {y} : Price (-b) y → BoundArc p (fun t => f t y)

/-- Priced orbital arc, in a band. -/
structure Silk (b p : ℝ) (f : K → Orbital) : Prop extends BoundArc p f where
  band {t : K} : t ∈ delta → PhaseBand b b (f t)

/-- Priced ticket arc. -/
structure Sash (b p : ℝ) (f : K → Ticket) : Prop where
  dart : Dart b p (fun t => (f t).1)
  silk : Silk b p (fun t => (f t).2.1)
  tone : BoundArc p (fun t => (f t).2.2)

variable {A B : Type} [Prices A] [Prices B] [Arcs A] [Arcs B] {p q b : ℝ} {t : K}

namespace BoundArc

theorem pair {f : K → A} {g : K → B} (hf : BoundArc p f) (hg : BoundArc p g) :
    BoundArc p (fun t => (f t, g t)) :=
  ⟨⟨hf.arc, hg.arc⟩, fun _ h => ⟨hf.price _ h, hg.price _ h⟩⟩

theorem fst {f : K → A × B} (hf : BoundArc p f) : BoundArc p (fun t => (f t).1) :=
  ⟨hf.arc.1, fun _ h => (hf.price _ h).1⟩

theorem snd {f : K → A × B} (hf : BoundArc p f) : BoundArc p (fun t => (f t).2) :=
  ⟨hf.arc.2, fun _ h => (hf.price _ h).2⟩

theorem apply {ι : Type} {f : K → ι → A} (h : BoundArc p f) (i) :
    BoundArc p (fun t => f t i) := ⟨h.arc i, fun _ ht => h.price _ ht i⟩

variable {u v : K → KC}

theorem cmul (h : BoundArc p u) (g : BoundArc q v) : BoundArc (p + q) (fun t => u t * v t) :=
  ⟨h.arc.mul g.arc, fun _ ht => (h.price _ ht).mul (g.price _ ht)⟩

theorem ofK {f : K → K} (h : BoundArc p f) : BoundArc p (fun t => (f t : KC)) :=
  ⟨h.arc.ofK, fun _ ht => (h.price _ ht).ofK⟩

theorem re (h : BoundArc p u) : BoundArc p (fun t => (u t).re) :=
  ⟨h.arc.re, fun _ ht => (h.price _ ht).re⟩

theorem im (h : BoundArc p u) : BoundArc p (fun t => (u t).im) :=
  ⟨h.arc.im, fun _ ht => (h.price _ ht).im⟩

theorem conj' (h : BoundArc p u) : BoundArc p (fun t => conj (u t)) :=
  ⟨⟨by simpa using h.arc.re, by simpa using h.arc.im.neg⟩, fun _ ht => (h.price _ ht).conj⟩

theorem freeze {f : K → A} (h : BoundArc p f) (ht : t ∈ delta) :
    BoundArc p (fun _ => f t) := const (h.price _ ht)
end BoundArc

namespace Dart
variable {R S : Type} [Reps A R] [Reps B S] {f : K → Y → A}

theorem freeze (h : Dart b p f) (ht : t ∈ delta) : Dart b p (fun _ => f t) :=
  ⟨fun _ => h.reg ht, fun hy => (h.eval hy).freeze ht⟩

theorem uniform {a : K → A} (h : BoundArc p a) : Dart b p (fun t _ => a t) :=
  ⟨fun _ => .const _, fun _ => h⟩

variable {w : K → Y → A × B}

theorem fst (h : Dart b p w) : Dart b p (fun t y => (w t y).1) :=
  ⟨fun ht => (h.reg ht).fst, fun hy => (h.eval hy).fst⟩

theorem snd (h : Dart b p w) : Dart b p (fun t y => (w t y).2) :=
  ⟨fun ht => (h.reg ht).snd, fun hy => (h.eval hy).snd⟩

theorem ofK {f : K → Y → K} (h : Dart b p f) : Dart b p (fun t y => (f t y : KC)) :=
  ⟨fun ht => (h.reg ht).ofK, fun hy => (h.eval hy).ofK⟩

variable [AddCommGroup A] [Module K A] [Cart A]

theorem zero : Dart b p (fun _ _ => (0 : A)) := uniform .zero

end Dart

namespace Silk
variable {u v : K → Orbital}

theorem mono (h : Silk b p u) (e : q ≤ p) : Silk b q u := ⟨h.toBoundArc.mono e, h.band⟩

theorem wider (h : Silk b p u) {d} (e : b ≤ d) : Silk d p u :=
  ⟨h.toBoundArc, fun ht => (h.band ht).mono e e⟩

theorem congr (h : Silk b p u) (e : ∀ t ∈ delta, u t = v t) : Silk b p v :=
  ⟨h.toBoundArc.congr e, fun ht => e _ ht ▸ h.band ht⟩

theorem freeze (h : Silk b p u) (ht : t ∈ delta) : Silk b p (fun _ => u t) :=
  ⟨h.toBoundArc.freeze ht, fun _ => h.band ht⟩

theorem zero : Silk b p (fun _ => 0) := ⟨.zero, fun _ => .zero⟩

theorem add (h : Silk b p u) (g : Silk b p v) : Silk b p (fun t => u t + v t) :=
  ⟨h.toBoundArc.add g.toBoundArc, fun ht => (h.band ht).add (g.band ht)⟩

theorem sub (h : Silk b p u) (g : Silk b p v) : Silk b p (fun t => u t - v t) :=
  ⟨h.toBoundArc.sub g.toBoundArc, fun ht => (h.band ht).sub (g.band ht)⟩

theorem smul {a : K → K} (ha : BoundArc p a) (h : Silk b q u) :
    Silk b (p + q) (fun t => a t • u t) :=
  ⟨ha.smul h.toBoundArc, fun ht => (h.band ht).const_smul (a _)⟩

theorem csmul {a : K → KC} (ha : BoundArc p a) (h : Silk b q u) :
    Silk b (p + q) (fun t => a t • u t) :=
  ⟨⟨fun y => ha.arc.mul (h.arc y), fun _ ht => (ha.price _ ht).smul (h.price _ ht)⟩,
    fun ht => (h.band ht).const_smul (a _)⟩

theorem band_mul (hb : 0 ≤ b) {c v : Orbital} (hc : RegularZ b c (yard b))
    (hv : PhaseBand b b v) : PhaseBand b b (fun y => c y * v y) where
  lifts := by
    refine LiftsOn.glue₂ (.high .id (-b - 1 / 4)) (.not_price .id (-b)) ?_ ?_ ?_
    · intro y _
      by_cases h : Price (-b) y
      · exact .inl (h.high (by rarith []))
      · exact .inr h
    · exact ((hc.liftsOn.mono fun _ h => h.2.price).mul (hv.lifts.mono (Set.subset_univ _)))
    · exact (LiftsOn.const 0).congr fun _ h => by rw [hv.eq_zero h.2, mul_zero]
  support _ h := hv.support _ (right_ne_zero_of_mul h)
  hol y := by
    by_cases h : Price (-b) y
    · have := hc.hol y (h.mono (by rarith []))
      rw [kBall_eq_disc] at this
      exact this.mul (hv.hol _)
    · apply (Hol.const 0).congr
      intro z hz
      dsimp only
      rw [hv.eq_zero, mul_zero]
      intro e
      apply h
      have d := e.sub ((mem_disc.mp hz).price.mono (by rarith [hb]))
      simpa using d

theorem mul_dart (hb : 0 ≤ b) {c : K → Orbital} (hc : Dart b p c) (h : Silk b q u) :
    Silk b (p + q) (fun t y => c t y * u t y) where
  band ht := band_mul hb (hc.reg ht) (h.band ht)
  toBoundArc := by
    have e (y) : BoundArc (p + q) (fun t => c t y * u t y) := by
      by_cases hy : Price (-b) y
      · exact (hc.eval hy).cmul (h.toBoundArc.apply y)
      · exact BoundArc.zero.congr fun _ ht => by rw [(h.band ht).eq_zero hy, mul_zero]
    exact ⟨fun y => (e y).arc, fun _ ht y => (e y).price _ ht⟩

theorem smul_dart (hb : 0 ≤ b) {c : K → Y → K} (hc : Dart b p c) (h : Silk b q u) :
    Silk b (p + q) (fun t y => c t y • u t y) := by
  simp only [KC.smul_def]
  exact h.mul_dart hb hc.ofK

theorem web (h : Silk b p u) (ht : t ∈ delta) : Web 0 b b (fun _ => u t) :=
  .const (h.band ht)

theorem deriv [RibbonTheory] (h : Silk b p u) {v} (hv : Price 0 v) :
    Silk b (p - b) (fun t y => difZ (u t) y v) where
  arc := arc_web_deriv_y (fun _ ht => h.web ht) (fun _ => h.arc) v 0
  price _ ht := (h.web ht).price_deriv_y (fun _ => h.price _ ht) hv 0
  band ht := ((h.web ht).deriv_y v).band 0

theorem partials [RibbonTheory] (h : Silk b p u) (i : Fin 2) :
    Silk b (p - b) (fun t y => difZ (u t) y (Pi.single i 1)) :=
  h.deriv fun j => by rw [Pi.single_apply]; split; exact .one; exact .zero

theorem mom [RibbonTheory] (h : Silk b p u) (i : Fin 2) :
    Silk b (p - b) (fun t => pOp i (u t)) :=
  ((h.partials i).csmul (.const (Price.I.neg))).mono (zero_add _).symm.le

theorem reg_id : RegularZ b (fun y => y) (yard b) := ⟨.id, fun _ _ => .id⟩

theorem coord (b) (i : Fin 2) : Dart b (-b) (fun _ y => y i) :=
  ⟨fun _ => reg_id.apply i, fun hy => .const (hy i)⟩

theorem euler [RibbonTheory] [ArcTheory] (hb : 0 ≤ b) (h : Silk b p u) :
    Silk b (-b + (p - b)) (fun t y => difZ (u t) y y) := by
  have d i := (h.partials i).smul_dart hb (coord _ i)
  refine ((d 0).add (d 1)).congr fun t ht => funext fun y => ?_
  have a := (h.band ht).softZ.holAt y
  dsimp only [Pi.add_apply]
  rw [← a.difZ_dir_smul, ← a.difZ_dir_smul, ← a.difZ_dir_add]
  congr 1
  ext i
  fin_cases i <;> simp

variable [RibbonTheory] [IntegrationTheory]

theorem integral (h : Silk b p u) : BoundArc (p - 2 * b) (fun t => integralZ volumeZ (u t)) where
  arc := arc_integralZ (fun y _ => h.arc y) (fun _ ht => (h.web ht).integrable_slice 0)
  price _ ht := (h.web ht).price_integral_y (fun _ => h.price _ ht) 0

theorem ip (h : Silk b p u) (g : Silk b q v) :
    BoundArc (p + q - 2 * b) (fun t => kip2 (u t) (v t)) := by
  have w (y) := (h.toBoundArc.apply y).conj'.cmul (g.toBoundArc.apply y)
  simp only [kip2_kc]
  exact integral {
    arc := fun y => (w y).arc
    price := fun _ ht y => (w y).price _ ht
    band := fun ht => (h.band ht).conj.mul (g.band ht)
  }

theorem across' (hb : 0 ≤ b) (h : Silk b 0 u) (g : Silk b q v) :
    Silk b (q - 2 * b) (fun t => v t - kip2 (u t) (v t) • u t) :=
  (g.mono (by rarith [hb])).sub ((h.csmul (h.ip g)).mono (by rarith []))

end Silk

namespace Sash
variable {f : K → Ticket}

theorem freeze (h : Sash b p f) (ht : t ∈ delta) : Sash b p (fun _ => f t) :=
  ⟨h.dart.freeze ht, h.silk.freeze ht, h.tone.freeze ht⟩

theorem rune {c} (h : Dart b p c) : Sash b p (fun t => Ticket.rune (c t)) :=
  ⟨h, .zero, .zero⟩

theorem tail {u s} (hu : Silk b p u) (hs : BoundArc p s) :
    Sash b p (fun t => Ticket.tail (u t, s t)) := ⟨.zero, hu, hs⟩

end Sash

/-- A scale path, with relative motion smaller than transverse resolution. -/
structure Thimble (b p : ℝ) (f : K → K) : Prop where
  arc : Arc f
  stamp {t : K} : t ∈ delta → ExactPrice p (f t)
  step {t : K} : t ∈ delta → High (p + 4 * b) (f t - f 0)

namespace Thimble
variable {f g : K → K}

theorem bound (h : Thimble b p f) : BoundArc p f :=
  ⟨h.arc, fun _ ht => (h.stamp ht).price⟩

theorem mul (h : Thimble b p f) (k : Thimble b q g) :
    Thimble b (p + q) (fun t => f t * g t) where
  arc := h.arc.mul k.arc
  stamp ht := (h.stamp ht).mul (k.stamp ht)
  step {t} ht := by
    rw [← sub_add_sub_cancel (f t * g t) (f 0 * g t) (f 0 * g 0), ← sub_mul, ← mul_sub]
    exact (((h.step ht).mul_price (k.stamp ht).price).mono (by rarith [])).add
      (((h.stamp zero_mem_delta).price.mul_high (k.step ht)).mono (by rarith []))

theorem inv [ArcTheory] (h : Thimble b p f) : Thimble b (-p) (fun t => (f t)⁻¹) where
  arc := (h.bound.inv (h.stamp zero_mem_delta).low).arc
  stamp ht := (h.stamp ht).inv
  step ht := by
    have a := h.stamp ht
    have z := h.stamp zero_mem_delta
    rw [inv_sub_inv a.ne_zero z.ne_zero]
    exact ((h.step ht).sub_symm.div (a.mul z).low).mono (by rarith [])

variable [ElemTheory]

theorem sqrt (h : Thimble b p f) (e : ∀ t ∈ delta, 0 ≤ f t) :
    Thimble b (p / 2) (fun t => (f t).sqrt) where
  arc := h.arc.sqrt (h.stamp zero_mem_delta).low fun _ ht =>
    (h.stamp ht).price.sub (h.stamp zero_mem_delta).price
  stamp ht := (h.stamp ht).sqrt (e _ ht)
  step {t} ht := by
    have low : Low (p / 2) ((f t).sqrt + (f 0).sqrt) :=
      ((h.stamp ht).sqrt (e _ ht)).low.of_abs_le (by
        rw [abs_of_nonneg (K.sqrt_nonneg _)]
        exact (le_add_of_nonneg_right (K.sqrt_nonneg _)).trans (le_abs_self _))
    rw [show (f t).sqrt - (f 0).sqrt = (f t - f 0) / ((f t).sqrt + (f 0).sqrt) by
      rw [eq_div_iff low.ne_zero, mul_comm, ← sq_sub_sq, K.sq_sqrt (e _ ht),
        K.sq_sqrt (e _ zero_mem_delta)]]
    exact ((h.step ht).div low).mono (by rarith [])

theorem abs (h : Thimble b p f) : Thimble b p (fun t => |f t|) := by
  simpa only [add_self_div_two, ← sq, K.sqrt_sq_eq_abs] using
    (h.mul h).sqrt (fun _ _ => mul_self_nonneg _)
end Thimble

namespace Silk
variable {d : ℝ} {u : K → Orbital} [RibbonTheory]

theorem dilate (h : Silk b p u) {s} (hs : Thimble b d s) (hd : 0 ≤ d) (hw : d ≤ b) :
    Silk (2 * b) p (fun t y => u t (s t • y)) := by
  have band {t} (ht : t ∈ delta) : PhaseBand (2 * b) (2 * b) (fun y => u t (s t • y)) := by
    refine (h.band ht).comp ((LiftsOn.const _).smul .id) ?_ (fun _ => (Hol.const _).smul .id) ?_
    · intro y hy
      have x := hs.stamp ht
      have z := x.inv.price.smul hy
      rw [inv_smul_smul₀ x.ne_zero] at z
      exact z.mono (by rarith [hw])
    · intro y z hz
      rw [mem_disc, ← smul_sub]
      exact ((hs.stamp ht).price.smul_high (mem_disc.mp hz)).mono (by rarith [hw, hd])
  refine ⟨⟨fun y => ?_, fun _ ht _ => h.price _ ht _⟩, band⟩
  by_cases hy : Price (-(2 * b)) y
  · refine arc_eval_web (u := fun t _ => u t) (ψ := fun _ => 0) (fun _ ht => h.web ht)
      (fun _ => h.arc) (Arc.const 0)
      (fun _ _ => by rw [sub_self]; exact .zero) (hs.arc.smul (.const y)) ?_
    intro t ht
    rw [← sub_smul]
    exact ((hs.step ht).smul_price hy).mono (by rarith [hd, hw])
  · exact (Arc.const 0).congr fun _ ht => ((band ht).eq_zero hy).symm

theorem std [ArcTheory] [ElemTheory] (h : Silk b p u) {β f}
    (hβ : Thimble b 0 β) (hf : Thimble b (-2 * d) f) (hf' : ∀ t ∈ delta, 0 ≤ f t)
    (hd : 0 ≤ d) (hw : d ≤ b) :
    Silk (2 * b) p (fun t => qStd (β t) (f t) (u t)) := by
  have g := ((hβ.abs.mul hf).sqrt fun _ ht => mul_nonneg (abs_nonneg _) (hf' _ ht)).inv
  rw [show -((0 + -2 * d) / 2) = d by ring] at g
  exact (((h.dilate g hd hw).smul g.bound).smul (hf.sqrt hf').bound).mono (by rarith [])
end Silk

namespace Dart
variable {c : K → Rune} {U : K → Orbital} (hb : 0 ≤ b) (hc : Dart b p c)
  (hu : Silk b q U)
include hb hc hu

theorem touch : Silk b (p + q) (fun t => Rune.touch (U t) (c t)) := hu.smul_dart hb hc.fst

theorem act [RibbonTheory] {f : K → K} (hf : BoundArc (-2 * b) f) :
    Silk b (p + q - 2 * b) (fun t => Rune.act (f t) (U t) (c t)) :=
  ((((hu.smul hf).smul_dart hb hc.fst).mono (q := p + q - 2 * b) (by rarith [])).add
    ((hu.mul_dart hb hc.snd.fst).mono (by rarith [hb])) |>.add
    (((hu.mom 0).smul_dart hb hc.snd.snd.fst).mono (by rarith [hb])) |>.add
    (((hu.mom 1).smul_dart hb hc.snd.snd.snd).mono (by rarith [hb])))

theorem chink [RibbonTheory] [IntegrationTheory] :
    BoundArc (q + (p + q) - 2 * b) (fun t => Rune.chink (U t) (c t)) :=
  (hu.ip (hc.touch hb hu)).re
end Dart
end

section
variable [Request] [Design] [Block]

def Mold.face (dye : KC) (m : Mold) : Face :=
  ⟨m.β, m.mass, m.freq, m.hat, dye * m.tone, m.u⟩

theorem Mold.face_A (dye : KC) (m : Mold) : (m.face dye).A = dye • m.amp := by
  unfold face Face.A amp
  rw [mul_smul, smul_comm]
  rfl

namespace Brim

structure Firm (s : Brim) (x : K → Face) : Prop where
  β : Thimble s.b 0 (fun t => (x t).β)
  f : Thimble s.b (-2 * s.d) (fun t => (x t).f)
  m : Thimble s.b 0 (fun t => (x t).m)
  f0 : ∀ t ∈ delta, 0 ≤ (x t).f
  m0 : ∀ t ∈ delta, 0 ≤ (x t).m
  u : Silk s.b 0 (fun t => (x t).u)
  anchor : Silk s.b 0 (fun t => (x t).anchor)
  tint : BoundArc 0 (fun t => (x t).tint)
  A : Silk s.b 0 (fun t => (x t).A)

variable {s : Brim} {dye : KC} {p q : ℝ}

omit [Request] [Design] [Block] in
theorem b0 (s : Brim) : 0 ≤ s.b := by rarith [s.width]

theorem Test.firm [MoldTheory] {m} (h : s.Test m) (hd : Price 0 dye) :
    s.Firm (fun t => (m t).face dye) := by
  have g {t} (ht : t ∈ delta) := MoldTheory.shape (h.good ht)
  have j : s.j ≤ s.b := by rarith [s.width]
  have tone : BoundArc 0 (fun t => (m t).tone) := ⟨h.out.2.2.1, fun _ ht => (g ht).price.2.2.1⟩
  have amp : Silk s.b 0 (fun t => (m t).amp) := by
    refine ⟨⟨h.out.2.2.2, fun _ ht => (g ht).price.2.2.2⟩, ?_⟩
    intro t ht
    have r := (g ht).raw.mono (show s.j - s.d ≤ s.b by rarith [s.width]) s.width.2.2
    exact (r.const_smul (m t).tone).const_smul (m t).mass.sqrt
  refine ⟨⟨h.arc.1, fun ht => (h.good ht).beta,
      fun ht => (h.step ht).fst.mono (by rarith [s.width])⟩,
    ⟨h.arc.2.2.1.add h.arc.2.2.2.2.1, fun ht => (g ht).freq.2, ?_⟩,
    ⟨h.arc.2.1, fun ht => (h.good ht).mass.2,
      fun ht => (h.step ht).snd.fst.mono (by rarith [s.width])⟩,
    fun _ ht => (g ht).freq.1.le, fun _ ht => (h.good ht).mass.1.le,
    ⟨⟨h.out.1, fun _ ht => (g ht).price.1⟩, fun ht => (g ht).hat.mono j j⟩,
    ⟨⟨h.arc.2.2.2.1, fun _ ht => (h.good ht).u⟩, fun ht => (h.good ht).band.1.mono j j⟩,
    ((BoundArc.const hd).cmul tone).mono (by rw [zero_add]),
    ((amp.csmul (.const hd)).mono (by rw [zero_add])).congr (fun _ _ => (Mold.face_A ..).symm)⟩
  intro t ht
  have d := (h.step ht).snd.snd
  dsimp only [Mold.face, Mold.freq]
  rw [add_sub_add_comm]
  exact (d.fst.add d.snd.snd.fst).mono (by rarith [s.width])

namespace Firm
variable [ArcTheory] [RibbonTheory] {x : K → Face} (h : s.Firm x)
include h

theorem stir : Silk s.b (-(2 * s.b)) (fun t => (x t).stir) := by
  have k := BoundArc.const (show Price 0 ((2 : K)⁻¹) by zprice [])
  unfold Face.stir
  simp only [mul_inv]
  exact ((h.A.euler s.b0).smul (k.mul h.f.inv.bound)).mono (by rarith [s.width])

theorem pick [IntegrationTheory] :
    Silk s.b (-(6 * s.b)) (fun t => (x t).pick) := by
  have k := ((h.A.ip h.stir).im.mul (h.m.mul h.f.inv).inv.bound).ofK
  simp only [Face.pick, div_eq_mul_inv]
  exact (h.stir.mono (by rarith [s.width])).sub
    ((h.A.csmul ((BoundArc.const .I).cmul k)).mono (by rarith [s.width]))

theorem decode [ElemTheory] {u} (hu : Silk s.b p u) :
    Silk (2 * s.b) p (fun t => (x t).decode (u t)) :=
  let v := hu.std h.β h.f h.f0 s.width.2.1 (by rarith [s.width])
  let k := ((h.m.sqrt h.m0).mul h.f).inv
  ((v.csmul h.tint.conj').smul k.bound).mono (by rarith [s.width])

variable [IntegrationTheory] [ElemTheory]

theorem weigh {t : K → Slip} (v : Silk s.b p (fun i => (t i).1))
    (z : BoundArc p (fun i => (t i).2)) :
    BoundArc (p - 8 * s.b) (fun i => (x i).weigh (t i)) := by
  have e : s.b ≤ 2 * s.b := by rarith [s.width]
  have d := h.decode v
  have u := h.u.wider e
  have a := h.anchor.wider e
  have n := (h.pick.ip v).re
  have k := BoundArc.const (show Price 0 (2 : K) by zprice [])
  have e0 := s.b0.trans e
  have y := a.across' e0 (u.across' e0 d)
  exact ((u.ip d).re.mono (by rarith [s.width])).pair
    (((z.mono (by rarith [s.width])).add ((k.mul n).mono (by rarith []))).pair
      (y.toBoundArc.mono (by rarith [])))

theorem score {t} (ht : Sash s.b p t) :
    BoundArc (p - 10 * s.b) (fun i => (x i).score (t i)) := by
  have d := ht.dart.act s.b0 h.A (h.f.bound.mono (by rarith [s.width]))
  have c := ht.dart.chink s.b0 h.A
  have e : p + 0 - 2 * s.b ≤ p := by rarith [s.width]
  exact (h.weigh (t := fun i => Ticket.out (x i).f (x i).A (t i)) (d.add (ht.silk.mono e))
    ((c.mono (by rarith [])).add (ht.tone.mono e))).mono (by rarith [])
end Firm

theorem test_const {m} (h : s.Good m) : s.Test (fun _ => m) :=
  ⟨fun _ => h, Arc.const _, fun _ => by rw [sub_self]; exact .zero⟩

theorem clear_score [ArcTheory] [IntegrationTheory] [ElemTheory] [RibbonTheory] [MoldTheory]
    (hd : Price 0 dye) {t : Ticket} (ht : Sash s.b p (fun _ => t)) :
    s.Clear (p - 10 * s.b) (fun m => (m.face dye).score t) where
  price h := (((test_const h).firm hd).score ht).price _ zero_mem_delta
  arc h := ((h.firm hd).score ht).arc

end Brim

end

/-! ## Tickets that move with longitude -/

section
variable [Zoom]

/-- Arc path of functions of longitude: value price p, Lipschitz price q. -/
structure Trot {A : Type} [Sub A] [Prices A] [Arcs A] (p q : ℝ)
    (f : K → K → A) : Prop extends BoundArc p f where
  stroll {t} : t ∈ delta → Stroll q (f t)

/-- Coefficients that move with longitude. -/
structure Coast {A R : Type} [Sub A] [Prices A] [Arcs A] [Reps A R] (b p q : ℝ)
    (f : K → K → Y → A) : Prop where
  reg {t} : t ∈ delta → ∀ ψ, RegularZ b (f t ψ) (yard b)
  eval {y} : Price (-b) y → Trot p q (fun t ψ => f t ψ y)

/-- Tickets that move with longitude. -/
structure Sail (b p q : ℝ) (f : K → K → Ticket) : Prop where
  sash (ψ) : Sash b p (fun t => f t ψ)
  speed {x y : K} {d} : 100 ≤ d → Price d (x - y) → Sash b (q + d) (fun t => f t x - f t y)

variable {A B : Type} [Prices A] [Arcs A] [Prices B] [Arcs B] {b p q r s : ℝ}

namespace Trot
variable [AddCommGroup A] {f g : K → K → A}

theorem mono (h : Trot p q f) (ep : r ≤ p) (eq : s ≤ q) : Trot r s f :=
  ⟨h.toBoundArc.mono ep, fun ht => (h.stroll ht).mono eq⟩

theorem congr (h : Trot p q f) (e : ∀ t ∈ delta, f t = g t) : Trot p q g :=
  ⟨h.toBoundArc.congr e, fun ht => e _ ht ▸ h.stroll ht⟩

variable [AddCommGroup B]

theorem pair {g : K → K → B} (h : Trot p q f) (k : Trot p q g) :
    Trot p q (fun t ψ => (f t ψ, g t ψ)) where
  arc ψ := ⟨h.arc ψ, k.arc ψ⟩
  price _ ht ψ := ⟨h.price _ ht ψ, k.price _ ht ψ⟩
  stroll ht _ _ _ e d := ⟨h.stroll ht e d, k.stroll ht e d⟩

variable {w : K → K → A × B}

theorem fst (h : Trot p q w) : Trot p q (fun t ψ => (w t ψ).1) where
  arc ψ := (h.arc ψ).1
  price _ ht ψ := (h.price _ ht ψ).1
  stroll ht _ _ _ e d := (h.stroll ht e d).1

theorem snd (h : Trot p q w) : Trot p q (fun t ψ => (w t ψ).2) where
  arc ψ := (h.arc ψ).2
  price _ ht ψ := (h.price _ ht ψ).2
  stroll ht _ _ _ e d := (h.stroll ht e d).2

variable [Module K A] [Gauze A]

theorem diff (h : Trot p q f) {x y : K} {d} (e : 100 ≤ d) (hxy : Price d (x - y)) :
    BoundArc (q + d) (fun t => f t x - f t y) :=
  ⟨(h.arc x).gsub (h.arc y), fun _ ht => h.stroll ht e hxy⟩

theorem still {f : K → A} (h : BoundArc p f) : Trot p q (fun t _ => f t) :=
  ⟨⟨fun _ => h.arc, fun _ ht _ => h.price _ ht⟩, fun _ => .const _⟩

theorem zero : Trot p q (fun _ _ => (0 : A)) := still .zero

theorem add (h : Trot p q f) (k : Trot p q g) :
    Trot p q (fun t ψ => f t ψ + g t ψ) :=
  ⟨h.toBoundArc.add k.toBoundArc, fun ht => (h.stroll ht).add (k.stroll ht)⟩

theorem sub (h : Trot p q f) (k : Trot p q g) :
    Trot p q (fun t ψ => f t ψ - g t ψ) :=
  ⟨h.toBoundArc.sub k.toBoundArc, fun ht => (h.stroll ht).sub (k.stroll ht)⟩

variable {a : K → K → K}

/-- Product estimate, giving up speed separately if necessary. -/
theorem smul' (h : Trot p q a) (k : Trot r s f) {l}
    (e : l ≤ p + s) (e' : l ≤ q + r) :
    Trot (p + r) l (fun t ψ => a t ψ • f t ψ) where
  arc ψ := (h.arc ψ).gsmul (k.arc ψ)
  price _ ht ψ := (h.price _ ht ψ).smul (k.price _ ht ψ)
  stroll {t} ht x y d hd dxy := by
    rw [← sub_add_sub_cancel _ (a t x • f t y), ← smul_sub, ← sub_smul]
    exact (((h.price _ ht x).smul (k.stroll ht hd dxy)).mono (by rarith [e])).add
      (((h.stroll ht hd dxy).smul (k.price _ ht y)).mono (by rarith [e']))

theorem smul (h : Trot p p a) (k : Trot q q f) :
    Trot (p + q) (p + q) (fun t ψ => a t ψ • f t ψ) := h.smul' k le_rfl le_rfl

theorem mul {c} (h : Trot p p a) (k : Trot q q c) :
    Trot (p + q) (p + q) (fun t ψ => a t ψ * c t ψ) := h.smul k

end Trot

namespace Coast
variable [AddCommGroup A] {R : Type} [Reps A R] {f g : K → K → Y → A}

theorem mono (h : Coast b p q f) (ep : r ≤ p) (eq : s ≤ q) : Coast b r s f :=
  ⟨h.reg, fun hy => (h.eval hy).mono ep eq⟩

theorem relax (h : Coast b p p f) (e : r ≤ p) : Coast b r r f := h.mono e e

theorem congr (h : Coast b p q f) (e : ∀ t ∈ delta, ∀ ψ y, f t ψ y = g t ψ y) : Coast b p q g :=
  ⟨fun ht ψ => funext (e _ ht ψ) ▸ h.reg ht ψ,
    fun hy => (h.eval hy).congr (fun _ ht => funext fun _ => e _ ht ..)⟩

theorem dart (h : Coast b p q f) (ψ) : Dart b p (fun t => f t ψ) :=
  ⟨fun ht => h.reg ht ψ, fun hy => (h.eval hy).toBoundArc.apply ψ⟩

theorem uniform {f : K → K → A} (h : Trot p q f) :
    Coast b p q (fun t ψ _ => f t ψ) :=
  ⟨fun _ _ => .const _, fun _ => h⟩

variable [AddCommGroup B] {S : Type} [Reps B S] {w : K → K → Y → A × B}

theorem pair {g : K → K → Y → B} (h : Coast b p q f) (k : Coast b p q g) :
    Coast b p q (fun t ψ y => (f t ψ y, g t ψ y)) :=
  ⟨fun ht ψ => (h.reg ht ψ).pair (k.reg ht ψ), fun hy => (h.eval hy).pair (k.eval hy)⟩

theorem fst (h : Coast b p q w) : Coast b p q (fun t ψ y => (w t ψ y).1) :=
  ⟨fun ht ψ => (h.reg ht ψ).fst, fun hy => (h.eval hy).fst⟩

theorem snd (h : Coast b p q w) : Coast b p q (fun t ψ y => (w t ψ y).2) :=
  ⟨fun ht ψ => (h.reg ht ψ).snd, fun hy => (h.eval hy).snd⟩

variable [Module K A] [Cart A]

theorem zero : Coast b p q (fun _ _ _ => (0 : A)) := uniform .zero

theorem still {f : K → Y → A} (h : Dart b p f) : Coast b p q (fun t _ => f t) :=
  ⟨fun ht _ => h.reg ht, fun hy => .still (h.eval hy)⟩

theorem constant {f : K → A} (h : BoundArc p f) : Coast b p q (fun t _ _ => f t) :=
  still (.uniform h)

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem diff (h : Coast b p q f) {x y : K} {d} (e : 100 ≤ d) (hxy : Price d (x - y)) :
    Dart b (q + d) (fun t z => f t x z - f t y z) :=
  ⟨fun ht => (h.reg ht x).sub (h.reg ht y), fun hy => (h.eval hy).diff e hxy⟩

theorem add (h : Coast b p q f) (k : Coast b p q g) :
    Coast b p q (fun t ψ y => f t ψ y + g t ψ y) :=
  ⟨fun ht ψ => (h.reg ht ψ).add (k.reg ht ψ), fun hy => (h.eval hy).add (k.eval hy)⟩

theorem sub (h : Coast b p q f) (k : Coast b p q g) :
    Coast b p q (fun t ψ y => f t ψ y - g t ψ y) :=
  ⟨fun ht ψ => (h.reg ht ψ).sub (k.reg ht ψ), fun hy => (h.eval hy).sub (k.eval hy)⟩

theorem neg (h : Coast b p q f) : Coast b p q (fun t ψ y => -f t ψ y) := by simpa using zero.sub h

variable {a : K → K → Y → K}

theorem smul' (h : Coast b p q a) (k : Coast b r s f) {l}
    (e : l ≤ p + s) (e' : l ≤ q + r) :
    Coast b (p + r) l (fun t ψ y => a t ψ y • f t ψ y) :=
  ⟨fun ht ψ => (h.reg ht ψ).smul (k.reg ht ψ), fun hy => (h.eval hy).smul' (k.eval hy) e e'⟩

theorem smul (h : Coast b p p a) (k : Coast b q q f) :
    Coast b (p + q) (p + q) (fun t ψ y => a t ψ y • f t ψ y) := h.smul' k le_rfl le_rfl

theorem mul {c} (h : Coast b p p a) (k : Coast b q q c) :
    Coast b (p + q) (p + q) (fun t ψ y => a t ψ y * c t ψ y) := h.smul k

theorem stretch {c : K → K} (h : BoundArc r c) (k : Coast b p q f) :
    Coast b (r + p) (r + q) (fun t ψ y => c t • f t ψ y) :=
  (constant (q := r + q - p) h).smul' k le_rfl (by rarith [])

theorem sum {ι : Type} {s : Finset ι} {u : ι → K → K → Y → A}
    (h : ∀ i ∈ s, Coast b p q (u i)) :
    Coast b p q (fun t ψ => ∑ i ∈ s, u i t ψ) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun _ e => h _ (Finset.mem_insert_of_mem e))
end Coast

namespace Sail
variable {f : K → K → Ticket}

theorem rune {f} (h : Coast b p q f) : Sail b p q (fun t ψ => Ticket.rune (f t ψ)) where
  sash ψ := Sash.rune (h.dart ψ)
  speed e d := by
    simp only [← map_sub]
    exact Sash.rune (h.diff e d)

theorem tail {u z} (band : ∀ t ∈ delta, ∀ ψ, PhaseBand b b (u t ψ))
    (h : Trot p q u) (k : Trot p q z) :
    Sail b p q (fun t ψ => Ticket.tail (u t ψ, z t ψ)) where
  sash ψ := Sash.tail ⟨h.toBoundArc.apply ψ, fun ht => band _ ht ψ⟩ (k.toBoundArc.apply ψ)
  speed e d := by
    simp only [← map_sub, Prod.mk_sub_mk]
    exact Sash.tail ⟨h.diff e d, fun ht => (band _ ht _).sub (band _ ht _)⟩ (k.diff e d)

theorem freeze (h : Sail b p q f) {t} (ht : t ∈ delta) : Sail b p q (fun _ => f t) :=
  ⟨fun ψ => (h.sash ψ).freeze ht, fun e d => (h.speed e d).freeze ht⟩

end Sail
end

namespace Sail
variable [Request] [Design] [Block] [ArcTheory] [IntegrationTheory] [ElemTheory]
  [RibbonTheory] [MoldTheory] {s : Brim} {p q u v : ℝ} {dye : KC} {f : K → K → Ticket}

theorem score (hd : Price 0 dye) (h : Sail s.b p q f) {m : K → K → Mold}
    (test : ∀ ψ, s.Test (fun t => m t ψ))
    (stroll : ∀ t ∈ delta, Stroll u (m t))
    (e : v ≤ p + u - 110 * s.b) (e' : v ≤ q - 10 * s.b) :
    Trot (p - 10 * s.b) v (fun t ψ => ((m t ψ).face dye).score (f t ψ)) where
  arc ψ := (((test ψ).firm hd).score (h.sash ψ)).arc
  price _ ht ψ := (((test ψ).firm hd).score (h.sash ψ)).price _ ht
  stroll {t} ht x y d hd' dxy := by
    rw [← sub_add_sub_cancel _ (((m t x).face dye).score (f t y)), ← map_sub]
    have a := ((test x).firm hd).score (h.speed hd' dxy)
    have b := Brim.clear_score (s := s) hd ((h.sash y).freeze ht)
    exact ((a.price _ ht).mono (by rarith [e'])).add
      ((b.lip ((test x).good ht) ((test y).good ht) (stroll _ ht hd' dxy)).mono (by rarith [e]))
end Sail

namespace Tour
variable [Request] [Design] [Block] [Loom] (T : Tour)

variable (i : Clr)

def front (j : Fin 2) (t ψ : K) : Face :=
  ⟨(T.s t).β i, (T.x t).m i j ψ, (T.x t).f i j ψ, (T.x t).u i j ψ,
    (T.s t).tint (T.x t) i j ψ, (T.s t).base.u i j ψ⟩

def plinth (j : Fin 2) (t ψ : K) : Face :=
  let b := (T.s t).base
  ⟨(T.s t).β i, b.m i j ψ, b.f i j ψ, b.u i j ψ,
    T.dye i j * (T.center i t ψ).tone, b.u i j ψ⟩

variable {t : K} (ht : t ∈ delta)
include ht

theorem front_eq (j ψ) :
    T.front i j t ψ = (T.clay i j t ψ).face (T.dye i j) := by
  rw [front, x, Seat.tint_eq, T.dye_eq i ht]
  rfl

theorem plinth_eq (j ψ) :
    T.plinth i j t ψ = (T.center i t ψ).face (T.dye i j) := by
  obtain ⟨m, f, u⟩ := (T.sound ht).twin i
  rw [plinth, Mold.face, T.center_hat, T.center_unfold]
  fin_cases j <;> simp [Mold.β, Mold.freq, Mold.f, Mold.df, Mold.mass, Mold.u, m, f, u]

omit ht

variable [MoldTheory]

theorem mold_good {m} (h : (T.brim i).Good m) (unit : kip2 m.u m.u = 1) (j) :
    (m.face (T.dye i j)).Good :=
  let s := MoldTheory.shape h
  ⟨h.beta.ne_zero, h.mass.1, s.freq.1, (s.unit unit).1, s.hat.softZ,
    circle_unit (by simp [Mold.face, s.tone, T.dye_abs])⟩

variable [PayloadTheory] {i} (hi : T.Active i)
include ht hi

theorem front_good (j ψ) : (T.front i j t ψ).Good := by
  rw [T.front_eq i ht]
  exact T.mold_good i ((T.test_clay hi j ψ).good ht)
    ((T.sound ht).unit ((T.active_iff ht).mpr hi) j ψ) _

theorem plinth_good (j ψ) : (T.plinth i j t ψ).Centered where
  anchor := rfl
  parity := (T.sturdy ht).parity i |>.imp (fun _ h => ⟨h.1, h.2 j ψ⟩)
  toGood := by
    rw [T.plinth_eq i ht]
    exact T.mold_good i ((T.test_center hi ψ).good ht)
      ((T.sound ht).unit ((T.active_iff ht).mpr hi) 0 ψ) _

omit ht hi

def heard (i : Clr) (j : Fin 2) : (K → K → Ticket) →ₗ[K] (K → K → Pip) where
  toFun f t ψ := (T.front i j t ψ).score (f t ψ)
  map_add' _ _ := funext₂ fun _ _ => map_add ..
  map_smul' _ _ := funext₂ fun _ _ => by simp

def quiet (i : Clr) (j : Fin 2) : (K → K → Ticket) →ₗ[K] (K → K → Pip) where
  toFun f t ψ := (T.plinth i j t ψ).score (f t ψ)
  map_add' _ _ := funext₂ fun _ _ => map_add ..
  map_smul' _ _ := funext₂ fun _ _ => by simp

variable [ArcTheory] [IntegrationTheory] [ElemTheory] [RibbonTheory] {p q : ℝ}
  {f : K → K → Ticket}
include hi

theorem heard_trot (h : Sail T.band p q f) (qp : q ≤ p) (j) :
    Trot (p - 10 * T.band) (q - T.cost) (T.heard i j f) := by
  refine (h.score (s := T.brim i) (T.dye_price i j) (T.test_clay hi j)
    (fun _ ht => T.stroll_clay i ht j) ?_ ?_).congr ?_
  · dsimp only [brim]
    rarith [qp, T.band_cost, T.costs, T.good.ledger]
  · dsimp only [brim]
    rarith [T.band_cost]
  · intro t ht
    funext ψ
    rw [← T.front_eq i ht]
    rfl

theorem arc_quiet (h : Sail T.band p q f) (j) : Arc (T.quiet i j f) := by
  intro ψ
  have e := ((T.test_center hi ψ).firm (T.dye_price i j)).score (h.sash ψ)
  exact e.arc.congr (fun _ ht => by dsimp only; rw [← T.plinth_eq i ht]; rfl)

/-- Lipschitz gain for moving off center. -/
theorem heard_shift (h : Sail T.band p q f) (qp : q ≤ p) (j) {w}
    (hw : w ≤ p + T.M.L - 3 * T.M.H) (hw' : w ≤ q + T.M.D - 3 * T.M.H) :
    Trot (p + T.M.D - 3 * T.M.H) w (T.heard i j f - T.quiet i j f) := by
  let r := T.M.D - 2 * T.M.H
  have er : r = T.M.D - 2 * T.M.H := rfl
  have mem : mon r ∈ delta := (Price.mon r).high (by rarith [er, T.good.ledger])
  refine ⟨⟨(T.heard_trot hi h qp j).arc.gsub (T.arc_quiet hi h j), ?_⟩, ?_⟩
  · intro t ht ψ
    show Price _ ((T.front i j t ψ).score (f t ψ) - (T.plinth i j t ψ).score (f t ψ))
    rw [T.front_eq i ht, T.plinth_eq i ht]
    refine ((Brim.clear_score (s := T.brim i) (T.dye_price i j) ((h.sash ψ).freeze ht)).lip
      ((T.test_clay hi j ψ).good ht) ((T.test_center hi ψ).good ht) (T.clay_error i ht j ψ)).mono ?_
    dsimp only [brim]
    rarith [T.band_cost, T.costs]
  intro t ht

  let m z ψ := Brim.line (T.center i t ψ) (T.clay i j t ψ) r z
  have test ψ : (T.brim i).Test (fun z => m z ψ) := Brim.line_test
    ((T.test_center hi ψ).good ht) ((T.test_clay hi j ψ).good ht)
    ((T.clay_error i ht j ψ).mono (by dsimp only [brim]; rarith [T.costs, er, T.band_cost]))
  have walk z (hz : z ∈ delta) : Stroll (T.M.L - T.M.D - T.cost) (m z) := by
    intro x y d hd hxy
    simp only [m, Brim.line, T.clay_eq i ht, add_sub_cancel_left]
    rw [add_sub_add_comm, ← smul_sub]
    refine ((T.stroll_center i ht hd hxy).mono (by rarith [T.good.ledger, T.costs])).add ?_
    exact (((mem_delta.mp hz).price.mul (.mon _)).smul (T.stroll_push i ht j hd hxy)).mono
      (by rarith [T.costs, er])
  have a := (h.freeze ht).score (v := w - r) (T.dye_price i j) test walk
    (by dsimp only [brim]; rarith [hw, er, T.costs, T.band_cost])
    (by dsimp only [brim]; rarith [hw', er, T.costs, T.band_cost])
  intro x y d hd hxy
  have e := (a.diff hd hxy).price_sub mem zero_mem_delta (by rw [sub_zero]; exact .mon _)
  rw [sub_sub_sub_comm] at e
  simp only [m, Brim.line_right, Brim.line_left, ← T.plinth_eq i ht, ← T.front_eq i ht] at e
  exact e.mono (by rarith [])

/-- Spin gain for a symbol. -/
theorem heard_spin {c : K → K → Rune} (h : ∀ ψ, Dart T.band p (fun t => c t ψ)) :
    let t k ψ := Ticket.rune (c k ψ)
    BoundArc (p + T.M.r - 2 * T.M.H) (T.heard i 1 t - T.heard i 0 t) := by
  intro t
  have a j : Arc (T.heard i j t) := fun ψ =>
    (((T.test_clay hi j ψ).firm (T.dye_price i j)).score (.rune (h ψ))).arc.congr
      fun _ hk => by dsimp only; rw [← T.front_eq i hk]; rfl
  refine ⟨(a 1).gsub (a 0), fun k hk ψ => ?_⟩
  show Price _ ((T.front i 1 k ψ).score (t k ψ) - (T.front i 0 k ψ).score (t k ψ))
  rw [T.front_eq i hk, T.front_eq i hk]
  have u := T.dye_price i 0
  let m := T.clay i 1 k ψ
  have e : (m.face (T.dye i 1)).score (t k ψ) = (m.face (T.dye i 0)).score (t k ψ) := by
    rcases T.dye_sign i 1 with e | e
    · rw [e]
    · have g := (((T.test_clay hi 1 ψ).firm u).A.band hk).softZ
      rw [e, Mold.face, neg_mul]
      exact Face.score_rune_neg_tint g _
  rw [e]
  exact ((Brim.clear_score (s := T.brim i) u (.rune ((h ψ).freeze hk))).lip
    ((T.test_clay hi 1 ψ).good hk) ((T.test_clay hi 0 ψ).good hk) (T.clay_spin i hk ψ)).mono
    (by dsimp only [brim]; rarith [T.costs, T.band_cost])

end Tour

namespace Tour
variable [Request] [Design] [Block] [Loom] {T : Tour} {P : Rail} {p q : ℝ}

/-- Priced orbitals along any line. -/
structure Veil (T : Tour) (p : ℝ) (u : K → Pattern KC) : Prop where
  silk (ψ) : Silk T.band p (fun t => u t ψ)

namespace Veil
variable {u v : K → Pattern KC}

theorem mono (h : T.Veil p u) (e : q ≤ p) : T.Veil q u := ⟨fun ψ => (h.silk ψ).mono e⟩

theorem bound (h : T.Veil p u) : BoundArc p u :=
  ⟨fun ψ => (h.silk ψ).arc, fun _ ht ψ => (h.silk ψ).price _ ht⟩

theorem add (h : T.Veil p u) (k : T.Veil p v) : T.Veil p (fun t => u t + v t) :=
  ⟨fun ψ => (h.silk ψ).add (k.silk ψ)⟩

theorem ip [RibbonTheory] [IntegrationTheory] (h : T.Veil p u) (k : T.Veil q v) (ψ) :
    BoundArc (p + q - 2 * T.band) (fun t => (kip2 (u t ψ) (v t ψ)).re) :=
  ((h.silk ψ).ip (k.silk ψ)).re

end Veil

namespace On
variable (h : T.On P)
include h

theorem band {u} (g : P.Cloth T.M.r u) (ψ) : PhaseBand T.band T.band (u ψ) :=
  (g.band ψ).mono (by unfold Tour.band; rarith [h.width]) (by unfold Tour.band; rarith [h.width])

theorem thimble_β : Thimble T.band 0 (fun t => (P.L t).β) where
  arc := (Arc.const _).congr (fun _ ht => (h.β_eq ht).symm)
  stamp ht := (h.valid ht).radius
  step ht := by rw [h.β_eq ht, sub_self]; exact .zero

variable [Through] [CoverTheory]

theorem veil_U [PayloadTheory] (j) : T.Veil (T.weight P.w) (P.U j) where
  silk ψ :=
    ⟨⟨h.arc_U j ψ, fun _ ht => h.price_U ht j ψ⟩, fun ht => h.band (h.cloth ht j) ψ⟩

variable [ArcTheory] [Echo.Rays.RowSeparation]

theorem thimble_f (j ψ) : Thimble T.band (-2 * (P.e - T.M.r)) (fun t => P.f j t ψ) where
  arc := (h.skims_f j).arc ψ
  stamp ht := by convert (h.freq ht j ψ).2 using 1; ring
  step ht := ((h.skims_f j).step ht ψ).high (by rarith [h.width, T.band_cost])

theorem act [RibbonTheory] [PayloadTheory] (j)
    {c : K → K → Rune} (g : ∀ ψ, Dart T.band p (fun t => c t ψ)) :
    T.Veil (p + T.weight P.w - 2 * T.band) (fun t ψ => Rune.act (P.f j t ψ) (P.U j t ψ) (c t ψ)) :=
  ⟨fun ψ => (g ψ).act T.band_cost.1 ((h.veil_U j).silk ψ)
    ((h.thimble_f j ψ).bound.mono (by unfold Tour.band; rarith [h.width]))⟩

end On

variable (T P)

def unwrap (j : Fin 2) (t ψ : K) : Orbital →ₗ[K] Orbital :=
  (P.f j t ψ)⁻¹ • conj ((T.s t).phase P.w) •
    (stdL (P.L t).β (P.f j t ψ)).restrictScalars K

variable {T P}

namespace On
variable [Through] [CoverTheory] [ArcTheory] [Echo.Rays.RowSeparation] (h : T.On P)
include h

omit [Through] [CoverTheory] [ArcTheory] [Echo.Rays.RowSeparation] h in
theorem phase (T : Tour) (w) : BoundArc 0 (fun t => (T.s t).phase w) := by
  have p : Price 0 ((T.s 0).phase w) :=
    let k : Price 0 ((T.s 0).phase w).abs := by rw [Menu.phase, KC.abs_phase]; exact .one
    by zprice [k]
  exact (BoundArc.const p).congr fun _ ht => by rw [Menu.phase, Menu.phase, (T.fixed ht).2.2]

theorem unwrap_bound [ElemTheory] [RibbonTheory] (j ψ) {u} (g : Silk T.band p u) :
    BoundArc p (fun t => T.unwrap P j t ψ (u t)) :=
  let f := h.thimble_f j ψ
  let d := g.std h.thimble_β f (fun _ ht => (h.freq ht j ψ).1.le)
    (sub_nonneg.mpr h.width.1) (by unfold Tour.band; rarith [h.width])
  ((d.csmul (phase T P.w).conj').smul f.inv.bound).toBoundArc.mono (by rarith [h.width])

end On

/-! ## Longitudinal jet -/

def spark (T : Tour) (P : Rail) (j t) := (P.d t).jet T.ℓ (P.U j t)

def flash (T : Tour) (P : Rail) (j) (c : K → K → Rune) (t ψ) :=
  Rune.touch (T.spark P j t ψ) (c t ψ)

namespace On
variable [Through] [CoverTheory] (h : T.On P) (j : Fin 2)
include h

omit [Through] [CoverTheory] in
theorem spark_factor :
    BoundArc (2 * T.M.r) (fun t => T.ℓ ^ 2 / (P.L t).β) := by
  have g := (T.sound zero_mem_delta).ell.price
  have p : Price (2 * T.M.r) (T.ℓ ^ 2 / (P.L 0).β) := by zprice [g, (h.valid zero_mem_delta).radius]
  exact (BoundArc.const p).congr fun _ ht => by rw [h.β_eq ht]

variable [RibbonTheory] {t : K}

theorem spark_cloth (ht : t ∈ delta) : P.Cloth T.M.r (T.spark P j t) :=
  (((h.cloth ht j).deriv_ψ).const_smul (-KC.I)).const_smul (T.ℓ ^ 2 / (P.L t).β)

omit [Through] [CoverTheory] [RibbonTheory] in
theorem spark_price (ht : t ∈ delta) {q}
    (e : ∀ ψ y, Price q (difZ (fun φ => P.U j t φ y) ψ 1)) :
    Price (2 * T.M.r + q) (T.spark P j t) :=
  fun ψ y => (h.spark_factor.price _ ht).smul
    ((Price.I.neg.mul (e ψ y)).mono (by rarith []))

variable [PayloadTheory]

theorem arc_spark : Arc (T.spark P j) :=
  let d := arc_web_deriv_ψ (fun _ ht => h.cloth ht j) (h.arc_U j)
  fun ψ y => h.spark_factor.arc.smul ((Arc.const (-KC.I)).mul (d ψ y))

theorem veil_spark : T.Veil (T.weight P.w + T.M.r - T.band) (T.spark P j) := by
  have a {t} (ht : t ∈ delta) := h.spark_price j ht ((h.cloth ht j).price_deriv_ψ (h.price_U ht j))
  exact ⟨fun ψ => ⟨⟨h.arc_spark j ψ, fun _ ht => (a ht ψ).mono
      (by unfold Tour.band; rarith [h.width])⟩,
    fun ht => h.band (h.spark_cloth j ht) ψ⟩⟩

theorem veil_flash {c : K → K → Rune} (g : ∀ ψ, Dart T.band p (fun t => c t ψ)) :
    T.Veil (p + (T.weight P.w + T.M.r - T.band)) (T.flash P j c) :=
  ⟨fun ψ => (g ψ).touch T.band_cost.1 ((h.veil_spark j).silk ψ)⟩
end On

variable [Through] [CoverTheory] [ArcTheory] [RibbonTheory] [PayloadTheory] [MoldTheory]
  {i : Clr} (hi : T.Active i) (j : Fin 2)
include hi

abbrev glint (T : Tour) := T.M.sig - 2 * T.cost

theorem spark_trot :
    Trot (2 * T.M.r + T.glint) (T.M.r + T.glint) (T.spark (T.car i) j) := by
  have h := On.car hi
  have a {t} (ht : t ∈ delta) := h.spark_price j ht fun ψ y =>
    ((h.cloth ht j).speed_of_stroll (T.stroll_car hi ht j) y).price ψ
  refine ⟨⟨h.arc_spark j, fun _ ht => (a ht).mono (by unfold glint; rarith [T.costs])⟩,
    fun ht => ?_⟩
  have b := h.spark_cloth j ht
  have d := b.price_deriv_ψ (a ht)
  exact (b.stroll_difZ (by rarith [h.width, T.good.ledger, T.costs]) (fun y ψ => d ψ y)).mono
    (by unfold glint; rarith [h.width, T.costs])

theorem sail_flash {c : K → K → Rune} (g : Coast T.band p p c) :
    Sail T.band (p + (2 * T.M.r + T.glint)) (p + (T.M.r + T.glint))
      (fun t ψ => Ticket.tail (T.flash (T.car i) j c t ψ, 0)) := by
  let P := T.car i
  have h := On.car hi
  have s := spark_trot hi j
  have d ψ : Silk T.band (p + (2 * T.M.r + T.glint)) (fun t => T.flash P j c t ψ) :=
    (g.dart ψ).touch T.band_cost.1
      ⟨s.toBoundArc.apply ψ, fun ht => h.band (h.spark_cloth j ht) ψ⟩
  refine Sail.tail (fun _ ht ψ => (d ψ).band ht) ⟨⟨fun ψ => (d ψ).arc,
    fun _ ht ψ => (d ψ).price _ ht⟩, ?_⟩ .zero
  intro t ht x y r hr hxy z
  by_cases hz : Price (-T.band) z
  · have k : Trot (2 * T.M.r + T.glint) (T.M.r + T.glint) (fun t ψ => T.spark P j t ψ z) :=
      ⟨⟨fun ψ => s.arc ψ z, fun _ ht ψ => s.price _ ht ψ z⟩, fun ht _ _ _ e d => s.stroll ht e d z⟩
    exact ((g.fst.eval hz).smul' k le_rfl (by rarith [T.good.ledger])).stroll ht hr hxy

  · have k := (((d x).band ht).sub ((d y).band ht)).eq_zero hz
    rw [Pi.sub_apply]
    unfold P at k
    rw [k]
    exact Price.zero

end Tour

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
