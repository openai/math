module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Optical
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Corrected optical chart

We change tube coordinates by

* adjusting the initial labels, so first label is the actual phase;
* propagating the labels along the corrected rays.

Both operations by small ODE flows in reference label coordinates.
For the first operation this is via a homotopy which gives the
inverse of a near-identity map.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance
open ER Wave Set MeasureTheory Filter
open scoped Topology

variable {K : Scale}

open X

@[expose] public section

def step (H : ℝ) := H⁻¹ / 8

/-- Skip narrower tubes (the amplitude has to vanish there). -/
def Wide (p : Packet) (H : ℝ) :=
  ∀ i : Fin 3, p.lo i.succ + H⁻¹ < p.hi i.succ

/-- Chart aligned with actual phase, after shrinking label box.
The two image inclusions encode the margins we'll use. -/
structure Chart (p : Packet) (H : ℝ) (q : Tube) : Prop extends Rect q where
  start : q.lo 0 = p.lo 0
  finish : q.hi 0 = p.hi 0
  sub : q.image ⊆ p.image
  cover (x) : x ∈ p.image → p.margin x H⁻¹ →
    x ∈ q.image ∧ q.margin x (2 * step H)
  move : ∀ z ∈ q.box, pd 0 q.param z = velocity p (q.param z)
  phase : ∀ z ∈ q.box, p.φ (q.param z) = z 1

/-- Quantitative regularity of a boxed chart. The `Drift` estimates
control its fourth derivatives (but needn't control the value). -/
structure Atlas (K : Scale) (p : ℋ Packet) (H : ℋ ℝ) (q : ℋ Tube) : Prop where
  chart : Ev (Chart p H q)
  param : ∀ z : ℋ (X 4), Ev (z ∈ q.box) → K.g.Drift 4 q.param z 1 1
  coord : ∀ x : ℋ (X 4), Ev (x ∈ q.image) → K.g.Drift 4 q.coord x 1 1

theorem step_pos {H : ℝ} (h : 0 < H) : 0 < step H := by unfold step; positivity

end

namespace Build
open StableAttractors.Extensions
open Ode

def Deep (p : Packet) (H : ℝ) (a : ℕ) (u : X 3) : Prop :=
  ∀ i, u i ∈ Icc (p.lo i.succ + a * step H) (p.hi i.succ - a * step H)

def times (p : Packet) := Icc (p.lo 0) (p.hi 0)

theorem Deep.change {p : Packet} {H : ℝ} {a b : ℕ} {u v : X 3} (hu : Deep p H a u)
    (hv : ‖v - u‖ ≤ (a-(b : ℝ)) * step H) : Deep p H b v := by
  intro i
  have e := (norm_le_pi_norm (v-u) i).trans hv
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at e
  obtain ⟨l, r⟩ := hu i
  constructor <;> linarith only [l, r, e]

theorem Deep.cons {p : Packet} {H t : ℝ} {u : X 3} (hu : Deep p H 0 u) (ht : t ∈ times p) :
    cons t u ∈ p.box := by
  simp only [Deep, Nat.cast_zero, zero_mul, add_zero, sub_zero] at hu
  exact ⟨fun i => by cases i using Fin.cases; exact ht.1; exact (hu _).1,
    fun i => by cases i using Fin.cases; exact ht.2; exact (hu _).2⟩

variable {H : ℋ ℝ}

structure Travels (K : Scale) (p : ℋ Packet) (H : ℋ ℝ) (v : ℋ (ℝ → X 3 → X 3))
    (s t : ℋ ℝ) (n : ℕ) (u : ℋ (X 3)) : Prop where
  flows : Ev (Flows v s t u)
  deep : Ev (Deep p H n (flow v s t u))
  drift : K.g.Drift 4 (fun z : ℝ × ℝ × X 3 => flow v z.1 z.2.1 z.2.2) (s, t, u) 1 1

variable {p : ℋ Packet} {b : ℋ TenF} {u : ℋ (X 3)}

theorem hpos (h : Overhead K H) : Ev (0 < H) := h.one.mono fun h => zero_lt_one.trans_le h

theorem shallower {l m : ℕ} (h : Overhead K H) (hu : Ev (Deep p H m u)) (hl : l ≤ m) :
    Ev (Deep p H l u) := by
  evt [hpos h, hu] with h hu
  apply hu.change
  rw [sub_self, norm_zero]
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl)) (step_pos h).le

theorem ones {α β : Type} :
    Sum.elim (fun _ : α => (1 : ℝ)) (fun _ : β => (1 : ℝ)) = 1 := by funext i; cases i <;> rfl

/-- One step of depth suffices to use the short-flow theorem in
either time direction. -/
theorem travel {v : ℋ (ℝ → X 3 → X 3)} {a b s t : ℋ ℝ}
    (h : Overhead K H) (n : ℕ) (hu : Ev (Deep p H (n+1) u))
    (hs : Ev (s ∈ Icc a b)) (ht : Ev (t ∈ Icc a b)) (hab : Ev (b-a ≤ H))
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ Icc a b) → ∀ y : ℋ (X 3), Ev (Deep p H 0 y) →
      K.g.Sym 4 (Function.uncurry v) (r, y) 1 (size K.val)) :
    Travels K p H v s t n u := by
  have hp := hpos h
  have hstep := hp.mono fun h => step_pos h
  have lo : K.Lo 0 (step H) := by unfold step; dominance! only [h.dom, hp]
  have near (y : ℋ (X 3)) (hy : Ev (‖y - u‖ ≤ |step H|)) : Ev (Deep p H n y) := by
    evt [hu, hstep, hy]
    apply hu.change; simpa [abs_of_pos hstep] using hy
  have hlen : K.g.Dom (t-s) 1 := by
    refine (dom_abs_le ?_).trans h.dom
    evt [hs, ht, hab]
    exact le_trans (abs_le.mpr ⟨by rw [neg_sub]; exact sub_le_sub ht.1 hs.2,
      sub_le_sub ht.2 hs.1⟩) hab
  obtain ⟨f, d, m, -⟩ := short_flow (k := 4) (G := K.g) (v := v)
    (s := s) (t := t) (x := u) (R := step H) (V := size K.val)
    (d := 1) (τ := 1) (by decide) (by simp)
    (fun r hr y hy => by
      have hr' : Ev (r ∈ Icc a b) := by evt [hs, ht, hr]; exact uIcc_subset_Icc hs ht hr
      simpa only [ones] using! hv r hr' y (shallower h (near y hy) (Nat.zero_le _)))
    (by simpa using sizeDom K) (by dominance! only [lo, hlen, sizeMag K])
    (by dominance! only [hlen, sizeMag K])
  exact ⟨f, near _ (by dominance! only [lo, hlen, m.val, sizeMag K]), by simpa [ones] using! d⟩

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] {z : ℋ E}
  {l : ℕ∞} {s t : ℋ (E → ℝ)} {y : ℋ (E → X 3)}

theorem drift_cons (ht : K.g.Drift l t z 1 1) (hy : K.g.Drift l y z 1 1) :
    K.g.Drift l (fun x => cons (t x) (y x)) z 1 1 :=
  (ht.prodMk hy).clm (consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

theorem Travels.comp {v : ℋ (ℝ → X 3 → X 3)} {n : ℕ}
    (h : Travels K p H v (s z) (t z) n (y z)) (hs : K.g.Drift 4 s z 1 1)
    (ht : K.g.Drift 4 t z 1 1) (hy : K.g.Drift 4 y z 1 1) :
    K.g.Drift 4 (fun x => flow v (s x) (t x) (y x)) z 1 1 :=
  h.drift.comp (f := fun x => (s x, t x, y x)) (hs.prodMk (ht.prodMk hy)).fits_one

theorem d_id (K : Scale) (l : ℕ∞) (z : ℋ E) : K.g.Drift l (fun x => x) z 1 1 :=
  .of_linear (.id ℝ E) (fun i => by simpa using Gauge.Dom.const (axis E i))

end

/-! ### Launch homotopy

The phase slips relative to the reference phase on the launch face.
For `0 ≤ t ≤ 1` we use labels with first component
`u 0 + t * slip u`, and need the inverse map at `t = 1`. This
is easy by flowing the launch point so as to keep the labels fixed.
-/

def launch (p : Packet) (u : X 3) := p.param (cons (p.lo 0) u)

def slip (p : Packet) (u : X 3) := (p.φ - p.lab 0) (launch p u)

def jac1 (p : Packet) (t : ℝ) (u : X 3) := 1 + t * pd 0 (slip p) u

def homotopy (p : Packet) (t : ℝ) (u : X 3) : X 3 :=
  (- slip p u / jac1 p t u) • axis (X 3) (0 : Fin 3)

variable (h : Optics K H p b)
include h

theorem start : Ev (p.lo 0 ∈ times p) :=
  h.rect.mono fun h => left_mem_Icc.mpr (h.width 0).le

theorem slip_sym (hu : Ev (Deep p H 0 u)) : K.g.Sym 5 (slip p) u 1 (size K.val) := by
  have hz := (hu.and (start h)).mono fun h => h.1.cons h.2
  have dl : K.g.Drift 5 (launch p) u 1 1 :=
    (h.dp hz).comp (drift_cons (.const _) (d_id K 5 u)).fits_one
  have hx : Ev (launch p u ∈ p.image) := hz.mono fun h => mem_image_of_mem _ h
  exact (h.phase_sym hx).comp dl.fits_one

variable {s t : ℋ ℝ}

theorem launch_field (ht : Ev (t ∈ Icc 0 1)) (hu : Ev (Deep p H 0 u)) :
    K.g.Sym 4 (Function.uncurry (homotopy p)) (t, u) 1 (size K.val) ∧
    Ev (jac1 p t u ≠ 0) := by
  have di := d_id K 4 (t, u)
  have tt := di.fst.sym (Gauge.Dom.of_le (ht.mono fun h => by simpa [abs_of_nonneg h.1] using h.2))
  have ds := slip_sym h hu
  have js := tt.mul ((sym_pd_unit (k := 4) ds 0).comp (f := Prod.snd) di.snd.fits_one)
  simp only [one_mul] at js
  have hj : K.g.Sym 4 (fun z => jac1 p z.1 z.2) (t, u) 1 1 :=
    (Gauge.Sym.fixed 1).add (js.mono (sizeDom K))
  have hl : K.Lo 0 (jac1 p t u) := by
    have a : K.g.Dom (t * pd 0 (slip p) u) (size K.val) := js.val
    unfold jac1; dominance! only [a, sizeMag K]
  have hs := (ds.lower (by decide : (4 : ℕ∞) ≤ 5)).comp (f := Prod.snd) di.snd.fits_one
  have ha : K.g.Dom (1 : ℋ ℝ) ‖jac1 p t u‖ := by dominance only [hl]
  have := (hs.neg.div hj ha hl.ne_zero).smul (.fixed (axis (X 3) (0 : Fin 3)))
  simp only [div_one, mul_one] at this
  exact ⟨this, hl.ne_zero⟩

theorem launch_travel (n : ℕ) (hs : Ev (s ∈ Icc 0 1)) (ht : Ev (t ∈ Icc 0 1))
    (hu : Ev (Deep p H (n+1) u)) : Travels K p H (homotopy p) s t n u :=
  travel h.toOverhead _ hu hs ht (by simpa using h.one)
    (fun _ hr _ hy => (launch_field h hr hy).1)

omit h in
theorem const_eq {f : ℝ → ℝ} {a b x y}
    (h : ∀ r ∈ Icc a b, HasDerivAt f 0 r) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f y = f x := by
  simpa [sub_eq_zero] using (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun _ hr => (h _ hr).differentiableAt) (fun _ hr => by rw [(h _ hr).deriv, norm_zero]) hx hy

omit h in
theorem launch_invariant {p : Packet} {r : ℝ} {y : ℝ → X 3}
    (hy : HasDerivAt y (homotopy p r (y r)) r)
    (hd : DifferentiableAt ℝ (slip p) (y r)) (hn : jac1 p r (y r) ≠ 0) :
    HasDerivAt (fun t => y t 0 + t * slip p (y t)) 0 r := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt.comp_hasDerivAt r hy).add
    ((hasDerivAt_id' r).mul (hd.hasFDerivAt.comp_hasDerivAt r hy))
  unfold homotopy at h
  rw [map_smul, map_smul] at h
  apply h.congr_deriv
  change _ • (1 : ℝ) + (_ + r * (_ • pd 0 (slip p) (y r))) = (0 : ℝ)
  simp only [smul_eq_mul, Function.comp_apply]
  field_simp; unfold jac1; ring

theorem launch_eq (hu : Ev (Deep p H 1 u)) :
    Ev (p.φ (launch p (flow (homotopy p) 0 1 u)) = u 0) := by
  let y : ℋ (ℝ → X 3) := fun t => flow (homotopy p) 0 t u
  have hh (r : ℋ ℝ) (hr : Ev (r ∈ Icc 0 1)) :=
    launch_travel h 0 (s := 0) (.all (by simp)) hr hu
  have eq : Ev (∀ r ∈ Icc 0 1, HasDerivAt (fun t => y t 0 + t * slip p (y t)) 0 r) := by
    refine Ev.forall_dep.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
    have dr := (hh r hr).deep
    evt [(hh r hr).flows, (slip_sym h dr).uc 1 (by decide), (launch_field h hr dr).2] with hf hd hn
    exact launch_invariant hf.hasDerivAt hd.diff1 hn
  evt [eq, h.rect, start h, (hh 1 (.all (by simp))).deep] with eq h ht hd
  have e := const_eq eq (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have e₀ : y 0 = u := flow_self
  rw [zero_mul, add_zero, e₀, one_mul, slip, Pi.sub_apply, Tube.lab, launch, h.left (hd.cons ht),
    cons_succ, add_sub_cancel] at e
  exact e

/-! ### Transport -/

def wind (p : Packet) (b : TenF) (t : ℝ) (u : X 3) :=
  breeze p b (p.param (cons t u))

theorem ray_travel (n : ℕ) (hs : Ev (s ∈ times p)) (ht : Ev (t ∈ times p))
    (hu : Ev (Deep p H (n+1) u)) : Travels K p H (wind p b) s t n u := by
  refine travel h.toOverhead n hu hs ht (h.ref.mono (·.length)) ?_
  intro r hr y hy
  have hz := (hy.and hr).mono fun h => h.1.cons h.2
  have d := d_id K 4 (r, y)
  have m := h.breeze_sym (hz.mono fun h => mem_image_of_mem _ h)
  exact (m.comp ((h.dp hz).lower (by decide)).fits_one).comp
    (f := fun z : ℝ × X 3 => cons z.1 z.2) (drift_cons d.fst d.snd).fits_one

/-! ### The pair of maps

`send` is the conversion from target-box to reference-box coordinates:
change the label at launch, then propagate. Inverse: run both flows
backwards. The target box (four steps deep) suffices exactly for the
round trip of four flows.
-/

def startLabel (p : Packet) (u : X 3) := flow (homotopy p) 0 1 u

def send (p : Packet) (b : TenF) (z : X 4) :=
  cons (z 0) (flow (wind p b) (p.lo 0) (z 0) (startLabel p (tail z)))

def readLabel (p : Packet) (b : TenF) (z : X 4) :=
  cons (z 0) (flow (homotopy p) 1 0 (flow (wind p b) (z 0) (p.lo 0) (tail z)))

def target (p : Packet) (b : TenF) (H : ℝ) : Tube where
  lo := cons (p.lo 0) (fun i => p.lo i.succ + 4*step H)
  hi := cons (p.hi 0) (fun i => p.hi i.succ - 4*step H)
  param := p.param ∘ send p b
  coord := readLabel p b ∘ p.coord

omit h in
theorem target_box {p : Packet} {b : TenF} {H : ℝ} {z} :
    z ∈ (target p b H).box ↔ z 0 ∈ times p ∧ Deep p H 4 (tail z) := by
  constructor
  · exact fun ⟨l, r⟩ => ⟨⟨l 0, r 0⟩, fun i => ⟨l i.succ, r i.succ⟩⟩
  · rintro ⟨⟨l, r⟩, h⟩
    constructor
    · exact fun i => by cases i using Fin.cases; exact l; exact (h _).1
    · exact fun i => by cases i using Fin.cases; exact r; exact (h _).2

variable {z : ℋ (X 4)}

structure Forward (K : Scale) (p : ℋ Packet) (b : ℋ TenF) (H : ℋ ℝ) (z : ℋ (X 4)) : Prop where
  box : Ev (send p b z ∈ p.box)
  time : Ev ((target p b H).param z 0 = z 0)
  left : Ev ((target p b H).coord ((target p b H).param z) = z)
  deep : Ev (Deep p H 2 (tail (send p b z)))
  param : K.g.Drift 4 (target p b H).param z 1 1
  flow : Ev (Flows (wind p b) (p.lo 0) (z 0) (startLabel p (tail z)))

theorem forward (hz : Ev (z ∈ (target p b H).box)) : Forward K p b H z := by
  obtain ⟨ht, hu⟩ := Ev.and_iff.mp (hz.mono fun h => target_box.mp h)
  have a := launch_travel h 3 (s := 0) (t := 1) (by simp) (by simp) hu
  have b' := ray_travel h 2 (start h) ht a.deep
  have hb : Ev (send p b z ∈ p.box) :=
    ((shallower h.toOverhead b'.deep (Nat.zero_le _)).and ht).mono fun h => h.1.cons h.2
  refine ⟨hb, (h.rect.and hb).mono (fun h => h.1.time _ h.2), ?_, ?_, ?_, b'.flows⟩
  · evt [h.rect, hb, a.flows, b'.flows] with h hb ha hb'
    simp only [target, Function.comp_apply, h.left hb]
    rw [readLabel, send, cons_zero, tail_cons, startLabel, hb'.flow_symm, ha.flow_symm, cons_tail]
  · simpa [send, startLabel] using b'.deep
  · have dz := d_id K 4 z
    have dt := dz.clm (.proj 0)
    have dy : K.g.Drift 4 (fun z => startLabel p (tail z)) z 1 1 :=
      Travels.comp a (.const _) (.const _) (dz.clm (tailL 3))
    have ds : K.g.Drift 4 (send p b) z 1 1 :=
      drift_cons dt (Travels.comp b' (.const _) dt dy)
    exact ((h.dp hb).lower (by decide)).comp ds.fits_one

theorem reverse (ht : Ev (z 0 ∈ times p)) (n : ℕ)
    (hu : Ev (Deep p H (n+2) (tail z))) :
    K.g.Drift 4 (readLabel p b) z 1 1 ∧
    Ev (send p b (readLabel p b z) = z) ∧
    Ev (Deep p H n (tail (readLabel p b z))) := by
  have a := ray_travel h (n+1) ht (start h) hu
  have b' := launch_travel h n (s := 1) (t := 0) (by simp) (by simp) a.deep
  have dz := d_id K 4 z
  have dt := dz.clm (.proj 0)
  refine ⟨drift_cons dt (Travels.comp b' (.const _) (.const _)
    (Travels.comp a dt (.const _) (dz.clm (tailL 3)))), ?_, ?_⟩
  · evt [a.flows, b'.flows] with ha hb
    rw [send, readLabel, cons_zero, tail_cons, startLabel, hb.flow_symm, ha.flow_symm, cons_tail]
  · simpa only [readLabel, tail_cons] using b'.deep

theorem coord {x : ℋ (X 4)} (hx : Ev (x ∈ (target p b H).image)) :
    K.g.Drift 4 (target p b H).coord x 1 1 := by
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp hx
  obtain ⟨hz, he⟩ := Ev.and_iff.mp hz
  have d := forward h hz
  have g : Ev (x ∈ p.image ∧ p.coord x 0 ∈ times p ∧ Deep p H 2 (tail (p.coord x))) := by
    evt [h.rect, d.box, d.deep, he] with h hb hd he
    refine ⟨⟨_, hb, he⟩, ?_⟩
    change p.param (send p b z) = _ at he
    rw [← he, h.left hb]
    exact ⟨⟨hb.1 0, hb.2 0⟩, hd⟩
  have hr := reverse h (g.mono (·.2.1)) 0 (g.mono (·.2.2))
  exact hr.1.comp ((h.dc (g.mono (·.1))).lower (by decide)).fits_one

theorem cover {x : ℋ (X 4)} (hx : Ev (x ∈ p.image)) (hm : Ev (p.margin x H⁻¹)) :
    Ev (x ∈ (target p b H).image ∧ (target p b H).margin x (2 * step H)) := by
  have hu : Ev (Deep p H 8 (tail (p.coord x))) := by
    evt [hm]
    unfold Deep
    rw [show ((8 : ℕ) : ℝ) * step H = H⁻¹ by unfold step; push_cast; ring]
    exact hm
  have ht : Ev (p.coord x 0 ∈ times p ∧ p.param (p.coord x) = x) := by
    evt [hx, h.rect] with hx h
    obtain ⟨z, hz, e⟩ := hx
    rw [← e, h.left hz]
    exact ⟨⟨hz.1 0, hz.2 0⟩, rfl⟩
  obtain ⟨_, he, hd⟩ := reverse h (ht.mono (·.1)) 6 hu
  evt [ht, he, hd, shallower h.toOverhead hd (by decide : 4 ≤ 6)] with ht he hd hd'
  refine ⟨⟨_, target_box.mpr ⟨?_, hd'⟩, ?_⟩, fun i => ?_⟩
  · exact ht.1
  · exact (congrArg _ he).trans ht.2
  · simp only [target, cons_succ]
    rw [add_assoc, sub_sub, show 4*step H + 2*step H = 6*step H by ring]
    exact hd i

theorem move (hz : Ev (z ∈ (target p b H).box)) :
    Ev (pd 0 (target p b H).param z = velocity p ((target p b H).param z)) := by
  have d := forward h hz
  evt [d.flow, d.box, h.motion d.box, h.rect, d.param.uc 1 (by decide)] with hf hb hm h hd
  have hs : HasDerivAt (fun t => send p b (cons t (tail z)))
      (cons 1 (breeze p b (p.param (send p b z)))) (z 0) := by
    simp only [send, cons_zero, tail_cons]
    exact (hasDerivAt_id' _).xcons hf.hasDerivAt
  have hb' := (h.dp hb).along_path hs (by simp)
  rw [← jac_mv, hm] at hb'
  exact (hd.diff1.along_path (hasDerivAt_time ..) (cons_tail z)).unique hb'

theorem stationary (ht : Ev (t ∈ times p)) (hu : Ev (Deep p H 4 u)) :
    Ev (HasDerivAt (fun r => p.φ ((target p b H).param (cons r u))) 0 t) := by
  have hz : Ev (cons t u ∈ (target p b H).box) := by
    evt [ht, hu]; rw [target_box, cons_zero, tail_cons]; exact ⟨ht, hu⟩
  have d := forward h hz
  have hx : Ev ((target p b H).param (cons t u) ∈ p.image) :=
    d.box.mono fun h => mem_image_of_mem _ h
  evt [move h hz, d.param.uc 1 (by decide), (h.drift hx).uc 1 (by decide), h.null hx]
    with hm hd hp hn
  refine (hp.diff1.along_path hd.diff1.along_time rfl).congr_deriv ?_
  rw [hm, fderiv_eq_sum]
  let x := (target p b H).param (cons t u)
  change velocity p x ⬝ᵥ xi p x = 0
  rw [velocity, dotProduct_comm, dotProduct_smul, ray, ← Mat.bil_eq_dot, hn, smul_zero]

theorem phase (hz : Ev (z ∈ (target p b H).box)) :
    Ev (p.φ ((target p b H).param z) = z 1) := by
  obtain ⟨ht, hu⟩ := Ev.and_iff.mp (hz.mono fun h => target_box.mp h)
  have d : Ev (∀ t ∈ times p,
      HasDerivAt (fun r => p.φ ((target p b H).param (cons r z.tail))) 0 t) :=
    Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ht => stationary h ht hu
  have l := launch_eq h (shallower h.toOverhead hu (by decide))
  evt [ht, d, l, start h] with ht d l hs
  have e := const_eq d hs ht
  rw [cons_tail] at e
  rw [e, target]
  simp only [Function.comp_apply, send, cons_zero, tail_cons, flow_self]
  exact l

theorem atlas (hw : Ev (Wide p H)) : Atlas K p H (target p b H) := by
  let q : ℋ Tube := target p b H
  refine ⟨?_, fun z hz => (forward h hz).param, fun x => coord h⟩
  have g : Ev (∀ z ∈ q.box, CAt 1 q.param z ∧ q.param z 0 = z 0 ∧ q.coord (q.param z) = z ∧
      q.param z ∈ p.image ∧ pd 0 q.param z = velocity p (q.param z) ∧ p.φ (q.param z) = z 1) := by
    refine Ev.forall_dep.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    have d := forward h hz
    evt [d.param.uc 1 (by decide), d.time, d.left, d.box, move h hz, phase h hz]
      with c t l v m e
    exact ⟨c, t, l, mem_image_of_mem _ v, m, e⟩
  have c : Ev (∀ x ∈ q.image, CAt 1 q.coord x) :=
    Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun hx => (coord h hx).uc 1 (by decide)
  have v : Ev (∀ x ∈ p.image, p.margin x H⁻¹ → x ∈ q.image ∧ q.margin x (2 * step H)) :=
    Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr (cover h hx)
  evt [hw, h.rect, g, c, v] with hw hr g c v
  refine ⟨⟨?_, fun z hz => (g z hz).1, c, fun z hz => (g z hz).2.1,
    fun _ hz => (g _ hz).2.2.1⟩, rfl, rfl, ?_, v,
    fun z hz => (g z hz).2.2.2.2.1, fun z hz => (g z hz).2.2.2.2.2⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hr.width 0
    | succ i =>
      simp only [target, cons_succ, step]
      linarith only [hw i]
  · rintro _ ⟨z, hz, rfl⟩
    exact (g z hz).2.2.2.1

end Build

@[expose] public section

variable {H : ℋ ℝ} {p : ℋ Packet} {b : ℋ TenF} {q : ℋ Tube}

theorem Optics.hasChart (h : Optics K H p b) (hw : Ev (Wide p H)) : ∃ q, Atlas K p H q :=
  ⟨_, Build.atlas h hw⟩

/-! ### Ray differentiation and transformed matrix -/

def grid (p : Packet) (q : Tube) (z) :=
  (cone p (q.param z)).pull (jac q.coord (q.param z)).tp

namespace Rect

variable {q : Tube} (h : Rect q) {z : X 4}
include h

theorem onto (hz : z ∈ q.box) : Function.Surjective (fderiv ℝ q.param z) :=
  fun v => ⟨(jac q.coord (q.param z)).mv v, by
    rw [← jac_mv, ← Mat.mm_mv, h.jac_right hz, Mat.one_mv]⟩

theorem onto_nhds (hz : z ∈ q.box) : map q.param (𝓝 z) = 𝓝 (q.param z) :=
  ((h.param z hz).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (h.onto hz))

theorem interior (hz : z ∈ interior q.box) : q.image ∈ 𝓝 (q.param z) := by
  rw [← h.onto_nhds (interior_subset hz)]
  exact image_mem_map (mem_interior_iff_mem_nhds.mp hz)

theorem grid_back (hz : z ∈ q.box) (p : Packet) :
    (grid p q z).pull (jac q.param z).tp = cone p (q.param z) := by
  rw [grid, ← Mat.pull_mm, ← Mat.tp_mm, h.jac_right hz, Mat.tp_one, Mat.pull_one]

end Rect

namespace Chart
variable {p : Packet} {H : ℝ} {q : Tube} (h : Chart p H q) {z : X 4}
include h

theorem grad (hz : z ∈ q.box) (hp : DifferentiableAt ℝ p.φ (q.param z)) :
    xi p (q.param z) = jac q.coord (q.param z) 1 := by
  let L : X 4 →L[ℝ] ℝ := .proj 1
  have e : EqOn (p.φ ∘ q.param) L q.box := fun _ => h.phase _
  have d := h.toRect.dp hz
  have g := h.toRect.fd_eq hz e (hp.comp z d) L.differentiableAt
  rw [fderiv_comp z hp d, L.fderiv] at g
  funext i
  let v := axis (X 4) i
  have := DFunLike.congr_fun g ((jac q.coord (q.param z)).mv v)
  rw [ContinuousLinearMap.comp_apply, ← jac_mv, ← Mat.mm_mv, h.toRect.jac_right hz,
    Mat.one_mv, jac_mv] at this
  exact this

theorem coord_velocity (hz : z ∈ q.box) :
    (jac q.coord (q.param z)).mv (velocity p (q.param z)) = axis (X 4) (0 : Fin 4) := by
  rw [← h.move z hz, pd, ← jac_mv, ← Mat.mm_mv, h.toRect.jac_left hz, Mat.one_mv]

theorem grid_screen (hz : z ∈ q.box) (hp : DifferentiableAt ℝ p.φ (q.param z))
    (hs : (cone p (q.param z)).Symm) (hn : speed p (q.param z) ≠ 0) :
    Screen (grid p q z) := by
  refine screen_of_mv hs ?_
  rw [← h.grad hz hp]
  have e := congrArg (speed p (q.param z) • ·) (h.coord_velocity hz)
  rw [velocity, Mat.mv_smul, smul_smul, mul_inv_cancel₀ hn, one_smul, ray] at e
  rw [e]; simp

theorem transport (hz : z ∈ q.box) {Y : X 4 → ℝ} (hy : DifferentiableAt ℝ Y z)
    (hn : speed p (q.param z) ≠ 0) :
    (cone p (q.param z)).bil (grad4 (Y ∘ q.coord) (q.param z)) (xi p (q.param z)) =
      speed p (q.param z) * pd 0 Y z := by
  have e : fderiv ℝ (Y ∘ q.coord) (q.param z) (velocity p (q.param z)) = pd 0 Y z := by
    rw [fderiv_comp _ (by rwa [h.left hz]) (h.toRect.dc hz), ContinuousLinearMap.comp_apply,
      ← jac_mv, h.coord_velocity hz, h.left hz]
    rfl
  rw [← e, velocity, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul,
    fderiv_eq_sum, Mat.bil_eq_dot, dotProduct_comm]
  rfl

end Chart

namespace Atlas
variable (a : Atlas K p H q) (h : Optics K H p b) {z : ℋ (X 4)}
include a

theorem point (hz : Ev (z ∈ q.box)) : Ev (q.param z ∈ p.image) :=
  (a.chart.and hz).mono fun h => h.1.sub (mem_image_of_mem _ h.2)

include h

theorem grid_good (hz : Ev (z ∈ q.box)) :
    Ev (Screen (grid p q z)) ∧ Strong K (grid p q z) := by
  have hx := a.point hz
  have hs := h.strong hx
  constructor
  · evt [a.chart, hz, hs.symm, (h.drift hx).uc 1 (by decide), (h.swift hx).ne_zero] with a hz hs hd hn
    exact a.grid_screen hz hd.diff1 hs hn
  · exact hs.push
      (jac_sym (n := 3) (a.coord _ (hz.mono fun h => mem_image_of_mem _ h))).val
      (jac_sym (n := 3) (a.param _ hz)).val
      ((a.chart.and hz).mono fun h => h.1.toRect.jac_left h.2)

theorem grid_sym (hz : Ev (z ∈ q.box)) : K.g.Sym 3 (grid p q) z 1 1 := by
  have c := (h.cone_pair (a.point hz)).left
  have j := jac_sym (n := 3) (a.coord _ (hz.mono fun h => mem_image_of_mem _ h))
  have g := (c.lower (by decide)).pull j.tp
  simp only [mul_one] at g
  exact g.comp ((a.param _ hz).lower (by decide)).fits_one

omit a h in
private theorem rad_error {x : X 4} (hx : 0 < Cyl.rad x) (v : X 4) :
    fderiv ℝ Cyl.rad x v ≤ √(Fintype.card (Fin 4)) * ‖v‖ := by
  rw [Cyl.fderiv_rad hx]
  apply (dot_le _ _).trans
  have hp : 0 < len x.tail := hx
  have e : len (ang x.tail) = 1 := by
    rw [ang, len_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  rw [e, one_mul]
  exact (len_tail_le _).trans (len_le _)

theorem inward {R : ℋ ℝ} (hR : Ev (0 < R)) (he : Ev (p.Enters H R)) :
    Ev (∀ z ∈ q.box, Cyl.rad (q.param z) = R → pd 0 (Cyl.rad ∘ q.param) z < 0) := by
  refine Ev.forall_dep.mpr fun z => Ev.imp_iff.mpr fun hz => Ev.imp_iff.mpr fun hr => ?_
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp (a.point hz)
  obtain ⟨hy, e⟩ := Ev.and_iff.mp hy
  have hb := (h.breeze_sym (hy.mono fun h => mem_image_of_mem _ h)).val
  have bu : K.g.Dom (cons 0 (breeze p b (p.param y))) (size K.val) :=
    hb.mono_left (by simp [norm_cons])
  have g := (jac_sym (n := 4) (h.dp hy)).val.mv bu
  have ge : Ev (velocity p (q.param z) - pd 0 p.param y =
      (jac p.param y).mv (cons 0 (breeze p b (p.param y)))) := by
    evt [e, h.motion hy] with e hm
    rw [← e, ← hm, pd, ← jac_mv, ← Mat.mv_sub]
    congr 1
    funext i; cases i using Fin.cases <;> simp
  have d : Ev (√(Fintype.card (Fin 4)) * ‖velocity p (q.param z) - pd 0 p.param y‖ < H⁻¹) := by
    dominance! only [ge, g, h.one, h.dom, sizeMag K]
  evt [a.chart, h.rect, hR, he, hz, hy, e, hr, d] with a h hR he hz hy e hr d
  have rp : 0 < Cyl.rad (q.param z) := by rwa [hr]
  have hd := (Cyl.rad_cAt rp).diff1
  have hp := he.inward y hy (by rw [e, hr])
  unfold Function.comp at hp ⊢
  rw [pd_chain _ hd (a.toRect.dp hz), a.move z hz]
  rw [pd_chain _ (by rwa [e]) (h.dp hy), e] at hp
  have j := (rad_error rp _).trans_lt d
  rw [map_sub] at j
  linarith only [hp, j]

end Atlas
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof
