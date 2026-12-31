module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Mist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Motif

/-! # Resonance/drift analysis

How will the soft errors evolve during the activation iteration?

* Budget scales for the iteration.
  Here, as throughout, we use prices (larger is better).
* `Studio.drift`: mean shift through cubic terms.
  `drift_debt`: debt shift is negligible if the first variation vanishes.
* Mean derivatives expand over grids and are invariant under symmetries.
* `Dance` abstraction.
  One block of chords, with their angle-translation symmetries
  (the `move`) but without the details of the calendar.
  The block moves with a common beat. More precisely, once we've
  picked the three key and three tag rotations (the wheel),
  taking the eigenvalue of each constituent wave
  uses the same wheel; but the result also sees a tag unique
  to this chord.
* `solo`, `duo`, `trio`: evaluate linear, quadratic and cubic
  responses of the block, using the resonance analysis upstairs
  from `Motif`. In particular: quadratic response is independent of
  phase; cubic response gives a phase weighted sum.
  `mixed` for vanishing with two invariant slots,
  as needed for tracking the shift of the debt.

See also optional scope `QuickMist` (like `Quick` in Taylor).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped RealArith
open ZoomCalc Profile Bell Respond
open scoped FastAdd Quick

variable [Zoom]

namespace QuickMist
set_option synthInstance.maxSize 512

section
variable {F : Type}

@[reducible] scoped instance [Prices F] : Prices (Smog F) := inferInstance
@[reducible] scoped instance [Arcs F] : Arcs (Smog F) := inferInstance

variable [AddCommGroup F] {R : Type} [Semiring R]

@[reducible] scoped instance smogGroup : AddCommGroup (Smog F) := inferInstance
@[reducible] scoped instance : AddCommMonoid (Smog F) := smogGroup.toAddCommMonoid
@[reducible] scoped instance : Zero (Smog F) := smogGroup.toZero
@[reducible] scoped instance : Add (Smog F) := smogGroup.toAdd
@[reducible] scoped instance : Sub (Smog F) := smogGroup.toSub
@[reducible] scoped instance : Neg (Smog F) := smogGroup.toNeg
@[reducible] scoped instance smogModule [Module R F] : Module R (Smog F) := inferInstance
@[reducible] scoped instance [Module R F] : SMul R (Smog F) := smogModule.toSMul

variable [Prices F]

scoped instance [Module R F] [Prices R] [PriceSMul R F] : PriceSMul R (Smog F) := inferInstance
scoped instance [PriceGroup F] : PriceGroup (Smog F) := inferInstance
@[reducible] scoped instance [Module K F] [Batched F] : Batched (Smog F) := inferInstance

scoped instance [PriceGroup F] [PriceComplete F] : PriceComplete (Smog F) := inferInstance
scoped instance : Tested (Smog K) := inferInstance

end

scoped instance : Tint.Plus (Smog KC) (Smog K) := inferInstance
scoped instance : Tint.Turns (Smog KC) (Smog K) := inferInstance
scoped instance : Tint.Priced (Smog KC) (Smog K) := inferInstance
scoped instance : Vivid (Smog KC) (Smog K) := inferInstance

end QuickMist

open scoped QuickMist

variable {d : Day} {c : Concert} {l : Label K} {i : ℕ}

/-- Always compare prices against these two scales: initial and current. -/
theorem Studio.rates (s : Studio d c l) (i : ℕ) :
    10*ΛG + 100000 < d.tickCost ∧
    d.tickCost = d.k / 1000000000000 ∧
    d.k ≤ fee d.k i :=
  ⟨s.slack,rfl,le_fee ..⟩

def stock (d : Day) : ℝ := (80/100)*d.k
def pending (d : Day) (i : ℕ) : ℝ := (92/100)*(fee d.k i)
def strike (d : Day) (i : ℕ) : ℝ := fee d.k i - (2/100)*d.k
def repair (d : Day) (i : ℕ) : ℝ := 3*(fee d.k i) - (5/100)*d.k
def precision (d : Day) (i : ℕ) : ℝ := 3*(fee d.k i) + (60/100)*d.k

/-- Base solver for price comparisons in a studio. -/
scoped macro "insure " s:term:max i:term:max : tactic =>
  `(tactic| (
    try dsimp only [stock, pending, strike, repair, precision]
    rarith [Studio.rates $s $i]))

namespace Studio

variable (s : Studio d c l)
include s

theorem stock_bound : d.tickCost < stock d := by insure s 0

theorem basic (i) : stock d ≤ pending d i ∧ pending d i ≤ strike d i ∧
    strike d i ≤ repair d i :=
  ⟨by insure s i, by insure s i, by insure s i⟩

variable {W U C : Cmd K}
variable (g : Allowed d c l (stock d) W)
  (u : Allowed d c l (strike d i) U)
  (a : Allowed d c l (repair d i) C)
include g

theorem order_stock : Ordered d c l W := g.mono s.stock_bound.le

include u

theorem stock_hit : Allowed d c l (stock d) (W+U) :=
  g.add (u.mono (by insure s i))

include a

theorem restock : Allowed d c l (stock d) (W+U+C) :=
  (s.stock_hit g u).add (a.mono (by insure s i))

variable [Profile.Theory] [Respond.Theory] [ArcTheory]
  [IntegrationTheory] [GenericTheory]

/-- Split the mean change into three contributions. We assume vanishing
of the linear term. Notice the quadratic term still evaluated at W,
like outstanding debts. The cubic term can be evaluated at zero. -/
theorem drift (n : difZ (fog d c l) W U = 0) :
    let f := fog d c l
    Price (precision d i) (f (W+U+C) -
      (f W + (2 : K)⁻¹ • difZ2 f W U U +
        (f C - f 0) + (6 : K)⁻¹ • difZ3 f 0 U U U)) := by
  have z := (d.scale c l).zero (p := d.tickCost)
  have h₀ := s.fog_canvas.translate_increment z (s.stock_hit g u).fits a.fits
    s.stock_bound (by insure s i)
  rw [zero_add,zero_add,zero_add,sub_right_comm] at h₀
  have h₁ := s.fog_canvas.cubic (s.order_stock g).fits u.fits (by insure s i)
  rw [n,sub_zero] at h₁
  have v : Price 0 ((6 : K)⁻¹) := by
    simpa only [map_inv₀,map_ofNat] using Price.real 6⁻¹
  have h₂ := v.smul ((((s.fog_canvas.step u.fits).step u.fits).step u.fits).increment
    z g.fits s.stock_bound)
  rw [zero_add (a := W),smul_sub] at h₂
  have low := Price.sub_trans (h₁.mono (q := precision d i) (by insure s i))
    (h₂.mono (by insure s i))
  rw [← sub_add_eq_sub_sub (fog d c l (W+U)), ← sub_add_eq_sub_sub] at low
  have ans := Price.sub_trans (h₀.mono (by insure s i)) low
  dsimp only
  rw [add_right_comm _ (fog d c l C - _), sub_add_eq_sub_sub, sub_right_comm]
  exact ans

private theorem drift_pair {v : Cmd K} (hv : Allowed d c l (pending d i) v)
    (n : difZ3 (fog d c l) W U v v = 0) :
    Price (precision d i + d.tickCost)
      (difZ2 (fog d c l) (W+U+C) v v - difZ2 (fog d c l) W v v) := by
  have b := (s.fog_canvas.step hv.fits).step hv.fits
  have x := b.tangent (s.order_stock g).fits u.fits (by insure s i)
  have y := b.increment (s.order_stock (s.stock_hit g u)).fits a.fits (by insure s i)
  unfold difZ3 difZ2 at n
  rw [n,sub_zero] at x
  exact (Price.sub_trans (y.mono (q := precision d i + d.tickCost) (by insure s i))
    (x.mono (by insure s i)) : _)

omit u a

theorem split_mean {z} (hz : z ∈ d.palette c l) :
    smog (debt (d.act c l) W z) =
      difZ2 (fog d c l) W (Tint.re z) (Tint.re z) +
      difZ2 (fog d c l) W (Tint.im z) (Tint.im z) := by
  rw [s.smog_debt (s.order_stock g) hz]
  exact (s.fog_triad (s.order_stock g)).re_var2_bar hz

include u a in
theorem drift_debt {z : Cmd KC} (hz : Allowed d c l (pending d i) z)
    (n₁ : difZ3 (fog d c l) W U (Tint.re z) (Tint.re z) = 0)
    (n₂ : difZ3 (fog d c l) W U (Tint.im z) (Tint.im z) = 0) :
    Price (precision d i + d.tickCost)
      (smog (debt (d.act c l) (W+U+C) z) - smog (debt (d.act c l) W z)) := by
  rw [s.split_mean g hz.pigment, s.split_mean (s.restock g u a) hz.pigment,
    add_sub_add_comm]
  exact (s.drift_pair g u a hz.re n₁).add (s.drift_pair g u a hz.im n₂)

omit g
theorem initial_debt {z : Cmd KC} (hz : Allowed d c l (pending d 0) z)
    (k : Allowed d c l ((17/10)*d.k) W) :
    Price (3*d.k + d.tickCost)
      (smog (debt (d.act c l) W z) - smog (debt (d.act c l) 0 z)) := by
  rw [s.split_mean (k.mono (by insure s 0)) hz.pigment, s.split_mean .zero hz.pigment,
    add_sub_add_comm]
  have step {v : Cmd K} (hv : Allowed d c l (pending d 0) v) :
      Price (3*d.k + d.tickCost) (difZ2 (fog d c l) W v v - difZ2 (fog d c l) 0 v v) := by
    have h := ((s.fog_canvas.step hv.fits).step hv.fits).increment
      (d.scale c l).zero k.fits (by insure s 0)
    rw [zero_add W] at h
    exact h.mono (by insure s 0)
  exact (step hz.re).add (step hz.im)

end Studio

/-! ## Invariance and expansion for variations of the mean -/

variable {p : ℝ}

namespace Studio
variable [Profile.Theory] [Respond.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  (s : Studio d c l) {W : Cmd K} (g : Ordered d c l W) {u v w : Cmd KC}
include s g

section
variable {δ} (e : Spin c δ) (fix : Cmd.shift δ W = W)
include e fix

theorem inv1 (hw : w ∈ d.palette c l) :
    var1 (fog d c l) W (Cmd.shift δ w) =
    var1 (fog d c l) W w := by
  obtain ⟨_,kw⟩ := Order.of_pigment hw
  have b := s.day.spin_switch s.hk s.valid s.wall e
  have h := b.v1 g hw
  rw [fix] at h
  rw [← s.smog_v1 g hw,
    ← s.smog_v1 g (b.color hw),
    ← h]
  exact (s.day.skein_v1 s.hk s.valid.visible g kw).smog_shift s.rig _

theorem inv2 (hv : v ∈ d.palette c l) (hw : w ∈ d.palette c l) :
    var2 (fog d c l) W (Cmd.shift δ v) (Cmd.shift δ w) =
    var2 (fog d c l) W v w := by
  obtain ⟨_,kv⟩ := Order.of_pigment hv
  obtain ⟨_,kw⟩ := Order.of_pigment hw
  have b := s.day.spin_switch s.hk s.valid s.wall e
  have h := b.v2 g hv hw
  rw [fix] at h
  rw [← s.smog_v2 g hv hw,
    ← s.smog_v2 g (b.color hv) (b.color hw),
    ← h]
  exact (s.day.skein_v2 s.hk s.valid.visible g kv kw).smog_shift s.rig _

theorem inv3 (hu : u ∈ d.palette c l) (hv : v ∈ d.palette c l) (hw : w ∈ d.palette c l) :
    var3 (fog d c l) W (Cmd.shift δ u) (Cmd.shift δ v) (Cmd.shift δ w) =
    var3 (fog d c l) W u v w := by
  obtain ⟨_,ku⟩ := Order.of_pigment hu
  obtain ⟨_,kv⟩ := Order.of_pigment hv
  obtain ⟨_,kw⟩ := Order.of_pigment hw
  have b := s.day.spin_switch s.hk s.valid s.wall e
  have h := b.v3 g hu hv hw
  rw [fix] at h
  rw [← s.smog_v3 g hu hv hw,
    ← s.smog_v3 g (b.color hu) (b.color hv) (b.color hw),
    ← h]
  exact (s.day.skein_v3 s.hk s.valid.visible g ku kv kw).smog_shift s.rig _

theorem quiet_v1 (hw : w ∈ d.palette c l) {z : KC}
    (ne : z ≠ 1) (eig : Cmd.shift δ w = z • w) :
    smog (var1 (d.act c l) W w) = 0 := by
  rw [s.smog_v1 g hw]
  have h := s.inv1 g e fix hw
  rw [eig,(s.fog_triad g).v1.smul z hw] at h
  have k : (z - 1) • var1 (fog d c l) W w = 0 := by rw [sub_smul,h,one_smul,sub_self]
  exact (smul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr ne)

end

variable {J J₀ : Type} [Reps J J₀] {μ : MeasureZ J} [μ.Finite] (σ : Serial μ)
  {f : J → Cmd KC} (hf : Order d c (.loose μ.set) (fun _ => l) p f)
include σ hf

theorem expand1 :
    var1 (fog d c l) W (batch μ f) =
    ∫ᴮ j, var1 (fog d c l) W (f j) ∂μ := by
  obtain ⟨_,m⟩ := exists_price μ.mass
  rw [← s.smog_v1 g (hf.collect_one m).pigment,
    s.day.v1_expand s.hk s.valid σ g hf,
    (s.day.skein_v1 s.hk s.valid.visible g.family hf).smog_batch s.rig.family]
  exact batch_congr fun _ e => s.smog_v1 g (hf.at_param e).pigment

theorem expand2 (hv : v ∈ d.palette c l) :
    var2 (fog d c l) W v (batch μ f) =
    ∫ᴮ j, var2 (fog d c l) W v (f j) ∂μ := by
  obtain ⟨_,kv⟩ := Order.of_pigment hv
  obtain ⟨_,m⟩ := exists_price μ.mass
  rw [← s.smog_v2 g hv (hf.collect_one m).pigment,
    s.day.v2_expand s.hk s.valid σ g hv hf,
    (s.day.skein_v2 s.hk s.valid.visible g.family kv.family hf).smog_batch s.rig.family]
  exact batch_congr fun _ e => s.smog_v2 g hv (hf.at_param e).pigment

theorem expand3 (hu : u ∈ d.palette c l) (hv : v ∈ d.palette c l) :
    var3 (fog d c l) W u v (batch μ f) =
    ∫ᴮ j, var3 (fog d c l) W u v (f j) ∂μ := by
  obtain ⟨_,ku⟩ := Order.of_pigment hu
  obtain ⟨_,kv⟩ := Order.of_pigment hv
  obtain ⟨_,m⟩ := exists_price μ.mass
  rw [← s.smog_v3 g hu hv (hf.collect_one m).pigment,
    s.day.v3_expand s.hk s.valid σ g hu hv hf,
    (s.day.skein_v3 s.hk s.valid.visible g.family ku.family kv.family hf).smog_batch s.rig.family]
  exact batch_congr fun _ e => s.smog_v3 g hu hv (hf.at_param e).pigment

end Studio

/-! ## Dance

A family of chords, with a phase assigned to each. -/

open Motif
open Tint (re im bar wash)
open scoped ComplexConjugate

variable {J J₀ : Type} [Reps J J₀]

structure Dance (J : Type) where
  move : Wheel → Ang
  tag : J → K
  v : J → Leaf → Cmd KC
  phase : J → KC

namespace Dance
variable (D : Dance J)

def z (m : J) (j : Leaf) : KC := if j = 0 then D.phase m else 1
def total (μ : MeasureZ J) : Cmd K := batch μ (tutti D.z D.v)
abbrev notes := Motif.strike D.z D.v

structure Pulses (d : Day) (c : Concert) (l : Label K)
    (p : ℝ) (μ : MeasureZ J) (D : Dance J) : Prop where
  serial : Serial μ
  inj : μ.set.InjOn D.tag
  unit : ∀ m ∈ μ.set, D.phase m * conj (D.phase m) = 1
  phase : Fringe (.loose μ.set) 0 D.phase
  order (j) : Order d c (.loose μ.set) (fun _ => l) p (fun m => D.v m j)
  spin t : Spin c (D.move t)
  eigen {m} : m ∈ μ.set → ∀ j t,
    Cmd.shift (D.move t) (D.v m j) = tone (D.tag m) (j,true) t • D.v m j

omit [Reps J J₀] in
theorem wash_total (μ) : wash (D.total μ) = massed μ D.notes := by
  unfold total massed
  rw [wash_batch]
  exact batch_congr fun _ _ => wash_tutti ..

namespace Pulses
variable {D} {μ : MeasureZ J} (h : Pulses d c l p μ D)
include h

theorem unit_z {m} (hm : m ∈ μ.set) (j) : D.z m j * conj (D.z m j) = 1 := by
  unfold z
  split
  · exact h.unit _ hm
  simp

theorem eigen_notes {m} (hm : m ∈ μ.set) (i t) :
    Cmd.shift (D.move t) (D.notes m i) = tone (D.tag m) i t • D.notes m i := by
  have sh (j) :
      Cmd.shift (D.move t) (D.z m j • D.v m j) =
      tone (D.tag m) (j,true) t • (D.z m j • D.v m j) := by
    rw [smul_comm, ← h.eigen hm]
    rfl
  obtain ⟨j,_|_⟩ := i
  · have ec : conj (tone (D.tag m) (j,true) t) = tone (D.tag m) (j,false) t := by
      simp [tone,hum,KC.conj_wave]
    rw [← ec]
    change _ = _ • bar _
    rw [← bar_cmul, ← sh]
    rfl
  · exact sh j

variable [Profile.Theory]

theorem order_notes (i) :
    Order d c (.loose μ.set) (fun _ => l) p (fun m => D.notes m i) := by
  have ez : Fringe (.loose μ.set) 0 (fun m => D.z m i.1) := by
    unfold z
    split
    · exact h.phase
    exact .const .one
  have b := (h.order i.1).smulFam ez
  rw [zero_add] at b
  obtain ⟨_,_|_⟩ := i
  · exact b.re.pack b.im.neg
  exact b

theorem order_beat :
    Order d c (.loose μ.set) (fun _ => l) p (beat D.notes) := by
  unfold beat
  induction (Finset.univ : Finset Voice) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert _ _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h.order_notes _).add ih

theorem pigment {m} (hm : m ∈ μ.set) (j) : D.v m j ∈ d.palette c l :=
  ((h.order j).at_param hm).pigment

variable [IntegrationTheory] [GenericTheory] [μ.Finite]

theorem allows {q} (m : Price q μ.mass) :
    Allowed d c l (q+p) (D.total μ) := by
  have k := h.order_beat.collect_one m
  change Allowed _ _ _ _ (massed _ _) at k
  rw [← wash_total] at k
  simpa only [Tint.re_wash] using k.re

theorem space : D.total μ ∈ (d.scale c l).space := by
  obtain ⟨_,m⟩ := exists_price μ.mass
  exact (h.allows m).space

theorem spectrum :
    Spectrum (d.palette c l) (fun t => Cmd.shift (D.move t)) μ D.tag D.notes := by
  obtain ⟨_,m⟩ := exists_price μ.mass
  exact ⟨fun hm i => ((h.order_notes i).at_param hm).pigment,
    (h.order_beat.collect_one m).pigment,h.eigen_notes,h.serial.1,h.inj⟩

variable [Respond.Theory] [ArcTheory]
  (s : Studio d c l) {W : Cmd K} (g : Ordered d c l W)
  (fix : ∀ t, Cmd.shift (D.move t) W = W)
include s g fix

theorem solo :
    difZ (fog d c l) W (D.total μ) = 0 := by
  have k := h.spectrum.solo (s.fog_triad g).v1
    (fun _ ha t => s.inv1 g (h.spin t) (fix t) ha)
    (s.expand1 g h.serial h.order_beat)
  rw [← wash_total, (s.fog_triad g).var1_wash] at k
  rw [← Tint.re_wash (difZ _ _ _), k, Tint.re_zero]

theorem mixed {v} (hv : v ∈ (d.scale c l).space) (fv : ∀ t, Cmd.shift (D.move t) v = v) :
    difZ3 (fog d c l) W (D.total μ) v v = 0 := by
  have a := s.fog_triad g
  have b := wash_mem_pigment hv
  have k := h.spectrum.solo (a.v3.right b b)
    (fun _ hx t => by
      have e : Cmd.shift (D.move t) (wash v) = wash v := congrArg wash (fv t)
      simpa only [e] using s.inv3 g (h.spin t) (fix t) b b hx)
    (s.expand3 g h.serial h.order_beat b b)
  rw [← wash_total, a.var3_wash hv hv h.space] at k
  rw [a.d3.swap12 h.space hv hv,a.d3.swap23 hv h.space hv,
    ← Tint.re_wash (difZ3 ..),k,Tint.re_zero]

theorem duo :
    (2 : K)⁻¹ • difZ2 (fog d c l) W (D.total μ) (D.total μ) =
    ∫ᴮ m, ∑ j, smog (debt (d.act c l) W (D.v m j)) ∂μ := by
  have a := s.fog_triad g
  have k := h.spectrum.duo a.v2
    (fun _ _ x y t => s.inv2 g (h.spin t) (fix t) x y)
    (fun _ x => s.expand2 g h.serial h.order_beat x)
  rw [← wash_total, a.var2_wash h.space h.space] at k
  rw [← Tint.re_wash (difZ2 ..), k, re_batch, ← batch_smul]
  apply batch_congr
  intro m hm
  rw [re_nsmul, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat,
    inv_smul_smul₀ (by norm_num), re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have b := h.pigment hm j
  rw [s.smog_debt g b]
  exact congrArg re (pair_phase a.v2 _ (h.unit_z hm j) b (bar_mem_pigment b))

theorem trio :
    (6 : K)⁻¹ • difZ3 (fog d c l) W (D.total μ) (D.total μ) (D.total μ) =
    (2 : K) • re (∫ᴮ m, D.phase m •
      smog (var3 (d.act c l) W (D.v m 0) (D.v m 1) (D.v m 2)) ∂μ) := by
  have a := s.fog_triad g
  have k := h.spectrum.trio a.v3
    (fun _ _ _ x y z t => s.inv3 g (h.spin t) (fix t) x y z)
    (fun _ _ x y => s.expand3 g h.serial h.order_beat x y)
  rw [← wash_total, a.var3_wash h.space h.space h.space] at k
  rw [← Tint.re_wash (difZ3 ..), k, re_batch,re_batch, ← batch_smul, ← batch_smul]
  apply batch_congr
  intro m hm
  have b := h.pigment hm
  rw [re_nsmul, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, inv_smul_smul₀ (by norm_num),
    chord_phase D.z D.v a.v3 (fun _ _ _ => a.var3_bar) b, s.smog_v3 g (b _) (b _) (b _),
    ← Nat.cast_smul_eq_nsmul K,Nat.cast_ofNat]
  have e : D.z m 0 * D.z m 1 * D.z m 2 = D.phase m :=
    (by change _ * 1 * 1 = _; rw [mul_one,mul_one]; rfl)
  rw [e]

end Pulses

omit [Reps J J₀]
variable {μ : MeasureZ J}

theorem through {P : Cmd K → Prop} {Q : Cmd KC → Prop}
    (w : Wired P) (e : Dyed P Q) (h : ∀ m ∈ μ.set, ∀ j, Q (D.v m j)) :
    P (D.total μ) := by
  apply w μ
  intro m hm
  unfold tutti
  induction (Finset.univ : Finset Leaf) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w.zero
  | insert j _ ne ih =>
    rw [Finset.sum_insert ne,two_smul]
    have k := (e.mp (e.smul w.cord (D.z m j) (h m hm j))).1
    exact w.add (w.add k k) ih

theorem poetic {b} (h : ∀ m ∈ μ.set, ∀ j, (D.v m j).Poetic d b) :
    (D.total μ).Poetic d b :=
  D.through Cmd.wired_poetic Cmd.dyed_poetic h

theorem fixed {δ} (h : ∀ m ∈ μ.set, ∀ j, Cmd.shift δ (D.v m j) = D.v m j) :
    Cmd.shift δ (D.total μ) = D.total μ := by
  refine D.through (P := fun v => Cmd.shift δ v = v) (Q := fun v => Cmd.shift δ v = v) ?_ ?_ h
  · intro _ σ f a
    change batch σ (fun x => Cmd.shift δ (f x)) = _
    exact batch_congr a
  · intro v
    change Cmd.shift δ v = v ↔ re (Cmd.shift δ v) = _ ∧ im (Cmd.shift δ v) = _
    exact ⟨fun e => ⟨congrArg re e,congrArg im e⟩, fun e => Tint.ext e.1 e.2⟩

end Dance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre
