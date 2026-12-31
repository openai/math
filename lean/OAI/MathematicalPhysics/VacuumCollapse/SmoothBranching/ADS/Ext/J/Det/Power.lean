module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.ReadoutAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetHarbor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMARelay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Power correction: normalize and decode

ADS jfabric ("The trace measurements", "Recovering the test from the measurements").

The Tanner probe measurements have power corrections, defined
in terms of changed frequencies, swaps and relative swap
responses. They too are valuable for detection.

Here we start the power part of the recognition argument. We
rewrite the corrections in normalized units (mass, power,
ink). Also:

* writing DC sums over the cast;
* nonvanishing and bounds for cross coefficients via hooks;
* estimates for power responses from legwise estimates;
* ink control, stamp interpolation, and frequency tag algebra.

Then we complete recognition from the pre-power readout
and legwise estimates (desk condition `Ready`). For a
non-fast tone, the lower bound for measurements works
as follows. If it's violated:

* As on the phase side, we can use Latin cancellation:
  on DC campaigns, power corrections cancel up to tiny
  error (and on slow campaigns they vanish outright).
* Thus the earlier readout gives us smallness of the
  geometric residual and, up to one remaining unknown χ
  (scaling), the pre-power responses are now known.
* Frequency-tagging trials let us recover χ and paint
  (the stamp reads), also finding these to be tiny. This
  is impossible for a sufficiently well-chosen view.

Finally, we prove the legwise estimates from the swap and
bond-response theories, completing recognition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Power

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped DPrice

section

open ZoomCalc Soft Tanner

variable [Zoom]

/-! ## Prices of dot products -/

theorem int_exact {n : ℤ} (hn : n ≠ 0) : ExactPrice 0 (n : K) := by
  simpa only [map_intCast] using ExactPrice.real (c := (n : ℝ)) (by exact_mod_cast hn)

theorem int_exactC {n : ℤ} (hn : n ≠ 0) : ExactPrice 0 (n : KC) := by
  rw [← KC.ofK_intCast]
  dprice [int_exact hn]

theorem cancel_mulC {p : ℝ} {x y : KC} (hx : ExactPrice 0 x)
    (h : Price p (x*y)) : Price p y := by
  simpa only [neg_zero, zero_add, inv_mul_cancel_left₀ hx.ne_zero] using hx.inv.price.mul h

section

variable {A : Type}

omit [Zoom] in
theorem price_zsmul {M : Type} [AddCommGroup M] [Prices M] [PriceGroup M]
    {p : ℝ} {x : M} (h : Price p x) (n : ℤ) : Price p (n • x) :=
  let G : AddSubgroup M := ⟨⟨⟨Price p, fun {_ _} => Price.add⟩, Price.zero⟩, fun {_} => Price.neg⟩
  G.zsmul_mem h n

omit [Zoom] in
theorem dot_price {M : Type} [AddCommGroup M] [Prices M] [PriceGroup M]
    {p : ℝ} {w : Word A} {f : A → M} (h : ∀ i ∈ w.support, Price p (f i)) :
    Price p (w.dot f) := by
  rw [Word.dot_def]
  apply Price.sum
  intro i hi
  exact price_zsmul (h i hi) _

theorem dot_smul {M : Type} [AddCommGroup M] [Module K M]
    (c : K) (w : Word A) (f : A → M) :
    w.dot (fun i => c • f i) = c • w.dot f := by
  rw [Word.dot_def, Word.dot_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem dot_mul (c : K) (w : Word A) (f : A → K) :
    w.dot (fun i => c * f i) = c * w.dot f :=
  dot_smul c w f

end

variable {b : Book} {N : ℕ}

/-- Unsigned reindexing for simple words. We can obtain it from
signed reindexing, signing the data by the word itself. -/
theorem cast_sum {M : Type} [AddCommGroup M] {σ : Cast b N} {w : Word b.Wave}
    (h : σ.Represents w) (hw : ∀ i, |w i| ≤ 1) (f : b.Wave → M) :
    ∑ i ∈ w.support, f i = ∑ j, f (σ j).2 := by
  have e := h.dot (fun i => w i • f i)
  rw [Word.dot_def] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) (e.trans (Finset.sum_congr rfl ?_))

  · intro i hi
    have z := Finsupp.mem_support_iff.mp hi
    have a := abs_le.mp (hw i)
    rcases show w i = 1 ∨ w i = -1 by omega with t | t <;> simp [t]
  · intro j _
    rw [← mul_smul]
    have t : ((σ j).1 : ℤ) * w (σ j).2 = 1 := by
      have a : 0 < ((σ j).1 : ℤ) * w (σ j).2 :=
        Word.mem_ink.mp (h.mem.mpr ⟨j, rfl⟩)
      have c := hw (σ j).2
      apply le_antisymm _ (by omega)
      refine le_trans (le_abs_self _) ?_
      rcases Int.units_eq_one_or (σ j).1 with q | q <;> simp [q,c]
    rw [t, one_smul]

/-! ## Hook -/

theorem cross_eq {k : b.Net} {p : b.Probe} {i : b.Wave}
    (h : Hooked k p i) (m : b.Wave → K) :
    k.cross m p = (b.probe p i : K) * (m i * (k.dummy p (b.bond i) : K)) := by
  rw [Book.Net.cross, Word.dot_def, Finset.sum_eq_single_of_mem i h.in_probe, zsmul_eq_mul]
  intro j hj ne
  have z : k.dummy p (b.bond j) = 0 := by
    by_contra g
    exact ne (h.unique j hj (Finsupp.mem_support_iff.mpr g))
  rw [z, Int.cast_zero, mul_zero, smul_zero]

variable [Request] [Design] [Forecast]

/-! ## Setup -/

/-- Context: one catalog and one viewed test. -/
structure Desk where
  s : Stage
  G : Rest
  t : ℝ
  a : Album
  k : a.Net
  r : Roster a.Probe
  u : Input a.toBook
  v : Ribbon
  o : View

namespace Desk

variable (D : Desk)

structure OK [Temper] : Prop where
  stage : D.s.Valid
  calm : Calm D.s D.G
  scale : Bond.TrueScale D.s D.t
  album : D.a.Valid D.s
  pairs : D.a.Pairs D.s D.t
  renders : D.u.Renders D.s D.G
  view : Viewed D.s D.G 0 D.v D.o

abbrev twin (d : K) (i : D.a.Wave) (e : K) (j : D.a.Wave) :=
  Twin D.a.toBook D.s d i e j

abbrev stand (N : ℕ) := Booth D.a.toBook N

structure Here (d : K) (i : D.a.Wave) : Prop extends Port D.a.toBook D.s d i where
  near : near D.s D.o.z d

structure Open [Stencil] [Chime] (x : D.stand N) : Prop extends x.Valid D.k D.s where
  near : near D.s D.o.z x.d

/-! ## Units

The units are chosen for reasonable prices of the
measured quantities:

* Multiply m (a swap coefficient) by μ for a mass.
* Power as share (units of nominal mouth).
* P-tag measured in ink units (mouth/μ).

In DC language:

* toll = ink at mate / mass
* bill = toll / share
* wage = κ + bill

The power correction ratio is half the sum of wages.
For slow tones we sum flows with dummy weights instead.
-/

def H := test D.s D.G 0 D.v

def m := D.a.swap D.s D.G D.u.n

def κ := D.a.kappa D.s D.G D.u.n D.H

def P := (D.s.keys D.G).P D.H ∘ D.a.reed D.s

def power := fun p => Tanner.power D.a D.k D.s D.G D.u p D.v

/-- Mass multiplier. -/
def μ : K := mon (D.s.pole .tanPort)

theorem μ_ne : D.μ ≠ 0 := (mon_pos _).ne'

theorem mouth_ne : D.s.mouth ≠ 0 := (mon_pos _).ne'

section leg

variable (i : D.a.Wave)

def mass : K := D.μ * D.m i

def share : K := D.a.power i / D.s.mouth

def ink : KC := paint D.s D.G D.H (D.a.reed D.s i)

def toll : KC := (D.mass i)⁻¹ • D.ink (D.a.bond i)

def bill : KC := (D.share i)⁻¹ • D.toll i

def wage : KC := D.κ i + D.bill i

def flow : KC := D.ink i + (D.mass i * D.share (D.a.bond i)) • D.κ i

theorem ink_eq : D.ink i = (D.μ / D.s.mouth) • D.P i := by
  rw [ink, paint, inkPrice, mon_sub, inv_div]
  rfl

omit [Request] [Design] [Forecast] in
private theorem bill_alg (x y a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (y / b)⁻¹ * ((a*x)⁻¹ * (a/b)) = (x*y)⁻¹ := by
  simp only [inv_inv, div_eq_mul_inv, mul_inv]
  calc
    _ = x⁻¹ * y⁻¹ * (a*a⁻¹) * (b*b⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_one, mul_one]

theorem wage_eq : D.wage i = perLeg D.a D.m D.κ D.P i := by
  rw [wage, perLeg, bill, toll, ink_eq, mass, share,
    smul_smul ((D.μ * _)⁻¹), smul_smul, bill_alg _ _ _ _ D.μ_ne D.mouth_ne]

theorem flow_eq : D.flow i = (D.μ / D.s.mouth) • perPower D.a D.m D.κ D.P i := by
  have e : D.mass i * D.share (D.a.bond i) =
      (D.μ / D.s.mouth) * (D.m i * D.a.power (D.a.bond i)) := by
    simp only [mass, share, div_eq_mul_inv]
    ring
  rw [flow, perPower, smul_add, smul_smul, ink_eq, e]

end leg

section probe

variable (p : D.a.Probe)

def link : K := D.k.cross D.mass p

def tilt : K := Tanner.tilt D.a D.s p

def dummy : Word D.a.Wave := D.k.dummy p

theorem link_eq : D.link p = D.μ * D.k.cross D.m p := by
  simp only [link, Book.Net.cross, mass, mul_assoc]
  exact dot_mul ..

theorem tilt_eq :
    D.tilt p = D.s.mouth * (D.a.probe p).dot (fun i => (D.a.power i)⁻¹) := by
  simp only [tilt, Tanner.tilt, div_eq_mul_inv]
  exact dot_mul ..

omit [Request] [Design] [Forecast] in
private theorem slow_alg (x y a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    b*x / (2*(a*y)) * (a/b) = x / (2*y) := by
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = x * ((2 : K)⁻¹ * y⁻¹) * (a*a⁻¹) * (b*b⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_one, mul_one]

theorem power_slow (hp : D.a.tone p ≠ 0) :
    D.power p = (D.tilt p / (2 * D.link p)) • (D.dummy p).dot D.flow := by
  rw [power, Tanner.power]
  rw [ite_eq_right hp, funext D.flow_eq, dot_smul, smul_smul, tilt_eq, link_eq,
    slow_alg _ _ _ _ D.μ_ne D.mouth_ne]
  rfl

end probe

theorem power_dc [Stencil] [Chime] (S : D.a.Valid D.s)
    {x : D.stand N} (hx : D.Open x) (hp : D.a.tone x.p = 0) :
    D.power x.p = (∑ j, D.wage (x.wave j)) / 2 := by
  have e := cast_sum hx.cast (S.probe_simple _) D.wage
  rw [power, Tanner.power]
  rw [ite_eq_left hp]
  change dc D.a D.m D.κ D.P x.p = _
  rw [dc, ← funext D.wage_eq, e]
  rfl

/-! ## Price hypotheses on legs

We state precisely the estimates we are going to need: price
control on each leg, and small differences between twins (even
if their powers are different). -/

/-- Prices at the n-scale multiplied by menu slots. -/
abbrev fee (q : ℚ) := D.s.ny (D.s.v q)

abbrev Detected := Price (D.fee 230.14) D.o.p.A

structure Ready [Temper] : Prop extends D.OK where
  ink_price {d i} : D.Here d i → Price 0 (D.ink i)
  mass_bounds {d i} : D.Here d i →
    Price (-D.fee 230.115) (D.mass i) ∧ Low (D.fee 230.115) (D.mass i)
  kappa_price {d i} : D.Here d i → Price (-D.fee 230.12) (D.κ i)
  kappa_scale {d i} : D.Here d i →
    D.Detected → Price (D.fee 230.138) (D.κ i + D.o.p.χ)
  ink_close {d i e j} : D.Here d i → D.Here e j → D.twin d i e j →
    Price (D.fee 230.195) (D.ink i - D.ink j)
  mass_close {d i e j} : D.Here d i → D.Here e j → D.twin d i e j →
    Price (D.fee 230.195) (D.mass i - D.mass j)
  kappa_close {d i e j} : D.Here d i → D.Here e j → D.twin d i e j →
    Price (D.fee 230.195) (D.κ i - D.κ j)

variable {D} {d e : K} {i j : D.a.Wave}

namespace Open

variable [Stencil] [Chime] {x : D.stand N} (hx : D.Open x)
include hx

theorem here (l) : D.Here x.d (x.wave l) := ⟨hx.port l, hx.near⟩

theorem here_dummy (h : i ∈ (D.dummy x.p).support) :
    D.Here x.d i := ⟨hx.dummy i h, hx.near⟩

theorem target : D.Here x.d x.target := hx.here_dummy hx.hook.targets

end Open

variable [Temper]

namespace OK

variable (H : D.OK)
include H

theorem bond_here (hi : D.Here d i) : D.Here d (D.a.bond i) := by
  refine ⟨⟨?_, hi.mate, ?_⟩, hi.near⟩
  · rw [H.album.weight_bond, hi.weight]
  · rw [H.album.bond_bond]
    exact hi.tall

theorem bond_twin (h : D.twin d i e j) :
    D.twin d (D.a.bond i) e (D.a.bond j) := by
  refine ⟨h.mate, ?_, ?_⟩
  · rw [H.album.bond_bond, H.album.bond_bond]
    exact h.reed
  · rw [H.pairs.coupon_bond H.album.toStructural,
      H.pairs.coupon_bond H.album.toStructural]
    exact h.gap

theorem share_port (hi : D.a.weight i = .tanPort) :
    Price (-D.s.ny 20) (D.share i) ∧ Low (D.s.ny 20) (D.share i) := by
  unfold share Album.power Params.mouth
  dprice D.s.weight_pos [H.album.port_price i hi, H.album.port_low i hi]

theorem share_bounds (hi : D.Here d i) :
    Price (-D.s.ny 20) (D.share i) ∧ Low (D.s.ny 20) (D.share i) :=
  H.share_port hi.weight

theorem tilt_price (p) : Price (-D.s.ny 20) (D.tilt p) := by
  apply dot_price
  intro i hi
  have h := H.share_port (H.album.probe_support _ i hi)
  have e : (D.share i)⁻¹ = D.s.mouth / D.a.power i := inv_div _ _
  rw [← e]
  dprice D.s.weight_pos [h]

end OK

namespace Ready

variable (H : D.Ready)
include H

theorem toll_price (hi : D.Here d i) :
    Price (-D.fee 230.115) (D.toll i) := by
  rw [toll]
  dprice D.s.weight_pos [H.mass_bounds hi, H.ink_price (H.bond_here hi)]

theorem wage_price (hi : D.Here d i) :
    Price (-D.fee 230.12) (D.wage i) := by
  rw [wage, bill]
  dprice D.s.weight_pos [H.toll_price hi, H.kappa_price hi, H.share_bounds hi]

theorem flow_price (hi : D.Here d i) :
    Price (-D.fee 230.121) (D.flow i) := by
  rw [flow]
  dprice D.s.weight_pos [H.mass_bounds hi, H.kappa_price hi,
    H.share_bounds (H.bond_here hi), H.ink_price hi]

theorem toll_close (hi : D.Here d i) (hj : D.Here e j) (h : D.twin d i e j) :
    Price (D.fee 230.194) (D.toll i - D.toll j) := by
  have e := H.ink_close (H.bond_here hi) (H.bond_here hj) (H.bond_twin h)
  unfold toll
  dprice D.s.weight_pos [e, H.ink_price (H.bond_here hj),
    H.mass_bounds hi, H.mass_bounds hj, H.mass_close hi hj h]

/-- Comparison including different powers. If we rescale
the power on leg i by r to get the power on leg j, we
predict bill i ≈ r • bill j. -/
theorem bill_close (hi : D.Here d i) (hj : D.Here e j) (h : D.twin d i e j)
    {r : K} (hr : r ≠ 0) (p : D.a.power j = r * D.a.power i) :
    Price (D.fee 230.193) (D.bill i - r • D.bill j) := by
  have f : D.share j = r * D.share i := by rw [share, share, p, mul_div_assoc]
  rw [bill, bill, smul_smul, f, mul_inv, mul_inv_cancel_left₀ hr, ← smul_sub]
  dprice D.s.weight_pos [H.toll_close hi hj h, H.share_bounds hi]

theorem wage_close (hi : D.Here d i) (hj : D.Here e j) (h : D.twin d i e j)
    (p : D.a.power i = D.a.power j) :
    Price (D.fee 230.193) (D.wage i - D.wage j) := by
  have f := H.bill_close hi hj h one_ne_zero (by rw [one_mul, p])
  rw [one_smul] at f
  unfold wage
  dprice D.s.weight_pos [f, H.kappa_close hi hj h]

variable [Stencil] [Chime] {x : D.stand N}

theorem link_bounds (hx : D.Open x) :
    Price (-D.fee 230.115) (D.link x.p) ∧ Low (D.fee 230.115) (D.link x.p) := by
  rw [link, cross_eq hx.hook]
  dprice D.s.weight_pos [int_exact (Finsupp.mem_support_iff.mp hx.hook.in_probe),
    int_exact (Finsupp.mem_support_iff.mp hx.hook.targets), H.mass_bounds (hx.here x.hook)]

theorem power_price (hx : D.Open x) :
    Price (-D.fee 230.122) (D.power x.p) := by
  by_cases dc : D.a.tone x.p = 0
  · rw [D.power_dc H.album hx dc]
    have h : Price (-D.fee 230.12) (∑ j, D.wage (x.wave j)) :=
      .sum fun j _ => H.wage_price (hx.here j)
    dprice D.s.weight_pos [h]
  · rw [D.power_slow _ dc]
    have h : Price (-D.fee 230.121) ((D.dummy x.p).dot D.flow) :=
      dot_price fun _ hi => H.flow_price (hx.here_dummy hi)
    dprice D.s.weight_pos [h, H.tilt_price x.p, H.link_bounds hx]

end Ready

end Desk

/-! ## Stamp interpolation

We estimate reads (the stamp divided by a power of the
normalized charge). We also give the algebraic core of
frequency tag decoding:

* If on a grid the reads are tiny we get tiny stamp
  everywhere.
* The same follows from tiny card combinations of the
  reads, provided the card is loaded.
-/

namespace Printing

variable {s : Stage} {f : Stamp} {a q q' I I' : K}

/-- A usable target. -/
structure Good (q I : K) : Prop where
  q : ExactPrice 0 q
  I : Price 0 I

theorem denominator (s : Stage) (h : Good q I) : ExactPrice 0 (q ^ inkPower s) := by
  simpa only [mul_zero] using h.q.pow (inkPower s)

theorem read_price (hf : f.Valid s) (ha : SpinOK a) (h : Good q I) :
    Price 0 (f.read s a q I) := by
  rw [Stamp.read]
  dprice [denominator s h, hf.price _ _ _ ha h.q.price h.I]

theorem power_degree (s : Stage) : inkPower s ≤ shadeDegree s := by
  eprice []

variable {p : ℝ}

private theorem denominator_lip (s : Stage) (h : Good q I) (h' : Good q' I')
    (hq : Price p (q-q')) :
    Price p (q ^ inkPower s - q' ^ inkPower s) := by
  have g (x : K) (hx : Price 0 x) : Price 0 (x ^ inkPower s) := by
    simpa only [mul_zero] using hx.pow (inkPower s)
  simpa only [add_zero] using
    (LowDegree.X.pow (inkPower s)).lip g h.q.price h'.q.price hq

theorem read_lip (hp : 0 < p) (hf : f.Valid s) (ha : SpinOK a)
    (h : Good q I) (h' : Good q' I')
    (hq : Price p (q-q')) (hi : Price p (I-I')) :
    Price p (f.read s a q I - f.read s a q' I') := by
  have e : Price p (f a q I - f a q' I') := by
    have c := (hf.q a I ha).lip (fun _ hx => hf.price _ _ _ ha hx h.I)
      h.q.price h'.q.price hq
    have j := (hf.action a q' ha).lip (fun _ hx => hf.price _ _ _ ha h'.q.price hx)
      h.I h'.I hi
    simpa only [add_zero] using c.sub_trans j
  unfold Stamp.read
  dprice hp [e, hf.price _ _ _ ha h.q.price h.I,
    denominator_lip s h h' hq, denominator s h, denominator s h']

/-- Stamp prices at a fixed spin. -/
def Pale (p : ℝ) (f : Stamp) (a : K) :=
  ∀ q I, Price 0 q → Price 0 I → Price p (f a q I)

/-- Reads are close to a constant; stated in denominator-cleared
form on the full ball. -/
def Flat (p : ℝ) (s : Stage) (f : Stamp) (a : K) (t : KC) :=
  ∀ q I, Price 0 q → Price 0 I →
    Price p (f a q I - q ^ inkPower s • t)

variable {t : KC}

theorem cleared (hp : 0 < p) (hq : Good q I) :
    Price p (f.read s a q I - t) ↔ Price p (f a q I - q ^ inkPower s • t) := by
  have d := denominator s hq
  constructor
  · intro h
    have e : q ^ inkPower s • (f.read s a q I - t) = _ :=
      (smul_sub _ _ _).trans
        (congrArg (· - _) (smul_inv_smul₀ d.ne_zero (f a q I)))
    rw [← e]
    dprice hp [h,d]
  · intro h
    have r : Price p ((q ^ inkPower s)⁻¹ • (f a q I - q ^ inkPower s • t)) := by
      dprice hp [h,d]
    rwa [smul_sub, inv_smul_smul₀ d.ne_zero] at r

theorem Flat.read (h : Flat p s f a t) (hp : 0 < p) (hq : Good q I) :
    Price p (f.read s a q I - t) :=
  (cleared hp hq).mpr (h _ _ hq.q.price hq.I)

theorem Flat.pale (h : Flat p s f a t) (hp : 0 < p) (ht : Price p t) :
    Pale p f a := by
  intro q I hq hi
  have e : Price 0 (q ^ inkPower s) := by
    simpa only [mul_zero] using hq.pow (inkPower s)
  dprice hp [e, ht, h _ _ hq hi]

variable {u : Node s → K} {v : Node s → Node s → K}

theorem extrapolate (hp : 0 < p) (hf : f.Valid s) (ha : SpinOK a)
    (hu : Roomy u) (hv : ∀ i, Roomy (v i))
    (h : ∀ i j, Good (u i) (v i j) ∧ Price p (f.read s a (u i) (v i j) - t)) :
    Flat p s f a t := by
  intro q I hq hi
  refine ((hf.q a I ha).sub (.monomial (power_degree s) t)).price_grid hu (fun i => ?_) q hq
  refine ((hf.action a (u i) ha).sub (.const _)).price_grid (hv i) (fun j => ?_) I hi
  exact (cleared hp (h i j).1).mp (h i j).2

theorem pale_grid (hp : 0 < p) (hf : f.Valid s) (ha : SpinOK a)
    (hu : Roomy u) (hv : ∀ i, Roomy (v i))
    (h : ∀ i j, Good (u i) (v i j) ∧ Price p (f.read s a (u i) (v i j))) :
    Pale p f a := by
  have l : Flat p s f a 0 :=
    extrapolate hp hf ha hu hv (by simpa only [sub_zero])
  exact l.pale hp .zero

/-- Signed sum on a card. -/
def tally (c : Card) (x : KC) (y : Fin c.M → KC) : KC :=
  (c.sign : ℤ) • x + ∑ k, (c.signs k : ℤ) • y k

/-- Conditions on a card and its reads. -/
def Counts (p : ℝ) (s : Stage) (f : Stamp) (c : Card) (a q I : K) :=
  Good q I ∧
  (∀ k, Good (c.q k) (c.I k)) ∧
  Price p (tally c (f.read s a q I) (fun k => f.read s a (c.q k) (c.I k)))

variable {c : Card} {x x' : KC} {y y' : Fin c.M → KC}

omit [Request] [Design] [Forecast] in
theorem tally_diff (hx : Price p (x-x')) (hy : ∀ k, Price p (y k - y' k)) :
    Price p (tally c x y - tally c x' y') := by
  rw [tally, tally, add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
  exact (price_zsmul hx _).add (.sum fun k _ => by
    rw [← smul_sub]
    exact price_zsmul (hy k) _)

omit [Request] [Design] [Forecast] in
private theorem tally_cancel (h : Price p (tally c x y))
    (h' : Price p (tally c x' y)) : Price p (x-x') := by
  have e := h.sub h'
  rw [tally, tally, add_sub_add_right_eq_sub, ← smul_sub, zsmul_eq_mul] at e
  exact cancel_mulC (int_exactC c.sign.ne_zero) e

omit [Request] [Design] [Forecast] in
private theorem tally_loaded (hc : c.Loaded)
    (h : Price p (tally c x y)) (hy : ∀ k, Price p (y k - x)) :
    Price p x := by
  have e : Price p (tally c x y - tally c x (fun _ => x)) :=
    tally_diff (by rw [sub_self]; exact .zero) hy
  have r : Price p (tally c x (fun _ => x)) := by
    simpa only [sub_sub_cancel] using h.sub e
  rw [tally, ← Finset.sum_smul, ← add_smul, zsmul_eq_mul] at r
  exact cancel_mulC (int_exactC hc) r

theorem pale_card (hp : 0 < p) (hf : f.Valid s) (ha : SpinOK a) (hc : c.Loaded)
    (hu : Roomy u) (hv : ∀ i, Roomy (v i))
    (h : ∀ i j, Counts p s f c a (u i) (v i j)) :
    Pale p f a := by
  obtain ⟨_, ex, ht⟩ := h 0 0
  have l : Flat p s f a (f.read s a (u 0) (v 0 0)) :=
    extrapolate hp hf ha hu hv
      (fun i j => ⟨(h i j).1, tally_cancel (h i j).2.2 ht⟩)
  exact l.pale hp (tally_loaded hc ht (fun k => l.read hp (ex k)))

end Printing

/-! ## Reading ink

On a port wave, the actual charge and action are a usable
target, and we predict the ink from a stamp read. This lets
us compare ink across twins and replace actual ink by reads at
aimed parameters.
-/

open Printing

theorem sits_near {s : Stage} {z d : K}
    (hz : Price 0 z) (h : near s z d) : Sits s d := by
  unfold near at h
  unfold Sits
  dprice s.weight_pos [hz,h]

theorem near_of_price {s : Stage} {z d e : K}
    (h : near s z d) (g : Price 0 (e-d)) :
    near s z e := by
  apply Price.sub_trans _ h
  rw [seat, seat, ← mul_sub]
  dprice s.weight_pos [g]

theorem tiny_pos (s : Stage) : 0 < tiny s := by
  eprice [s.weight_pos]

omit [Request] [Design] [Forecast] in
theorem same_spin {a b : K}
    (ha : SpinOK a) (hb : SpinOK b) (h : High 0 (a-b)) :
    a = b := by
  by_contra g
  apply (show Low 0 (a-b) from ?_) h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (g rfl).elim
  · rw [sub_neg_eq_add, one_add_one_eq_two]
    dprice []
  · rw [← neg_add', one_add_one_eq_two]
    dprice []
  · exact (g rfl).elim

namespace Desk

variable (D : Desk)

def reed := D.a.reed D.s

def leg (i : D.a.Wave) := asLeg D.s (D.reed i)

def read := D.o.p.stamp.read D.s

variable {D} {d e : K} {i j : D.a.Wave}

namespace Here

variable (h : D.Here d i)
include h

theorem seat : Price 0 ((D.leg i).y - d) := by
  have g : Price 0 (((D.reed i).B - d * (D.reed i).q) / (D.reed i).q) :=
    h.tall.asLeg_price.fst.snd.fst
  have q : (D.reed i).q ≠ 0 := h.tall.q_ne
  rw [sub_div, mul_div_cancel_right₀ _ q] at g
  exact g

theorem near_leg : Det.near D.s D.o.z (D.leg i).y :=
  near_of_price h.near h.seat

theorem good : Good (D.leg i).q (D.leg i).I := by
  obtain ⟨_, ht, hq, _⟩ := h.tall
  exact ⟨ht.fst.fst.exactPrice hq, ht.snd.price⟩

end Here

namespace OK

variable [Temper] (H : D.OK)
include H

theorem spin (i) : SpinOK (D.leg i).spin := (H.album.tuned i).valid.spin

theorem pos (i) : 0 < (D.reed i).q := H.album.q_pos i

theorem test_reed (hi : D.Here d i) : D.s.TestReed (D.reed i) := by
  have h := H.album.tuned i
  refine ⟨⟨h.valid.spin, h.valid.int, h.valid.nonneg⟩,
    ⟨h.audible.top, h.audible.low, ?_⟩, h.level, ?_⟩
  · refine ((sits_iff D.s).mp (sits_near H.view.position hi.near_leg)).mono ?_
    eprice [D.s.weight_pos]
  · change Price _ (D.s.baseKey (D.reed i) - D.s.baseKey (D.reed i))
    rw [sub_self]
    exact .zero

theorem ink_read (hi : D.Here d i) :
    Price (tiny D.s) (D.ink i - D.read (D.leg i).spin (D.leg i).q (D.leg i).I) :=
  H.view.seen.read _ rfl (H.test_reed hi) (H.pos i)
    hi.near_leg hi.good.q hi.good.I

theorem ink_price (hi : D.Here d i) : Price 0 (D.ink i) :=
  price_carry (read_price H.view.seen.stamp (H.spin i) hi.good)
    ((H.ink_read hi).mono (tiny_pos _).le)

theorem ink_close (hi : D.Here d i) (hj : D.Here e j) (h : D.twin d i e j) :
    Price (D.fee 230.195) (D.ink i - D.ink j) := by
  have gt := tiny_pos D.s
  have c := hj.tall.lip gt (h.reed.mono (by eprice [D.s.weight_pos])) h.reed.snd.fst
  have sp := same_spin (H.spin i) (H.spin j) (c.fst.snd.snd.high gt)
  have g := Printing.read_lip gt H.view.seen.stamp (H.spin i) hi.good hj.good
    c.fst.fst c.snd
  have l := (H.ink_read hi).sub_trans g
  rw [sp] at l
  exact (l.sub_trans (H.ink_read hj).sub_symm).mono (by eprice [D.s.weight_pos])

theorem aimed (hi : D.Here d i) {a q I} (h : Aimed D.a.toBook D.s a q I i) :
    Good q I ∧ Price (D.s.ny 0.1) (D.ink i - D.read a q I) := by
  have hp : 0 < D.s.ny 0.1 := by eprice [D.s.weight_pos]
  have cq : Price (D.s.ny 0.1) ((D.leg i).q - q) := h.charge
  have ci : Price (D.s.ny 0.1) ((D.leg i).I - I) := h.action
  have g : Good q I :=
    ⟨by dprice D.s.weight_pos [hi.good.q, cq], by dprice D.s.weight_pos [hi.good.I, ci]⟩
  have sp : (D.leg i).spin = a := h.spin_eq
  rw [← sp]
  exact ⟨g, Price.sub_trans ((H.ink_read hi).mono (by eprice [D.s.weight_pos]))
    (Printing.read_lip hp H.view.seen.stamp (H.spin i) hi.good g cq ci)⟩

variable [Stencil] [Chime] {x : D.stand N} (hx : D.Open x) {c : Card} {a q I : K}
  (tag : Tagged c D.s a q I D.k x)

include hx tag

/-- DC-style tag reading (known small ink on the target). -/
theorem read_target (h : Price (D.s.ny 0.1) (D.ink x.target)) :
    Good q I ∧ Price (D.s.ny 0.1) (D.read a q I) := by
  obtain ⟨g,r⟩ := H.aimed hx.target tag.aim
  exact ⟨g, price_carry h r.sub_symm⟩

/-- Slow-style tag reading (known small total ink). -/
theorem read_card (h : Price (D.s.ny 0.1) ((D.dummy x.p).dot D.ink)) :
    Counts (D.s.ny 0.1) D.s D.o.p.stamp c a q I := by
  obtain ⟨v, e, hv⟩ := tag.extras
  change (D.dummy x.p).ink = _ at e
  have mem (k) : v k ∈ (D.dummy x.p).support := by
    refine Word.mem_support_iff.mpr ⟨c.signs k, ?_⟩
    rw [e]
    exact Multiset.mem_cons.mpr (.inr (Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩))
  have f := Word.dot_word (D.dummy x.p).ink D.ink
  rw [Word.word_ink, e, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map] at f
  rw [f] at h
  change Price _ (tally c (D.ink x.target) (fun k => D.ink (v k))) at h
  have more (k) := H.aimed (hx.here_dummy (mem k)) (hv k)
  obtain ⟨g,r⟩ := H.aimed hx.target tag.aim
  exact ⟨g, fun k => (more k).1,
    price_carry h (tally_diff r.sub_symm (fun k => (more k).2.sub_symm))⟩

end OK
end Desk

/-! ## Combining with pre-power readout -/

namespace Desk

variable (D : Desk)

def pre (p : D.a.Probe) := Tanner.pre D.a D.k D.u p D.v

def testJ (p : D.a.Probe) :=
  (tScale D.s (D.a.probe p).len)⁻¹ • D.u.jP p

def measurement (p : D.a.Probe) :=
  (tScale D.s (D.a.probe p).len)⁻¹ • signal D.a D.k D.s D.G D.u p D.v

variable [Temper] [Stencil] [Chime]

structure Decoding : Prop extends D.Ready where
  early : EarlyReadout D.s D.G D.a D.k D.r D.u

namespace Decoding

variable {D} (H : D.Decoding) {p : D.a.Probe}
include H

theorem J_price (p) : Price 0 (D.testJ p) := H.early.probe p

theorem J_low (hp : (D.a.tone p).1 = 0) : Low (D.s.ny 1) (D.testJ p) :=
  H.early.low p hp

theorem measurement_eq (hp : (D.a.tone p).1 = 0) :
    D.measurement p = D.testJ p * (D.pre p - D.power p) := by
  have hj : D.u.jP p ≠ 0 := fun g =>
    (H.J_low hp).ne_zero (by rw [testJ, g, smul_zero])
  rw [measurement, signal, ite_eq_left hp, testJ, pre, Tanner.pre, power,
    smul_mul_assoc, sub_sub, mul_sub, mul_div_cancel₀ _ hj]

/-- Upper measurement bound. -/
theorem upper {x : D.stand N} (hx : D.Open x) (hp : (D.a.tone x.p).1 = 0) :
    Price (-feeCost D.s) (D.measurement x.p) := by
  have c : Price (D.s.ny (-2)) (D.pre x.p) :=
    H.early.cheap _ _ hp H.view.eligible H.view.sized
  rw [H.measurement_eq hp]
  dprice D.s.weight_pos [H.J_price x.p, c, H.power_price hx]

end Decoding

/-! ## If the measurements are small -/

structure Hushed (t : Beat) (U : D.a.Probe → Prop) : Prop extends D.Decoding where
  slow : t.1 = 0
  tone {p} : U p → D.a.tone p = t
  quiet {p} : U p → Price (feeCost D.s) (D.measurement p)
  program : Program D.a D.s D.k t U D.o.z

abbrev Ticket (U : D.a.Probe → Prop) (x : D.stand N) :=
  Offered D.k D.s U D.o.z x

namespace Hushed

variable {D} {t : Beat} {U : D.a.Probe → Prop} (H : D.Hushed t U)
  {x : D.stand N}

omit [Temper] in
theorem start (hx : D.Ticket U x) : D.Open x :=
  ⟨hx.1, hx.2.1⟩

include H

theorem slow_ticket (hx : D.Ticket U x) : (D.a.tone x.p).1 = 0 := by
  rw [H.tone hx.2.2, H.slow]

/-- Measurements are small, so pre-power responses and power
corrections agree to high precision on every ticket. -/
theorem accord (hx : D.Ticket U x) :
    Price (D.fee 230.16) (D.pre x.p - D.power x.p) := by
  have s := H.slow_ticket hx
  have l := H.J_low s
  rw [← inv_mul_cancel_left₀ l.ne_zero (D.pre x.p - D.power x.p),
    ← H.measurement_eq s]
  dprice D.s.weight_pos [l, H.quiet hx.2.2]

theorem dc (ht : t = 0) (hx : D.Ticket U x) :
    D.power x.p = (∑ j, D.wage (x.wave j)) / 2 :=
  D.power_dc H.album (start hx) ((H.tone hx.2.2).trans ht)

theorem level (ht : t ≠ 0) (hx : D.Ticket U x) (e : D.tilt x.p = 0) :
    D.power x.p = 0 := by
  have c : D.a.tone x.p ≠ 0 := by rwa [H.tone hx.2.2]
  rw [D.power_slow _ c, e, zero_div, zero_smul]

/-! ## Latin cancellation -/

omit H [Temper] [Stencil] [Chime] [Request] [Design] [Forecast] in
private theorem alt_sum {I : Type} [Fintype I] {p : ℝ}
    (f : Line → I → KC) (e : Equiv.Perm (Fin 5 × I))
    (h : ∀ x, Price p (f (false, x.1) x.2 - f (true, (e x).1) (e x).2)) :
    Price p (alternating (fun l => ∑ i, f l i)) := by
  let g (b : Bool) (x : Fin 5 × I) := f (b, x.1) x.2
  have a (b) : ∑ j, ∑ i, f (b, j) i = ∑ x, g b x :=
    (Fintype.sum_prod_type (g b)).symm
  rw [alternating, a, a, ← Equiv.sum_comp e (g true), ← Finset.sum_sub_distrib]
  exact .sum fun x _ => h x

theorem cancel {u : Line → D.stand N}
    (m : Match D.a D.s D.k u) (hu : ∀ l, D.Ticket U (u l)) :
    Price (D.fee 230.16) (alternating fun l => D.power (u l).p) := by
  by_cases ht : t = 0
  · obtain ⟨e, pair⟩ := m.power
    have a : Price (D.fee 230.193)
        (alternating fun l => ∑ i, D.wage ((u l).wave i)) :=
      alt_sum _ e fun x => H.wage_close
        ((start (hu (false, x.1))).here _) ((start (hu (true, (e x).1))).here _)
        (pair x).1 (pair x).2
    have pow (l) : D.power (u l).p = (2 : KC)⁻¹ * ∑ i, D.wage ((u l).wave i) := by
      rw [H.dc ht (hu l), div_eq_mul_inv, mul_comm]
    simp only [pow]
    rw [alternating_mul]
    dprice D.s.weight_pos [a]
  · simp only [fun l => H.level ht (hu l) (m.level l), alternating_const]
    exact .zero

theorem detected : D.Detected := by
  apply H.early.decode H.view
  refine H.program.campaign.mono ?_
  rintro N g ⟨u, m, hu⟩
  refine ⟨u, m H.slow, fun l => ⟨⟨(hu l).1.1, (hu l).1.2.1, H.slow_ticket (hu l).1⟩,
    (hu l).2⟩, ?_⟩
  have a := price_alternating fun l => H.accord (hu l).1
  rw [alternating_sub] at a
  exact price_carry (H.cancel (m H.slow) fun l => (hu l).1) a

/-- Now we know pre-power responses to high precision in
terms of χ. So we know the power corrections as well. -/
theorem predict (hx : D.Ticket U x) :
    Price (D.fee 230.132) (D.power x.p - (1 - ((5+N : ℕ) : KC) / 2) * D.o.p.χ) := by
  rw [← hx.1.cast.len]
  exact Price.sub_trans ((H.accord hx).sub_symm.mono (by eprice [D.s.weight_pos]))
    (H.early.scale H.view H.detected hx.1 hx.2.1 (H.slow_ticket hx))

/-! ## DC tag test

Modulo a high price, twice a DC power is

* −length × χ plus a sum of bills;
* also (2 − length) × χ by the prediction above.

Thus every such sum of bills must be 2χ. Compare experiments
that rescale all powers: the bills rescale too. We conclude χ
is small. Compare experiments that rescale one power: we
conclude that one bill is small. -/

variable (D) in
def due (x : D.stand N) := ∑ j, D.bill (x.wave j)

theorem dc_due (ht : t = 0) (hx : D.Ticket U x) :
    Price (D.fee 230.132) (due D x - 2 * D.o.p.χ) := by
  have k : Price (D.fee 230.138) (∑ j, (D.κ (x.wave j) + D.o.p.χ)) :=
    .sum fun j _ => H.kappa_scale ((start hx).here j) H.detected
  have card : Fintype.card (Quire N) = 5 + N := by simp [Quire]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul] at k
  have id : due D x - 2 * D.o.p.χ =
      2 * (D.power x.p - (1 - ((5+N : ℕ) : KC) / 2) * D.o.p.χ) -
        ((∑ j, D.κ (x.wave j)) + ((5+N : ℕ) : KC) * D.o.p.χ) := by
    rw [H.dc ht hx]
    simp only [due, wage, Finset.sum_add_distrib]
    ring
  rw [id]
  dprice D.s.weight_pos [H.predict hx, k]

variable {y z : D.stand N}

theorem dc_scale (ht : t = 0) (hx : D.Ticket U x) (hy : D.Ticket U y)
    (v : Versions D.a D.s x y z) : Price (D.fee 230.132) D.o.p.χ := by
  have g : Price (D.fee 230.193) (due D x - 4 * due D y) := by
    rw [due, due, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Price.sum
    intro j _
    have a := H.bill_close ((start hx).here j) ((start hy).here j)
      (v.twin_v j) (by norm_num) (v.power_v j)
    rwa [Algebra.smul_def, map_ofNat] at a
  rw [show D.o.p.χ = ((due D x - 2 * D.o.p.χ) -
    4 * (due D y - 2 * D.o.p.χ) - (due D x - 4 * due D y)) / 6 by ring]
  dprice D.s.weight_pos [g, H.dc_due ht hx, H.dc_due ht hy]

theorem dc_hook (ht : t = 0) (hx : D.Ticket U x) (hz : D.Ticket U z)
    (v : Versions D.a D.s x y z) :
    Price (D.fee 230.132) (D.bill (z.wave z.hook)) := by
  let b := D.bill (z.wave z.hook)
  have leg (j) : Price (D.fee 230.193)
      (D.bill (x.wave j) - D.bill (z.wave j) - (if j = z.hook then 3 * b else 0)) := by
    have a := H.bill_close ((start hx).here j) ((start hz).here j)
      (v.twin_w j) (by split <;> norm_num) (v.power_w j)
    split
    next h =>
      rw [ite_eq_left h, Algebra.smul_def, map_ofNat] at a
      subst j
      rw [sub_sub, show b + 3 * b = 4 * b by ring]
      exact a
    next h =>
      rw [ite_eq_right h, one_smul] at a
      rw [sub_zero]
      exact a
  have g : Price (D.fee 230.193) (due D x - due D z - 3 * b) := by
    have h := Price.sum fun j (_ : j ∈ Finset.univ) => leg j
    rwa [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at h
  change Price _ b
  rw [show b = ((due D x - 2 * D.o.p.χ) -
    (due D z - 2 * D.o.p.χ) - (due D x - due D z - 3 * b)) / 3 by ring]
  dprice D.s.weight_pos [g, H.dc_due ht hx, H.dc_due ht hz]

variable {a q I : K} {c : Card}

theorem dc_tag (ht : t = 0) (w : TagTrial D.a D.s D.k U D.o.z c a q I) :
    Price (D.fee 230.132) D.o.p.χ ∧
    Good q I ∧ Price (D.s.ny 0.1) (D.read a q I) := by
  obtain ⟨N, x, y, z, hx, hy, hz, v, tag⟩ := w
  refine ⟨H.dc_scale ht hx hy v, H.read_target (start hz) tag ?_⟩
  have m := H.mass_bounds ((start hz).here z.hook)
  have g := H.share_bounds ((start hz).here z.hook)
  have id : D.ink z.target =
      D.mass (z.wave z.hook) • D.share (z.wave z.hook) • D.bill (z.wave z.hook) := by
    rw [bill, smul_inv_smul₀ g.2.ne_zero, toll, smul_inv_smul₀ m.2.ne_zero]
    rfl
  rw [id]
  dprice D.s.weight_pos [H.dc_hook ht hx hz v, m, g]

theorem dc_end (ht : t = 0) (ha : SpinOK a) :
    Price (D.fee 230.132) D.o.p.χ ∧
    Pale (D.s.ny 0.1) D.o.p.stamp a := by
  obtain ⟨_, _, _, _, hu, hv, tests⟩ := H.program.tags a H.slow ha
  exact ⟨(H.dc_tag ht (tests 0 0)).1,
    pale_grid (by eprice [D.s.weight_pos]) H.view.seen.stamp ha hu hv
      (fun i j => (H.dc_tag ht (tests i j)).2)⟩

/-! ## Slow tag test

We have some level experiments; these see χ with coefficient
1 − length/2. Then we can use experiments with nonzero tilt
to read a combination of the inks.
-/

omit H [Temper] [Stencil] [Chime] [Request] [Design] [Forecast] in
private theorem coefficient (N : ℕ) :
    ExactPrice 0 (1 - ((5+N : ℕ) : KC) / 2) := by
  rw [show 1 - ((5+N : ℕ) : KC) / 2 =
    (((2:ℤ) - (5+N : ℕ) : ℤ) : KC) / 2 by push_cast; ring]
  dprice [int_exactC (n := (2:ℤ) - (5+N : ℕ)) (by omega)]

variable [StencilLaw] [ChimeLaw]

theorem slow_scale (ht : t ≠ 0) :
    Price (D.fee 230.132) D.o.p.χ := by
  obtain ⟨N, g, ⟨u, m, hu⟩, _⟩ := H.program.campaign.exists_pair H.stage
  have hx := (hu (false, 0)).1
  have p := H.predict hx
  rw [H.level ht hx ((m H.slow).level _), zero_sub] at p
  apply cancel_mulC (coefficient N)
  simpa only [neg_neg] using p.neg

theorem kappa_small (ht : t ≠ 0) {i d} (hi : D.Here d i) :
    Price (D.fee 230.132) (D.κ i) := by
  dprice D.s.weight_pos [H.kappa_scale hi H.detected, H.slow_scale ht]

theorem flow_close (ht : t ≠ 0) {i d} (hi : D.Here d i) :
    Price (D.s.ny 0.1) (D.ink i - D.flow i) := by
  rw [flow, sub_add_cancel_left]
  dprice D.s.weight_pos [H.mass_bounds hi, H.share_bounds (H.bond_here hi), H.kappa_small ht hi]

theorem flow_sum (ht : t ≠ 0) (hx : D.Ticket U x)
    (tilted : Low (D.s.ny 50) (D.tilt x.p)) :
    Price (D.s.ny 0.1) ((D.dummy x.p).dot D.flow) := by
  have p : Price (D.fee 230.132) (D.power x.p) := by
    dprice D.s.weight_pos [H.slow_scale ht, coefficient N, H.predict hx]
  have l := H.link_bounds (start hx)
  have g : D.tilt x.p / (2 * D.link x.p) ≠ 0 :=
    div_ne_zero tilted.ne_zero (mul_ne_zero two_ne_zero l.2.ne_zero)
  rw [← inv_smul_smul₀ g ((D.dummy x.p).dot D.flow),
    ← D.power_slow _ (by rwa [H.tone hx.2.2])]
  dprice D.s.weight_pos [p, tilted, l]

theorem slow_tag (ht : t ≠ 0) (w : TagTrial D.a D.s D.k U D.o.z c a q I) :
    Counts (D.s.ny 0.1) D.s D.o.p.stamp c a q I := by
  obtain ⟨_, _, _, z, _, _, hz, v, tag⟩ := w
  apply H.read_card (start hz) tag
  apply price_carry (H.flow_sum ht hz v.tilted)
  rw [← Word.dot_sub]
  exact dot_price fun _ hi => H.flow_close ht ((start hz).here_dummy hi)

theorem conclude (ha : SpinOK a) :
    Price (D.fee 230.132) D.o.p.χ ∧
    Pale (D.s.ny 0.1) D.o.p.stamp a := by
  by_cases ht : t = 0
  · exact H.dc_end ht ha
  · obtain ⟨_, _, _, hc, hu, hv, tests⟩ := H.program.tags a H.slow ha
    exact ⟨H.slow_scale ht,
      pale_card (by eprice [D.s.weight_pos]) H.view.seen.stamp ha hc hu hv
        (fun i j => H.slow_tag ht (tests i j))⟩

/-- If all measurements of the program are tiny then
the viewed test has faint portrait. -/
theorem faint : D.o.p.Faint D.s := by
  refine ⟨Price.mono H.detected ?_, (H.conclude (.inl rfl)).1.mono ?_,
    fun _ _ _ ha hq hi => ((H.conclude ha).2 _ _ hq hi).mono ?_⟩
  all_goals eprice [D.s.weight_pos]

end Hushed
end Desk

/-! ## Recognition from leg estimates -/

variable [Stencil] [StencilLaw] [Chime] [ChimeLaw] [Temper] [TemperLaw] [Readout]

theorem tanner
    (ready : ∀ D : Desk, D.OK → D.Ready)
    {s : Stage} {G : Rest} {t : ℝ}
    {a : Album} {k : a.Net} {r : Roster a.Probe} {u : Input a.toBook}
    (hs : s.Valid) (hg : Calm s G) (ht : Bond.TrueScale s t)
    (ha : a.Valid s) (pairs : a.Pairs s t)
    (layout : TannerLayout a s k r) (render : u.Renders s G) :
    TannerRecognition s G a k r u := by
  have e := Readout.tanner hs hg ha layout render
  let D (v o) : Desk := ⟨s, G, t, a, k, r, u, v, o⟩
  have h {v o} (ho : Viewed s G 0 v o) : (D v o).Decoding :=
    ⟨ready _ ⟨hs, hg, ht, ha, pairs, render, ho⟩, e⟩
  refine ⟨e.lock, fun p => (e.probe p).mono (by eprice [s.weight_pos]), e.tested, ?_, ?_⟩
  · intro p v el size
    by_cases hp : (a.tone p).1 = 0
    · rw [(ear_zero_iff _).mpr hp] at el size
      obtain ⟨N, x, rfl, hx⟩ := layout.booths p
      obtain ⟨o, ho, near⟩ := Viewed.seat hs hg el size hx.sits
      exact (h ho).upper (x := x) ⟨hx, near⟩ hp
    · exact e.fast_upper p v hp el size
  · intro l tone v need el size i
    by_cases slow : tone.1 = 0
    · rw [(ear_zero_iff _).mpr slow] at el size
      obtain ⟨z, roomy, prog⟩ := layout.program l tone need i
      obtain ⟨j, o, ho, eq, bold⟩ := Viewed.bold hs hg el size roomy
      have test := prog j
      rw [← eq] at test
      by_contra miss
      have hushed : (D v o).Hushed tone (accept r l tone i) := by
        refine ⟨h ho, slow, fun a => a.2.1, fun {p} ac => ?_, test⟩
        have nl : ¬Low (feeCost s) ((D v o).measurement p) :=
          fun low => miss ⟨p, ac.1, ac.2.1, ac.2.2, low⟩
        exact High.price (by_contra nl)
      exact bold hushed.faint
    · obtain ⟨p, ⟨b,c,d⟩, low⟩ := e.fast_lower l tone v need slow el size i
      exact ⟨p,b,c,d,low⟩

end

/-!
## Power charges on twin bonds

In ADS jfabric, on the two legs of a power bill we use the
bond measurements. Here we justify the legwise controls
used in decoding from the Tanner measurements:

* Use the swap estimate to predict mass, and prove closeness
  on twins using the bond parameter conditions (including on
  the pole gap itself).
* Use local modeling of the bond response to control κ,
  including on twins, and see how it reduces to scaling.

This completes the recognition argument.
-/

open ZoomCalc Tanner Soft

variable [Zoom]

private theorem sign_carry {x y : K} {p : ℝ}
    (h : Low p x) (g : High p (x-y)) : 0 < x ↔ 0 < y := by
  have b := abs_lt.mp (g.abs_lt h)
  rcases le_total 0 x with e | e
  · rw [abs_of_nonneg e] at b
    exact iff_of_true (lt_of_le_of_ne e h.ne_zero.symm) (by linarith only [b])
  · rw [abs_of_nonpos e] at b
    exact iff_of_false (not_lt.mpr e) (by linarith only [b])

variable [Request] [Design] [Forecast]

private theorem low_delta {s : Stage} {t E} {z : Bond} (h : z.Valid s t E) :
    Low 0 z.δ := by
  have n : z.δ ≠ 0 := (sub_pos.mpr h.lt).ne'
  dprice [n, h.low.price]

namespace Desk

variable (D : Desk)

/-- The Tanner port pole price. -/
abbrev E := D.s.fy D.s.e

theorem pole_eq : D.s.pole .tanPort = D.E := by
  simp [Params.pole, E]

theorem range : Bond.Range D.s D.E := by
  rw [← D.pole_eq]
  exact range_pole ..

/-- The ordered bond in global and local charts. -/
def bond (i : D.a.Wave) := D.a.coupon D.s i

def localBond (d : K) (i : D.a.Wave) : Bond := (D.bond i).there d

variable {D} {d d' : K} {i i' : D.a.Wave}

theorem Here.here (hi : D.Here d i) : (D.localBond d i).Here := by
  unfold localBond bond Book.coupon
  rcases D.a.pair_cases D.s i with a | a <;> rw [a]
  · exact .inl hi.tall.asLeg_price.fst.snd.fst
  · exact .inr hi.tall.asLeg_price.fst.snd.fst

namespace OK

variable [Temper] (H : D.OK)
include H

theorem bond_valid (hi : D.Here d i) : (D.bond i).Valid D.s D.t D.E := by
  have a := H.pairs i
  rw [hi.weight, D.pole_eq] at a
  exact a

theorem local_valid (hi : D.Here d i) : (D.localBond d i).Valid D.s D.t D.E :=
  (H.bond_valid hi).there d

theorem low_diff (i) :
    Low 0 ((D.reed (D.a.bond i)).q - (D.reed i).q) := by
  have h := low_delta (H.pairs i)
  rw [Book.coupon] at h
  rcases D.a.pair_cases D.s i with a | a <;> rw [a] at h
  · exact h
  · rw [← neg_sub, low_neg_iff]
    exact h

/-- Local bonds are close across twins; in particular,
sorting by charge works consistently. -/
theorem local_tiny (h : D.twin d i d' i') :
    Price (tiny D.s) (D.localBond d i - D.localBond d' i') := by
  have ord : ((D.reed i).q < (D.reed (D.a.bond i)).q) ↔
      ((D.reed i').q < (D.reed (D.a.bond i')).q) := by
    rw [← sub_pos, ← sub_pos (b := (D.reed i').q)]
    apply sign_carry (H.low_diff i)
    rw [sub_sub_sub_comm]
    exact (h.mate.fst.snd.sub h.reed.fst.snd).high (tiny_pos _)
  simp only [reed] at ord
  simp only [localBond, bond, Book.coupon, Book.pair, ord]
  split
  · exact ⟨h.reed, h.mate⟩
  · exact ⟨h.mate, h.reed⟩

theorem gap_close (hi : D.Here d i) (hi' : D.Here d' i') (h : D.twin d i d' i') :
    Price (tiny D.s + D.E)
      ((D.localBond d i).Gap D.s - (D.localBond d' i').Gap D.s) := by
  rw [add_comm, localBond, localBond, (H.bond_valid hi).Gap, (H.bond_valid hi').Gap,
    ← D.pole_eq]
  exact h.gap

theorem local_close (h : D.twin d i d' i') :
    Price (feeInput D.s) (D.localBond d i - D.localBond d' i') :=
  (H.local_tiny h).mono (by eprice [D.s.weight_pos])

/-! ## Mass -/

section mass

variable [BondTheory]

theorem swap (i) : D.a.SwapReady D.s D.G D.u.n i :=
  H.pairs.active H.stage H.scale H.calm.timber H.renders.fresh H.renders.reed i

theorem mass_bounds (hi : D.Here d i) :
    Price (-D.fee 230.115) (D.mass i) ∧ Low (D.fee 230.115) (D.mass i) := by
  have p := (H.swap i).price
  have l := (H.swap i).low
  rw [hi.weight, D.pole_eq] at p l
  rw [mass, m, μ, D.pole_eq]
  dprice D.s.weight_pos [p,l]

theorem m_approx (hi : D.Here d i) :
    Price (D.fee 230.195 - D.E) (D.m i - (D.localBond d i).m₀ D.s) := by
  rw [localBond, (H.bond_valid hi).m₀]
  exact (H.swap i).approx.mono (by eprice [D.s.weight_pos])

theorem mass_close [BondResponseTheory]
    (hi : D.Here d i) (hi' : D.Here d' i') (h : D.twin d i d' i') :
    Price (D.fee 230.195) (D.mass i - D.mass i') := by
  have a := BondResponseTheory.twin H.stage H.scale D.range
    (H.local_valid hi) (H.local_valid hi') hi.here hi'.here (H.local_close h)
    ((H.gap_close hi hi' h).mono (by eprice [D.s.weight_pos]))
  have b : Price (D.fee 230.195 - D.E) (D.m i - D.m i') :=
    (H.m_approx hi).sub_trans (a.sub_trans (H.m_approx hi').sub_symm)
  rw [mass, mass, ← mul_sub, μ, D.pole_eq]
  dprice D.s.weight_pos [b]

end mass

/-! ## Swap response -/

variable {γ γ' : Bond → KC}
  (F : Bond.Tariff D.s D.t D.E D.o.p.L γ γ')
include F

/-- Prediction using the local pose. The local fee function
is common to all legs. -/
theorem prediction (hi : D.Here d i) :
    Price (D.fee 230.195)
      (D.κ i - (-D.o.p.χ + D.o.p.A * γ (D.localBond d i))) := by
  obtain ⟨χ,L,Z,p,c,b⟩ := H.view.seen.close d hi.near
  have place : Place D.s d :=
    ((sits_iff D.s).mp (sits_near H.view.position hi.near)).mono (by eprice [D.s.weight_pos])
  have r := F.rates H.calm.timber place H.view.lawn p.toPose b (H.bond_valid hi) hi.here
  have a : Price (D.fee 230.195)
      (D.κ i - (-χ + D.o.p.A * γ (D.localBond d i))) := by
    rw [κ, Book.kappa, Book.hand]
    exact r.swap (Prod.ext (H.renders.reed _) (H.renders.reed _))
      (H.renders.fresh _) (H.renders.fresh _)
  apply a.sub_trans
  rw [add_sub_add_right_eq_sub, neg_sub_neg]
  exact c.sub_symm.mono (by eprice [D.s.weight_pos])

theorem kappa_price (hi : D.Here d i) :
    Price (-D.fee 230.12) (D.κ i) := by
  dprice D.s.weight_pos [H.prediction F hi, H.view.scale, H.view.size.price,
    F.swap.price (H.local_valid hi) hi.here]

theorem kappa_scale (hi : D.Here d i) (h : D.Detected) :
    Price (D.fee 230.138) (D.κ i + D.o.p.χ) := by
  have p := H.prediction F hi
  rw [← sub_sub, sub_neg_eq_add] at p
  dprice D.s.weight_pos [h,p, F.swap.price (H.local_valid hi) hi.here]

theorem kappa_close (hi : D.Here d i) (hi' : D.Here d' i') (h : D.twin d i d' i') :
    Price (D.fee 230.195) (D.κ i - D.κ i') := by
  apply (H.prediction F hi).sub_trans
  apply Price.sub_trans _ (H.prediction F hi').sub_symm
  rw [add_sub_add_left_eq_sub, ← mul_sub]
  dprice D.s.weight_pos [H.view.size.price,
    F.swap.stable (H.local_valid hi) (H.local_valid hi') hi.here hi'.here (H.local_close h)]

omit F in
theorem ready [BondTheory] [BondResponseTheory] : D.Ready := by
  obtain ⟨_,_,f⟩ := BondResponseTheory.tariff H.stage H.scale D.range H.view.bud
  exact ⟨H, H.ink_price, H.mass_bounds, H.kappa_price f, H.kappa_scale f, H.ink_close,
    H.mass_close, H.kappa_close f⟩

end OK
end Desk

omit [Zoom] in
public theorem makeRecognizer
    [Stencil] [StencilLaw] [Chime] [ChimeLaw] [Temper] [TemperLaw] [Readout]
    [BondTheory] [BondResponseTheory] : Recognizer where
  reserve := Readout.reserve
  tanner := tanner fun _ H => H.ready

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.Power.makeRecognizer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Power
