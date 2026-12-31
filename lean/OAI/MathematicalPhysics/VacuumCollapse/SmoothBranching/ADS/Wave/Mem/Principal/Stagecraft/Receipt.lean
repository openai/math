module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Dress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Paying for the nonlinear chamber response

For a fixed run (meter width, lock, rest), we use a wallet
charging essentially the sup norm with different weights on
different slots, and additional weights on helicity differences
and longitude slopes. The input and output wallets have similar
form despite this asymmetry. The scales here will be used in
larger balls than in the final perturbation estimates.

* Receipt calculus; analytic interpolation for quadratic estimates
  modulo a few inputs (`License`).
* Master spotwise bounds on nonlinear expressions: see `Stage`
  for the framework and `Mic` for targeting a specific output.
* Arcs, shifts and helicities: specialize stage estimates to obtain
  arc analyticity, wallet bounds and symmetry preservation. Key
  results include `Entry.voucher`, `Entry.reply_pool`, `Trip.arc`.

Reflecting proof (ADS §hcell).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Use a common theory context throughout the implementation.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow
open ZoomCalc Ultra Pack Hart Classical
open scoped ComplexConjugate FastAdd

variable
  [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
  [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [ModeTheory] [LinChangeTheory] [FourierTheory] [RibbonTheory]
variable {T : Troupe}

section

structure Run (T : Troupe) extends Dress where
  lock : Bool
  rest : Bool
  mode : Camp.Mode T M q lock rest

namespace Run
variable (d : Run T)

/-- Additional valuation on harmonic slots. -/
abbrev gain := 2 * d.M.r - d.M.D

/-- Valuation on the output, relative to the input sized at unit scale. -/
abbrev due := -24 * d.u

/-- The satellite can source your equation. -/
def Open := d.lock = false ∧ d.q = auxTop

abbrev pool (s : Seat) := s.Pool d.M d.q d.rest

/-- Equation in the leading chamber model. -/
abbrev reply (p : Camp T) := p.opera d.lock

theorem gain_nonneg : 0 ≤ d.gain := by price [d.good.ledger]

end Run

/-- Assumptions at a single input. Sufficient for analyticity.
No derivative or helicity-gain hypotheses here. -/
structure Entry (d : Run T) (p : Camp T) (s : Seat) (lam : K) (z : Vars) : Prop where
  accord : p.Accord s d.M
  price_lam : Price 0 lam
  open_of : lam ≠ 0 → d.Open
  pool : d.pool s z
  light : d.M.Light d.M.H z
  harm : Price (d.M.H + d.gain) z.harm

/-- Allowances for helicity (gain) and Lipschitz (loss). -/
structure Bonus where
  spin : ℝ
  lip : ℝ
  spin_ok : 0 ≤ spin
  lip_ok : 0 ≤ lip

structure Tariff extends Bonus where
  mass : ℝ
  detune : ℝ

private theorem price_close_shift {A : Type} [Prices A] {x : A} {t a : ℝ}
    (h : ∀ r < t, Price (r + a) x) : Price (t + a) x :=
  Price.close fun u hu => sub_add_cancel u a ▸ h _ (sub_lt_iff_lt_add.mpr hu)

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Slope bounds via finite differences, equivalent to speed
on an analytic slot. -/
def SlowSlope (t : ℝ) (f : K → A) : Prop :=
  ∀ a ψ, Price t (a⁻¹ • (f (ψ + a) - f ψ))

theorem slope_money {f : K → A} {t} :
    SlowSlope t f ↔ ∀ ψ a, Cart.size (f (ψ + a) - f ψ) ≲ₖ[thin] mon t * a := by
  simp only [SlowSlope, price_money, Cart.size_smul]
  constructor
  · intro h ψ a
    by_cases z : a = 0
    · rw [z, add_zero, sub_self, Cart.size_zero]; exact .zero
    kgrow [h a ψ, z]
  · intro h a ψ; kgrow [h ψ a]

theorem slope_iff {r t} {f : K → A} (h : Ribbon r f) :
    SlowSlope t f ↔ Speed t f := slope_money.trans (speed_iff h).symm

/-- Receipt on a paired slot. -/
structure Pay (b : Bonus) (t : ℝ) (f : Fin 2 → K → A) : Prop where
  price : Price t f
  spin : Price (t + b.spin) (f 1 - f 0)
  slow (j) : SlowSlope (t - b.lip) (f j)

namespace Pay
open scoped RealArith
variable {b : Bonus} {t r : ℝ} {f g : Fin 2 → K → A}

theorem zero : Pay b t (0 : Fin 2 → K → A) where
  price := .zero
  spin := by rw [Pi.zero_apply, Pi.zero_apply, sub_self]; exact .zero
  slow _ _ _ := by simp

theorem mono (h : Pay b t f) (le : r ≤ t) : Pay b r f where
  price := h.price.mono le
  spin := h.spin.mono (add_le_add_left le _)
  slow j a ψ := (h.slow j a ψ).mono (sub_le_sub le le_rfl)

theorem add (h : Pay b t f) (k : Pay b t g) : Pay b t (f + g) where
  price := h.price.add k.price
  spin := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact h.spin.add k.spin
  slow j a ψ := by
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, smul_add]
    exact (h.slow j a ψ).add (k.slow j a ψ)

theorem smul (h : Pay b t f) {c : K} (p : Price r c) : Pay b (r + t) (c • f) where
  price := p.smul h.price
  spin := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, add_assoc]
    exact p.smul h.spin
  slow j a ψ := by
    simp only [Pi.smul_apply]
    rw [← smul_sub, smul_comm, add_sub_assoc]
    exact p.smul (h.slow j a ψ)

theorem close (h : ∀ r < t, Pay b r f) : Pay b t f where
  price := .close fun _ hr => (h _ hr).price
  spin := price_close_shift fun _ hr => (h _ hr).spin
  slow j a ψ := by
    rw [sub_eq_add_neg]
    exact price_close_shift fun _ hr =>
      sub_eq_add_neg _ b.lip ▸ (h _ hr).slow j a ψ

theorem close_shift {c} (h : ∀ r < t, Pay b (r + c) f) : Pay b (t + c) f :=
  close fun u hu => sub_add_cancel u c ▸ h _ (sub_lt_iff_lt_add.mpr hu)

private theorem near {E : Type} [AddCommGroup E] [Prices E] [PriceGroup E] {x : E}
    (h : ∃ y, Price t y ∧ Price t (x - y)) : Price t x :=
  let ⟨y, p, q⟩ := h
  sub_add_cancel x y ▸ q.add p

theorem approx (h : ∀ r, ∃ g, Pay b t g ∧ Price r (f - g)) : Pay b t f where
  price := near (let ⟨_, p, q⟩ := h t; ⟨_, p.price, q⟩)
  spin := by
    obtain ⟨_, p, q⟩ := h (t + b.spin)
    refine near ⟨_, p.spin, ?_⟩
    rw [sub_sub_sub_comm]
    exact (q 1).sub (q 0)
  slow j a ψ := by
    obtain ⟨r, l⟩ := exists_price a⁻¹
    obtain ⟨_, p, q⟩ := h (t - b.lip - r)
    refine near ⟨_, p.slow j a ψ, ?_⟩
    rw [← smul_sub, sub_sub_sub_comm, ← add_sub_cancel r (t - b.lip)]
    exact l.smul ((q j (ψ + a)).sub (q j ψ))

theorem of_ribbon {p u} (rb : ∀ j, Ribbon p (f j))
    (h : Price r f) (pu : p ≤ u) (le : t ≤ r - max b.spin u) :
    Pay b t f where
  price := h.mono (by rarith [b.spin_ok, le, le_max_left b.spin u])
  spin := ((h 1).sub (h 0)).mono (by rarith [le, le_max_left b.spin u])
  slow j := (slope_iff (rb j)).mpr (((rb j).speed (h j)).mono
    (by rarith [b.lip_ok, le, pu, le_max_right b.spin u]))

end Pay
end

structure Receipt (d : Run T) (s : Seat) (k : Tariff) (t : ℝ) (z : Vars) : Prop where
  pool : d.pool s z
  price : Price t z
  nu : Price (t + k.detune) z.nu
  harm : Price (t + d.gain) z.harm
  m (i) : Pay k.toBonus (t + k.mass) (z.m i)
  f (i) : Pay k.toBonus (t + k.mass) (z.f i)
  u (i y) : Pay k.toBonus t (fun j ψ => z.u i j ψ y)

variable {d : Run T} {p : Camp T} {s : Seat} {z : Vars} {lam : K}
variable {k : Tariff} {t r : ℝ}

namespace Receipt

theorem zero : Receipt d s k t 0 where
  pool := ⟨.zero, fun _ => .zero⟩
  price := .zero
  nu := Price.zero
  harm := Price.zero
  m _ := Pay.zero
  f _ := Pay.zero
  u _ _ := Pay.zero

theorem mono (h : Receipt d s k t z) (le : r ≤ t) : Receipt d s k r z where
  pool := h.pool
  price := h.price.mono le
  nu := h.nu.mono (add_le_add_left le _)
  harm := h.harm.mono (add_le_add_left le _)
  m i := (h.m i).mono (add_le_add_left le _)
  f i := (h.f i).mono (add_le_add_left le _)
  u i y := (h.u i y).mono le

theorem add {z'} (h : Receipt d s k t z) (g : Receipt d s k t z') :
    Receipt d s k t (z + z') where
  pool := ⟨h.pool.1.add g.pool.1, fun e => (h.pool.2 e).add (g.pool.2 e)⟩
  price := h.price.add g.price
  nu := h.nu.add g.nu
  harm := h.harm.add g.harm
  m i := (h.m i).add (g.m i)
  f i := (h.f i).add (g.f i)
  u i y := (h.u i y).add (g.u i y)

theorem smul {a : K} (h : Receipt d s k t z) (pa : Price r a) :
    Receipt d s k (r + t) (a • z) where
  pool := ⟨h.pool.1.smul a, fun e => (h.pool.2 e).smul a⟩
  price := pa.smul h.price
  nu := by rw [add_assoc]; exact pa.smul h.nu
  harm := by rw [add_assoc]; exact pa.smul h.harm
  m i := by rw [add_assoc]; exact (h.m i).smul pa
  f i := by rw [add_assoc]; exact (h.f i).smul pa
  u i y := (h.u i y).smul pa

theorem close (h : ∀ r < t, Receipt d s k r z) : Receipt d s k t z where
  pool := (h (t - 1) (sub_one_lt _)).pool
  price := .close fun _ hr => (h _ hr).price
  nu := price_close_shift fun _ hr => (h _ hr).nu
  harm := price_close_shift fun _ hr => (h _ hr).harm
  m i := .close_shift fun _ hr => (h _ hr).m i
  f i := .close_shift fun _ hr => (h _ hr).f i
  u i y := .close fun _ hr => (h _ hr).u i y

theorem approx (h : ∀ r, ∃ y, Receipt d s k t y ∧ Price r (z - y)) :
    Receipt d s k t z := by
  choose y a b using h
  exact {
    pool := ⟨.of_near fun r => ⟨_, (a r).pool.1, (b r).sub_symm⟩,
      fun e => .of_approx fun r => ⟨_, (a r).pool.2 e, b r⟩⟩
    price := Pay.near ⟨_, (a t).price, b t⟩
    nu := Pay.near ⟨_, (a _).nu, (b _).2.2.2.1⟩
    harm := Pay.near ⟨_, (a _).harm, (b _).2.2.2.2.2.2⟩
    m := fun i => .approx fun r => ⟨_, (a r).m i, (b r).1 i⟩
    f := fun i => .approx fun r => ⟨_, (a r).f i, (b r).2.1 i⟩
    u := fun i x => .approx fun r => ⟨_, (a r).u i x, fun j ψ => (b r).2.2.1 i j ψ x⟩ }

end Receipt

namespace Run
variable (d)

def wallet (s : Seat) (k : Tariff) : Wallet Vars where
  val := Receipt d s k
  law := {
    zero := .zero
    mono := Receipt.mono
    add := Receipt.add
    smul p h := h.smul p
    close := Receipt.close
    bound := Receipt.price
    limit f h := .approx fun r =>
      let ⟨_, a, b⟩ := (h.and (f r)).exists
      ⟨_, a, b.sub_symm⟩ }

theorem finite (hz : d.pool s z) : (d.wallet s k).Has z := by
  obtain ⟨r, h⟩ := hz.1.toShape.price_finite
  let t := min r (min (r - k.detune) (min (r - d.gain)
    (min (r - max k.spin (d.span true)) (r - max k.spin (d.span true) - k.mass))))
  have e : t ≤ r ∧ t ≤ r - k.detune ∧ t ≤ r - d.gain ∧
      t ≤ r - max k.spin (d.span true) ∧ t ≤ r - max k.spin (d.span true) - k.mass :=
    by simp only [← le_min_iff]; exact le_refl _
  have b (i) : (d.venue s).pc i ≤ d.span true := (d.pc s i).le.trans (d.span_true _)
  exact ⟨t, show Receipt d s k t z from {
    pool := hz
    price := h.mono e.1
    nu := h.2.2.2.1.mono (le_sub_iff_add_le.mp e.2.1)
    harm := h.2.2.2.2.2.2.mono (le_sub_iff_add_le.mp e.2.2.1)
    m := fun i => .of_ribbon (hz.1.m i).ribbon (h.1 i) (b i) (le_sub_iff_add_le.mp e.2.2.2.2)
    f := fun i => .of_ribbon (hz.1.f i).ribbon (h.2.1 i) (b i) (le_sub_iff_add_le.mp e.2.2.2.2)
    u := fun i y => .of_ribbon (fun j => web_ribbon ((hz.1.u i).web j) y)
      (fun j ψ => h.2.2.1 i j ψ y) (b i) e.2.2.2.1 }⟩

/-- Input gains on m and f, output gain on ν. -/
def ticket (b : Bonus) : Tariff := ⟨b, d.M.k, 0⟩
def voucher (b : Bonus) : Tariff := ⟨b, 0, d.M.k⟩

abbrev Ticket s b := Receipt d s (d.ticket b) d.M.H
abbrev Voucher s b := Receipt d s (d.voucher b)

/-- Spin and speed excesses for quadratic estimates. -/
def usual : Bonus where
  spin := d.M.r - d.M.D
  lip := d.M.D - d.M.L
  spin_ok := by price [d.good.ledger]
  lip_ok := by price [d.good.ledger]

/-- Spin and speed excesses for activation. -/
def matinee : Bonus where
  spin := d.M.r
  lip := 0
  spin_ok := by price [d.good.ledger]
  lip_ok := le_rfl

end Run

namespace Receipt

theorem entry {b : Bonus} (e : d.Ticket s b z) (a : p.Accord s d.M) (v : Price 0 lam)
    (op : lam ≠ 0 → d.Open) : Entry d p s lam z :=
  ⟨a, v, op, e.pool, ⟨e.price, fun i => (e.m i).price, fun i => (e.f i).price⟩, e.harm⟩

theorem of_ball (hz : d.pool s z) (g : d.M.Ball (-d.M.H) z) :
    Receipt d s (d.ticket d.usual) (-d.M.H + d.M.D) z := by
  refine {
    pool := hz
    price := g.light.price
    nu := by
      change Price (_ + 0) _
      rw [add_zero]
      exact g.light.price.2.2.2.1
    harm := g.harm.mono (by unfold Run.gain; price [])
    m := fun i => ⟨g.light.m i, ?_, ?_⟩
    f := fun i => ⟨g.light.f i, ?_, ?_⟩
    u := fun i y => ⟨fun j ψ => g.light.price.2.2.1 i j ψ y, ?_, ?_⟩ }
  all_goals simp only [Run.ticket, Run.usual]
  · exact (g.spin_m i).mono (by price [])
  · exact fun j => (slope_iff ((hz.1.m i).ribbon j)).mpr ((g.bright.dm i j).mono (by price []))
  · exact (g.spin_f i).mono (by price [d.good.ledger])
  · exact fun j => (slope_iff ((hz.1.f i).ribbon j)).mpr ((g.bright.df i j).mono (by price []))
  · exact fun ψ => (g.spin_u i ψ y).mono (by price [])
  · exact fun j => (slope_iff (web_ribbon ((hz.1.u i).web j) y)).mpr
      ((g.bright.du i j y).mono (by price []))

variable {b : Bonus}

theorem load (e : d.Voucher s b t z) : d.M.Load t z :=
  ⟨e.price, e.nu⟩

theorem m_out (e : d.Voucher s b t z) (i) : Pay b t (z.m i) := by
  simpa only [Run.voucher, add_zero] using e.m i

theorem f_out (e : d.Voucher s b t z) (i) : Pay b t (z.f i) := by
  simpa only [Run.voucher, add_zero] using e.f i

theorem clear (e : d.Voucher s b t z) : d.M.Clear (t - b.lip) z where
  toLoad := e.load.mono (sub_le_self _ b.lip_ok)
  dm i j := (slope_iff ((e.pool.1.m i).ribbon j)).mp ((e.m_out i).slow j)
  df i j := (slope_iff ((e.pool.1.f i).ribbon j)).mp ((e.f_out i).slow j)
  du i j y := (slope_iff (web_ribbon ((e.pool.1.u i).web j) y)).mp ((e.u i y).slow j)

theorem box (e : d.Voucher s b t z)
    (le : r + d.M.D ≤ t) (lip : r + d.M.L ≤ t - b.lip)
    (spin : r + (d.M.r + d.M.D - 6 * d.M.H) ≤ t + b.spin) :
    d.M.Box r z where
  load := e.load.mono le
  clear := e.clear.mono lip
  harm := e.harm.mono (by unfold Run.gain; price [le])
  spin_m i := (e.m_out i).spin.mono spin
  spin_f i := (e.f_out i).spin.mono (by price [spin, d.good.ledger])
  spin_u i ψ y := ((e.u i y).spin ψ).mono (by
    change _ ≤ _ + b.spin
    price [spin, d.good.ledger])

theorem quadratic
    (e : d.Voucher s d.usual (d.due + 2 * (-d.M.H + d.M.D - d.M.H)) z) :
    d.pool s z ∧ d.M.Box (-d.M.fee d.q) z ∧ d.M.Clear (d.M.R - d.M.fee d.q) z := by
  refine ⟨e.pool, e.box ?_ ?_ ?_, e.clear.mono ?_⟩
  all_goals
    simp only [Run.due, Dress.u, Run.usual]
    price [d.good.ledger, d.M.losses d.q]

theorem single (e : d.Voucher s d.matinee d.due z) :
    d.pool s z ∧ d.M.Clear (-d.M.fee d.q) z ∧ d.M.Box (-d.M.D - d.M.fee d.q) z := by
  refine ⟨e.pool, e.clear.mono ?_, e.box ?_ ?_ ?_⟩
  all_goals
    simp only [Run.due, Dress.u, Run.matinee]
    price [d.good.ledger, d.M.losses d.q]

end Receipt

/-! ## The activation axis -/

section
variable {A : Type} [AddCommGroup A] [Module K A]

/-- Affineness in the activation parameter. -/
private def Stroke (f : K → A) : Prop :=
  ∀ x, f x - f 0 = x • (f 1 - f 0)

namespace Stroke
variable {f g : K → A}

private theorem const (a : A) : Stroke (fun _ => a) := by intro x; simp

private theorem add (h : Stroke f) (k : Stroke g) : Stroke (fun x => f x + g x) := by
  intro x
  rw [add_sub_add_comm, add_sub_add_comm (f 1), smul_add, h x, k x]

private theorem sub (h : Stroke f) (k : Stroke g) : Stroke (fun x => f x - g x) := by
  intro x
  rw [sub_sub_sub_comm, sub_sub_sub_comm (f 1), smul_sub, h x, k x]

private theorem mul {f : K → K} (h : Stroke f) (c : K) : Stroke (fun x => c * f x) := by
  intro x
  rw [← mul_sub, ← mul_sub, h x, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem sum {ι : Type} {S : Finset ι} {f : K → ι → A}
    (h : ∀ i ∈ S, Stroke (fun x => f x i)) : Stroke (fun x => ∑ i ∈ S, f x i) := by
  intro x
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi x

private theorem kip {v : K → Orbital} (h : Stroke v) (u) :
    Stroke (fun x => (kip2 u (v x)).re) := by
  intro x
  rw [← KC.sub_re, ← kip2_sub_right, h x, kip2_real_right, kip2_sub_right,
    KC.smul_re, KC.sub_re]; rfl

private theorem across {v : K → Orbital} (h : Stroke v) (u) :
    Stroke (fun x => across u (v x)) := by
  unfold Mem.across alongside
  refine h.sub ?_
  intro x
  rw [← sub_smul, ← kip2_sub_right, h x, kip2_real_right, kip2_sub_right,
    smul_assoc, sub_smul]

private theorem car (a : A) (i) : Stroke (fun x => carWeight x i • a) := by
  intro x
  by_cases h : i = 0 <;> simp [carWeight, h]

private theorem mean {g : K → K → K} (h : ∀ ψ, Stroke (fun x => g x ψ)) :
    Stroke (fun x => integralZ circleZ (g x)) := by
  intro x
  rw [← integralZ_sub, ← integralZ_sub, ← integralZ_smul]
  exact integralZ_congr fun ψ _ => h ψ x
end Stroke

private theorem activation_axis (s : Seat) (x) : Stroke (fun lam => s.jCore false lam x) := by
  have g (a ψ u) : Stroke (fun l => s.gift l x a ψ u) :=
    .sum fun i _ => .sum fun _ _ => .car _ i
  have D (a ψ u) : Stroke (fun l => s.giftD l x a ψ u) :=
    .sum fun i _ => .sum fun _ _ => .car _ i
  have cost i j ψ : Stroke (fun l => s.toll l x i j ψ - x.nu i / x.f i j ψ) :=
    let off : Stroke (fun l => s.offer l x i j ψ) :=
      (Stroke.const _).add ((g _ _ _).kip _)
    (((off.sub (.const _)).sub (.const _)).add (.const _)).sub (.const _)
  have cad i j ψ : Stroke (fun l => s.cadence l x i j ψ) :=
    ((Stroke.const _).add (((D _ _ _).kip _).sub (.const _))).mul _
  have osc i j ψ : Stroke (fun l => across (s.base.u i j ψ) (s.transverseForce l x i j ψ)) :=
    (((g _ _ _).add (.const _)).across _).across _
  have harm w j ψ : Stroke (fun l => s.harmonicForce l x w j ψ) :=
    (Stroke.const _).add (g _ _ _)
  intro l
  apply Vars.ext
  all_goals simp only [Vars.sub_m, Vars.smul_m, Vars.sub_f, Vars.smul_f, Vars.sub_u, Vars.smul_u,
    Vars.sub_nu, Vars.smul_nu, Vars.sub_b, Vars.smul_b, Vars.sub_geo, Vars.smul_geo,
    Vars.sub_harm, Vars.smul_harm, Seat.jCore]
  · funext i j ψ
    simp only [Pi.sub_apply, Pi.smul_apply]
    split; exact cost i j ψ l; simp
  · funext i j ψ
    simp only [Pi.sub_apply, Pi.smul_apply]
    split; exact (cad i j ψ).sub (.mean (cad i j)) l; simp
  · funext i j ψ
    simp only [Pi.sub_apply, Pi.smul_apply]
    split; exact osc i j ψ l; simp
  · simp
  · simp
  · simp
  · funext w j ψ; exact harm w j ψ l

theorem axis (s : Seat) (x : K) :
    s.j false x 0 - s.j false 0 0 = x • s.jdose :=
  (activation_axis s (s.atZ 0)).add (.const (s.excess 0)) x
end

/-! ## Quadratic estimate via analytic interpolation -/

/-- Fixed-camp prerequisites for the remainder argument. -/
structure License (d : Run T) (p : Camp T) (s : Seat) : Prop where
  accord : p.Accord s d.M
  eq {l z} : Entry d p s l z → s.j d.lock l z = d.reply p l z
  cost {b l z} : Entry d p s l z → d.Ticket s b z → d.Voucher s b d.due (d.reply p l z)
  arc {l : K → K} {z : K → Vars} : (∀ t ∈ delta, Entry d p s (l t) (z t)) →
    Arc l → Arc z → Arc fun t => d.reply p (l t) (z t)
  zero : d.reply p 0 0 = 0

namespace Run
variable (d)

def source (s) := (Wallet.cash K).prod (d.wallet s (d.ticket d.usual))
def target (s) := d.wallet s (d.voucher d.usual)

def passage (l : K) := if d.Open then l else 0
def map (s : Seat) (x : K × Vars) := s.j d.lock (d.passage x.1) x.2

theorem passage_zero : d.passage 0 = 0 := by simp [passage]

abbrev depth := -d.M.H + d.M.D

theorem margin : d.M.H < d.depth := by price [d.good.ledger]

end Run

theorem of_ball (a : p.Accord s d.M) (l : s.Splash d.M d.q d.lock lam)
    (hz : d.pool s z) (g : d.M.Ball (-d.M.H) z) : Entry d p s lam z :=
  ((Receipt.of_ball hz g).mono d.margin.le).entry a
    (l.val.mono (by price [d.good.ledger]))
    (fun h => ⟨(l.on h).2.2.2, (l.on h).2.2.1⟩)

namespace License
open Engine
variable (a : License d p s)
include a

theorem axis_entry (l : Price 0 lam) (op : lam ≠ 0 → d.Open) :
    Entry d p s lam 0 :=
  (Receipt.zero (k := d.ticket d.usual)).entry a.accord l op

theorem j_zero : s.j d.lock 0 0 = 0 :=
  (a.eq (a.axis_entry .zero (fun g => (g rfl).elim))).trans a.zero

theorem map_zero : d.map s 0 = 0 := by
  change s.j d.lock (d.passage 0) 0 = _
  rw [d.passage_zero, a.j_zero]

theorem onBall :
    OnBall (d.source s) (d.target s) d.M.H d.due (d.map s) 0 := by
  have ticket {x} (h : x ∈ (d.source s).ball d.M.H 0) : d.Ticket s d.usual x.2 := by
    rw [Wallet.mem_ball, sub_zero] at h; exact h.2
  have e {x} (h : x ∈ (d.source s).ball d.M.H 0) :
      Entry d p s (d.passage x.1) x.2 := by
    refine (ticket h).entry a.accord ?_ ?_
    · rw [Wallet.mem_ball, sub_zero] at h
      unfold Run.passage; split
      · exact Price.mono h.1 d.M.H_pos.le
      · exact .zero
    · intro g; by_contra n; exact g (ite_eq_right n)
  refine .of_bound ?_ ?_
  · intro x ar mem
    have l : Arc (fun t => d.passage (x t).1) := by
      unfold Run.passage; split
      · exact ar.1
      · exact .const _
    exact (a.arc (fun _ ht => e (mem ht)) l ar.2).congr
      fun _ ht => (a.eq (e (mem ht))).symm
  · intro x hx
    unfold Run.map
    rw [a.eq (e hx)]
    exact a.cost (e hx) (ticket hx)

omit a in
theorem finite (h : d.pool s z) (l : K) : (d.source s).Has (l, z) :=
  let ⟨p, hp⟩ := d.finite (k := d.ticket d.usual) h
  let ⟨q, hq⟩ := exists_price l
  ⟨min p q, hq.mono (min_le_right ..), hp.mono (min_le_left ..)⟩

theorem has (h : d.pool s z) :
    HasDifZ (s.j d.lock 0) 0 z (difZ (d.map s) 0 (0, z)) :=
  (a.onBall.hasDifZ Wallet.ball_self (finite h 0)).congr_line
    (Filter.Eventually.of_forall fun t => by simp [Run.map, d.passage_zero])

theorem hasJac (h : d.pool s z) : HasDifZ (s.j d.lock 0) 0 z (s.jac d.lock z) := by
  rw [Seat.jac, (a.has h).difZ]; exact a.has h

theorem derivative (h : d.pool s z) (op : lam ≠ 0 → d.Open) :
    difZ (d.map s) 0 (lam, z) = s.jac d.lock z + lam • s.jdose := by
  by_cases e : lam = 0
  · rw [e, Seat.jac, zero_smul, add_zero, (a.has h).difZ]
  rw [show (lam, z) = (0, z) + (lam, 0) by exact Prod.ext (zero_add lam).symm (add_zero z).symm,
    a.onBall.difZ_add Wallet.ball_self (finite h 0)
      (finite ⟨.zero, fun _ => .zero⟩ lam), Seat.jac, (a.has h).difZ]
  congr 1
  apply HasDifZ.difZ
  intro p
  refine ⟨0, fun t _ ht => ?_⟩
  rw [zero_add]
  unfold Run.map
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_zero, Run.passage,
    ite_eq_left (op e), (op e).1]
  rw [axis, smul_eq_mul, mul_smul, inv_smul_smul₀ ht, sub_self]
  exact .zero

theorem remainder (v : Receipt d s (d.ticket d.usual) t z) (l : Price t lam)
    (op : lam ≠ 0 → d.Open) (lt : d.M.H ≤ t) :
    d.Voucher s d.usual (d.due + 2 * (t - d.M.H)) (s.rem d.lock lam z) := by
  have h : d.source s t ((lam, z) - 0) := by rw [sub_zero]; exact ⟨l, v⟩
  have r := a.onBall.remainder (Wallet.mem_ball.mpr (h.mono lt)) Wallet.ball_self h
  have e : d.map s (lam, z) = s.j d.lock lam z := by
    unfold Run.map Run.passage
    split
    · rfl
    · next g =>
      have q := not_not.mp (mt op g)
      rw [q]
  rw [a.map_zero, sub_zero, sub_zero, a.derivative v.pool op, e, ← sub_sub] at r
  exact r

theorem prelude (score : ∀ z, d.pool s z → s.jac d.lock z = p.score d.lock z) :
    p.Prelude s d.M d.q d.lock d.rest where
  j l h g := a.eq (of_ball a.accord l h g)
  jac := score _
  rem l h g _ := Receipt.quadratic (a.remainder (Receipt.of_ball h g)
    (l.val.mono (by price [])) (of_ball a.accord l h g).open_of d.margin.le)
  quadratic {z c} h g hc ne := by
    obtain ⟨q, eq⟩ := exists_exact ne
    have pos : 0 ≤ q := by kgrow [eq, hc.price]
    have v := a.remainder ((Receipt.of_ball h g).smul eq.price) (lam := 0) .zero
      (fun e => (e rfl).elim) (by price [d.margin, pos])
    refine ((eq.pow 2).inv.price.smul v.price).mono ?_
    unfold Run.due
    price [d.good.ledger, d.U]

theorem dose (op : d.Open) : s.jdose = d.reply p 1 0 ∧
    d.pool s s.jdose ∧ d.M.Clear (-d.M.fee d.q) s.jdose ∧
      d.M.Box (-d.M.D - d.M.fee d.q) s.jdose := by
  have e := a.axis_entry Price.one (fun _ => op)
  have eq : s.jdose = d.reply p 1 0 := by
    rw [Seat.jdose, ← op.1, a.j_zero, sub_zero, a.eq e]
  rw [eq]
  exact ⟨rfl, Receipt.single (a.cost e .zero)⟩

end License

end

section

/-!
## Spotwise control of the nonlinear chamber expressions

A master estimate. Give the live sources, also the added sources
if transmitting, and ("mic") a single target. The latter even
allows variable target helicity (we will especially want the case
where helicity differs on the two paths of the Spot). No rate of
change on the *whole* family parametrized by P is required. The
Show data gives sharp base costs, but on perturbed quantities we
trade for up to twelve coins.

This will yield arc, Lipschitz, helicity-difference and angular
regularity estimates by specialization. In particular it works
with cost parameter 1 (ordinary arc estimate) or tiny cost
(changes of angle, helicity flip).
-/

variable {d : Run T} {i : Clr}

namespace Run
variable (d)

abbrev rent := d.coin ^ 12

theorem cheap_rent : 1 ≲ₖ[thin] d.rent := by kgrow [d.cheap]
theorem exact_rent : ExactPrice d.due d.rent := by unfold due rent Dress.coin tix; kgrow []

def Heard (i : Clr) := T.Play i ∧ (i ≠ 0 ∨ d.Open)

theorem heard {i} (h : T.Live i) : d.Heard i := ⟨h.play, .inl h.ne⟩

variable {d}

theorem Open.unison (op : d.Open) (b) : d.span b = d.q :=
  d.span_open (op.2.symm ▸ d.good.sat.2) _

theorem Open.heard (op : d.Open) (hi : T.Play i) : d.Heard i := ⟨hi, .inr op⟩

theorem Heard.span (h : d.Heard i) (b) : d.span (tag i) ≤ d.span b := by
  rcases h.2 with h'|h'
  · rw [(show T.Live i from ⟨h.1, h'⟩).tag]; exact d.span_false b
  · rw [h'.unison]; exact d.span_le _

end Run

/-! ## Preliminary pointwise facts -/

section
variable {u : Orbital}

theorem kip_across (h : kip2 u u = 1) (v) : kip2 u (across u v) = 0 := by
  rw [across, alongside, kip2_sub_right, kip2_smul_right, h, mul_one, sub_self]

theorem project (h : kip2 u u = 1) (v) :
    (kip2 (across u v) (across u v)).re ≤ (kip2 v v).re := by
  change (kip2 (v - _ • u) (across u v)).re ≤ _
  rw [kip2_sub_left, kip2_smul_left, kip_across h, mul_zero, sub_zero]
  rw [across, alongside, kip2_sub_right, kip2_smul_right,
    ← kip2_conj_symm v u, KC.mul_conj, KC.sub_re, KC.ofK_re]
  exact sub_le_self _ (KC.normSq_nonneg _)

theorem top_up (h : kip2 u u = 1) {v} (k : kip2 u v = 0)
    (small : 0 ≤ 1 - (kip2 v v).re) :
    let w := v + K.sqrt (1 - (kip2 v v).re) • u
    kip2 w w = 1 := by
  have e : kip2 v v = KC.ofK (kip2 v v).re := by rw [kip2_self_pairZ, KC.ofK_re]
  dsimp
  rw [kip2_add_left, kip2_real_left, kip2_add_right, kip2_add_right,
    kip2_real_right, kip2_real_right, ← kip2_conj_symm v u, k, h,
    map_zero, smul_zero, add_zero, zero_add, smul_smul, ← sq, K.sq_sqrt small]
  nth_rw 1 [e]
  rw [KC.smul_def, mul_one, ← KC.ofK_add, add_sub_cancel, KC.ofK_one]

end

/-- Restoring component uses a square root with this argument. -/
def headroom (p : Camp T) (z : Vars) : Chorus :=
  fun i j ψ => let v := p.tangent z.u i j ψ; 1 - (kip2 v v).re

namespace Entry
variable {p : Camp T} {s : Seat} {l : K} {z : Vars} (e : Entry d p s l z)
include e

theorem std : p.Standard := e.accord.std
theorem fit : (d.venue s).Fit z := e.pool.1

theorem m (i j) : Ribbon (d.span (tag i)) (z.m i j) :=
  d.pc s i ▸ (e.fit.m i).ribbon j
theorem f (i j) : Ribbon (d.span (tag i)) (z.f i j) :=
  d.pc s i ▸ (e.fit.f i).ribbon j

theorem u (i j) : Web (d.span (tag i)) (d.band (tag i)) (d.band (tag i)) (z.u i j) := by
  simpa only [d.pc, d.ec, Dress.band] using (e.fit.u i).web j

theorem harmonic (w j) :
    Web (d.span (tagH w)) (d.band (tagH w)) (d.band (tagH w)) (z.harm w j) := by
  simpa only [d.pw, d.ew, Dress.band] using (e.fit.harm w).web j

theorem f_small (i j ψ) : High (4 * d.u) (z.f i j ψ) := by
  have h : Price d.M.H (z.f i j ψ) := e.light.price.2.1 i j ψ
  kgrow [h, d.U, d.M.H_pos]

theorem load_pos (hi : T.Play i) (j ψ) : 0 < p.load z i j ψ := by
  have g : T.mat i ≐ₖ[thin] 1 := by unfold Troupe.mat Troupe.scale; split <;> kgrow []
  change 0 < p.m i ψ + _
  have h : Price d.M.H (z.m i j ψ) := e.light.price.1 i j ψ
  kgrow [h, g, e.std.mass_local hi ψ, e.std.m_pos hi ψ, d.M.H_pos]

theorem u_band (i j ψ) : Band (d.band (tag i)) (z.u i j ψ) :=
  (lace (e.u i j)).band ψ

theorem room (hi : T.Play i) (j ψ) :
    0 < headroom p z i j ψ ∧ 1 ≲ₖ[thin] headroom p z i j ψ := by
  have p1 := project (e.std.unit hi ψ) (z.u i j ψ)
  have u := e.u_band i j ψ
  rw [u.softZ.integrableZ.kip2_self, KC.ofK_re] at p1
  have e1 : 1 - knorm2 (z.u i j ψ) ^ 2 ≤ headroom p z i j ψ := sub_le_sub le_rfl p1
  kgrow [norm_price u (e.light.price.2.2.1 i j ψ), d.band_le (tag i), d.U, d.M.H_pos, e1]

theorem unit (hi : T.Play i) (j ψ) : kip2 (p.wave z i j ψ) (p.wave z i j ψ) = 1 :=
  top_up (e.std.unit hi ψ) (kip_across (e.std.unit hi ψ) _) (e.room hi j ψ).1.le

theorem crowd_pay : Price d.M.H (crowd T.live z.m) :=
  Price.sum fun i _ => Price.sum fun j _ =>
    price_circleZ ((e.m i j).lifts.mono (Set.subset_univ _)) fun _ _ => e.light.price.1 i j _

theorem crowd_unit : p.total + crowd T.live z.m ≐ₖ[thin] 1 := by
  kgrow [e.std.total, e.crowd_pay, d.M.H_pos]

theorem total_ne : p.total + crowd T.live z.m ≠ 0 := by kgrow [e.crowd_unit]

theorem dark (n : ¬d.Open) : l = 0 := not_not.mp (mt e.open_of n)

end Entry

/-! ## Stage and target estimates -/

variable {P R : Type} [Reps P R]

structure Mic (d : Run T) (k : Spot P) (z : P → Vars) (i) (j : P → Fin 2) : Prop where
  play : T.Play i
  m : Gem k d.seed (fun x => (z x).m i (j x))
  f : Gem k d.seed (fun x => (z x).f i (j x))
  u : Orb k (d.band (tag i)) 1 (fun x => (z x).u i (j x))

structure Stage (d : Run T) (k : Spot P) (p : P → Camp T) (s : P → Seat)
    (l : P → K) (z : P → Vars) : Prop extends Show d.toDress k p where
  entry (x) : Entry d (p x) (s x) (l x) (z x)
  mic {i : Clr} : d.Heard i → ∀ j, Mic d k z i (fun _ => j)
  lam : Token k 1 l
  b : Token k 1 (fun x => (z x).b)
  nu (i : Clr) : Token k 1 (fun x => (z x).nu i)
  geo (i : Clr) (t) : Token k 1 (fun x => (z x).geo i t)

namespace Stage
variable {k : Spot P} {p : P → Camp T} {s : P → Seat} {l : P → K} {z : P → Vars}
variable (a : Stage d k p s l z)
include a

theorem log : K.logSize ≲ₖ[k.b] 1 := by rw [a.rough]; kgrow []

variable {j : P → Fin 2}

section
variable (m : Mic d k z i j)
include m

theorem load : Gem k 1 (fun x => (p x).load (z x) i (j x)) :=
  (a.unit_mass m.play).toGem.add (m.m.thin a.rough d.small)

theorem note : Channel d.toDress k (tag i) (fun x => (p x).note (z x) i (j x)) :=
  (a.freq m.play).add (m.f.thin a.rough d.small) fun x => (a.entry x).f_small i _

theorem span : Lane d.toDress k (tag i) (fun x => (p x).spanW (z x) i (j x)) :=
  (a.note m).width a.toShade _

theorem tangent : Orb k (d.band (tag i)) 1 (fun x => (p x).tangent (z x).u i (j x)) :=
  (a.wing m.play).across m.u

theorem room : Rich k 1 (fun x => headroom (p x) (z x) i (j x)) where
  toGem := Gem.one.sub (((a.tangent m).ip (a.tangent m)).re.mono (by rw [one_mul]))
  nz x ψ := ((a.entry x).room m.play _ ψ).1.ne'
  cover b ψ := by rw [a.rough]; exact ((a.entry _).room m.play _ ψ).2

theorem root :
    Rich k 1 (fun x ψ => K.sqrt (headroom (p x) (z x) i (j x) ψ)) :=
  .root (by rw [one_pow]; exact a.room m) (fun x _ => ((a.entry x).room m.play ..).1)

theorem wave : Orb k (d.band (tag i)) 1 (fun x => (p x).wave (z x) i (j x)) :=
  (a.tangent m).add ((a.wing m.play).smulL (a.root m).toGem)

theorem dial (t) : Orb k (d.band (tag i)) d.rent
    (fun x ψ => T.dial i ((p x).spanD (z x) i (j x) ψ) ψ t ((p x).wave (z x) i (j x) ψ)) :=
  ((a.note m).dial a.toShade (T.line i) i (a.wave m) t).thin a.rough (by kgrow [d.cheap])

theorem poke :
    Orb k (d.band (tag i)) d.rent (fun x => (p x).poke (z x) i (j x)) := by
  unfold Camp.poke Troupe.press
  exact .sum fun t _ => (a.dial m t).smulL (a.geo i t)

end

variable {q : Bool} {g : P → K → K} {D : List TrapD}

theorem gate (G : Lane d.toDress k q g) (hi : d.Heard i) (j) :
    Gate k (d.band (tag i)) (d.band q) d.coin g (fun x => (p x).spanW (z x) i j) :=
  G.gate (a.span (a.mic hi j)) (hi.span q)

variable {B : K} {v : P → K → Orbital}

theorem cloud (G : Lane d.toDress k q g) (hv : Orb k (d.band q) B v) (short : Short D)
    {S} (src : ∀ i ∈ S, d.Heard i) (r) :
    Orb k (d.band q) (B * d.rent)
      (fun x ψ => (p x).cloud (z x) S D r (g x ψ) ψ (v x ψ)) := by
  refine .sum fun i hi => .sum fun j _ => ?_
  have h := src i (Finset.mem_filter.mp hi).1
  have m := a.mic h j
  exact ((a.gate G h j).cross (a.load m) (a.wave m) (a.wave m) hv short _).mono
    (by simp only [one_mul]; exact .rfl)

omit a in
theorem live : ∀ i ∈ T.live, d.Heard i := fun i h => d.heard ((T.mem_live i).mp h)

omit a in
theorem added (op : d.Open) : ∀ i ∈ T.added, d.Heard i :=
  fun i h => op.heard ((T.mem_plays i).mp (Finset.mem_sdiff.mp h).1)

theorem sky (G : Lane d.toDress k q g) (hv : Orb k (d.band q) B v) (short : Short D)
    (r) :
    Orb k (d.band q) (B * d.rent)
      (fun x ψ => (p x).sky (l x) (z x) D r (g x ψ) ψ (v x ψ)) := by
  refine (a.cloud G hv short live r).add ?_
  by_cases op : d.Open
  · exact (a.cloud G hv short (added op) r).smulL a.lam
  · exact Orb.zero.congr (fun x _ => by rw [(a.entry x).dark op, zero_smul])

theorem noise (r) : Gem k 1 (fun x => (p x).noiseDelta (l x) (z x) r) := by
  refine Gem.add ?_ ?_
  · exact (a.chorus (fun i h j => (a.mic (live i h) j).m) r).thin a.rough (by kgrow [d.small])
  · by_cases op : d.Open
    · exact a.lam.mulL ((a.chorus (fun i h j => a.load (a.mic (added op i h) j)) r).mono
        (by rw [mul_one]; exact a.log))
    · exact Gem.zero.congr (fun x _ => by rw [(a.entry x).dark op, zero_mul])

theorem cost_one (hi : T.Play i) : Gem k 1 (fun x => (p x).cost i) :=
  (a.cost hi).mono (by kgrow [T.pit_small i])

section
variable (m : Mic d k z i j)
include m

theorem call (short : Short D) :
    Orb k (d.band (tag i)) d.rent (fun x => (p x).call (l x) (z x) D i (j x)) :=
  (a.sky (a.span m) (a.wave m) short (T.line i)).mono (by rw [one_mul])

theorem invoice (short : Short D) :
    Gem k d.rent (fun x => (p x).invoice (l x) (z x) D i (j x)) :=
  ((a.wave m).ip (a.call m short)).re.mono (by rw [one_mul])

theorem poise : Gem k d.rent (fun x => (p x).poise (z x) i (j x)) :=
  ((a.wave m).ip (a.poke m)).re.mono (by rw [one_mul])

theorem raise : Gem k d.rent (fun x => (p x).raise (l x) (z x) i (j x)) :=
  (((a.noise _).add (a.cost_one m.play)).thin a.rough d.cheap_rent).sub (a.invoice m .nil)

theorem bumpAt : Gem k d.rent (fun x => (p x).bumpAt (l x) (z x) i (j x)) :=
  ((a.invoice m .s1).sub (a.poise m)).half

theorem discord : Gem k 1 (fun x => (p x).discord (z x) i (j x)) :=
  ((m.f.mul (a.h m.play).toGem).mono (by kgrow [a.unit_gap i])).sub (a.nu i)

theorem errorNu : Gem k 1 (fun x => (p x).errorNu (z x) i (j x)) := by
  unfold Camp.errorNu
  simp only [div_eq_mul_inv]
  exact (a.discord m).mulL (a.note m).inverse

theorem fee : Gem k d.rent (fun x => (p x).fee (l x) (z x) i (j x)) :=
  (((a.raise m).add (a.poise m)).sub (a.b.thin a.rough d.cheap_rent)).add
    ((a.errorNu m).thin a.rough d.cheap_rent)

theorem pulse : Gem k d.rent (fun x => (p x).pulse (l x) (z x) i (j x)) := by
  unfold Camp.pulse
  simp only [div_eq_mul_inv]
  have v := (a.note m).inverse
  refine (((a.load m).mulL v).mulL ?_).add ?_
  · exact ((a.bumpAt m).sub ((a.bump m.play).thin a.rough
      (by kgrow [T.pit_small i, d.cheap_rent]))).sub
      ((a.errorNu m).thin a.rough d.cheap_rent)
  · have u := (a.unit_mass m.play).toGem.mulL (a.freq m.play).inverse
    exact ((((m.m.sub (u.mulL m.f)).mulR v).mul (a.raised_gem m.play)).mono
      (by kgrow [a.unit_gap i])).thin a.rough d.cheap_rent

theorem station :
    Orb k (d.band (tag i)) d.rent (fun x => (p x).station (l x) (z x) i (j x)) :=
  let base := a.wing m.play
  let u := a.wave m
  let drift := (u.smulL (a.cost_one m.play)).thin a.rough d.cheap_rent
  (base.across (u.across ((a.poke m).sub ((a.call m .nil).sub drift)))).add
    ((base.alongside m.u).thin a.rough d.cheap_rent)
end

theorem moment (hi : d.Heard i) (t) :
    Token k d.rent (fun x => (p x).moment (z x) i t) :=
  .sum fun j _ =>
    let m := a.mic hi j
    ((a.load m).mulL (((a.wave m).ip (a.dial m t)).re.mono (by rw [one_mul]))).mean

/-! ### Harmonics -/

section
variable {w : P → Word} (r : Piece k p w)
variable (supp : ∀ i, w k.eye i ≠ 0 → ∀ j, Mic d k z i (fun _ => j))
include r supp

theorem fan :
    Channel d.toDress k (tagH (w k.eye)) (fun x => (p x).fan (z x) (w x)) :=
  a.toShow.fan r (fun i h j => (supp i h j).f.thin a.rough d.small)
    (fun i _ x => (a.entry x).f_small i)

theorem pitch : Gem k d.rent (fun x => (p x).pitch (l x) (z x) (w x)) := by
  have noise' : Gem k 1 (fun x => (p x).noiseDelta (l x) (z x) (T.vox (w x))) :=
    (a.noise (T.vox (w k.eye))).congr fun x _ => by rw [r.vox x k.eye]
  unfold Camp.pitch
  simp only [div_eq_mul_inv]
  refine ((noise'.sub a.b).thin a.rough d.cheap_rent).add
    (Gem.mulR (r.blend ?_) (a.fan r supp).inverse)
  intro i h j
  have m := supp i h j
  exact (((a.note m).cheap.mulR (a.cost_one m.play)).thin a.rough (by kgrow [d.cheap])).add
    ((a.discord m).thin a.rough d.cheap_rent)

theorem tremble (j)
    (hv : Orb k (d.band (tagH (w k.eye))) B (fun x => (z x).harm (w x) j)) :
    Orb k (d.band (tagH (w k.eye))) (B * d.rent)
      (fun x => (p x).tremble (l x) (z x) (w x) j) := by
  let r0 := T.vox (w k.eye)
  refine ((hv.smul (a.pitch r supp)).mono (by rw [mul_comm])).sub ?_
  exact (a.sky ((a.fan r supp).width a.toShade r0) hv .nil r0).congr fun x _ =>
    by rw [r.vox x k.eye]

end

/-! ### Elevation -/

theorem crowd_pay :
    Token k 1 (fun x => crowd T.live (z x).m) :=
  .sum fun i h => .sum fun j _ => ((a.mic (live i h) j).m.thin a.rough d.small).mean

theorem denominator : Coin k 1 (fun x => (p x).total + crowd T.live (z x).m) where
  toGem := a.total.toGem.add a.crowd_pay
  nz x _ := (a.entry x).total_ne
  cover _ _ := by rw [a.rough]; exact (a.entry _).crowd_unit.2

theorem center (hi : T.Play i) (j) : Gem k 1 (fun x => (p x).centered i j) :=
  ((a.relative hi).mono a.log).add a.total.toGem.half

theorem elevation (dark : ∀ x, l x = 0) :
    Token k d.rent (fun x => (p x).elevation (z x)) := by
  unfold Camp.elevation
  refine (a.crowd_pay.half.thin a.rough d.cheap_rent).add
    (((Gem.add ?_ ?_).div a.denominator).mono (by rw [div_one]))
  all_goals unfold audience crowd
  · refine .sum fun i h => .sum fun j _ => ?_
    have m := a.mic (live i h) j
    exact ((m.m.thin a.rough (d.small.trans d.cheap_rent)).mulR (a.center m.play j)).mean
  · refine .sum fun i h => .sum fun j _ => ?_
    have m := a.mic (live i h) j
    exact ((a.load m).mulL ((a.raise m).congr fun x _ => by rw [dark x])).mean
end Stage

/-! ## Outputs (including masks) -/

/-- Estimate the three carrier outputs at a Spot. -/
structure Air (d : Run T) (k : Spot P) (y : P → Vars) (i) (j : P → Fin 2) : Prop where
  m : Gem k d.rent (fun x => (y x).m i (j x))
  f : Gem k d.rent (fun x => (y x).f i (j x))
  u : Orb k (d.band (tag i)) d.rent (fun x => (y x).u i (j x))

abbrev Run.output (d : Run T) (p : P → Camp T) (l : P → K) (z : P → Vars) :=
  fun x => d.reply (p x) (l x) (z x)

namespace Stage
variable {k : Spot P} {p : P → Camp T} {s : P → Seat} {l : P → K} {z : P → Vars}
variable (a : Stage d k p s l z)
include a

theorem air {j} (m : T.Play i → Mic d k z i j) :
    Air d k (d.output p l z) i j := by
  constructor
  all_goals
    simp only [Run.output, Run.reply, Camp.opera, Troupe.script, Troupe.mask]
    split
  · next h => exact a.fee (m h)
  · exact Gem.zero
  · next h => exact (a.pulse (m h)).nc
  · exact Gem.zero
  · next h => exact a.station (m h)
  · exact Orb.zero

theorem nu_out (m : T.Play i → ∀ j, Mic d k z i (fun _ => j)) :
    Token k d.seed (fun x => (d.output p l z x).nu i) := by
  simp only [Run.output, Run.reply, Camp.opera, Troupe.script, Troupe.mask]
  split
  · next h => exact .sum fun j _ => (m h j).m.mean
  · exact Gem.zero

theorem geo_out (i t) : Token k d.rent (fun x => (d.output p l z x).geo i t) := by
  simp only [Run.output, Run.reply, Camp.opera, Troupe.script]
  split
  · next h => exact a.moment (d.heard h.live) _
  · exact Gem.zero

theorem b_out : Token k d.rent (fun x => (d.output p l z x).b) := by
  refine (a.b.thin a.rough d.cheap_rent).sub ?_
  split
  · next g =>
      exact a.elevation fun x => (a.entry x).dark fun op => Bool.noConfusion (g.symm.trans op.1)
  · exact Gem.zero
end Stage

theorem harm_off {p : Camp T} {l : K} {z : Vars} {w}
    (h : z.harm w = 0) :
    (d.reply p l z).harm w = 0 := by
  funext j ψ
  simp [Run.reply, Camp.opera, Troupe.script, Camp.tremble, h, Camp.sky,
    Camp.cloud, T.mass_zero_u]

end

/-!
## Stationary and tiny-cost Spots

* Parking: extract joint and pointwise lifts. Includes sending a
  liftable family of input harmonics (with label varying) through
  the master estimate; needed to glue all harmonic labels.
* Angle steps and helicity changes as Spot estimates of cost
  possibly much smaller even than the small input scale.
-/

section

open ZoomCalc.Cart

variable {P R : Type} [Reps P R]
variable {d : Run T} {i : Clr} {w : Word} {p : Camp T} {s : Seat} {l : K} {z : Vars}

theorem Entry.cue (e : Entry d p s l z) (h : z.harm w ≠ 0) : p.Cue w :=
  e.accord.cue e.fit.toShape h

theorem Entry.dressed (e : Entry d p s l z) : p.Dressed d.toDress :=
  e.accord.dressed

theorem Run.packet {k : Spot P} {t j} {f : P → K → Orbital} (r : Rough k)
    (c : Clear (d.band j) (Function.uncurry f)) (hp : ∀ x, PeriodicAngle (f x))
    (h : ∀ ψ y, Streak k (mon (d.M.H + t)) (fun i s => k.view f ψ i s y)) :
    Orb k (d.band j) (mon t) f :=
  (d.rough_orb r c hp h).thin r (by unfold Dress.coin tix; kgrow [d.U])

theorem Run.cable {k : Spot P} {j} {f : P → K → Orbital} (r : Rough k)
    (c : Clear (d.band j) (Function.uncurry f)) (hp : ∀ x, PeriodicAngle (f x))
    (h : ∀ ψ y, Streak k (mon d.M.H) (fun i s => k.view f ψ i s y)) :
    Orb k (d.band j) 1 f := by
  rw [← mon_zero]
  exact packet r c hp (by rwa [add_zero])

theorem Run.seedroom (d : Run T) : mon (d.M.H + d.M.k) ≲ₖ[thin] d.seed := by
  unfold Dress.seed; kgrow [d.M.H_pos]

/-! ## Parking -/

def parked (x : P) : Skid P :=
  ⟨thin, haze_le_thin, x, ⟨0, 1, .rfl⟩⟩

abbrev park (x : P) := (parked x).spot

private theorem parkStreak
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {x : P} {t : ℝ} {f : P → K → A} (h : Price t (f x)) (ψ) :
    Streak (park x) (mon t) ((park x).view f ψ) :=
  (Streak.const (s := park x) (price_money.mp (h (ψ + 0)))).congr fun i _ _ =>
    by cases i <;> rfl

private theorem parkMicK {f : K → K} {q} (h : Ribbon q f) (pay : Price (d.M.H + d.M.k) f)
    (x : P) : Gem (park x) d.seed (fun _ => f) :=
  ⟨fun _ => h.periodic, LiftsOn.id.snd.post h.lifts, fun ψ => (parkStreak pay ψ).mono d.seedroom⟩

namespace Entry
variable (e : Entry d p s l z)
include e

theorem park_mic (x : P) (hi : T.Play i) (j) :
    Mic d (park x) (fun _ => z) i (fun _ => j) where
  play := hi
  m := parkMicK (e.m i j) (e.light.m i j) x
  f := parkMicK (e.f i j) (e.light.f i j) x
  u := by
    have b := lace (e.u i j)
    refine Run.cable rfl ⟨?_, fun _ _ => b.band _⟩ (fun _ => b.periodic)
      (fun ψ y => parkStreak (f := fun _ ψ => z.u i j ψ y)
        (fun φ => e.light.price.2.2.1 i j φ y) ψ)
    exact ((LiftsOn.id.fst.snd).pair LiftsOn.id.snd).post b.lifts

theorem skid {k : Skid P} (r : k.b = thin) (pay : k.run.Pays 1) :
    Show d.toDress k.spot (fun _ => p) :=
  ((Camp.joint_const _ _ e.std).skid k e.accord.pace pay).show_skid r (fun _ => e.dressed)

theorem constant {k : Spot P} (h : Show d.toDress k (fun _ => p))
    (mic : ∀ i, T.Play i → ∀ j, Mic d k (fun _ => z) i (fun _ => j)) :
    Stage d k (fun _ => p) (fun _ => s) (fun _ => l) (fun _ => z) := by
  have t (x : K) (pay : Price d.M.H x) : Token k 1 (fun _ => x) :=
    Gem.constK (by rw [h.rough]; kgrow [pay, d.M.H_pos])
  exact ⟨h, fun _ => e, fun hi => mic _ hi.1,
    Gem.constK (by rw [h.rough]; kgrow [e.price_lam]),
    t _ e.light.price.2.2.2.2.1, fun i => t _ (e.light.price.2.2.2.1 i),
    fun i j => t _ (e.light.price.2.2.2.2.2.1 i j)⟩

theorem parking (x : P) : Stage d (park x) (fun _ => p) (fun _ => s)
    (fun _ => l) (fun _ => z) :=
  e.constant (e.skid (k := parked x) rfl (by
    change 1 * 0 ≲ₖ[thin] 1; rw [mul_zero]; exact .zero))
    (fun _ => e.park_mic x)

variable {ws : P → Word}

theorem motif (x : P) (m : Motif (fun _ => p) ws) (j) :
    Orb (park x) (d.band (tagH (ws x))) (mon d.gain * d.rent)
      (fun y => (d.reply p l z).harm (ws y) j) := by
  have b y : Laced (d.band (tagH (ws x))) (z.harm (ws y) j) :=
    m.tagH y x ▸ lace (e.harmonic (ws y) j)
  refine (e.parking x).tremble (m.piece _)
    (fun _ hi => e.park_mic x ((m.cue _).play hi)) j ?_
  refine Run.packet rfl ⟨?_, fun _ _ => (b _).band _⟩ (fun _ => (b _).periodic)
    (fun ψ u => parkStreak (f := fun y φ => z.harm (ws y) j φ u)
      (fun _ => e.harm _ j _ u) ψ)
  exact (e.fit.lifts j).comp ((LiftsOn.id.fst.fst.post m.lifts).pair
    (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)) fun _ _ => m.int _

theorem lifts (j) :
    LiftsOn (fun t : Word × K × Y => (d.reply p l z).harm t.1 j t.2.1 t.2.2)
      {t | IntWord t.1} := by
  refine lift_motif (p := fun _ => p) LiftsOn.id.fst (fun _ h => h) (fun _ _ => e.std)
    (fun _ _ => .const _) ?_ ?_
  · intro t _ n
    rw [harm_off (not_not.mp (mt e.cue n))]
    rfl
  · intro r m
    have g := (e.motif r.x m j).clear.lifts
    have k := g.comp ((LiftsOn.id.pair r.lifts.snd.fst).pair r.lifts.snd.snd)
      (fun _ _ => ⟨trivial, trivial⟩)
    exact k
end Entry

/-- Park at this point for single-input estimates. -/
abbrev here : K := 0

private theorem park_price {A R : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {M : K} {t} {f : K → A} (h : Gem (park here) M (fun _ => f))
    (v : Price t M) : Price t f :=
  fun ψ => price_money.mpr ((h.bound false zero_mem_delta ψ).trans
    (show M ≲ₖ[thin] mon t by kgrow [v]))

private theorem token_price {M t} {f : K → K} (h : Token (park here) M f)
    (v : Price t M) : Price t (f here) :=
  price_money.mpr ((h.bound false zero_mem_delta 0).trans
    (show M ≲ₖ[thin] mon t by kgrow [v]))

namespace Entry
variable (e : Entry d p s l z)
include e

theorem air (i j) : Air d (park here) (fun _ => d.reply p l z) i (fun _ => j) :=
  (e.parking here).air fun hi => e.park_mic here hi j

theorem orb (w j) :
    Orb (park here) (d.band (tagH w)) (mon d.gain * d.rent)
      (fun _ => (d.reply p l z).harm w j) := by
  by_cases h : z.harm w = 0
  · rw [harm_off h]; exact Orb.zero
  · exact e.motif here (motif_const fun _ => e.cue h) j

theorem price_harm : Price (d.due + d.gain) (d.reply p l z).harm :=
  fun w j ψ y => park_price ((e.orb w j).eval y) (by kgrow [d.exact_rent]) ψ

theorem price_nu : Price (d.due + d.M.k) (d.reply p l z).nu :=
  fun i => token_price ((e.parking here).nu_out (e.park_mic here (i := i)))
    (by unfold Dress.seed Run.due; kgrow [d.U])

theorem price : Price d.due (d.reply p l z) :=
  let r := d.exact_rent.price
  ⟨fun i j => park_price (e.air i j).m r,
   fun i j => park_price (e.air i j).f r,
   fun i j ψ y => park_price ((e.air i j).u.eval y) r ψ,
   e.price_nu.mono (le_add_of_nonneg_right d.k_nonneg),
   token_price (e.parking here).b_out r,
   fun i t => token_price ((e.parking here).geo_out i t) r,
   e.price_harm.mono (le_add_of_nonneg_right d.gain_nonneg)⟩

end Entry

/-! ## Angle edge, helicity edge -/

section
variable {k : Spot P} {M : K} (see : Bool → K → P)

private theorem reset_gem {f : K → K} (h : Gem k M (fun _ => f)) :
    Gem { k with see } M (fun _ => f) :=
  ⟨h.per, h.lifts, fun ψ => ⟨(h.streak ψ).fog, (h.streak ψ).diff⟩⟩

private theorem reset_track {q n f} (h : Track k q n M f) :
    Track { k with see } q n M f :=
  ⟨h.band, h.bound, h.arc, h.fine⟩

private theorem reset_orb {q f} (h : Orb k q M (fun _ => f)) :
    Orb { k with see } q M (fun _ => f) :=
  ⟨h.per, h.clear, fun ψ => ⟨fun i => reset_track see ((h.curl ψ).tr i),
    reset_track see (h.curl ψ).diff⟩⟩

private theorem reset_show (h : Show d.toDress k (fun _ => p)) :
    Show d.toDress { k with see } (fun _ => p) where
  std := h.std
  sin := reset_gem see h.sin
  cos := reset_gem see h.cos
  mean_eq _ _ _ _ := rfl
  m_gem hi := reset_gem see (h.m_gem hi)
  f_gem hi := reset_gem see (h.f_gem hi)
  u hi := reset_orb see (h.u hi)
  pair := h.pair
  same _ := .rfl
  share_gem _ := reset_gem see (h.share_gem _)
  key _ _ := reset_gem see (h.key ..)
  star_gem hi := reset_gem see (h.star_gem hi)
  rest hi := reset_gem see (h.rest hi)
  bonus hi := reset_gem see (h.bonus hi)
  m_dev hi := reset_gem see (h.m_dev hi)
  f_dev hi := reset_gem see (h.f_dev hi)
  rough := h.rough
  dressed := h.dressed
  slow := h.slow
end

abbrev Click := Ice Bool

/-- A step in angle, weighted for a potential loss of speed. -/
structure Step (b : Bonus) extends Slide thin where
  paid : mon (-b.lip) * a ≲ₖ[thin] e

variable {b : Bonus}

namespace Step
variable (u : Step b)

def skid : Skid Click := ⟨thin, haze_le_thin, ⟨false⟩, u.toSlide⟩

def spot : Spot Click := { u.skid.spot with see := fun i _ => ⟨i⟩ }

/-- May also change helicity (from 0 to 1) if paid for it. -/
def Switch (j : Click → Fin 2) :=
  j ⟨false⟩ = j ⟨true⟩ ∨ (j ⟨false⟩ = 0 ∧ j ⟨true⟩ = 1 ∧ mon b.spin ≲ₖ[thin] u.e)

theorem scene (h : Entry d p s l z) : Show d.toDress u.spot (fun _ => p) :=
  reset_show _ (h.skid (k := u.skid) rfl (by
    change 1 * u.a ≲ₖ[thin] u.e; kgrow [u.paid, b.lip_ok]))

end Step

variable {u : Step b} {j : Click → Fin 2}

section
variable {A Q : Type} [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] [Reps A Q] [AddCommGroup Q] [Module ℝ Q] [RepsCart A Q]
variable {f : Fin 2 → K → A} {t : ℝ}

theorem Pay.click (h : Pay b t f) (sw : u.Switch j) (ψ) :
    Streak u.spot (mon t) (u.spot.view (fun x => f (j x)) ψ) := by
  refine (rough_streak (s := u.spot) rfl).mpr
    ⟨fun i => .const (f (j ⟨i⟩) (ψ + if i then u.a else 0)),
    fun _ _ _ => price_money.mp (h.price _ _), fun _ _ => ?_⟩
  change size (f (j ⟨true⟩) (ψ + u.a) - f (j ⟨false⟩) (ψ + 0)) ≲ₖ[thin] u.e * mon t
  rw [add_zero, ← sub_add_sub_cancel _ (f (j ⟨true⟩) ψ)]
  refine Fog.kadd ((slope_money.mp (h.slow _) ψ u.a).trans (by kgrow [u.paid])) ?_
  rcases sw with g|⟨L, R, p⟩
  · rw [g, sub_self, size_zero]; exact .zero
  · rw [L, R]; exact (price_money.mp (h.spin ψ)).trans (by kgrow [p])

theorem Pay.click_gem (h : Pay b t f) (sw : u.Switch j) {q}
    (r : ∀ i, Ribbon q (f i)) :
    Gem u.spot (mon t) (fun x => f (j x)) :=
  ice_gem (fun _ => (r _).lifts) (fun _ => (r _).periodic) (h.click sw)

/-- Test membership using angle edges and a single helicity edge. -/
theorem pay_click {M} (p : Price t M) (price : Price t f)
    (h : ∀ (u : Step b) j, u.Switch j → Gem u.spot M (fun x => f (j x))) :
    Pay b t f := by
  have trace (u : Step b) j (g : u.Switch j) (ψ) :
      size (f (j ⟨true⟩) (ψ + u.a) - f (j ⟨false⟩) ψ) ≲ₖ[thin] u.e * M := by
    nth_rw 2 [← add_zero ψ]; exact ((h u j g).streak ψ).diff.bound zero_mem_delta
  refine ⟨price, fun ψ => price_money.mpr ?_, fun i => slope_money.mpr (fun ψ a => ?_)⟩
  · have e := trace ⟨⟨0, mon b.spin, by kgrow [b.spin_ok]⟩, by rw [mul_zero]; exact .zero⟩
      (fun x => if x.val then 1 else 0) (.inr ⟨rfl, rfl, .rfl⟩) ψ
    change size (f 1 (ψ + 0) - f 0 ψ) ≲ₖ[thin] mon b.spin * M at e
    rw [add_zero] at e
    exact e.trans (by kgrow [p])
  · by_cases g : mon (-b.lip) * a ≲ₖ[thin] 1
    · exact (trace ⟨⟨a, _, g⟩, .rfl⟩ (fun _ => i) (.inl rfl) ψ).trans
        (show mon (-b.lip) * a * M ≲ₖ[thin] _ by kgrow [p])
    · exact (price_money.mp ((price i _).sub (price i _))).trans
        (by kgrow [show 1 ≺ₖ[thin] mon (-b.lip) * a from g])
end

namespace Entry
variable (e : Entry d p s l z) (bill : d.Ticket s b z)
include e bill

theorem click_mic (hi : T.Play i) (sw : u.Switch j) :
    Mic d u.spot (fun _ => z) i j where
  play := hi
  m := ((bill.m i).click_gem sw (e.m i)).mono d.seedroom
  f := ((bill.f i).click_gem sw (e.f i)).mono d.seedroom
  u := by
    exact Run.cable rfl (ice_clear fun _ => lace (e.u i _))
      (fun _ => (e.u i _).periodic)
      (fun ψ y => (bill.u i y).click sw ψ)

theorem click_air (u : Step b) (i j) (sw : u.Switch j) :
    Air d u.spot (fun _ => d.reply p l z) i j :=
  (e.constant (u.scene e)
    (fun _ hi _ => e.click_mic bill hi (.inl rfl))).air
    (fun hi => e.click_mic bill hi sw)

theorem voucher (pool : d.pool s (d.reply p l z)) :
    d.Voucher s b d.due (d.reply p l z) where
  pool := pool
  price := e.price
  nu := e.price_nu
  harm := e.price_harm
  m i := by
    change Pay b (_ + 0) _
    rw [add_zero]
    exact pay_click d.exact_rent.price (e.price.1 i) (fun _ _ sw => (e.click_air bill _ _ _ sw).m)
  f i := by
    change Pay b (_ + 0) _
    rw [add_zero]
    exact pay_click d.exact_rent.price (e.price.2.1 i) (fun _ _ sw => (e.click_air bill _ _ _ sw).f)
  u i y := pay_click d.exact_rent.price (fun _ _ => e.price.2.2.1 _ _ _ y)
    (fun _ _ sw => (e.click_air bill _ _ _ sw).u.eval y)
end Entry

end

/-!
## Entries on screened arc excursions

Pack arcs in a Dial (as in Camp.Picture), recovering the joint
liftability required for Spot estimates without assuming joint
liftability on the arc itself. We compare to the base at no extra
cost. We get angle regularity and nonlinear arc propagation.
-/

section

open ZoomCalc.Cart
open Camp (screenTime screenTime_delta Picture)

variable {d : Run T} {θ : K → K} {i : Clr} {w : Word}

abbrev ride (θ : K → K) := Camp.screen θ KBound.rfl

abbrev tap {A : Type} (f : K → A) (x : Dial) := f (screenTime x)

/-- Tracks analytically after changing the angle. -/
def Sings {A : Type} [Arcs A] (θ : K → K) (f : K → K → A) :=
  ∀ ψ, Arc fun t => f t (ψ + θ t)

theorem sings_zero {A : Type} [Arcs A] {f : K → K → A} :
    Sings 0 f ↔ Arc f := by
  simp only [Sings, Pi.zero_apply, add_zero]; rfl

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {f : K → K → A} {v : K → A} {r : ℝ} {B : K}

/-- On a ride, arc + pointwise price pay for a streak. -/
theorem ride_streak (a : Sings θ f) (p : ∀ t ∈ delta, Price r (f t)) (ψ) :
    Streak (ride θ) (mon r) ((ride θ).view (tap f) ψ) := by
  have b i t : Price r ((ride θ).view (tap f) ψ i t) := p _ (screenTime_delta _) _
  refine (rough_streak (s := ride θ) rfl).mpr
    ⟨?_, fun _ _ _ => price_money.mp (b ..), fun _ _ => ?_⟩
  · rintro (_|_)
    · exact .const (f 0 (ψ + 0))
    · exact (a ψ).congr (fun t ht => by unfold Spot.view tap; rw [Camp.screenTime_right ht]; rfl)
  · change _ ≲ₖ[thin] 1 * _
    rw [one_mul]; exact price_money.mp ((b ..).sub (b ..))

theorem ride_pass (h : Gem (ride θ) B (tap f)) : Sings θ f :=
  fun ψ => (h.fog ψ true).arc.congr
    (fun t ht => by unfold Spot.view tap; rw [Camp.screenTime_right ht]; rfl)

theorem ride_token (a : Arc v) (p : ∀ t ∈ delta, Price 0 (v t)) :
    Token (ride θ) 1 (tap v) := by
  rw [← mon_zero]
  exact ice_gem (fun _ => .const _) (fun _ => .const _)
    (ride_streak (f := fun t _ => v t) (fun _ => a) (fun t ht _ => p t ht))

theorem ride_token_pass (h : Token (ride θ) B (tap v)) : Arc v :=
  ride_pass (f := fun t _ => v t) h 0

theorem ride_gem {q} (r : ∀ t ∈ delta, Ribbon q (f t)) (a : Sings θ f)
    (p : ∀ t ∈ delta, Price (d.M.H + d.M.k) (f t)) :
    Gem (ride θ) d.seed (tap f) :=
  ice_gem (fun _ => (r _ (screenTime_delta _)).lifts) (fun _ => (r _ (screenTime_delta _)).periodic)
    (fun ψ => (ride_streak a p ψ).mono d.seedroom)
end

section
variable {f : K → K → Orbital}

theorem ride_orb {j q r} (b : ∀ t ∈ delta, Web q (d.band j) (d.band j) (f t))
    (a : Sings θ f) (p : ∀ t ∈ delta, Price (d.M.H + r) (f t)) :
    Orb (ride θ) (d.band j) (mon r) (tap f) :=
  Run.packet rfl (ice_clear fun _ => lace (b _ (screenTime_delta _)))
    (fun _ => (b _ (screenTime_delta _)).periodic)
    (fun ψ y => ride_streak (f := fun t ψ => f t ψ y)
      (fun ψ => a ψ y) (fun _ ht _ => p _ ht _ y) ψ)

theorem ride_orb_pass {q B} (h : Orb (ride θ) q B (tap f)) : Sings θ f :=
  fun ψ y => ride_pass (f := fun t ψ => f t ψ y) (h.eval y) ψ

end

structure Tracks (θ : K → K) (z : K → Vars) (i : Clr) : Prop where
  m (j) : Sings θ (fun t => (z t).m i j)
  f (j) : Sings θ (fun t => (z t).f i j)
  u (j) : Sings θ (fun t => (z t).u i j)

/-- A parametric or angular excursion. -/
structure Trip (d : Run T) (p : K → Camp T) (s : K → Seat)
    (l : K → K) (z : K → Vars) (θ : K → K) : Prop where
  entry (t) : t ∈ delta → Entry d (p t) (s t) (l t) (z t)
  picture : Picture p d.M θ
  lam : Arc l
  vars : Arc z
  src {i : Clr} : d.Heard i → Tracks θ z i

namespace Trip
variable {p : K → Camp T} {s : K → Seat} {l : K → K} {z : K → Vars}

theorem tracks_zero (a : Arc z) (i) : Tracks 0 z i :=
  ⟨fun j => sings_zero.mpr (a.1 i j),
    fun j => sings_zero.mpr (a.2.1 i j), fun j => sings_zero.mpr (a.2.2.1 i j)⟩

theorem flat (pic : Picture p d.M 0)
    (e : ∀ t ∈ delta, Entry d (p t) (s t) (l t) (z t)) (a : Arc l) (b : Arc z) :
    Trip d p s l z 0 :=
  ⟨e, pic, a, b, fun _ => tracks_zero b _⟩

section
variable (c : Trip d p s l z θ)
include c

theorem mic (hi : T.Play i) (g : Tracks θ z i) (j) :
    Mic d (ride θ) (tap z) i (fun _ => j) where
  play := hi
  m := ride_gem (fun _ h => (c.entry _ h).m i j) (g.m j) (fun _ h => (c.entry _ h).light.m i j)
  f := ride_gem (fun _ h => (c.entry _ h).f i j) (g.f j) (fun _ h => (c.entry _ h).light.f i j)
  u := by
    rw [← mon_zero]
    exact ride_orb (fun _ h => (c.entry _ h).u i j) (g.u j)
      (fun _ h => by rw [add_zero]; exact (c.entry _ h).light.price.2.2.1 i j)

theorem stage : Stage d (ride θ) (tap p) (tap s) (tap l) (tap z) := by
  have v := Vars.arc_iff.mp c.vars
  have pay t (h : t ∈ delta) := Vars.price_iff.mp ((c.entry _ h).light.price.mono d.M.H_pos.le)
  exact {
    toShow := Camp.Picture.show_screen c.picture (fun _ h => (c.entry _ h).dressed)
      (by kgrow [d.M.H_pos]) KBound.rfl
    entry := fun _ => c.entry _ (screenTime_delta _)
    mic := fun hi => c.mic hi.1 (c.src hi)
    lam := ride_token c.lam (fun _ h => (c.entry _ h).price_lam)
    b := ride_token v.2.2.2.2.1 (fun _ h => (pay _ h).2.2.2.2.1)
    nu := fun i => ride_token (v.2.2.2.1 i) (fun _ h => (pay _ h).2.2.2.1 i)
    geo := fun i j => ride_token (v.2.2.2.2.2.1 i j) (fun _ h => (pay _ h).2.2.2.2.2.1 i j) }

theorem carry (g : Tracks θ z i) : Tracks θ (d.output p l z) i :=
  let air j := c.stage.air fun hi => c.mic hi g j
  ⟨fun j => ride_pass (air j).m, fun j => ride_pass (air j).f, fun j => ride_orb_pass (air j).u⟩

theorem input_harm {j} (a : Sings θ (fun t => (z t).harm w j)) :
    Orb (ride θ) (d.band (tagH w)) (mon d.gain) (tap (fun t => (z t).harm w j)) :=
  ride_orb (fun _ h => (c.entry _ h).harmonic w j) a
    (fun _ h => (c.entry _ h).harm w j)

theorem cue (w) (x : Dial) : (tap p x).Cue w ↔ (p 0).Cue w :=
  Camp.screen_cue c.stage.toShade w (screenTime_delta x)

theorem carry_harm {j}
    (g : ∀ i, w i ≠ 0 → Tracks θ z i) (a : Sings θ (fun t => (z t).harm w j)) :
    Sings θ (fun t => (d.output p l z t).harm w j) := by
  by_cases yes : (p 0).Cue w
  · exact ride_orb_pass (c.stage.tremble (piece_const fun x => (c.cue w x).mpr yes)
      (fun i h => c.mic (yes.play h) (g i h)) j (c.input_harm a))
  · intro ψ
    refine (Arc.const 0).congr fun t ht => ?_
    have n : ¬(p t).Cue w := mt (Camp.screen_cue c.stage.toShade w ht).mp yes
    unfold Run.output; beta_reduce
    rw [harm_off (not_not.mp (mt (c.entry t ht).cue n))]
    rfl

end

theorem mic_all (c : Trip d p s l z 0) (hi : T.Play i) (j) :
    Mic d (ride 0) (tap z) i (fun _ => j) :=
  c.mic hi (tracks_zero c.vars i) j

theorem arc (c : Trip d p s l z 0) : Arc (d.output p l z) :=
  let out i := c.carry (tracks_zero c.vars i)
  Vars.arc_iff.mpr
    ⟨fun i j => sings_zero.mp ((out i).m j), fun i j => sings_zero.mp ((out i).f j),
      fun i j => sings_zero.mp ((out i).u j),
      fun _ => ride_token_pass (c.stage.nu_out c.mic_all),
      ride_token_pass c.stage.b_out, fun i t => ride_token_pass (c.stage.geo_out i t),
      fun w j => sings_zero.mp (c.carry_harm (fun i _ => tracks_zero c.vars i)
        (sings_zero.mpr (c.vars.2.2.2.2.2.2 w j)))⟩

end Trip

/-! ## Angular trips -/

theorem tilt_tag (d : Run T) (h : w i ≠ 0) :
    d.span (tag i) ≤ d.span (tagH w) := by
  by_cases e : i = 0
  · subst i; simp [tagH, h]
  · rw [show tag i = false by simp [tag, e]]
    exact d.span_le _

namespace Entry
variable {p : Camp T} {s : Seat} {l : K} {z : Vars} {q : ℝ}
variable (e : Entry d p s l z)
include e

theorem tracks (x : Tilt q) (le : z ≠ 0 → d.span (tag i) ≤ q) :
    Tracks x.fn (fun _ => z) i := by
  by_cases n : z = 0
  · subst z; exact ⟨fun _ _ => .const _, fun _ _ => .const _, fun _ _ => .const _⟩
  have r := fun t h => (x.range t h).mono (le n)
  exact ⟨fun j => listen_iff.mpr (e.m i j).hol _ x.arc r,
    fun j => listen_iff.mpr (e.f i j).hol _ x.arc r,
    fun j => (listen_weave.mp (e.u i j)).2 _ x.arc r⟩

theorem angular {k} (x : Tilt q) (min : Camp.beam d.M ≤ q)
    (h : z ≠ 0 → d.span k ≤ q) :
    Trip d (fun _ => p) (fun _ => s) (fun _ => l) (fun _ => z) x.fn :=
  ⟨fun _ _ => e, e.accord.picture x.arc (fun t ht => (x.range t ht).mono min),
    .const _, .const _, fun hi => e.tracks x (fun n => (hi.span k).trans (h n))⟩

theorem bandOK (min : Camp.beam d.M ≤ q) (le : z ≠ 0 → d.span (tag i) ≤ q) :
    Reel.BandOK (d.reply p l z) i q (d.band (tag i)) :=
  let ar (x : Tilt q) := (e.angular x min le).carry (e.tracks x le)
  let g j := e.air i j
  ⟨fun j => ⟨(g j).m.per here, (g j).m.left here, Tilt.hol fun x => (ar x).m j⟩,
    fun j => ⟨(g j).f.per here, (g j).f.left here, Tilt.hol fun x => (ar x).f j⟩,
    fun j => web_intro ((g j).u.lace here) (Tilt.hol fun x => (ar x).u j)⟩

theorem carrier (i) :
    Reel.BandOK (d.reply p l z) i ((d.venue s).pc i) ((d.venue s).pc i - (d.venue s).ec i) := by
  rw [d.pc, d.ec]
  exact e.bandOK (d.beam.trans (d.span_le _)) (fun _ => le_rfl)

theorem web (w j) :
    Web ((d.venue s).pw w) ((d.venue s).pw w - (d.venue s).ew w)
      ((d.venue s).pw w - (d.venue s).ew w) ((d.reply p l z).harm w j) := by
  rw [d.pw, d.ew]
  refine web_intro ((e.orb w j).lace here) (Tilt.hol fun x => ?_)
  exact (e.angular x (d.beam.trans (d.span_le _)) (fun _ => le_rfl)).carry_harm
    (fun _ h => e.tracks x (fun _ => tilt_tag d h))
    ((listen_weave.mp (e.harmonic w j)).2 _ x.arc x.range)

end Entry

end

/-!
## Preservation of helicity returns and the static subspace

Covariance for a reversing shift: this interchanges the helicities
and invokes transverse reflection.  Sign `(T.role i).parity` acts
on the returning orbital. The shift amount is π, or **any**
longitude difference in the static problem. When all shifts work,
profiles are constant and pairing the helicities kills the horizontal
moment.
-/

section

variable {d : Run T} {i : Clr} {p : Camp T} {s : Seat} {l : K} {z : Vars}
variable {w : Word} {D : List TrapD}

theorem play_live (h : i ∈ T.live) : T.Play i :=
  ((T.mem_live i).mp h).play

theorem play_added (h : i ∈ T.added) : T.Play i :=
  (T.mem_plays i).mp (Finset.mem_sdiff.mp h).1

namespace Run

/-- Admissible returning shift. -/
def Turn (d : Run T) (x : K) := x = K.pi ∨ d.rest = true

theorem pi (d : Run T) : d.Turn K.pi := .inl rfl

theorem m_reply : (d.reply p l z).m = T.mask (p.fee l z) := rfl
theorem f_reply : (d.reply p l z).f = T.mask (fun i j => nc (p.pulse l z i j)) := rfl
theorem u_reply : (d.reply p l z).u = T.mask (p.station l z) := rfl
theorem nu_reply : (d.reply p l z).nu = T.mask z.energy := rfl
theorem geo_reply : (d.reply p l z).geo i = if T.Pin i then p.moment z i else 0 := rfl
theorem harm_reply : (d.reply p l z).harm = p.tremble l z := rfl

end Run

theorem press_vert {g : Pin} (h : g 2 = 0 ∧ g 3 = 0) (T : Troupe) (i D ψ φ v) :
    T.press i D ψ g v = T.press i D φ g v := by
  suffices ∀ (a b c d e f : Orbital),
      (∑ k, g k • D⁻¹ • arr4 a b c d k) = ∑ k, g k • D⁻¹ • arr4 a b e f k from
    this ..
  intro a b c d e f
  simp only [Fin.sum_univ_four, arr4_0, arr4_1, h.1, h.2, zero_smul]

theorem across_soft {u v : Orbital} (hu : SoftZ u) (hv : SoftZ v) :
    SoftZ (across u v) :=
  hv.sub (hu.const_smul (kip2 u v))

namespace Entry
variable (e : Entry d p s l z)
include e

theorem primary (r : d.rest = true) : T.primary = true := by
  rw [e.accord.primary]
  exact Bool.eq_true_of_true_le (r ▸ d.mode.rest_le)

theorem rest (r : d.rest = true) : z.Rest := e.pool.2 r

theorem sign (hi : T.Play i) : (d.venue s).sign i = (T.role i).parity :=
  e.accord.sign hi

/-! ## Regularity from parking -/

theorem load_reg (hi : T.Play i) (j) :
    PeriodicAngle (p.load z i j) ∧ Lifts (p.load z i j) :=
  let h := (e.parking here).load (e.park_mic _ hi j)
  ⟨h.per here, h.left here⟩

theorem pulse_reg (hi : T.Play i) (j) :
    PeriodicAngle (p.pulse l z i j) ∧ Lifts (p.pulse l z i j) :=
  let h := (e.parking here).pulse (e.park_mic _ hi j)
  ⟨h.per here, h.left here⟩

theorem note_pos (hi : T.Play i) (j ψ) : 0 < p.note z i j ψ :=
  ((e.parking here).note (e.park_mic _ hi j)).pos here ψ
theorem span_pos (hi : T.Play i) (j ψ) : 0 < p.spanW z i j ψ :=
  ((e.parking here).span (e.park_mic _ hi j)).pos here ψ

theorem fan_pos (h : p.Cue w) (ψ) : 0 < p.fan z w ψ :=
  ((e.parking here).fan (piece_const fun _ => h)
    (fun _ g => e.park_mic _ (h.play g))).pos here ψ

theorem wave_soft (hi : T.Play i) (j ψ) : SoftZ (p.wave z i j ψ) :=
  (((e.parking here).wave (e.park_mic _ hi j)).band here ψ).softZ

theorem call_soft (hi : T.Play i) (h : Short D) (j ψ) :
    SoftZ (p.call l z D i j ψ) :=
  (((e.parking here).call (e.park_mic _ hi j) h).band here ψ).softZ

theorem poke_soft (hi : T.Play i) (j ψ) : SoftZ (p.poke z i j ψ) :=
  (((e.parking here).poke (e.park_mic _ hi j)).band here ψ).softZ

/-! ## Covariance -/

section
variable {x : K} (h : d.Turn x)
include h

theorem free : T.Free x := Or.imp id e.primary h

theorem mass (i j ψ) : z.m i j.rev (ψ + x) = z.m i j ψ := by
  refine Eq.trans ?_ ((e.fit.m i).flip j ψ)
  rcases h with rfl|r
  · rfl
  · rw [(e.rest r).m i _ (ψ + x), (e.rest r).m i _ (ψ + K.pi)]

theorem freq (i j ψ) : z.f i j.rev (ψ + x) = z.f i j ψ := by
  refine Eq.trans ?_ ((e.fit.f i).flip j ψ)
  rcases h with rfl|r
  · rfl
  · rw [(e.rest r).f i _ (ψ + x), (e.rest r).f i _ (ψ + K.pi)]

variable (hi : T.Play i)
include hi

theorem state (j ψ) :
    Wing 1 (T.role i).parity (z.u i j ψ) (z.u i j.rev (ψ + x)) := by
  have g := wings_of_reg (e.fit.u i) j ψ
  rw [e.sign hi] at g
  rcases h with rfl|r
  · exact g
  · rw [(e.rest r).u i _ (ψ + K.pi)] at g
    rw [(e.rest r).u i _ (ψ + x)]; exact g

theorem base (ψ) : Wing 1 (T.role i).parity (p.u i ψ) (p.u i (ψ + x)) := by
  rw [e.std.u_free (e.free h) hi]
  exact Wing.centered 1 (e.std.centered hi _)

theorem load (j ψ) : p.load z i j.rev (ψ + x) = p.load z i j ψ :=
  congrArg₂ (· + ·) (e.std.m_free (e.free h) hi ψ) (e.mass h i j ψ)

theorem note (j ψ) : p.note z i j.rev (ψ + x) = p.note z i j ψ :=
  congrArg₂ (· + ·) (e.std.f_free (e.free h) hi ψ) (e.freq h i j ψ)

theorem spanD (j ψ) : p.spanD z i j.rev (ψ + x) = p.spanD z i j ψ :=
  congrArg _ (e.note h hi j ψ)

theorem spanW (j ψ) : p.spanW z i j.rev (ψ + x) = p.spanW z i j ψ :=
  congrArg _ (e.note h hi j ψ)

theorem wave (j ψ) :
    Wing 1 (T.role i).parity (p.wave z i j ψ) (p.wave z i j.rev (ψ + x)) := by
  have s := e.std.soft hi ψ
  have t := (e.u_band i j ψ).softZ
  have v := e.base h hi ψ
  have b := v.across (e.state h hi j ψ) (T.parity i) s t
  simp only [Camp.wave, Camp.tangent, b.kip b (T.parity i) (across_soft s t) (across_soft s t)]
  exact b.add (v.smul _)

theorem poke (j ψ) :
    Wing 1 (T.role i).parity (p.poke z i j ψ) (p.poke z i j.rev (ψ + x)) := by
  unfold Camp.poke
  rw [e.spanD h hi]
  have g := (e.wave h hi j ψ).press (e.wave_soft hi j ψ) T i (p.spanD z i j ψ) ψ (z.geo i)
  rcases h with rfl|r
  · exact g
  · rw [press_vert ((e.rest r).geo i) T i _ (ψ + x) (ψ + K.pi)]
    exact g

omit hi in
theorem sky {c u v a} (ha : 0 < a) (hu : SoftZ u) (hv : Wing 1 c u v)
    (D r ψ) :
    Wing 1 c (p.sky l z D r a ψ u) (p.sky l z D r a (ψ + x) v) := by
  have f (S) (play : ∀ i ∈ S, T.Play i) :
      Wing 1 c (p.cloud z S D r a ψ u) (p.cloud z S D r a (ψ + x) v) :=
    hv.mass D r ψ Fin.revPerm ha.ne' hu fun i g j φ =>
      let b := play i g
      ⟨(e.span_pos b j φ).ne', e.wave_soft b j φ, e.wave_soft b j φ,
        e.spanW h b j φ, e.load h b j φ, e.wave h b j φ, e.wave h b j φ⟩
  exact (f _ (fun _ => play_live)).add ((f _ (fun _ => play_added)).smul l)

theorem call (D j ψ) :
    Wing 1 (T.role i).parity (p.call l z D i j ψ) (p.call l z D i j.rev (ψ + x)) := by
  unfold Camp.call
  rw [e.spanW h hi]
  exact e.sky h (e.span_pos hi j ψ) (e.wave_soft hi j ψ) (e.wave h hi j ψ) ..

theorem poise (j ψ) : p.poise z i j.rev (ψ + x) = p.poise z i j ψ :=
  congrArg KC.re ((e.wave h hi j ψ).kip (e.poke h hi j ψ) (T.parity i)
    (e.wave_soft hi ..) (e.poke_soft hi ..))

theorem invoice (short : Short D) (j ψ) :
    p.invoice l z D i j.rev (ψ + x) = p.invoice l z D i j ψ :=
  congrArg KC.re ((e.wave h hi j ψ).kip (e.call h hi D j ψ) (T.parity i)
    (e.wave_soft hi ..) (e.call_soft hi short ..))

omit hi in
theorem noise (r ψ) : p.noiseDelta l z r (ψ + x) = p.noiseDelta l z r ψ := by
  have b {S} {m : Chorus}
      (src : ∀ i ∈ S, ∀ j : Fin 2, (∀ φ, m i j.rev (φ + x) = m i j φ) ∧
        PeriodicAngle (m i j) ∧ Lifts (m i j)) :
      p.chorus S m r (ψ + x) = p.chorus S m r ψ := by
    refine Finset.sum_congr rfl fun i g => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨_, r1, r2⟩ := src i g j.rev
    refine (congrFun (p.classic_shift _ _ r1 r2 x).symm ψ).trans ?_
    rw [funext (src i g j).1]
  unfold Camp.noiseDelta
  rw [b (m := z.m), b (m := p.load z)]
  · exact fun i g j => ⟨e.load h (play_added g) j, e.load_reg (play_added g) j⟩
  · exact fun i _ j => ⟨e.mass h i j, (e.m i j).periodic, (e.m i j).lifts⟩

theorem discord (j ψ) : p.discord z i j.rev (ψ + x) = p.discord z i j ψ := by
  unfold Camp.discord
  rw [e.freq h, e.std.h_free (e.free h) hi]

theorem fee (j ψ) : p.fee l z i j.rev (ψ + x) = p.fee l z i j ψ := by
  unfold Camp.fee Camp.raise Camp.errorNu
  rw [e.noise h, e.std.cost_free (e.free h) hi, e.invoice h hi .nil,
    e.poise h hi, e.discord h hi, e.note h hi]

theorem pulse (j ψ) : p.pulse l z i j.rev (ψ + x) = p.pulse l z i j ψ := by
  unfold Camp.pulse Camp.bumpAt Camp.errorNu
  rw [e.load h hi, e.note h hi, e.invoice h hi .s1, e.poise h hi, e.discord h hi,
    e.mass h, e.freq h, e.std.bump_free (e.free h) hi, e.std.m_free (e.free h) hi,
    e.std.f_free (e.free h) hi, e.std.raised_free (e.free h) hi]

theorem clock (j ψ) : nc (p.pulse l z i j.rev) (ψ + x) = nc (p.pulse l z i j) ψ := by
  obtain ⟨r, t⟩ := e.pulse_reg hi j.rev
  refine (congrFun (nc_shift r t x).symm ψ).trans ?_
  rw [funext (e.pulse h hi j)]

theorem station (j ψ) :
    Wing 1 (T.role i).parity (p.station l z i j ψ) (p.station l z i j.rev (ψ + x)) := by
  have v := e.base h hi ψ
  have u := e.wave h hi j ψ
  have r := (e.poke h hi j ψ).sub ((e.call h hi [] j ψ).sub (u.smul (p.cost i ψ)))
  have a := e.std.soft hi ψ
  have b := e.wave_soft hi j ψ
  have c := (e.poke_soft hi j ψ).sub
    ((e.call_soft hi .nil j ψ).sub (b.const_smul (p.cost i ψ)))
  simp only [Camp.station, e.std.cost_free (e.free h) hi]
  exact (v.across (u.across r (T.parity i) b c) (T.parity i) a (across_soft b c)).add
    (v.alongside (e.state h hi j ψ) (T.parity i) a (e.u_band i j ψ).softZ)

omit hi

theorem m_return (i j ψ) :
    (d.reply p l z).m i j.rev (ψ + x) = (d.reply p l z).m i j ψ := by
  rw [Run.m_reply, Troupe.mask]; split
  · next g => exact e.fee h g ..
  · rfl

theorem f_return (i j ψ) :
    (d.reply p l z).f i j.rev (ψ + x) = (d.reply p l z).f i j ψ := by
  rw [Run.f_reply, Troupe.mask]; split
  · next g => exact e.clock h g ..
  · rfl

theorem u_return (i j ψ) :
    Wing 1 ((d.venue s).sign i) ((d.reply p l z).u i j ψ)
      ((d.reply p l z).u i j.rev (ψ + x)) := by
  rw [Run.u_reply, Troupe.mask]; split
  · next g => rw [e.sign g]; exact e.station h g ..
  · exact .zero

end

/-! ### Returning harmonics -/

theorem fan (w ψ) : p.fan z w (ψ + K.pi) = p.fan z w ψ :=
  T.blend_half (fun _ hi => e.note d.pi hi) ..

theorem pitch (w ψ) : p.pitch l z w (ψ + K.pi) = p.pitch l z w ψ := by
  unfold Camp.pitch
  rw [e.noise d.pi, e.fan, Troupe.blend_half]
  intro i hi j φ
  beta_reduce
  rw [e.note d.pi hi, e.discord d.pi hi, e.std.cost_free T.pi hi]

theorem wings (w) : Wings 1 ((d.reply p l z).harm w) := by
  by_cases n : z.harm w = 0
  · rw [harm_off n]; exact .zero
  have c := e.cue n
  intro j ψ
  have u := wings_of_reg (e.fit.harm w) j ψ
  have soft := ((lace (e.harmonic w j)).band ψ).softZ
  simp only [Run.harm_reply, Camp.tremble, e.fan, e.pitch]
  refine (u.smul _).sub (e.sky d.pi ?_ soft u ..)
  exact div_pos (e.std.Rpos _) (K.sqrt_pos.mpr (mul_pos (e.std.Rpos _) (e.fan_pos c ψ)))

/-! ## Output membership -/

theorem fit_reply : (d.venue s).Fit (d.reply p l z) where
  m i := ⟨(e.carrier i).m, e.m_return d.pi i⟩
  f i := ⟨(e.carrier i).f, e.f_return d.pi i⟩
  u i := ⟨(e.carrier i).u, fun j ψ => Wing.flip_iff.mp (e.u_return d.pi i j ψ)⟩
  off {i} h := by
    have n : ¬T.Play i := mt (e.accord.play i).mpr h
    simp [Run.m_reply, Run.f_reply, Run.u_reply, Run.nu_reply, Troupe.mask, n]
  geo {i} h := by
    rw [Run.geo_reply, ite_eq_right (mt (e.accord.pin i).mpr h)]
  shot h := e.fit.shot (fun g => h (harm_off g))
  harm w := ⟨e.web w, fun j ψ => Wing.flip_iff.mp (e.wings w j ψ)⟩
  lifts := e.lifts
  mean i j := by
    rw [Run.f_reply, Troupe.mask]
    split
    · exact mean_nc _
    · exact integralZ_zero _

/- For a horizontal column, reflection with no angle change
causes a sign. -/

omit e in
private theorem odd_dial {u v c} (h : Wing 1 c u v) (s : SoftZ u) (i D ψ)
    {k} (hk : k = 2 ∨ k = 3) :
    Wing 1 c (T.dial i D ψ k u) (-(T.dial i D ψ k v)) := by
  have neg : axisSign 1 (pinAxis k) = -1 := by rcases hk with rfl|rfl <;> rfl
  unfold Troupe.dial
  rw [Wing, h.eq, pinLead_smul _ _ _ _ _ (soft_mirror _ s),
    mirror_pinLead _ _ _ _ _ _ s, neg, neg_one_smul, smul_neg]

variable (r : d.rest = true)
include r

theorem moment_zero (hi : T.Play i) {k} (hk : k = 2 ∨ k = 3) :
    p.moment z i k = 0 := by
  rw [Camp.moment, Fin.sum_univ_two, ← integralZ_add]
  refine Eq.trans (integralZ_congr (g := fun _ => 0) ?_) (integralZ_zero _)
  intro ψ _
  dsimp only
  have h : d.Turn 0 := .inr r
  have u := e.wave h hi 0 ψ
  have m := e.load h hi 0 ψ
  have g := e.spanD h hi 0 ψ
  rw [add_zero, show (0 : Fin 2).rev = 1 from rfl] at u m g
  have s := e.wave_soft hi 0 ψ
  have b := odd_dial (T := T) u s i (p.spanD z i 0 ψ) ψ hk
  rw [m, g, ← u.kip b (T.parity i) s (soft_pinLead _ _ _ _ _ s),
    kip2_neg_right, KC.neg_re, mul_neg, neg_add_cancel]

theorem rest_reply : (d.reply p l z).Rest where
  m i j ψ := by
    have w (x) := e.m_return (x := x) (.inr r) i j.rev 0
    simp only [Fin.rev_rev, zero_add] at w
    rw [w ψ, w 0]
  f i j ψ := by
    have w (x) := e.f_return (x := x) (.inr r) i j.rev 0
    simp only [Fin.rev_rev, zero_add] at w
    rw [w ψ, w 0]
  u i j ψ := by
    have w (x) := (e.u_return (x := x) (.inr r) i j.rev 0).eq
    simp only [Fin.rev_rev, zero_add] at w
    rw [w ψ, w 0]
  geo i := by
    rw [Run.geo_reply]
    split
    · next h => exact ⟨e.moment_zero r h.live.play (.inl rfl),
        e.moment_zero r h.live.play (.inr rfl)⟩
    · exact ⟨rfl, rfl⟩
  harm := funext fun w => harm_off (congrFun (e.rest r).harm w)

omit r in
theorem reply_pool : d.pool s (d.reply p l z) :=
  ⟨e.fit_reply, e.rest_reply⟩

end Entry

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft
