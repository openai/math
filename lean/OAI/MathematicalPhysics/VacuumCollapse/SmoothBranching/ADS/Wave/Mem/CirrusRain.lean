module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalOrdinary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Reel.Nimbus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Sweep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolGong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline

/-!
# Principal equations along sky scaling

See ADS (ordinary variations).
When prescribed mass changes, factoring out the corresponding
scaling induces a change in relative strength of the external
potential. Here we isolate the latter variation.

Scope: at a single ordinary principal seat as used for that
argument. Fixed reel p with `Reel.Reach`; fixed sky W with
`Reel.Cloth`. We work in the price field K. Scale the sky by
1+t. Compare:

* the derivative of the principal solution;
* response of the principal equations (free ν; level b
  held, not free) to a change of sky modulo its ring mean.

We identify the scaling derivative with **a difference of two
probe responses**. These are

* sky: right hand side in the m-row equal to −(W − ring mean W);
* tap: same with constant −1.

In the m-row the external field enters with plus sign, and the
level with minus sign. The scaling derivative equals response
to sky − δ tap, with δ the drift of the level after subtracting
the sky-mean change. This comparison refers to profiles (waves
transversally), and ν. Hence `Reel.SkyMatch`. Both δ and the ν
derivatives (divided by their frequencies) cost only 1/k with
haze budget; k is the large signed longitudinal parameter
(`p.k`, manuscript K).

This is for use with *other* arguments: for instance one can
invoke cancellations for modulations summed over species along
scaling, transferring such cancellations to sky up to a term
controlled by the constant tap. It's not a separate proof
of the full density comparison or the return to prescribed
frequencies.

Route to `Reel.Nimbus`, our assembly contract:

* `Mist` part is quite general.
  Start with exact stationarity all along the scaling, and
  solvability with estimates for the linearization at the
  central scale. Align phases to read the moving solution in
  fixed chart coordinates. Accounting separately for the level,
  the result satisfies our fixed equation with RHS *exactly*
  a combination of the two probe forcings (`Mist.aligned_j`).
  Thus the chart derivative is the corresponding linear
  response — we show this with a quadratic remainder
  estimate from analyticity, so no need to know that our
  chart path derivative is already in the domain of uniqueness.
  Undoing the phase to first order gives `Mist.reading`.
* `NimbusProof`: ordinary principal theory gives such a path;
  sharp fog estimates along it (`Mem.Principal.Sweep`) also
  control the drift and ν slope. Key cancellation in `shift_cost`:
  in rate × frequency modulation factor, −σᵢ k times the
  change in that factor balances the varying mean-free part
  of the normalized light (`Reel.screen` approximation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Request] [Design] [Block] [Loom]

def Seat.cloud (s : Seat) (x : K → Vars) (t : K) : Seat :=
  { s with W := (1 + t) • s.W, base := x t }

/-- A leading solution path `x` with linear estimates at the original seat. -/
structure Mist (s : Seat) (M : Meter) (x : K → Vars) : Prop where
  zero : x 0 = s.base
  arc : Arc x
  cabin : s.Cabin M true auxTop false false
  here (t) : t ∈ delta →
    let b := s.cloud x t
    b.Sound M.primary M.r M.sat
  solves (t) : t ∈ delta →
    let b := s.cloud x t
    b.jCore false 0 b.base = 0 ∧ ∀ {i}, b.Active i → ∀ j ψ, b.transverseForce 0 b.base i j ψ = 0

  half (t) : t ∈ delta → (x t).turn K.pi = x t
  energy (t) : t ∈ delta → (x t).energy = s.base.energy
  mean (t) : t ∈ delta → ∀ i j,
    integralZ circleZ ((x t).f i j) = integralZ circleZ (s.base.f i j)

/-- Level drift after subtracting the varying sky mean. -/
def Seat.vapor (s : Seat) (x : K → Vars) (t : K) :=
  (x t).b - s.base.b - t * integralZ circleZ s.toMenu.rimLight

namespace Mist

variable {s : Seat} {M : Meter} {x : K → Vars} (H : Mist s M x)

section
open scoped RealArith
variable [ArcTheory]

/-! ## Taking linear response from an equation with quadratic error -/

local notation "pool" => s.Pool M auxTop false
local notation "J" => s.j false 0
local notation "R" => s.resolvent false
local notation "E" => s.rem false 0

variable (c : s.Cabin M true auxTop false false)

include c

open Engine

private theorem inverse_cost {y} (hy : pool y) {q} (b : Price q (s.jac false y)) :
    Price (q - 20) y := by
  have g := c.ker.jac_pool hy
  have b := c.bound (c.ker.ball g (c.crude g b).2.toBox)
  rw [c.ker.inv_left hy] at b
  exact b.mono (by rarith [c.good.ledger, M.totals auxTop])

/-- Quadratic remainder along a line in the unit domain. -/
private theorem line {y} (hy : pool y) (small : Price 10 y) {q} (hq : 0 < q)
    {t : K} (ht : Price q t) : Price (-10 + 2 * q) (E (t • y) - E 0) := by
  have ball (a : K) (ha : a ∈ delta) : M.Ball (-M.H) (a • y) :=
    ((c.crude hy small).1.smul ha.price).mono (by rarith [c.good.ledger])
  have arc : ArcBall (Wallet.cash _) (-10) (fun a => E (a • y)) :=
    ⟨c.ker.arc_rem (.const 0) (.gsmul .id (.const _))
      (fun a ha => ⟨.zero, hy.smul _, ball a ha⟩),
     fun a ha =>
       (c.ker.rem .zero (hy.smul _) (ball a ha)).2.1.load.price.mono
         (by rarith [c.good.ledger, M.totals auxTop])⟩
  have d : difZ (fun (a : K) => E (a • y)) 0 1 = 0 := by
    have l : HasDifZ (fun (a : K) => s.jac false (a • y)) 0 1 (s.jac false y) := by
      simp_rw [c.ker.jac_smul hy]
      intro q
      exact ⟨0, fun a _ ha => by simp [ha]⟩
    have k := (arc.hasDifZ zero_mem_delta).add l
    apply add_eq_right (b := s.jac false y) |>.mp
    symm
    apply HasDifZ.difZ (f := J) (x := 0) (v := y)
    apply hasDifZ_line_iff.mp
    simpa [Seat.rem] using k
  simpa only [d, zero_smul, smul_zero, sub_zero] using (arc.second hq ht).price

/-- Read the derivative by inserting the displaced charts. The price argument
doesn't need a separate estimate for the Jacobian itself. -/
private theorem response {z : K → Vars} (hz : ArcBall (Wallet.cash _) (-10) z)
    (zero : z 0 = 0) {Y U} (hY : pool Y) (hU : pool U) (cost : Price 0 U)
    {f} (hf : ArcBall (Wallet.cash K) (-10) f)
    (eqn : ∀ t ∈ delta, pool (z t) ∧ J (z t) = t • Y - f t • U) :
    difZ z 0 1 = R Y - difZ f 0 1 • R U := by
  let y := R Y - difZ f 0 1 • R U
  have fit : pool y := (c.ker.inv_pool hY).sub ((c.ker.inv_pool hU).smul _)
  have jac : s.jac false y = Y - difZ f 0 1 • U := by
    unfold y
    rw [c.ker.jac_sub (c.ker.inv_pool hY) ((c.ker.inv_pool hU).smul _),
        c.ker.jac_smul (c.ker.inv_pool hU), c.ker.inv_right hU, c.ker.inv_right hY]

  apply eq_of_price
  intro p
  obtain ⟨q, hq, l⟩ : ∃ q, (20 : ℝ) < q ∧ p + 70 ≤ q := ⟨max 21 (p + 70),
    lt_of_lt_of_le (by norm_num) (le_max_left ..), le_max_right ..⟩
  let t := mon q
  have ht : Price q t := .mon _
  have pos : 0 < q := lt_trans (by norm_num) hq
  obtain ⟨g, e⟩ := eqn t (ht.high pos)
  have rem : Price (p + q + 20) (E (z t) - E 0) := by
    have b := (hz.first pos ht).price
    rw [zero, sub_zero] at b
    have d := line c (g.smul (mon (q - 20))⁻¹)
      (((ExactPrice.mon _).inv.price.smul b).mono (by rarith))
      (sub_pos.mpr hq) (.mon _)
    rw [smul_inv_smul₀ (mon_pos _).ne'] at d
    exact d.mono (by rarith [l])
  have err : Price (p + q + 20) (s.jac false (z t - t • y)) := by
    rw [c.ker.jac_sub g (fit.smul _), c.ker.jac_smul fit, jac]
    have b := (hf.second pos ht).price.smul cost
    have base := (eqn _ zero_mem_delta).2
    rw [zero] at base
    rw [Seat.rem, Seat.rem, e, base, c.ker.jac_zero] at rem
    convert rem.neg.sub (b.mono (by rarith [l])) using 1
    rw [smul_eq_mul, sub_smul, sub_smul, ←smul_smul, smul_sub, zero_smul, zero_smul]
    abel
  have b := inverse_cost c (g.sub (fit.smul _)) err
  have a := (hz.second pos ht).price
  rw [zero, sub_zero] at a
  have d := (a.sub_symm.mono (by rarith [l])).sub_trans b
  rw [←smul_sub] at d
  have d := (ExactPrice.mon q).inv.price.smul d
  rw [inv_smul_smul₀ (mon_pos _).ne'] at d
  exact d.mono (by rarith)

end

/-! ## Aligning two waves

Given the old wave and the new wave, to put the latter in
the former's chart we multiply by a phase formed from the overlap.
-/

section
omit [Request] [Design] [Block] [Loom]
variable [Zoom]

def paint (a : KC) := a.abs • a⁻¹

lemma paint_mul {a} (ha : a ≠ 0) : paint a * a = a.abs := by
  rw [paint, KC.smul_def, mul_assoc, inv_mul_cancel₀ ha, mul_one]

lemma paint_abs {a} (ha : a ≠ 0) : (paint a).abs = 1 := by
  rw [paint, KC.smul_def, KC.abs_mul, KC.abs_inv, KC.abs_ofK,
    abs_of_nonneg (KC.abs_nonneg a), mul_inv_cancel₀]
  simpa

theorem paint_arc [ArcTheory] [ElemTheory] {f : K → KC} (hf : Arc f)
    (he : ∀ t ∈ delta, ExactPrice 0 (f t)) : Arc (fun t => paint (f t)) := by
  have a : Arc (fun t => (f t).normSq) := by
    simp_rw [KC.normSq_apply]
    exact (hf.re.pow _).add (hf.im.pow _)
  exact (a.sqrt (he _ zero_mem_delta).normSq.low (fun _ h =>
    (he _ h).normSq.price.sub (he _ zero_mem_delta).normSq.price)).smul
      (hf.inv (fun _ h => (he _ h).price) (he _ zero_mem_delta).low)

theorem paint_ribbon [ArcTheory] [ElemTheory] {p} {f : K → KC} (hf : Ribbon p f)
    (he : ∀ ψ, ExactPrice 0 (f ψ)) : Ribbon p (fun ψ => paint (f ψ)) where
  lifts := hf.lifts.norm.smul (hf.lifts.inv (fun _ _ => (he _).ne_zero))
  periodic ψ _ h := congrArg paint (hf.periodic ψ h)
  hol ψ _ a ha := paint_arc (hf.hol ψ a ha) (fun _ _ => he _)

end

section
omit [Loom]

/-- The chart component. -/
def edge (u v : Orbital) :=
  paint (kip2 u v) • across u v

lemma along {u} (hu : kip2 u u = 1) (v : Orbital) :
    alongside u (edge u v) = 0 := by
  rw [alongside, edge, kip2_smul_right, across, kip2_sub_right, alongside,
    kip2_smul_right, hu, mul_one, sub_self, mul_zero, zero_smul]

lemma paint_unit {a : KC} (ha : a ≠ 0) : conj (paint a) * paint a = 1 := by
  rw [mul_comm, KC.mul_conj, ←KC.sq_abs, paint_abs ha, one_pow, KC.ofK_one]

lemma restore {u v : Orbital} (hu : kip2 u u = 1) (hv : kip2 v v = 1)
    (h : kip2 u v ≠ 0) :
    let a := across u (edge u v)
    a + (1 - (kip2 a a).re).sqrt • u = paint (kip2 u v) • v := by
  have n : kip2 (edge u v) (edge u v) = 1 - ((kip2 u v).normSq : KC) := by
    rw [edge, kip2_smul_left, kip2_smul_right, ← mul_assoc, paint_unit h, one_mul,
      across, alongside, kip2_sub_left, kip2_smul_left, kip2_sub_right, kip2_smul_right,
      kip2_sub_right, kip2_smul_right, hu, hv, ←kip2_conj_symm v u, KC.mul_conj]
    ring
  dsimp only
  rw [across, along hu, sub_zero, n, KC.sub_re, KC.one_re, KC.ofK_re, sub_sub_cancel]
  rw [edge, across, alongside, smul_sub, smul_smul, paint_mul h]
  have sm (b : K) : (b : KC) • u = b • u := by
    funext y
    exact (KC.smul_def ..).symm
  rw [sm]
  exact sub_add_cancel ..

/-- Geometry at a fixed longitude, for one wave component. -/
structure Pair (u : Orbital) (v : K → Orbital) : Prop where
  zero : v 0 = u
  arc : Arc v
  price (t) : t ∈ delta → Price 0 (v t)
  integrable (t) : t ∈ delta → IntegrableZ (v t) volumeZ
  unit : (∀ t ∈ delta, kip2 (v t) (v t) = 1) ∨ (∀ t ∈ delta, v t = 0)

namespace Pair
variable {u v} (g : Pair u v) {t : K}
include g

lemma split : kip2 u u = 1 ∨ u = 0 := by
  rw [←g.zero]; exact g.unit.imp (· _ zero_mem_delta) (· _ zero_mem_delta)

lemma across_self : across u u = 0 := by
  rcases g.split with h | h <;> simp [across, alongside, h]

lemma along : alongside u (edge u (v t)) = 0 := by
  rcases g.split with h | h
  · exact Mist.along h _
  · simp [alongside, h]

lemma edge_zero : edge u (v 0) = 0 := by
  rw [g.zero, edge, g.across_self, smul_zero]

lemma price₀ : Price 0 u := g.zero ▸ g.price _ zero_mem_delta
lemma int₀ : IntegrableZ u volumeZ := g.zero ▸ g.integrable _ zero_mem_delta

variable [KIPTheory]

omit [KIPTheory] in
lemma price_norm (ht : t ∈ delta) : Price 0 (knorm2 (v t)) := by
  rw [knorm2, ←kip2_re]
  rcases g.unit with h | h
  · simpa [h _ ht] using Price.one
  · simp [h _ ht]

lemma price_ip (ht : t ∈ delta) : Price 0 (kip2 u (v t)) := by
  simpa only [add_zero] using g.int₀.price_kip2 (g.integrable t ht)
    (g.zero ▸ g.price_norm zero_mem_delta) (g.price_norm ht)

lemma arc_ip : Arc (fun t => kip2 u (v t)) :=
  arc_kip2 (.const _) g.arc (fun _ _ => g.int₀) g.integrable

variable [ArcTheory]

lemma exact_ip (h : kip2 u u = 1) (ht : t ∈ delta) : ExactPrice 0 (kip2 u (v t)) := by
  have d := g.arc_ip.high_sub (fun _ => g.price_ip) ht zero_mem_delta
  rw [g.zero, h] at d
  simpa only [add_sub_cancel] using ExactPrice.one.add d

omit [ArcTheory] in
lemma price_edge (ht : t ∈ delta) : Price 0 (edge u (v t)) := by
  have e : Price 0 (paint (kip2 u (v t))) := by
    by_cases p : kip2 u (v t) = 0
    · simp [p, paint]
    · rw [←price_norm_iff, paint_abs p]; exact .one
  have b : Price 0 (alongside u (v t)) := fun y =>
    by simpa only [add_zero] using! (g.price_ip ht).mul (g.price₀ y)
  have d := (g.price _ ht).sub b
  exact fun y => by simpa only [add_zero] using! e.mul (d y)

variable [ElemTheory]

lemma arc_paint : Arc (fun t => paint (kip2 u (v t))) := by
  rcases g.split with h | h
  · exact paint_arc g.arc_ip (fun _ => g.exact_ip h)
  · simp [h, Arc.const]

lemma arc_edge : Arc (fun t => edge u (v t)) :=
  fun y => g.arc_paint.mul ((g.arc y).sub (g.arc_ip.mul (.const _)))

/-- Undoing the phase to first order. -/
lemma read (dv : Orbital) (d : ∀ y, HasDifZ (fun t => v t y) 0 1 (dv y)) (y) :
    HasDifZ (fun t => edge u (v t) y) 0 1 (across u dv y) := by
  have ip : HasDifZ (fun t => kip2 u (v t)) 0 1 (kip2 u dv) := by
    have e := hasDifZ_kip2_arc (.const u) g.arc (fun _ _ => g.int₀)
      g.integrable zero_mem_delta 1
    simp_rw [fun y => (d y).difZ, difZ_const] at e
    exact e.congr_value (show kip2 0 _ + _ = _ by simp)
  have j : HasDifZ (fun t => across u (v t) y) 0 1 (across u dv y) := by
    have k := ip.mul (HasDifZ.const (u y))
    rw [mul_zero, add_zero] at k
    exact (d y).sub k
  apply ((g.arc_paint.hasDifZ zero_mem_delta 1).mul j).congr_value
  rw [g.zero, g.across_self, Pi.zero_apply, mul_zero, zero_add]
  rcases g.unit with h | h
  · have eu := h _ zero_mem_delta
    rw [g.zero] at eu
    simp [eu, paint]
  · have o : across u dv y = 0 := j.uniq ((HasDifZ.const (across u u y)).congr (by
      filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] with t ht
      rw [h _ ht, show u = 0 from g.zero ▸ h _ zero_mem_delta]))
    rw [o, mul_zero]

end Pair

end

/-! ## The aligned increment -/

def ink (s : Seat) (v : Vars) : Vars :=
  { v - s.base with
    u := fun i j ψ => edge (s.base.u i j ψ) (v.u i j ψ)
    b := 0 }

local notation "step(" t ")" => ink s (x t)
local notation "wave0" i : max j : max ψ : max => s.base.u i j ψ
variable {t : K}
include H

section
variable [IntegrationTheory]

lemma pair (i j ψ) : Pair (wave0 i j ψ) (fun t => (x t).u i j ψ) where
  zero := by rw [H.zero]
  arc := H.arc.2.2.1 i j ψ
  price _ ht := (H.here _ ht).u i j ψ
  integrable _ ht := (((H.here _ ht).shape.u i).web j |>.band ψ).softZ.integrableZ
  unit := by
    by_cases a : s.Active i
    · exact .inl (fun _ ht => (H.here _ ht).unit a _ _)
    · exact .inr fun t ht => congrFun (congrFun ((H.here _ ht).shape.off a).2.2.1 j) ψ

lemma step_zero : step(0) = 0 := by
  apply Vars.ext
  all_goals dsimp only [ink]
  all_goals first
    | rfl
    | exact funext fun i => funext fun j => funext fun ψ => (H.pair i j ψ).edge_zero
    | rw [H.zero, sub_self]

omit [IntegrationTheory] in
lemma step_dark {i} (hi : ¬ s.Active i) :
    step(t).u i = 0 := by
  have u := (H.cabin.shape.off hi).2.2.1
  funext j ψ
  change edge (wave0 i j ψ) _ = 0
  rw [u]
  simp [edge, paint]

open Engine

omit [IntegrationTheory] in
lemma path : ArcBall (Wallet.cash _) (-10) x :=
  ⟨H.arc, fun _ ht => (H.here _ ht).rough.1⟩

omit [IntegrationTheory] in
lemma half_wave (ht : t ∈ delta) (i) (j : Fin 2) (ψ) :
    (x t).u i j.rev (ψ + K.pi) = (x t).u i j ψ := by
  have b := congrArg (fun z => z.u i j (ψ + K.pi)) (H.half t ht)
  dsimp only [Vars.turn] at b
  rw [add_sub_cancel_right] at b
  rw [b]
  have a : (x t).u i 0 = (x t).u i 1 := ((H.here t ht).twin i).2.2
  fin_cases j
  · exact congrFun a.symm _
  · exact congrFun a _

variable [KIPTheory] [ArcTheory] [ElemTheory]

lemma step_arc : ArcBall (Wallet.cash _) (-10) (fun t => step(t)) where
  arc := by
    obtain ⟨a, b, _, c, _, d, e⟩ := H.arc.gsub (.const s.base)
    exact ⟨a, b, fun i j ψ => (H.pair i j ψ).arc_edge, c, .const _, d, e⟩
  bound t ht := by
    obtain ⟨a, b, _, c, _, d, e⟩ := (H.path.bound _ ht).price.sub H.cabin.rough.1
    exact ⟨a, b, fun i j ψ => ((H.pair i j ψ).price_edge ht).mono (by norm_num), c, .zero, d, e⟩

omit H [Loom] [IntegrationTheory] [KIPTheory] in
lemma edge_reg [RibbonTheory] {p e : ℝ} {a : K} {u v : Sheets}
    (b : Sheets.Reg p e a u) (d : Sheets.Reg p e a v)
    (half₁ : ∀ (j : Fin 2) ψ, u j.rev (ψ + K.pi) = u j ψ)
    (half₂ : ∀ (j : Fin 2) ψ, v j.rev (ψ + K.pi) = v j ψ)
    (h : ∀ (j : Fin 2) ψ, ExactPrice 0 (kip2 (u j ψ) (v j ψ))) :
    Sheets.Reg p e a (fun j ψ => edge (u j ψ) (v j ψ)) where
  web j :=
    let ip := (b.web j).kip2 (d.web j)
    (paint_ribbon ip (h j)).smul_web ((d.web j).sub (ip.smul_web (b.web j)))
  flip j ψ y := by
    have f := b.flip j ψ y
    have g := d.flip j ψ y
    rw [half₁] at f
    rw [half₂] at g
    rw [half₁, half₂]
    simp only [edge, across, alongside, Pi.smul_apply, Pi.sub_apply, f, g]
    rw [smul_comm a, smul_sub a, smul_comm a]

omit H [IntegrationTheory] [KIPTheory] [ArcTheory] [ElemTheory] in
lemma uniform_shape (v : Venue) {b z}
    (h : Venue.Shape {v with board := b} z)
    (ha : b.Active = v.board.Active) (hp : b.Pin = v.board.Pin)
    (none : z.harm = 0) : v.Shape z :=
  { h with
    off := fun hi => h.off (ha.symm ▸ hi)
    geo := fun hi => h.geo (hp.symm ▸ hi)
    shot := fun hw => (hw (congrFun none _)).elim }

lemma step_pool [RibbonTheory] (ht : t ∈ delta) : s.Pool M auxTop false (step(t)) := by
  let v := s.venue M.r M.sat M.r
  suffices g : v.Fit (step(t)) from ⟨g.mono H.cabin.width.1, by simp⟩
  have b := H.cabin.shape
  have d : v.Shape (x t) :=
    uniform_shape v (b := (s.cloud x t).board) (H.here _ ht).shape rfl rfl (H.here _ ht).harm
  have k := d.sub b
  constructor
  case mean =>
    intro i j
    exact (integralZ_sub _ ((x t).f i j) _).trans (sub_eq_zero.mpr (H.mean _ ht i j))
  refine {k with
    u := ?wave
    off := fun h => ⟨(k.off h).1, (k.off h).2.1, H.step_dark h, (k.off h).2.2.2⟩ }
  case wave =>
    intro i
    by_cases hi : s.Active i
    swap
    · rw [H.step_dark hi]
      exact .zero
    exact edge_reg (b.u i) (d.u i)
      (H.zero ▸ H.half_wave zero_mem_delta i) (H.half_wave ht i)
      (fun j ψ => (H.pair i j ψ).exact_ip (H.cabin.unit hi _ _) ht)

end

/-! ## Exact equations in aligned coordinates -/

section
open Classical

local notation "y" => s.atZ (step(t))
local notation "X" => x t
local notation "s'" => s.cloud x t

section
omit H

lemma aligned_f : (y).f = (X).f := add_sub_cancel _ _
lemma aligned_m : (y).m = (X).m := add_sub_cancel _ _
lemma aligned_nu : (y).nu = (X).nu := add_sub_cancel _ _
lemma aligned_b : (y).b = s.base.b := add_zero _
lemma aligned_geo : (y).geo = (X).geo := add_sub_cancel _ _
lemma aligned_harm : (y).harm = (X).harm := add_sub_cancel _ _

lemma aligned_bowl (i j) : s.bowl y i j = (s').bowl X i j := by
  unfold Menu.bowl; rw [aligned_f]; rfl

def gloss (s : Seat) (v : Vars) (i j ψ) :=
  paint (kip2 (s.base.u i j ψ) (v.u i j ψ))

end

local notation "g" => gloss s X

variable [IntegrationTheory] [KIPTheory] [ArcTheory]
variable (ht : t ∈ delta) {i : Clr}
include ht

lemma ip_ne (hi : s.Active i) (j ψ) : kip2 (wave0 i j ψ) ((X).u i j ψ) ≠ 0 :=
  ((H.pair _ _ _).exact_ip (H.cabin.unit hi _ _) ht).ne_zero

lemma gloss_unit (hi : s.Active i) (j ψ) : conj (g i j ψ) * g i j ψ = 1 :=
  paint_unit (H.ip_ne ht hi j ψ)

lemma aligned_u (hi : s.Active i) (j ψ) : (y).u i j ψ = g i j ψ • (X).u i j ψ :=
  restore (H.cabin.unit hi _ _) ((H.here t ht).unit hi _ _) (H.ip_ne ht hi j ψ)

lemma aligned_bright (hi : s.Active i) (j) :
    (y).bright i j = fun ψ => g i j ψ • (X).bright i j ψ := by
  funext ψ; rw [Vars.bright, aligned_m, H.aligned_u ht hi]
  exact smul_comm ..

lemma aligned_charge {L : Rate} (h : RateLaw L)
    (a : Bowl) (ψ) (c : KC) (u) :
    (∑ k ∈ Finset.univ.filter s.Active, ∑ j, carWeight 0 k •
       L a (s.bowl y k j) ((y).bright k j) ((y).bright k j) ψ (c • u)) =
     c • (∑ k ∈ Finset.univ.filter (s').Active, ∑ j, carWeight 0 k •
       L a ((s').bowl X k j) ((X).bright k j) ((X).bright k j) ψ u) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have act := (Finset.mem_filter.mp hk).2
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [aligned_bowl, H.aligned_bright ht act,
      h.tint _ _ _ _ _ _ _ (H.gloss_unit ht act j), h.smul_u]
  exact smul_comm ..

lemma aligned_pin (hi : s.Active i) (j ψ k) :
    s.pinMark y i j ψ k ((y).u i j ψ) =
    g i j ψ • (s').pinMark X i j ψ k ((X).u i j ψ) := by
  rw [Menu.pinMark, aligned_bowl, H.aligned_u ht hi]
  exact Hart.pinLead_csmul _ _ _ _ _
    ((((H.here t ht).shape.u i).web j).band ψ).softZ _

lemma aligned_pinForce (hi : s.Active i) (j ψ) :
    s.pinForce y i j ψ ((y).u i j ψ) =
    g i j ψ • (s').pinForce X i j ψ ((X).u i j ψ) := by
  rw [Menu.pinForce, aligned_geo, Menu.pinForce, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [H.aligned_pin ht hi]
  exact smul_comm ..

lemma aligned_ip (hi : s.Active i) (j ψ) (u : Orbital) :
    kip2 ((y).u i j ψ) (g i j ψ • u) = kip2 ((X).u i j ψ) u := by
  rw [H.aligned_u ht hi, kip2_smul_left, kip2_smul_right, ← mul_assoc,
    H.gloss_unit ht hi, one_mul]

lemma aligned_moment (hi : s.Active i) (k) :
    s.pinnedMoment y i k = (s').pinnedMoment X i k := by
  simp only [Menu.pinnedMoment, aligned_m, H.aligned_pin ht hi, H.aligned_ip ht hi]

variable [LeadingTheory]

lemma aligned_gift (a ψ) (c : KC) (u) :
    s.gift 0 y a ψ (c • u) = c • (s').gift 0 X a ψ u :=
  H.aligned_charge ht (netRateLaw _) ..

lemma aligned_force (hi : s.Active i) (j ψ) :
    s.gift 0 y (s.bowl y i j) ψ ((y).u i j ψ) =
    g i j ψ • (s').gift 0 X ((s').bowl X i j) ψ ((X).u i j ψ) := by
  rw [aligned_bowl, H.aligned_u ht hi, H.aligned_gift ht]

lemma aligned_toll (hi : s.Active i) (j ψ) :
    s.toll 0 y i j ψ = (s').toll 0 X i j ψ +
      ((X).b - s.base.b) - t * s.rimLight ψ := by
  simp only [Menu.toll, Menu.offer, aligned_b, H.aligned_force ht hi,
    H.aligned_pinForce ht hi, H.aligned_ip ht hi]
  rw [show (s').rimLight ψ = (1 + t) * s.rimLight ψ from rfl,
      show (s').w = s.w from rfl, show (s').β = s.β from rfl]
  ring

lemma aligned_cadence (hi : s.Active i) (j) :
    s.cadence 0 y i j = (s').cadence 0 X i j := by
  funext ψ
  have d : s.giftD 0 y (s.bowl y i j) ψ ((y).u i j ψ) =
      g i j ψ • (s').giftD 0 X ((s').bowl X i j) ψ ((X).u i j ψ) := by
    rw [aligned_bowl, H.aligned_u ht hi]
    exact H.aligned_charge ht dNetRateLaw ..
  simp only [Menu.cadence, aligned_m, aligned_f, aligned_nu, Menu.tollD,
    d, H.aligned_pinForce ht hi, H.aligned_ip ht hi]

lemma aligned_harmonic (w j ψ) :
    s.harmonicForce 0 y w j ψ = (s').harmonicForce 0 X w j ψ := by
  have b : (X).harm = 0 := (H.here t ht).harm
  simp only [Menu.harmonicForce, aligned_harm, b, Pi.zero_apply, smul_zero, zero_add]
  have e : s.bowlH y w = (s').bowlH X w := by
    unfold Menu.bowlH Menu.can
    rw [aligned_f]
    rfl
  rw [e]
  simpa using H.aligned_gift ht ((s').bowlH X w) ψ 1 0

/-- Here it matters that the new state solves the *new* seat's
transverse equation, whose outer projection there is redundant. -/
lemma aligned_transverse (hi : s.Active i) (j ψ) :
    (s').transverseForce 0 X i j ψ = 0 ∧ s.transverseForce 0 y i j ψ = 0 := by
  have a : (s').transverseForce 0 X i j ψ = 0 := (H.solves t ht).2 hi j ψ
  refine ⟨a, ?_⟩
  suffices s.transverseForce 0 y i j ψ = g i j ψ • (s').transverseForce 0 X i j ψ by
    rw [this, a, smul_zero]
  simp only [Menu.transverseForce, H.aligned_force ht hi, H.aligned_pinForce ht hi,
    ←smul_add, across, alongside, H.aligned_ip ht hi]
  rw [H.aligned_u ht hi, smul_sub, smul_comm _ (g i j ψ)]

/-- Right hand side changing just the toll. -/
def beam (s : Seat) (w : K → K) :=
  { (0 : Vars) with m := fun i => if s.Active i then fun _ => w else 0 }

lemma aligned_j :
    s.j false 0 (step(t)) = beam s (fun ψ => ((X).b - s.base.b) - t * s.rimLight ψ) := by
  have o : s.excess (step(t)) = 0 := by
    apply Vars.ext
    all_goals try rfl
    funext k j ψ; exact (H.pair k j ψ).along
  rw [Seat.j, o, add_zero]
  have van : (s').jCore false 0 X = 0 := (H.solves t ht).1
  conv_rhs => rw [←zero_add (beam ..), ←van]
  apply Vars.ext
  all_goals simp only [Seat.jCore, beam, Vars.add_m, Vars.add_f, Vars.add_u, Vars.add_nu,
    Vars.add_b, Vars.add_geo, Vars.add_harm]
  · funext i j ψ
    rw [show (s').Active = s.Active from rfl]
    by_cases a : s.Active i
    · simp only [ite_eq_left a, H.aligned_toll ht a, aligned_nu, aligned_f, Pi.add_apply]
      ring
    · simp [a]
  · funext i j ψ
    rw [show (s').Active = s.Active from rfl]
    by_cases a : s.Active i
    · simp [a, H.aligned_cadence ht a]
    · simp [a]
  · funext i j ψ
    rw [show (s').Active = s.Active from rfl]
    by_cases a : s.Active i
    · obtain ⟨l, r⟩ := H.aligned_transverse ht a j ψ
      simp [a, l, r, across, alongside]
    · simp [a]
  · have l : (y).energy = (X).energy := by funext k; simp [Vars.energy, aligned_m]
    simp [l, show (s').base = X from rfl, H.energy t ht]
  · simp [aligned_b, show (s').base = X from rfl]
  · funext i k
    rw [show (s').Pin = s.Pin from rfl]
    by_cases a : s.Pin i
    · simp [a, H.aligned_moment ht a.1]
    · simp [a]
  · funext w j ψ; simp [H.aligned_harmonic ht]

end

/-! ## Beat against the constant probe -/

open Engine Classical
variable {k : Clr} (hk : ∀ i, s.Active i → |s.flag i| = |s.flag k|)

local notation "tap" => s.strike (Tune.tap k 0)
local notation "sky" => s.strike Tune.sky

omit H in
lemma sky_beam : sky = beam s (fun ψ => integralZ circleZ s.toMenu.rimLight - s.rimLight ψ) := by
  simp only [Seat.strike, lon, KS2.rotate_one]
  rfl

include hk

lemma tap_beam : tap = beam s (fun _ => -1) := by
  have a t u : Piper.cap 0 t u = u := by funext p; simp [Piper.cap, Piper.tap]
  have b t u : Piper.edge 0 t u = 0 := by funext p; simp [Piper.edge, Piper.tap]
  apply Vars.ext
  all_goals try rfl
  all_goals funext i j ψ
  all_goals
    by_cases hi : s.Active i
    · simp [Seat.strike, Seat.peal, beam, hi, hk i hi, a, b,
        H.cabin.unit hi, across, alongside]
    · simp [Seat.strike, Seat.peal, beam, hi]

lemma tap_cost : Price 0 tap := by
  rw [H.tap_beam hk, Vars.price_iff]
  refine ⟨fun i j ψ => ?_, .zero, .zero, .zero, .zero, .zero, .zero⟩
  by_cases hi : s.Active i <;> simp [beam, hi, Price.one]

variable [IntegrationTheory] [ElemTheory] [GenericTheory]

omit hk in
lemma vapor_arc : ArcBall (Wallet.cash _) (-10) (s.vapor x) where
  arc := (H.arc.2.2.2.2.1.sub (.const _)).sub (.mul .id (.const _))
  bound t ht := by
    have mean : Price 0 (integralZ circleZ s.toMenu.rimLight) :=
      price_circleZ (H.cabin.toSturdy.rimRibbon.lifts.mono (Set.subset_univ ..))
        (fun _ _ => H.cabin.edge.price _)
    exact ((H.path.bound _ ht).price.2.2.2.2.1.sub H.cabin.rough.1.2.2.2.2.1).sub
      ((ht.price.mul mean).mono (by norm_num))

variable [ArcTheory] [KIPTheory] [RibbonTheory] [LeadingTheory]

local notation "slope(" z ")" => difZ z 0 (1 : K)

lemma reply (h : s.Pool M auxTop false sky) (g : s.Pool M auxTop false tap) :
    slope(fun t => step(t)) =
      s.resolvent false sky - slope(s.vapor x) • s.resolvent false tap := by
  apply response H.cabin H.step_arc H.step_zero h g (H.tap_cost hk) H.vapor_arc
  intro t ht
  refine ⟨H.step_pool ht, ?_⟩
  rw [H.aligned_j ht, sky_beam, H.tap_beam hk]
  apply Vars.ext
  case m =>
    funext i j ψ
    by_cases hi : s.Active i
    · simp [beam, hi, Seat.vapor]; ring
    · simp [beam, hi]
  all_goals simp [beam]

/-- Scaling derivative versus the two probe responses,
including the correction by level drift. For the waves take
the component transverse to the old wave. -/
theorem reading (h : s.Pool M auxTop false sky) (g : s.Pool M auxTop false tap) :
    let z := s.resolvent false sky - slope(s.vapor x) • s.resolvent false tap
    (slope(x)).m = z.m ∧ (slope(x)).f = z.f ∧ (slope(x)).nu = z.nu ∧
      ∀ i j ψ, across (s.base.u i j ψ) ((slope(x)).u i j ψ) = z.u i j ψ := by
  rw [←H.reply hk h g]
  have d := H.path.hasDifZ zero_mem_delta
  have w := H.step_arc.hasDifZ zero_mem_delta
  have q : HasDifZ (fun t => x t - s.base) 0 1 (slope(x)) := by
    simpa only [sub_zero] using d.sub (.const s.base)
  refine ⟨(Vars.eye_m.hasDifZ q).uniq (Vars.eye_m.hasDifZ w : _),
    (Vars.eye_f.hasDifZ q).uniq (Vars.eye_f.hasDifZ w : _),
    (Vars.eye_nu.hasDifZ q).uniq (Vars.eye_nu.hasDifZ w : _), ?_⟩
  intro i j ψ
  funext a
  have du := (((Vars.eye_u.hasDifZ d).apply i).apply j).apply ψ
  exact ((H.pair i j ψ).read _ du.apply a).uniq
    (((((Vars.eye_u.hasDifZ w).apply i).apply j).apply ψ).apply a)

end Mist

end

section

open ZoomCalc Pack Hart Ultra

/-! ## Applying this at an ordinary reel seat -/

namespace NimbusProof
open scoped ZoomCalc.KGrow

open Principal Reel

-- Use uniform calculus dependencies as in Principal/Sweep throughout the application.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Selection] [Limit] [Hart.Theory] [Loom]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]

variable {p : Reel} (r : p.Reach)

local notation "fine" => Fog haze 1 p.k⁻¹
local notation "normal" => Fog haze 1 1
local notation "avg" => integralZ circleZ

/-- At zero modulation the external field affects the offset by just its mean. -/
lemma offset_flat (p : Reel) (V) :
    p.offset V 0 = p.offset 0 0 + avg V := by
  simp only [offset, Pi.zero_apply, zero_add, strip, Prod.fst_zero, add_zero, mul_one]
  simp only [integralZ_const_mul, integralZ_add, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, Principal.piece, one_mul]
  abel

section

variable {V} (w : Walk 1 (fun _ => p) V)
local notation "R(" t ")" => p.roll (V t)
include w

/-- First-order offset estimate in fog (including first differences). -/
lemma shift_offset : fine (fun t => p.offset (V t) R(t) - (p.offset 0 0 + avg (V t))) := by
  have k := dialDiff
    (f := fun j t _ => p.offset (V t) (duoX (fun _ => p) V j t))
    w.duo.offset 0
  rw [mul_one] at k
  exact k.congr fun t _ => congrArg (_ - ·) (offset_flat ..)

lemma shift_cost (i) :
    fine (fun t => p.h (V t) R(t) i 0 * (1 + (R(t) i 0).2) - p.h 0 0 i 0) := by
  have mr := dial_fog (f := fun t => minorRate p (V t) R(t) i)
    ((w.lamp .rfl).fieldRoll.mr i) 0
  have s := w.sharp
  have σ : normal (fun _ => i.σ) := Fog.constK (by kgrow [σ_sum i])
  have b := σ.mul (fog_prod_iff.mp (s.sub i 0)).2
  have d := mr.mul (fog_prod_iff.mp (s.roll i 0)).2
  rw [one_mul] at b d
  refine ((((s.finite i 0).sub (shift_offset w)).add d).sub b).congr fun t _ => ?_
  dsimp only [minorRate, Reel.h, screen, Pi.zero_apply, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
  linear_combination (V t 0 - avg (V t)) * σ_sum i

lemma base_arc : Arc (fun t => p.base (V t)) := by
  have l := w.lamp .rfl
  refine ⟨?_, ?_, ?_, ?_, .mul (.const _) (.add (.const _) w.sharp.offset.arc), .const _, .const _⟩
  · change ∀ i j ψ, Arc (fun t => (p.base (V t)).m i j ψ)
    refine use_color p (fun i hi j ψ => ?_) (fun i hi j ψ => ?_)
    · simp_rw [base_m hi]
      exact (dial_fog (f := fun t => m0 p (V t) i) (l.m i).toGem ψ).arc
    · simp_rw [base_moff hi]; exact .const _
  · change ∀ i j ψ, Arc (fun t => (p.base (V t)).f i j ψ)
    refine use_color p (fun i hi j ψ => ?_) (fun i hi j ψ => ?_)
    · simp_rw [base_f hi]
      exact (dial_fog (f := fun t => f0 p (V t) i) (l.f i).toGem ψ).arc
    · simp_rw [base_foff hi]; exact .const _
  · change ∀ i j ψ, Arc (fun t => (p.base (V t)).u i j ψ)
    refine use_color p (fun i hi j ψ => ?_) (fun i hi j ψ => ?_)
    · simp_rw [base_u hi]
      exact (dial_cap (f := fun t => u0 p (V t) i) (l.u i) ψ).arc
    · simp_rw [base_uoff hi]; exact .const _
  · change ∀ i, Arc (fun t => (p.base (V t)).nu i)
    refine use_color p (fun i hi => ?_) (fun i hi => ?_)
    · simp_rw [base_nu hi]
      exact (dial_fog (f := fun t _ => nu0 p (V t) i) (l.nu i).toGem 0).arc
    · simp_rw [base_nuoff hi]; exact .const _

/-- The ν slope costs only the small remainder after the offset and screen cancellations. -/
lemma nu_cost {c} (hc : p.Active c) {a}
    (d : HasDifZ (fun t => p.base (V t)) 0 1 a) :
    a.nu c / p.reed.freq c ≲ₖ[haze] p.k⁻¹ := by
  obtain ⟨i, hi, rfl⟩ := hc
  rw [show p.reed.freq (col i) = p.freq i from wire_col hi _ _, div_eq_mul_inv]
  have e := (((Vars.eye_nu.hasDifZ d).apply (col i)).mul (HasDifZ.const (p.freq i)⁻¹)).sub
    (HasDifZ.const (p.σ * p.h 0 0 i 0))
  rw [sub_zero, mul_zero, add_zero] at e
  dsimp only [Vars.eye_nu] at e
  rw [←e.difZ]
  apply Fog.val (Fog.deriv (n := 0) ?_) zero_mem_delta
  have r := w.reach _ zero_mem_delta
  have b := (Fog.constK (mass_unit r).1.up).mul (shift_cost w i)
  rw [one_mul] at b
  exact b.congr fun t _ => by
    rw [base_nu hi]
    dsimp only [nu0, h0, f0, pair0, Reel.pair]
    field_simp [(r.freq_pos i).ne']

end

lemma dif_const (a : K) (f : K → K) (x) :
    difZ (fun t => a * f t) x 1 = a * difZ f x 1 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases h : ∃ d, HasDifZ f x 1 d
  · obtain ⟨_, d⟩ := h
    rw [d.difZ, ((HasDifZ.const a).mul d).difZ, zero_mul, zero_add]
  have g : ¬∃ d, HasDifZ (fun t => a * f t) x 1 d := by
    rintro ⟨_, d⟩
    have w := (HasDifZ.const a⁻¹).mul d
    simp_rw [inv_mul_cancel_left₀ ha] at w
    exact h ⟨_, w⟩
  rw [difZ, dite_eq_right g, difZ, dite_eq_right h]

lemma edge_scale {M : Meter} {W} (b : M.Edge W) {a : K} (ha : Price 0 a) :
    M.Edge (a • W) where
  price y := (ha.mul (b.price y)).mono (by simp)
  equator ψ := by
    simp only [Pi.smul_apply, smul_eq_mul, dif_const]
    exact (ha.mul (b.equator ψ)).mono (by simp)
  shift hn _ _ h := by
    obtain ⟨u, v⟩ := b.shift hn h
    simp only [Pi.smul_apply, smul_eq_mul, ←mul_sub, dif_const]
    exact ⟨fun ψ => (ha.mul (u ψ)).mono (by simp), fun ψ => (ha.mul (v ψ)).mono (by simp)⟩

variable {W : KS2 → K} (c : p.Cloth W) {t : K}

local notation "path" => (fun t : K => (1 + t) • p.light W)
local notation "state" => (fun t => p.base (path t))

lemma scaled :
    p.light ((1 + t) • W) = path t := by
  funext ψ
  exact (mul_div_assoc ..)

include c

lemma cloth (ht : t ∈ delta) : p.Cloth ((1 + t) • W) := by
  have a := Price.one.add ht.price
  have b : 1 + t ≲ₖ[haze] 1 := by kgrow [show High 0 t from ht]
  refine ⟨?_, ?_, ?_, edge_scale c.edge a, ?_⟩
  · rw [scaled]
    exact ⟨Ribbon.mul (Ribbon.const _) c.light.ribbon,
      fun ψ => congrArg (_ * ·) (c.light.half ψ),
      fun ψ => (b.mul (c.light.size ψ)).trans (by rw [mul_one])⟩
  · rw [scaled]
    intro x y
    simp only [Pi.smul_apply, smul_eq_mul, ←mul_sub]
    exact (b.mul (c.lip x y)).trans (by rw [one_mul])
  · exact ⟨fun x => congrArg (_ * ·) (c.even.even x), .mul (.const _) c.even.reg⟩
  · intro ψ δ z u v
    simp only [Pi.smul_apply, smul_eq_mul, ←mul_sub]
    exact (a.mul (c.rim ψ u v)).mono (by simp)

lemma canvas (ht : t ∈ delta) : Canvas (path t) := by
  simpa only [scaled] using (cloth c ht).light

include r

lemma walk : Walk 1 (fun _ => p) path where
  reach _ _ := r
  ell _ _ := rfl
  ts _ _ := rfl
  j := Fog.constK (by kgrow [r.imbal, r.root_large])
  w := Fog.constK r.tube
  s := Fog.constK (sine_bound p).up
  c := Fog.constK (cosine_one r).up
  σ := Fog.constK (mass_unit r).1.up
  z := Fog.constK (low_z r)
  canvas _ := canvas c
  field ψ := ((Fog.one.add .id).mul (Fog.constK (c.light.size ψ))).mono (by rw [one_mul])

variable (frm : KS3) (χ : Word)
local notation "s" => p.seat W frm χ

lemma vapor : fine ((s).vapor state) := by
  have d := (Fog.constK (mass_unit r).1.up).mul (shift_offset (walk r c))
  rw [one_mul] at d
  refine (d.sub (.constK (d.val zero_mem_delta))).congr fun t _ => ?_
  have rim : (s).toMenu.rimLight = fun ψ => p.σ * p.light W ψ := by
    funext ψ
    rw [light, mul_div_cancel₀ _ (mass_pos r).ne']
    rfl
  rw [Seat.vapor, rim, integralZ_const_mul, add_zero, one_smul]
  dsimp only
  rw [show avg (path t) = (1 + t) * avg (p.light W) from integralZ_const_mul ..]
  dsimp only [seat, base]
  ring

omit r c in
lemma active {i} (h : (s).Active i) : p.Active i ∧ |(s).flag i| = 1 := by
  have u : p.Active i := by
    by_contra e
    exact h (wire_off e 0 Species.σ)
  refine ⟨u, ?_⟩
  obtain ⟨i, hi, rfl⟩ := u
  rw [show (s).flag (col i) = i.σ from wire_col hi _ _]
  unfold Species.σ; split <;> simp

omit r c in
lemma scaled_seat :
    (s).cloud state t = p.seat ((1 + t) • W) frm χ := by
  unfold seat
  rw [scaled]
  rfl

variable [OrdinaryTheory]

lemma mist : Mist (s) p.meter state where
  zero := by simp [seat]
  arc := base_arc (walk r c)
  cabin :=
    let h := (OrdinaryTheory.showcase r c frm χ).head
    h.cabin_any h.good.top (Bool.false_le _) (Bool.false_le _)
  here t ht := by
    rw [scaled_seat]
    exact (OrdinaryTheory.showcase r (cloth c ht) frm χ).head.toSound
  solves t ht := by
    rw [scaled_seat]
    exact OrdinaryTheory.still r (cloth c ht).light frm χ
  half _ ht := (base_ok r (canvas c ht)).half
  energy _ ht := (base_ok r (canvas c ht)).energy.trans (base_ok r c.light).energy.symm
  mean _ ht i j := ((base_ok r (canvas c ht)).freq i j).trans ((base_ok r c.light).freq i j).symm

variable [RibbonTheory] [LeadingTheory]

omit r c in
public theorem makeNimbus : Nimbus where
  scale {p W} r c {frm χ} _ hi h g := by
    have b := (vapor r c frm χ).deriv.val zero_mem_delta
    have m := mist r c frm χ
    obtain ⟨am, af, an, au⟩ := m.reading
      (fun _ a => (active frm χ a).2.trans (active frm χ hi).2.symm) h g
    refine ⟨⟨_, b, am, af, au⟩, _, b, fun _ a => ?_⟩
    rw [←an]
    exact nu_cost (walk r c) (active frm χ a).1 (m.path.hasDifZ zero_mem_delta)

end NimbusProof
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.NimbusProof.makeNimbus

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
