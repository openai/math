module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Aperture
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge.Basic

/-!
# Along an edge and across a processor

We verify matching for the raw bookings; see `Sailing` and `Meeting`.
Also do the exact flux calculations needed by `Link.Design`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link
open Problem Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

variable {P : Problem}
variable {α : Type} {l : Filter α} {q : α → P.Query}
local notation "A" => fun i => Query.a (q i)
local notation "L" => fun i => Query.L (q i)
local notation "W" => fun i => Query.w (q i)

/-!
## Balance along a flight

The aperture computed separately at each end agrees to high
relative precision. We show this using exact pricing by the flight
Jacobian, which in turn approximates the Jacobian of shape-control
transfer. This and the linearized control of shapes show the overall
gauge of the booking (`load`) suffers only a tiny change.
-/

section

section

variable (q : P.Query) (s : Side) (j : ℤ) (c : C P) (k : K P)

/-- Latitude already normalizes the node; tag normalizes the fiber variables. -/
def tag : K P :=
  ((spin q s.flip)⁻¹ • k.1, (cap q s j c)⁻¹ • k.2)

def turn : ℝ := ‖c.beta‖ / spin q s

/-- Aggregate gauge of the non-group variables through a flight.
Less than the working radius on a program; changes very little
along an edge and upon a successful processor stretch. -/
def load : ℝ :=
  max (level q s j c) (max (turn q s c) ‖tag q s j c k‖)

theorem tag_load : ‖tag q s j c k‖ ≤ load q s j c k :=
  (le_max_right ..).trans (le_max_right ..)

theorem level_load : level q s j c ≤ load q s j c k :=
  le_max_left ..

/-- At supplier pier a component of cost: multiply by cap squared
to get the product in the pricing test. -/
def principal : ℝ :=
  (fee q s j (c, k) * (ell q s).factor) * (spinVol q s * spinVol q s.flip)

/-- Value of group weight × spacing in the mesh idealization. -/
def par : ℝ := weight P c.gr * spacing q c.gr

/-- Variables at arrival; departure variables are `c` and `k`. -/
def land := (flip q j (c, k)).1
def post := (flip q j (c, k)).2

theorem tag_norm :
    ‖tag q s j c k‖ =
      max (‖k.1‖ / spin q s.flip) (‖k.2‖ / cap q s j c) := by
  have hn : 0 ≤ cap q s j c := Real.sqrt_nonneg _
  unfold tag
  simp only [Prod.norm_def, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (spin_pos q s.flip), abs_of_nonneg hn, inv_mul_eq_div]

theorem priced :
    principal q .future j c k * cap q .future j c ^ 2 =
      fee q .future j (c, k) * (plan q).unit j c := by
  have d : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  dsimp only [principal, spinVol, power, Plan.unit, plan, Side.flip]
  rw [d]
  vector

variable {q j c} {p : Layer}

theorem load_iff (hc : 0 < cap q .future j c) :
    (c, k) ∈ page q p j ↔
      c.gr ∈ zone q p ∧ load q .future j c k < radius q p := by
  simp only [page_iff, admits_iff, load, tag_norm, turn, max_lt_iff,
    div_lt_iff₀ (spin_pos _ _), div_lt_iff₀ hc, and_assoc]
  rfl

end

/-- Tiny relative error. Includes eventual nonvanishing. -/
def Close (l : Filter α) (a f g : α → ℝ) : Prop :=
  Tiny l a (fun i => f i / g i - 1)

namespace Close
variable {a f g u v : α → ℝ}

theorem tiny (h : Close l a f g) : Tiny l a (fun i => f i / g i - 1) := h

theorem ne (h : Close l a f g) : ∀ᶠ i in l, f i ≠ 0 ∧ g i ≠ 0 := by growth [h.tiny]

theorem refl (h : ∀ᶠ i in l, 0 < f i) : Close l a f f :=
  Tiny.zero.congr (h.mono fun i hi => by simp only [div_self hi.ne', sub_self])

theorem congr (h : Close l a f g) (h₁ : f =ᶠ[l] u) (h₂ : g =ᶠ[l] v) :
    Close l a u v :=
  h.tiny.congr ((h₁.and h₂).mono fun i he => by simp only [he.1, he.2])

theorem mul (h : Close l a f g) (k : Close l a u v) :
    Close l a (fun i => f i * u i) (fun i => g i * v i) := by
  have e (i) : f i * u i / (g i * v i) - 1 =
      (f i / g i - 1) * (u i / v i) + (u i / v i - 1) := by
    rw [mul_div_mul_comm]
    vector
  unfold Close
  growth [h.tiny, k.tiny, e]

theorem symm (h : Close l a f g) : Close l a g f := by
  have e : ∀ᶠ i in l, g i / f i - 1 = -(f i / g i - 1) * (g i / f i) :=
    h.ne.mono fun _ hi => by vector [hi.1, hi.2]
  unfold Close
  growth [h.tiny, e]

theorem inv (h : Close l a f g) :
    Close l a (fun i => (f i)⁻¹) (fun i => (g i)⁻¹) := by
  simpa only [Close, inv_div_inv] using h.symm.tiny

theorem div (h : Close l a f g) (k : Close l a u v) :
    Close l a (fun i => f i / u i) (fun i => g i / v i) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

theorem trans (h : Close l a f g) (k : Close l a g v) : Close l a f v :=
  (h.mul k).tiny.congr (k.ne.mono fun _ hi => by vector [hi.1, hi.2])

theorem cancel (h : Close l a f g)
    (k : Close l a (fun i => f i * u i) (fun i => g i * v i)) :
    Close l a u v :=
  (k.div h).congr (h.ne.mono fun _ hi => by vector [hi.1])
    (h.ne.mono fun _ hi => by vector [hi.2])

theorem of_diff (h : Tiny l a (fun i => f i - g i)) (k : ModUnit l a g) :
    Close l a f g := by
  have e : ∀ᶠ i in l, f i / g i - 1 = (f i - g i) / g i :=
    k.ne_zero.mono fun _ hi => by vector [hi]
  unfold Close
  growth [h, k, e]

theorem of_sq (h : Close l a (fun i => f i ^ 2) (fun i => g i ^ 2))
    (hu : ∀ᶠ i in l, 0 < f i) (hv : ∀ᶠ i in l, 0 < g i) : Close l a f g := by
  have e (i) : f i ^ 2 / g i ^ 2 - 1 = (f i / g i - 1) * (f i / g i + 1) := by
    rw [← div_pow]
    vector
  unfold Close
  growth [h.tiny, e, hu, hv]

end Close

section
variable {a f g u v : α → ℝ}

theorem tiny_max_diff (h : Tiny l a (fun i => f i - g i))
    (k : Tiny l a (fun i => u i - v i)) :
    Tiny l a (fun i => max (f i) (u i) - max (g i) (v i)) := by
  growth [h, k, fun i => abs_max_sub_max_le_max (f i) (u i) (g i) (v i)]

end

/-- Departing from a practical track, with booking variables supplied. -/
structure Sailing (p : Layer) (l : Filter α) (q : α → P.Query)
    (j : α → ℤ) (c : α → C P) (k : α → K P) : Prop extends Cargo l q j c k where
  ticketed : ∀ᶠ i in l, (c i, k i) ∈ page (q i) p (j i)

variable {p : Layer} {j : α → ℤ} {c : α → C P} {k : α → K P}

local notation "dst" => fun i => land (q i) (j i) (c i) (k i)
local notation "outK" => fun i => post (q i) (j i) (c i) (k i)

/-- A moderate tag means key components at most of spin-width order; in
particular within shape-scale bounds. -/
theorem Node.cargo (h : Node l q j c) (s : Side)
    (ht : Moderate l A (fun i => tag (q i) s (j i) (c i) (k i))) :
    Cargo l q j c k := by
  refine ⟨h, ?_⟩
  have h' := ht.norm
  simp only [tag_norm] at h'
  growth [h', h.cap_pos s, h.cap_size s, h.spin_size s.flip, h.spanT,
    fun i => spin_pos (q i) s.flip]

theorem World.sail (h : World l q)
    (hx : ∀ᶠ i in l, (c i, k i) ∈ page (q i) p (j i)) :
    Sailing p l q j c k := by
  have n : Node l q j c := h.admitted (hx.mono fun _ hi => (page_iff.mp hi).1)
  refine ⟨n.cargo .future (.of_bounded 1 ?_), hx⟩
  filter_upwards [hx, n.cap_pos .future, h.radius_bounds p] with i hi hc hr
  exact (tag_load ..).trans (((load_iff _ hc).mp hi).2.trans hr.2).le

theorem Cargo.fee_pos (h : Cargo l q j c k) (s : Side) :
    ∀ᶠ i in l, 0 < fee (q i) s (j i) (c i, k i) :=
  ((h.D_pos s).and (h.density_pos s)).mono fun _ hi => mul_pos hi.1 hi.2

theorem Site.par_pos (h : Site l q c) : ∀ᶠ i in l, 0 < par (q i) (c i) :=
  (h.weight_good.1.and h.safe).mono fun _ hi => mul_pos hi.1 (spacing_pos hi.2)

/-- Accuracy of the price at either end. -/
theorem Cargo.charge (h : Cargo l q j c k) (s : Side) :
    Close l A (fun i =>
      principal (q i) s (j i) (c i) (k i) * cap (q i) s (j i) (c i) ^ 2)
      (fun i => par (q i) (c i)) := by
  refine ((h.flights s).D_rel).congr ?_
  filter_upwards [h.cap_paid s, h.empty.D_pos s, h.density_pos s, h.weight_good.1,
    (h.shaped s).factor_pos, h.safe] with i hpay hd hr hw hf hg
  unfold budgetZ ask at hpay
  change D (q i) s (j i) (c i) (k i) / D (q i) s (j i) (c i) 0 - 1 = _
  dsimp only [par, principal, fee]
  vector [hpay, hd, hr, hw, hf, spacing_pos hg, spinVol_pos (q i) s]

def fareRatio (q : P.Query) (j : ℤ) (c : C P) (k : K P) :=
  jac (fderiv ℝ ((spanAt q c).flip .future (laps q j)) (c, k))

theorem rate_fee (q : P.Query) (s : Side) (j : ℤ) (c : C P) (k : K P) :
    (spanAt q c).rate s (laps q j) (c, k) = fee q s j (c, k) := by
  cases s <;> exact mul_comm ..

/-- Triangle inequality comparison for gauge errors. -/
theorem gauge_bound {s : Ell (H P) (X P)} (hs : Function.Surjective s.map)
    {x y : X P × ℝ} :
    |s.gauge x - s.gauge y| ≤ s.gauge (x - y) := by
  have hyx : s.gauge (y-x) = s.gauge (x-y) := by
    rw [← neg_sub x, ← neg_one_smul ℝ, s.gauge_smul, abs_neg, abs_one, one_mul]
  est [hyx, Ell.gauge_triangle hs y x, Ell.gauge_triangle hs x y]

namespace Sailing

variable (h : Sailing p l q j c k)
include h

theorem zone_src : ∀ᶠ i in l, (c i).gr ∈ zone (q i) p :=
  h.ticketed.mono fun _ hi => hi.1.1

theorem src :
    ∀ᶠ i in l, load (q i) .future (j i) (c i) (k i) < radius (q i) p :=
  (h.ticketed.and (h.cap_pos .future)).mono fun _ hi =>
    ((load_iff _ hi.2).mp hi.1).2

theorem drift : ModLe l A (fun i => (dst) i - c i) W :=
  (h.flights .future).drift

theorem gr_drift : ModLe l A (fun i => ((dst) i).gr - (c i).gr) W :=
  h.drift.fst.fst

theorem zeta_drift : ModLe l A (fun i => ((dst) i).gr.zeta - (c i).gr.zeta) W :=
  h.gr_drift.snd.snd

theorem trip : ∀ᶠ i in l, Travel (q i) (c i).gr ((dst) i).gr :=
  travel h.screen h.toScene h.zone_src (h.tiny_w.of_modLe h.gr_drift)

theorem agree_span : ∀ᶠ i in l, spanAt (q i) ((dst) i) = spanAt (q i) (c i) :=
  h.trip.mono fun _ hi => hi.booking

theorem arrived : Cargo l q j dst outK := by
  have b := h.booked.flip (h.flights .future)
    (h.rim.mono fun _ hi => (Metric.mem_closedBall.mp hi).trans (by unfold Gr.width; est))
    h.wind.moderate
  have s : Site l q dst := ⟨h.toWorld, h.trip.mono (fun _ hi => hi.dst), b.xi, b.beta⟩
  exact ⟨s.of_over (b.count.congr_left (h.winds.mono fun _ e => congrArg (· - _) e)), b.key⟩

theorem par_close :
    Close l A (fun i => par (q i) (c i)) (fun i => par (q i) ((dst) i)) := by
  refine Close.symm (Close.mul (Close.of_diff ?_ h.weight_good.2.1)
    ((Close.refl (.of_forall fun _ => pitch_pos _)).div
      (Close.of_diff (h.tiny_w.of_modLe h.zeta_drift) h.zeta)))
  exact h.weight_good.2.2.tiny (h.tiny_w.of_modLe h.gr_drift)

theorem balance : ∀ᶠ i in l, fee (q i) .future (j i) (c i, k i) =
      fee (q i) .past (j i) ((dst) i, (outK) i) * fareRatio (q i) (j i) (c i) (k i) := by
  filter_upwards [(h.flights .future).exact, h.agree_span] with i hi he
  rw [← rate_fee, ← rate_fee, he]
  exact hi.flux

theorem price_close :
    Close l A
      (fun i => principal (q i) .future (j i) (c i) (k i))
      (fun i => principal (q i) .past (j i) ((dst) i) ((outK) i)) := by
  have f : Close l A (fun i => fareRatio (q i) (j i) (c i) (k i))
      (fun i => |(q i).M.det|) :=
    .of_diff (h.join.transfer h.booked).jac_flip h.unit_det
  -- In fact the principal ratio is exactly fareRatio / absolute determinant.
  refine f.tiny.congr ?_
  filter_upwards [h.balance, h.factor_edge, h.arrived.fee_pos .past,
    (h.shaped .future).factor_pos] with i hb he fp ep
  dsimp only [principal, Side.flip]
  rw [hb, he]
  simp only [div_eq_mul_inv, mul_inv]
  vector [fp, ep, spinVol_pos (q i) .future, spinVol_pos (q i) .past]

theorem cap_edge :
    Close l A (fun i => cap (q i) .future (j i) (c i))
      (fun i => cap (q i) .past (j i) ((dst) i)) :=
  Close.of_sq
    (h.price_close.cancel (((h.charge .future).trans h.par_close).trans
      (h.arrived.charge .past).symm))
    (h.cap_pos .future) (h.arrived.cap_pos .past)

theorem level_edge :
    Tiny l A (fun i =>
      level (q i) .past (j i) ((dst) i) - level (q i) .future (j i) (c i)) := by
  let r i := gapPair (q i) (j i) ((dst) i) - (q i).M (gapPair (q i) (j i) (c i))
  have m : ModLt l A r W := by
    refine ModLe.trans_lt (ModBoth.of_eventuallyEq ?_).1 (h.join.transfer h.booked).shape
    refine h.winds.mono fun i hi => ?_
    dsimp only [r]
    rw [hi, mesh_gap, mesh_gap]
    rfl
  have t : Tiny l A (fun i => (ell (q i) .past).gauge (r i)) := by
    growth [m, (h.shaped .past).gauge r, h.spanW]
  refine t.of_le ?_
  filter_upwards [h.gauge, (h.shaped .past).surj] with i hg hs
  unfold level
  rw [← hg]
  exact gauge_bound hs

private theorem tag_edge :
    Tiny l A (fun i =>
      ‖(k i).2‖ / cap (q i) .past (j i) ((dst) i) -
      ‖(k i).2‖ / cap (q i) .future (j i) (c i)) := by
  have m : Moderate l A (fun i => ‖(k i).2‖ / cap (q i) .future (j i) (c i)) := by
    refine .of_bounded 1 ?_
    filter_upwards [h.cap_pos .future, h.src, h.radius_bounds p] with i hc hs hr
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hc.le)]
    have t := (tag_load ..).trans (hs.trans hr.2).le
    rw [tag_norm] at t
    exact (le_max_right ..).trans t
  refine (h.cap_edge.tiny.mul m).congr ?_
  refine h.cap_edge.ne.mono fun _ hi => ?_
  vector [hi.1, hi.2]

/-- Small change of the load. -/
theorem drift_load :
    Tiny l A (fun i =>
      load (q i) .past (j i) ((dst) i) ((outK) i) - load (q i) .future (j i) (c i) (k i)) := by
  simp only [load, turn, tag_norm, Side.flip]
  apply tiny_max_diff h.level_edge
  -- Destination reads the two spin norms in the opposite order.
  conv => arg 3; ext i; lhs; rw [max_left_comm]
  refine tiny_max_diff ?_ (tiny_max_diff ?_ h.tag_edge)
  · exact Tiny.zero.congr (.of_forall fun _ => (sub_self _).symm)
  · refine Tiny.zero.congr ((h.flights .future).exact.mono fun i hi => ?_)
    have he : ((dst) i).beta = (k i).1 := hi.beta
    simp only [he, sub_self]

theorem dst_load :
    ∀ᶠ i in l, load (q i) .past (j i) ((dst) i) ((outK) i) < 1 := by
  filter_upwards [h.spend h.drift_load, h.src, h.border] with i he hs b
  unfold radius at hs
  est [he, hs, b.fund p]

end Sailing

/-! ### Exact Jacobian computation and the waybill -/

namespace Cargo
variable (h : Cargo l q j c k)
include h

private theorem at_port (s : Side) : ∀ᶠ i in l,
    let f := (spanAt (q i) (c i)).port s (laps (q i) (j i))
    ContDiffAt ℝ 1 f (c i, k i) ∧
      jac (fderiv ℝ f (c i, k i)) * ((q i).pier s).density (c i) =
        fee (q i) s (j i) (c i, k i) := by
  filter_upwards [(h.flights s).exact, (h.flights s).z.cd] with i hi hz
  exact ⟨contDiffAt_fst.prodMk (hz.of_le (by norm_num)),
    congrArg (· * _) hi.jac_port⟩

private theorem port_send (s : Side) : ∀ᶠ i in l,
    ContDiffAt ℝ 1 (port (q i) s (j i)) (c i, k i) ∧
      jac (fderiv ℝ (port (q i) s (j i)) (c i, k i)) * ((q i).pier s).density (c i) =
        fee (q i) s (j i) (c i, k i) := by
  filter_upwards [h.at_port s, h.anchored] with i hi ha
  have e : port (q i) s (j i) =ᶠ[nhds (c i, k i)]
      (spanAt (q i) (c i)).port s (laps (q i) (j i)) := by
    filter_upwards [continuousAt_fst.tendsto.eventually ha] with x hx
    rw [port, hx]
  rw [e.fderiv_eq]
  exact ⟨hi.1.congr_of_eventuallyEq e, hi.2⟩

private theorem fee_cont (s : Side) :
    ∀ᶠ i in l, ContinuousAt (fee (q i) s (j i)) (c i, k i) := by
  filter_upwards [h.D_cont s, (h.density_tame s).cd] with i hd hr
  exact hd.mul (hr.continuousAt.comp (x := (c i, k i)) (f := Prod.fst) continuousAt_fst)

private theorem cost : ∀ᶠ i in l,
    |fee (q i) .future (j i) (c i, k i) * (plan (q i)).unit (j i) (c i) - par (q i) (c i)| ≤
      coin (q i) * par (q i) (c i) := by
  filter_upwards [h.spend (h.charge .future).tiny, h.par_pos] with i hi hp
  rw [← priced]
  rw [← div_le_iff₀ hp, ← abs_of_pos hp, ← abs_div,
    abs_of_pos hp, sub_div, div_self hp.ne']
  exact hi.le

end Cargo

namespace Sailing
variable (h : Sailing p l q j c k)
include h

/-- Second coordinate of dock in the arrival representation. -/
theorem unloaded :
    ∀ᶠ i in l,
      dock (q i) (j i) (c i, k i) =
        ((dst) i, chart (q i) .past (j i) ((dst) i) ((outK) i)) := by
  filter_upwards [h.agree_span] with i hi
  rw [chart, hi]
  rfl

private theorem receive : ∀ᶠ i in l,
    ContDiffAt ℝ 1 (dock (q i) (j i)) (c i, k i) ∧
      jac (fderiv ℝ (dock (q i) (j i)) (c i, k i)) * (q i).next.density ((dst) i) =
        fee (q i) .future (j i) (c i, k i) := by
  filter_upwards [h.arrived.at_port .past, h.anchored, h.agree_span,
    (h.flights .future).flip.cd, h.balance] with i hi ha he hf hb
  let f := (spanAt (q i) (c i)).flip .future (laps (q i) (j i))
  let g := (spanAt (q i) (c i)).port .past (laps (q i) (j i))
  have e : dock (q i) (j i) =ᶠ[nhds (c i, k i)] g ∘ f := by
    filter_upwards [continuousAt_fst.tendsto.eventually ha] with x hx
    rw [dock, flip, hx]
    rfl
  rw [he] at hi
  have cg : ContDiffAt ℝ 1 g (f (c i, k i)) := hi.1
  have cf : ContDiffAt ℝ 1 f (c i, k i) := hf.of_le (by norm_num)
  refine ⟨(cg.comp _ cf).congr_of_eventuallyEq e, ?_⟩
  rw [e.fderiv_eq, fderiv_comp _ (cg.differentiableAt one_ne_zero)
    (cf.differentiableAt one_ne_zero),
    jac_comp rfl, hb, ← hi.2, mul_right_comm]
  rfl

end Sailing

/-- The local waybill; smallness inputs will follow from the general
terminal size bounds used for the codec. -/
theorem Sailing.waybill (h : Sailing .track l q j c k)
    (zs : ∀ᶠ i in l, ‖chart (q i) .future (j i) (c i) (k i)‖ ≤ 1/4)
    (zt : ∀ᶠ i in l, ‖chart (q i) .past (j i) ((dst) i) ((outK) i)‖ ≤ 1/4) :
    ∀ᶠ i in l, Waybill (q i) (j i) (c i, k i) := by
  filter_upwards [h.port_send .future, h.receive, h.cost, h.trip, h.fee_cont .future,
    h.fee_pos .future, h.secure .future _ zs, h.arrived.secure .past _ zt, h.unloaded]
    with i ps dr co tr fc fp ss st eq
  exact ⟨ss, by rw [eq]; exact st, tr, ps.1, dr.1, fc, fp, ps.2, dr.2, co⟩

end

/-!
## Matching across the processor

Here we pair sites at the same encounter, with a possible base
perturbation from processor execution. The coefficients that multiply
standard volume (standardized node times tag or normalized codec volume, with the node
dimension treated as continuous) match up to tiny relative error.
The booking gauges match up to tiny error.

Applied to the arrival of a sailing from core, this supplies the
through-travel property on raw variables. The codec construction will
upgrade to variables amenable to reversible computation.
-/

section

/-- Mass factor for stretch: raw volume (node × virtual)
per standard volume. Uses widths at the fiber origin. -/
def fat (q : P.Query) (s : Side) (c : C P) :=
  room q s c * budgetZ q s c

section

variable {a f g : α → ℝ}

theorem tiny_norm_sub {E : Type} [SeminormedAddCommGroup E] {x y : α → E}
    (h : Tiny l a (fun i => x i - y i)) : Tiny l a (fun i => ‖x i‖ - ‖y i‖) :=
  h.of_bound (.of_forall fun _ => abs_norm_sub_norm_le _ _)

private theorem sq_err (h : Tiny l a (fun i => f i - g i)) (k : Moderate l a g) :
    Tiny l a (fun i => f i ^ 2 - g i ^ 2) := by
  simp only [sq_sub_sq]
  growth [h, k]

private theorem of_sq_err (h : Tiny l a (fun i => f i ^ 2 - g i ^ 2))
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i) :
    Tiny l a (fun i => f i - g i) := by
  simp only [sq_sub_sq] at h
  growth [h, hf, hg]

end

/-- Pairing across a processor. -/
structure Seam (l : Filter α) (q : α → P.Query) (c d : α → C P) : Prop extends Site l q c where
  right : Site l (fun i => (q i).next) d
  delta : Tiny l (fun i => (q i).L) (fun i => d i - c i)

variable {c d : α → C P}

private theorem uniform_mass (h : Site l q c) (s : Side) :
    ∀ᶠ i in l, fat (q i) s (c i) =
      (ask ((q i).pier s) (c i) * spinVol (q i) s *
        Ell.shapeFactor (ell (q i) s).shape)⁻¹ := by
  filter_upwards [h.safe, (h.shaped s).surj] with i hs he
  unfold fat room budgetZ Ell.factor
  simp only [div_eq_mul_inv, mul_inv]
  vector [spacing_pos hs, Ell.width_pos he]

namespace Seam
variable (h : Seam l q c d)
include h

theorem delta_a : Tiny l A (fun i => d i - c i) := h.delta.scale h.sep.subscale

theorem ask_close :
    Close l A (fun i => ask (q i).next (d i)) (fun i => ask (q i).next (c i)) := by
  have a := h.ask_tame .past
  have m := h.ask_size .past
  have hp := h.ask_pos .past
  simp only [Query.pier] at a m hp
  have e : ∀ᶠ i in l,
      ask (q i).next (d i) / ask (q i).next (c i) - 1 =
      (ask (q i).next (d i) - ask (q i).next (c i)) / ask (q i).next (c i) :=
    hp.mono fun _ hi => by vector [hi]
  unfold Close
  growth [h.delta_a, a.lip_weight h.delta_a, m, hp, e]

theorem stretch :
    Close l A (fun i => fat (q i).next .future (d i))
      (fun i => fat (q i) .past (c i)) := by
  have same := (Close.refl (l := l) (a := A)
    ((h.shaped .past).surj.mono fun _ hi =>
      Ell.shapeFactor_pos (Ell.surjective_shape hi)))
  refine (((h.ask_close.mul (Close.refl (.of_forall fun i => spinVol_pos (q i) .past))).mul
    same).inv).congr ?_ ((uniform_mass h.toSite .past).mono fun _ => Eq.symm)
  filter_upwards [h.seam, uniform_mass h.right .future] with i he hu
  rw [hu, he]
  rfl

private theorem turn_diff :
    Tiny l A (fun i => turn (q i).next .future (d i) - turn (q i) .past (c i)) := by
  have t : Tiny l L (fun i => ‖(d i).beta‖ - ‖(c i).beta‖) := tiny_norm_sub h.delta.snd
  simp only [turn, spin, Query.pier, ← sub_div]
  have sp := h.spin_size .past
  simp only [spin, Query.pier] at sp
  growth [t, sp, h.spanT, h.sep]

private theorem sec_diff :
    Tiny l A (fun i =>
      ‖sectionMap (ell (q i) .past).shape (d i).xi‖ ^ 2 -
      ‖sectionMap (ell (q i) .past).shape (c i).xi‖ ^ 2) := by
  have se := (h.shaped .past).sec
  have ex : Tiny l L (fun i => (d i).xi - (c i).xi) := h.delta.fst.snd
  refine sq_err (tiny_norm_sub ?_) ?_
  · simp only [← map_sub]
    growth [ex, se, h.spanW, h.sep]
  · growth [h.xi, se]

variable {j j' : α → ℤ}

theorem level_diff (n : Node l q j c)
    (hl : Tiny l A (fun i =>
      latitude (q i).next .future (j' i) (d i) - latitude (q i) .past (j i) (c i))) :
    Tiny l A (fun i =>
      level (q i).next .future (j' i) (d i) - level (q i) .past (j i) (c i)) := by
  refine of_sq_err ((h.sec_diff.add (sq_err hl (n.latitude_mod .past))).congr ?_)
    (.of_forall fun _ => Ell.gauge_nonneg ..) (.of_forall fun _ => Ell.gauge_nonneg ..)
  filter_upwards [(h.shaped .past).surj, h.seam] with i hi he
  dsimp only [level, gapPair, latitude]
  rw [Ell.gauge_sq hi, Ell.gauge_sq (surj _), he, add_sub_add_comm]

theorem load_diff {k k' : α → K P} (n : Node l q j c)
    (hl : Tiny l A (fun i =>
      latitude (q i).next .future (j' i) (d i) - latitude (q i) .past (j i) (c i)))
    (ht : Tiny l A (fun i =>
      tag (q i).next .future (j' i) (d i) (k' i) - tag (q i) .past (j i) (c i) (k i))) :
    Tiny l A (fun i =>
      load (q i).next .future (j' i) (d i) (k' i) - load (q i) .past (j i) (c i) (k i)) :=
  tiny_max_diff (h.level_diff n hl) (tiny_max_diff h.turn_diff (tiny_norm_sub ht))

end Seam

/-- An arrival from core paired to an outgoing seat as in `Linkage.Paired`. -/
structure Meeting (l : Filter α) (q : α → P.Query) (j : α → ℤ)
    (c : α → C P) (k : α → K P) (d : α → C P) : Prop extends Sailing .core l q j c k where
  tiny_d : Tiny l (fun i => (q i).L) (fun i => d i - land (q i) (j i) (c i) (k i))

namespace World

variable (h : World l q)
include h

theorem scale_next :
    Subscale l (fun i => (q i).next.a) A ∧ Subscale l A (fun i => (q i).next.a) :=
  h.shift_scale 1

theorem compare_next {f : P.Query → ℝ} (hf : Regular f) :
    ModBoth l A (fun i => f (q i).next) (fun i => f (q i)) :=
  h.compare_shift hf 1

end World

namespace Meeting

variable {j : α → ℤ} {k : α → K P}

local notation "dst" => fun i => land (q i) (j i) (c i) (k i)
local notation "outK" => fun i => post (q i) (j i) (c i) (k i)

variable (h : Meeting l q j c k d)
include h

theorem drift_d : ModLe l A (fun i => d i - c i) W := by
  growth [h.drift, h.tiny_d, h.spanW, h.sep,
    fun i => sub_add_sub_cancel (d i) ((dst) i) (c i)]

theorem zone_d : ∀ᶠ i in l, (d i).gr ∈ zone (q i).next .track := by
  have t : Tiny l A (fun i => (c i).gr - (d i).gr) :=
    (h.tiny_w.of_modLe h.drift_d).symm.fst.fst
  filter_upwards [h.zone_src, h.spend t, h.border] with i hs ht b
  exact b.move_core hs ((dist_eq_norm ..).trans_le ht.le)

theorem right : Site l (fun i => (q i).next) d := by
  have w := (h.compare_next P.w_regular).2
  exact
    ⟨h.next, (h.next.border.and h.zone_d).mono fun _ hx => hx.1.sub hx.2,
      ((h.xi.move h.drift_d.fst.snd).trans w).scale h.scale_next.2,
      ((h.beta.move h.drift_d.snd).trans w).scale h.scale_next.2⟩

theorem mating : Seam l q dst d :=
  ⟨h.arrived.toSite, h.right, h.tiny_d⟩

/-- Raw matching property. -/
theorem takeover {j' : α → ℤ} {k' : α → K P}
    (n : Node l (fun i => (q i).next) j' d)
    (hl : Tiny l A (fun i =>
      latitude (q i).next .future (j' i) (d i) - latitude (q i) .past (j i) ((dst) i)))
    (ht : Tiny l A (fun i =>
      tag (q i).next .future (j' i) (d i) (k' i) - tag (q i) .past (j i) ((dst) i) ((outK) i))) :
    ∀ᶠ i in l, (d i, k' i) ∈ page (q i).next .track (j' i) := by
  have e := h.mating.load_diff h.arrived.toNode hl ht
  filter_upwards [h.zone_d, h.spend (e.trans h.drift_load), h.border, h.src, n.cap_pos .future]
    with i hg he b hs hc
  exact (load_iff _ hc).mpr ⟨hg, by est [he, hs, b.forward]⟩

end Meeting

end

end OAI.MathematicalPhysics.NewtonianGravity.One.Link
