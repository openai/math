module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build.Strike

/-!
# Polynomial approximation: soundness, and the mode theory

Isolated frequency data (key at the root; response to a stationary
insertion) must be approximated by *polynomials* across the reeds of a
spin, for positive charge. We use the specific recurrence in `Pattern`.
Here we prove the validity and price side:

* Radial Taylor approximation of the pilot operator and of the test
  coefficients in the quadratic insertion.
* Iteration: a plane inverse updating the demodulated column, a Newton
  proxy updating the root, and a speed test updating the normalization.
* Soundness: a priced invariant gaining a fixed positive amount per
  step; key and response readout.

The other side (polyhedral frequency bookkeeping) need not look into
this proof; the interface gives the precise operations in the recurrence
and ensures mode admissibility throughout. At the end of this file
we finish assembling `ModeTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Mode.Build
open scoped XPay ZoomCalc.KRing KArith
open ZoomCalc
open scoped Matrix ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

-- Use a common list of background assumptions for these proofs.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ProfileTheory] [PlaneTheory] [LightTheory]
variable [EnergyTheory]

open Invoice (Spot)

open Pattern (Data Trial Multiplier Angular)

variable [Request] [Design] [Forecast] {s : Stage} {t : Piano s} {w : ℝ}
variable {r : Reed} {p e : ℝ} {H : MF}

abbrev depth (s : Stage) := s.m.v 230.073
abbrev fine (s : Stage) := s.fy (s.v 230.0725)
abbrev target (s : Stage) := s.fy (s.v 230.072)
abbrev tick (s : Stage) := s.fy 0.05

/-! ## Two Taylor truncations -/

def cut (s : Stage) (f : K4 → KC) :=
  strikeThrough f (depth s + 1)

namespace Piano
variable (t : Piano s)

def row (a : Spot) (i j : Fin 4) (X : K4) :=
  lc t.G X a (min i j) (max i j)

def probe (H : MF) (a b : Spot) (X : K4) :=
  EE.pair (H X) (bc t.G X a b)

def pattern (H : MF) : Data where
  skew := t.skew
  load a X := Matrix.of fun i j => cut s (t.row a i j) X
  probe a b := cut s (t.probe H a b)

theorem carrier (H r z) :
    (t.pattern H).carrier s r z = cov (t.shift r z) := rfl

end Piano

theorem cut_multiplier {d} {f : K4 → KC} (h : Sleeve d w f) :
    Multiplier w (depth s) (cut s f) :=
  ⟨stripe f,fun j => ⟨h.stripe j,h.still.stripe_period j⟩,fun _ => rfl⟩

theorem cut_reg {d} {f : K4 → KC} (h : Sleeve d w f) :
    Reg (cut s f) :=
  let m : Sleeve d w (cut s f) := .sum (r:=d) (s:=Finset.range (depth s+1)) fun j _ =>
    (Sleeve.x.pow j).smul (.angle (h.stripe j) (h.still.stripe_period j))
  m.reg

namespace Setup
variable (h : Setup t w)
include h

theorem row (a i j) : Sleeve (-reach s) w (t.row a i j) :=
  (Invoice.kernel_L a _ _).recipe.sleeve h.coat.field.base

theorem bc (a b) : Sleeve (-reach s) w (fun X => bc t.G X a b) :=
  .matrix fun i j => (Invoice.kernel_B a b i j).recipe.sleeve h.coat.field.base

theorem probe_sleeve (reg : Reg H) (still : Still H) (a b) :
    ∃ d, Sleeve d d (t.probe H a b) := by
  obtain ⟨_,u⟩ := reg.eePair (h.bc a b).reg
  exact ⟨_,.of_uniform (fun X y z k hk =>
    congrArg₂ EE.pair (still X y z k hk) ((h.bc a b).still X y z k hk)) u⟩

theorem order (reg : Reg H) (still : Still H) :
    Pattern.Order s (t.pattern H) :=
  ⟨fun a i j => cut_multiplier ((h.row a i j).mono le_rfl h.narrow),
   fun a b =>
    let ⟨_,q⟩ := h.probe_sleeve reg still a b
    ⟨_,cut_multiplier q⟩⟩

theorem row_deep (a i j) (X : K4) (hx : Price (-reach s) (X 2)) :
    Price (-204 * reach s) (t.row a i j X) :=
  ((Invoice.kernel_L a _ _).recipe.price (by xpay s.weight_pos []) (h.deep X hx)).mono
    (by push_cast; karith)

theorem bc_deep (a b) (X : K4) (hx : Price (-reach s) (X 2)) :
    Price (-234 * reach s) (Build.bc t.G X a b) :=
  fun i j => ((Invoice.kernel_B a b i j).recipe.price
    (by xpay s.weight_pos []) (h.deep X hx)).mono (by push_cast; karith)

/-- Truncation of the load coefficients. -/
theorem cut_row (a i j) {X : K4} (hx : Price (-s.bandR) (X 2)) :
    Price (fine s) (t.row a i j X - cut s (t.row a i j) X) :=
  (price_strikeThrough (h.row a i j) (fun _ hx _ =>
    h.row_deep a i j _ (zone .zero hx)) (reach_lt s) hx (depth s + 1)).mono (by
      push_cast
      xpay s.weight_pos [])

end Setup

structure Target (s : Stage) (H : MF) (p : ℝ) : Prop where
  reg : Reg H
  still : Still H
  radial : RadialData s p H

theorem inner_deep {x : K} (hx : Price (-s.bandR) x) :
    x ∈ disc (-reach s) 0 := by
  rw [mem_disc,sub_zero]; exact hx.high (reach_lt s)

theorem core_box {x : K} (hx : Price (-s.pitchR) x) : Price (-s.bandR) x :=
  hx.mono (by xpay s.weight_pos [])

theorem Target.core (k : Target s H p) : CorePrice s p H := by
  obtain ⟨u,_,eq,_,cost⟩ := k.radial
  intro X hx
  rw [← k.still.section_eq X,← eq _ _ hx]
  exact cost _ (inner_deep (core_box hx)) _

private theorem hol_pair {f g : K → KM} {U} (hf : Hol f U) (hg : Hol g U) :
    Hol (fun z => EE.pair (f z) (g z)) U := by
  unfold EE.pair
  intro _ h d
  refine Arc.sum fun i _ => Arc.sum fun j _ => ?_
  exact ((hf h d).entry i j).mul ((hg h d).entry i j)

private theorem edgeHol {v : MF} {d} (h : Sleeve d w v) (Y) :
    Hol (fun z => v (section4 z Y)) (disc d 0) :=
  (h.hol 0 Y).comp (g:=onSlice v) (f:=fun z => (z,Y)) (U:=disc d 0)
    (Hol.id.pair (.const Y)) (fun _ hz => ⟨hz,mem_disc_self⟩)

/-- Truncation of the quadratic probe. Use a radial representative:
the coefficients see only its germ; on the wide box we can still
price the approximation even though H need not agree there. -/
theorem cut_probe (h : Setup t w) (k : Target s H p) (a b) {X : K4}
    (hx : Price (-s.bandR) (X 2)) :
    Price (p-234*s.bandR) ((t.pattern H).probe a b X) ∧
    (Price (-s.pitchR) (X 2) →
      Price (p + fine s) (t.probe H a b X - (t.pattern H).probe a b X)) := by
  obtain ⟨u,_,eq,hol,cost⟩ := k.radial
  let Y := X 3
  let f (z : K) := EE.pair (u (z,Y)) (bc t.G (section4 z Y) a b)
  let B := h.bc a b
  have match_core z hz : f z = t.probe H a b (section4 z Y) :=
    congrArg₂ EE.pair (eq z Y hz) rfl
  have hf : Hol f (disc (-reach s) 0) := by
    exact hol_pair (hol Y) (edgeHol B Y)
  have price z (hz : z ∈ disc (-reach s) 0) : Price (p + -234*reach s) (f z) :=
    price_pair (cost z hz Y) (h.bc_deep a b _ (zone .zero hz))
  have px : Price (p-234*s.bandR) (f (X 2)) :=
    (price_pair (cost _ (inner_deep hx) Y)
      (h.close.Bcoeff (X:=section4 (X 2) Y) hx a b).right).mono (by karith)
  have e (n) : coeffZ f n = stripe (t.probe H a b) n (X 3) :=
    coeffZ_congr (germ_zone match_core) n
  have approx : Price (p+fine s) (f (X 2) - (t.pattern H).probe a b X) := by
    have taylor := Stripe.taylor hf price (reach_lt s) hx (depth s + 1)
    simp only [e] at taylor
    exact taylor.mono (by rw [add_assoc]; gcongr; push_cast; xpay s.weight_pos [])
  constructor
  · rw [← sub_sub_self (f (X 2)) ((t.pattern H).probe a b X)]
    exact px.sub (approx.mono (by eprice [s.weight_pos]))
  · intro core
    obtain ⟨_,bs⟩ := h.probe_sleeve k.reg k.still a b
    rw [← bs.still.section_eq X,← match_core _ core]
    exact approx

/-! ## Truncated push -/

namespace Piano
variable (t : Piano s)

def patched (ξ : Label) (u : MF) : MF :=
  fun X => Matrix.of fun i j =>
    ∑ a, cut s (t.row a i j) X * boost ξ u X a

def drive (r : Reed) (z) (u : MF) :=
  t.patched (t.shift r z) u - s.rest.L u

def fuel (r : Reed) (z) (u : MF) :=
  feed s.rest t.G (t.shift r z) u

theorem drive_eq (H r z u) : (t.pattern H).drive s r z u = t.drive r z u := by
  rw [Pattern.Data.drive,carrier,drive]
  congr 1
  funext X
  ext i j : 1
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,patched, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem patched_sym (ξ u) : SymF (t.patched ξ u) := by
  intro X
  ext i j : 1
  simp only [patched,Matrix.transpose_apply,Matrix.of_apply]
  -- rows are ordered
  unfold row
  rw [min_comm,max_comm]

end Piano

theorem Setup.push_sorted (h : Setup t w) (ξ) {u} (hu : Reg u) (sym : SymF u) (X i j) :
    push t.G ξ u X i j = ∑ a, t.row a i j X * boost ξ u X a := by
  have sy : SymF (push t.G ξ u) :=
    (h.valid.field.sym_L (reg_carry ξ hu) (sym.smul _)).smul _
  rcases le_total i j with le|le
  · simpa only [Piano.row,min_eq_left le,max_eq_right le] using
      push_apply h.valid ξ hu X i j
  · rw [← (sy X).apply i j]
    simpa only [Piano.row,min_eq_right le,max_eq_left le] using
      push_apply h.valid ξ hu X j i

/-- Throughout soundness the fields live at the base label. -/
abbrev BaseTile (s : Stage) (r : Reed) := Tile s.bandR s.bandR (s.baseNote r).lab

namespace Stand
open scoped DPrice
variable (h : Stand t w r)
include h

theorem patched {u} (a : BaseTile s r u) (ξ) : BaseTile s r (t.patched ξ u) := by
  have c : h.tone.all.HasM u := ⟨a.w,fun _ _ => trivial⟩
  have d : h.tone.all.HasM (t.patched ξ u) :=
    .matrix fun i j => .sum Finset.univ fun k =>
      (c.boost ξ k).strike (h.row k i j) (depth s+1)
  exact ⟨d.wide,t.patched_sym ξ u⟩

theorem drive {u} (a : BaseTile s r u) (z) : BaseTile s r (t.drive r z u) :=
  (h.patched a _).sub (h.close.left.tile h.low_q a)

theorem step_shift {z : K} (p : Price 0 z) : Price (-s.bandR) (t.shift r z) := by
  have k : Price (-s.bandR) (s.baseKey r) := (probe h.test).key h.toValid
  unfold Piano.shift key
  dprice s.weight_pos [p,h.time,h.skew,k]

theorem fuel_tile {u} (a : BaseTile s r u) {z} (p : Price 0 z) :
    BaseTile s r (t.fuel r z u) :=
  h.close.tile h.low_q ⟨rfl,h.step_shift p,rfl⟩ a

theorem fuel_cost {u} (a : BaseTile s r u) {z} (p : Price 0 z) {q} (b : Price q u) :
    Price (q-208*s.bandR) (t.fuel r z u) := by
  rw [← add_zero (q-208*s.bandR)]
  exact (h.close.mono (by xpay s.weight_pos [])).perturb h.tone.toSpan a.w b
    (h.step_shift p) (by rw [add_zero]; exact h.step_shift p)

theorem patch_error {u} (a : BaseTile s r u) {q} (b : Price q u)
    {z} (p : Price 0 z) :
    Price (fine s + (q-4*s.bandR)) (t.fuel r z u - t.drive r z u) := by
  rw [Piano.fuel,feed,Piano.drive,sub_sub_sub_cancel_right]
  intro X i j
  rw [Pi.sub_apply,Matrix.sub_apply,h.push_sorted _ a.reg a.sym,Piano.patched,
    Matrix.of_apply,← Finset.sum_sub_distrib]
  refine Price.sum fun k _ => ?_
  rw [← sub_mul]
  by_cases hx : Price (-s.bandR) (X 2)
  · exact (h.cut_row k i j hx).mul (h.tone.price_boost a.w b (h.step_shift p) X k)
  rw [boost_zero (h.tone.outside a.w hx),mul_zero]
  exact .zero

end Stand

/-! ## Soundness invariant -/

structure Ready (t : Piano s) (w : ℝ) (r : Reed) (e : ℝ) (c : Trial) : Prop
    extends Stand t w r where
  pos : 0 < r.q
  bottom : 0 ≤ e
  cap : e ≤ target s + tick s
  tile : BaseTile s r c.field
  key : Price (e + 6*tick s) (t.loc r - c.offset)
  field : Price (e + 4*tick s) (t.U r (t.loc r) - c.field)
  mass : Price (e + 2*tick s) ((t.keys.r₀ r)^2 - c.mass)

private theorem meters (s : Stage) :
    0 ≤ s.bandR ∧ s.bandR ≤ fee s ∧ fee s ≤ range s ∧
    10000*range s ≤ tick s :=
  by xpay s.weight_pos []

private theorem wide_mark (s : Stage) :
    5*tick s ≤ hull s ∧ hull s ≤ 5*tick s ∧
    9*tick s ≤ s.fy 0.48 :=
  by xpay s.weight_pos []

theorem Hit.U_tile {z} (h : Hit t w r z) :
    BaseTile s r (t.U r z) :=
  h.played_base.tile

theorem Stand.positive_polarity (h : Stand t w r) (p : 0 < r.q) :
    (t.keys.r₀ r)^2 * t.keys.slope r = 1 := by
  rw [h.r_mul,polarity,abs_of_pos p,div_self p.ne']

theorem Stand.ready (h : Stand t w r) (pos : 0 < r.q) :
    Ready t w r 0 (Pattern.start s r) := by
  refine ⟨h,pos,le_rfl,by xpay s.weight_pos [],h.start.tile,?_,?_,?_⟩
  · change Price _ (t.loc r - 0)
    rw [sub_zero]
    exact h.loc_price.mono (by xpay s.weight_pos [])
  · exact (h.target.base h.loc_price (by xpay s.weight_pos [])).1.mono
      (by xpay s.weight_pos [])
  · let y := (t.keys.r₀ r)^2
    let b := t.keys.slope r
    let a := 2*r.q*s.τ
    change Price _ (y - a⁻¹)
    rw [show y - a⁻¹ = -(y*(b-a)/a) by
          kring [show y*b = 1 from h.positive_polarity pos,show a ≠ 0 from h.model.2.ne_zero]]
    exact ((h.r_sq_price.mul h.slope_close).div h.model.2).neg.mono
      (by xpay s.weight_pos [])

variable {c : Trial}

namespace Ready
variable (h : Ready t w r e c)
include h

private theorem room : e + 20*tick s ≤ fine s :=
  (add_le_add (h.cap) le_rfl).trans (by xpay s.weight_pos [])

theorem offset : Price (hull s) c.offset := by
  rw [← sub_sub_self (t.loc r) c.offset]
  exact h.loc_hull.sub (h.key.mono (by karith [meters s,h.bottom,wide_mark s]))

theorem cheap : Price 0 c.offset :=
  h.offset.mono (by xpay s.weight_pos [])

theorem atTrial : Hit t w r c.offset := h.inner h.offset

theorem key_read : Price e (t.keys.root r - Pattern.key s r c) := by
  rw [h.root,Build.key,Pattern.key,add_sub_add_left_eq_sub,← mul_sub]
  exact (h.time.1.mul h.key).mono (by eprice [s.weight_pos])

theorem motion : Price (e+5*tick s) (t.U r (t.loc r) - t.U r c.offset) :=
  fun X => ((h.scale_U.coord X).lip h.target.price h.atTrial.price h.key).mono
    (by karith [meters s])

theorem local_error : Price (e+4*tick s) (t.U r c.offset - c.field) := by
  simpa only [sub_sub_sub_cancel_left] using h.field.sub (h.motion.mono (by karith [meters s]))

theorem field_price : Price (-5*s.bandR) c.field := by
  rw [← sub_sub_self (t.U r (t.loc r)) c.field]
  exact h.target.U_price.sub (h.field.mono (by karith [meters s,h.bottom]))

theorem mass_price : Price (-s.bandR) c.mass := by
  rw [← sub_sub_self ((t.keys.r₀ r)^2) c.mass]
  exact h.r_sq_price.sub (h.mass.mono (by karith [meters s,h.bottom]))

/-! ### Fundamental defect estimate

Evaluate the exact drive at the solved column of the current trial
offset. The truncation error lies beyond the horizon. The error due
to the trial's input field **gains** (the rate g below), because at
small offset the exact drive is a perturbation of zero. We also need
a non-gaining version at unit-separated offsets (for speed).
-/

local notation "U" => t.U r c.offset

theorem defect {z : K} (p : Price 0 z) {g} (budget : g ≤ hull s)
    (q : Price (-s.bandR+g) (t.shift r z)) :
    Price (e+4*tick s-208*s.bandR+g)
      (t.fuel r z U - t.drive r z c.field) := by
  rw [← sub_add_sub_cancel _ (t.fuel r z c.field)]
  refine Price.add ?_ ((h.patch_error h.tile h.field_price p).mono
    (by karith [meters s,h.room,budget,wide_mark s]))
  rw [Piano.fuel,Piano.fuel,← feed_sub h.close.left.toValid h.valid _
    h.atTrial.U_tile.reg h.tile.reg]
  exact (h.close.mono (budget.trans (by xpay s.weight_pos []))).perturb h.tone.toSpan
    (h.atTrial.U_wide.sub h.tile.w) h.local_error (h.step_shift p) q

theorem paid :
    Price (e+9*tick s-208*s.bandR)
      (t.fuel r c.offset U - t.drive r c.offset c.field) :=
  (h.defect h.cheap le_rfl (h.shift_price h.test h.atTrial.price h.offset
    (by xpay s.weight_pos []))).mono (by karith [wide_mark s])

/-! ### Plane solve and Newton proxy -/

local notation "src" => t.drive r c.offset c.field
local notation "base" => s.baseNote r
local notation "ans" => s.rest.answer (s.dual base) src 1

theorem solved :
    Plays s.rest s.bandR s.bandR (base).lab (s.dual base) src 1 (ans).1 (ans).2 :=
  ((probe h.test).route h.toScene).ans (h.drive h.tile _) (fun n => (h.tone.ne n).elim)

theorem solve_error :
    Price (e+8*tick s) (U - (ans).1, (t.D r c.offset : KC) - (ans).2) :=
  let k := (probe h.test).route h.toScene
  (k.quote (h.atTrial.played_base.sub h.solved k.valid)
    ((h.fuel_tile h.atTrial.U_tile h.cheap).sub (h.drive h.tile _))
    h.paid (by rw [sub_self]; exact .zero)).mono (by karith [meters s])

theorem solve_field :
    Price (e+tick s + 4*tick s) (t.U r (t.loc r) - (ans).1) := by
  rw [← sub_add_sub_cancel _ U]
  exact (h.motion.mono (by karith)).add
    (h.solve_error.fst.mono (by karith [meters s]))

theorem newton :
    Price (e+tick s + 6*tick s)
      (t.loc r - (c.offset - (ans).2.re/(2*r.q*s.τ))) := by
  have n := h.scale_step.lip h.loc_hull h.offset h.key
  rw [h.fixed] at n
  rw [← sub_add_sub_cancel _ (t.step r c.offset)]
  refine (n.mono (by karith [wide_mark s,meters s])).add ?_
  rw [Piano.step, ← neg_sub, sub_sub_sub_cancel_left, ← sub_div]
  have p := h.solve_error.snd.re
  simp only [KC.sub_re,KC.ofK_re] at p
  exact (p.div h.model.2).neg.mono (by karith [meters s])

/-! ### Speed and mass -/

omit h in
private theorem listen_cost {q : ℝ} {u v}
    (k : Stand t w r) (a : BaseTile s r u) (b : BaseTile s r v)
    (pu : Price p u) (pv : Price q v) :
    Price (p+q + -s.bandR) (listen u v) :=
  (price_pairings a.reg b.reg (k.tone.support a.w.within) pu pv).1

abbrev quality (s : Stage) (e : ℝ) := e+4*tick s-220*s.bandR

theorem listen_error {z} (p : Price 0 z) :
    Price (quality s e) (listen U (t.fuel r z U) - listen c.field (t.drive r z c.field)) := by
  have u := h.atTrial.U_tile
  have a := h.fuel_tile u p
  rw [← sub_add_sub_cancel _ (listen c.field (t.fuel r z U)),← listen_sub_left,
    ← listen_sub_right]
  refine Price.add ?_ ?_
  · exact (listen_cost h.toStand (u.sub h.tile) a h.local_error
      (h.fuel_cost u p h.atTrial.U_price)).mono (by
        unfold quality; karith [meters s])
  · exact (listen_cost h.toStand h.tile (a.sub (h.drive h.tile _)) h.field_price
      (h.defect (g:=0) p (by xpay s.weight_pos []) (by rw [add_zero]; exact h.step_shift p))).mono
      (by unfold quality; karith [meters s])

theorem speed (H) :
    Price (quality s e) (t.keys.slope r - (t.pattern H).speed s r c) := by
  rw [h.slope,← sub_add_sub_cancel _ (slopeZ (t.D r) c.offset)]
  refine Price.add ((h.scale_D.slope.lip h.target.price h.atTrial.price h.key).mono
    (by unfold quality; karith [meters s])) ?_
  rw [← h.atTrial.central, Pattern.Data.speed,t.drive_eq,t.drive_eq, ← sub_div, ← KC.sub_re,
    listen_sub_right, listen_sub_right, sub_sub_sub_comm]
  exact (((h.listen_error (h.cheap.add Price.one)).sub
    (h.listen_error (h.cheap.sub Price.one))).re.div (show Low 0 (2:K) by zprice [])).mono
    (by karith)

omit h in
private theorem step_mass {m b : K} (pos : m*b = 1) {q : K} (ne : q ≠ 0) (x y : K) :
    m - (x + (1 - x*y)/q) =
      -((m-x)*(b-q) + x*(b-y))/q := by
  kring [pos,ne]

theorem mass_update (H) :
    Price (e + tick s + 2*tick s)
      ((t.keys.r₀ r)^2 -
        (c.mass + (1-c.mass*(t.pattern H).speed s r c)/(2*r.q*s.τ))) := by
  rw [step_mass (h.positive_polarity h.pos) h.model.2.ne_zero]
  have a := h.mass.mul h.slope_close
  have b := h.mass_price.mul (h.speed H)
  exact (((a.mono (by unfold quality; karith [wide_mark s,meters s])).add b).neg.div h.model.2).mono
    (by unfold quality; karith [meters s])

theorem step (H) (he : e ≤ target s) :
    Ready t w r (e + tick s) ((t.pattern H).step s r c) := by
  unfold Pattern.Data.step
  rw [t.drive_eq]
  exact ⟨h.toStand, h.pos, add_nonneg h.bottom (by xpay s.weight_pos []),
    add_le_add he le_rfl,h.solved.tile,h.newton,h.solve_field,h.mass_update H⟩

end Ready

/-! ## Response readout

Compare the truncated quadratic integrand evaluated at the trial field
with the exact integrand at the trial offset. On the core we have both
the field and probe approximations. Off it (but in the wide box), the
probe need only have good price, since the exact field vanishes. Outside
the box both fields vanish.
-/

def mix (f : Spot → Spot → K4 → KC) (ξ : Label) (u : MF) (X : K4) :=
  ∑ a, ∑ b, f a b X * boost ξ u X a * conj (boost ξ u X b)

theorem lifts_mix {f : Spot → Spot → K4 → KC} (reg : ∀ a b, Reg (f a b))
    (ξ) {u} (hu : Reg u) :
    Lifts (mix f ξ u) := by
  unfold mix
  exact LiftsOn.sum fun a _ => LiftsOn.sum fun b _ =>
    ((reg a b).lifts.mul (boost_reg ξ hu a).lifts).mul (boost_reg ξ hu b).lifts.conj

private theorem swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → KC) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b =
      ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  calc
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f i j a b := Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem pair_duo (t : Piano s) {u} (hu : Reg u) (H ξ X) :
    EE.pair (H X) (duo t.G ξ u X) = mix (t.probe H) ξ u X := by
  simp only [mix,Piano.probe,EE.pair,duo_apply t.G ξ hu,Finset.mul_sum, Finset.sum_mul,
    ← mul_assoc]
  exact swap _

theorem Hit.direct_mix {z} (h : Hit t w r z) (H) :
    t.direct H r z =
      (t.keys.r₀ r)^2 • pave (mix (t.probe H) (t.shift r z) (t.U r z)) := by
  rw [t.direct_eq,h.density_eq,couple_scale,t.B_eq,couple]
  simp only [pair_duo t h.U_wide.reg]

theorem Piano.response (t : Piano s) (H r c) :
    (t.pattern H).response s r c =
      c.mass • pave (mix (t.pattern H).probe (t.shift r c.offset) c.field) := rfl

theorem mix_zero {u X} (j : jet4 u X = 0) (f ξ) : mix f ξ u X = 0 := by
  simp [mix,boost_zero j]

namespace Along

theorem mul_core {x y a b : KC} {q : ℝ} (h : Price p y)
    (d : a = 0 ∨ Along e p x y)
    (k : Along e q a b) :
    Along e (p+q) (x*a) (y*b) := by
  rcases d with rfl|d
  · simpa only [mul_zero] using (Along.refl h).mul k
  exact d.mul k

theorem pave_pair {u v : K4 → KC}
    (hu : Lifts u) (hv : Lifts v) {R : ℝ}
    (outside : ∀ X, ¬ Price R (X 2) → u X = 0 ∧ v X = 0)
    (inside : ∀ X, Price R (X 2) → Along e p (u X) (v X)) :
    Along e (p+R) (pave u) (pave v) := by
  have all X : Along e p (u X) (v X) := by
    by_cases hx : Price R (X 2)
    · exact inside X hx
    rw [(outside X hx).1,(outside X hx).2]
    exact Along.refl .zero
  refine ⟨price_pave hu (fun X => (all X).left)
      (fun X ne => by_contra fun hx => ne (outside X hx).1),
    price_pave hv (fun X => (all X).right)
      (fun X ne => by_contra fun hx => ne (outside X hx).2),?_⟩
  rw [← pave_sub, add_right_comm]
  exact price_pave (hu.sub hv) (fun X => (all X).diff)
    (fun X ne => by_contra fun hx => ne (sub_eq_zero.mpr
      ((outside X hx).1.trans (outside X hx).2.symm)))

end Along

namespace Ready
variable (h : Ready t w r e c) (k : Target s H p)
include h k

local notation "U" => t.U r c.offset
local notation "zeta" => t.shift r c.offset
local notation "leftMix" => mix (t.probe H) zeta U
local notation "rightMix" => mix (Pattern.Data.probe (t.pattern H)) zeta c.field
local notation "gain" => e+tick s

theorem mix_along (X : K4) (hx : Price (-s.bandR) (X 2)) :
    Along gain (p-252*s.bandR) (leftMix X) (rightMix X) := by
  have m : Along gain (-5*s.bandR) U c.field :=
    ⟨h.atTrial.U_price,h.field_price,h.local_error.mono (by karith [meters s])⟩
  have j (a) := h.tone.boost_pair h.atTrial.U_wide h.tile.w m
    (Along.refl (h.step_shift h.cheap)) X a
  unfold mix
  refine Along.sum fun a => Along.sum fun b => ?_
  have d := cut_probe h.toSetup k a b hx
  refine ((Along.mul_core d.1 ?_ (j a)).mul (j b).star).mono (by karith)
  by_cases core : Price (-s.pitchR) (X 2)
  · exact Or.inr
      ⟨(price_pair (k.core X core) (h.close.Bcoeff hx a b).right).mono (by karith),
       d.1,(d.2 core).mono (by karith [meters s,h.room])⟩
  exact Or.inl (boost_zero (h.atTrial.U_small.jet core) zeta a)

theorem integrals :
    Along gain (p-252*s.bandR + -s.bandR) (pave leftMix) (pave rightMix) := by
  have d := h.probe_sleeve k.reg k.still
  refine Along.pave_pair (lifts_mix ?_ _ h.atTrial.U_wide.reg)
    (lifts_mix ?_ _ h.tile.reg) ?_ (h.mix_along k)
  · intro a b; obtain ⟨_,w⟩ := d a b; exact w.reg
  · intro a b; obtain ⟨_,w⟩ := d a b; exact cut_reg w
  · exact fun _ hx =>
      ⟨mix_zero (h.tone.outside h.atTrial.U_wide hx) _ _,
       mix_zero (h.tone.outside h.tile.w hx) _ _⟩

theorem response :
    Price (p+e) (t.keys.P H r - (t.pattern H).response s r c) := by
  rw [h.P,← sub_add_sub_cancel _ (t.direct H r c.offset)]
  refine Price.add (((h.scale_direct k.reg k.core).lip h.target.price h.atTrial.price h.key).mono
    (by eprice [s.weight_pos])) ?_
  rw [h.atTrial.direct_mix,t.response]
  have m : Along gain (-s.bandR) ((t.keys.r₀ r)^2) c.mass :=
    ⟨h.r_sq_price,h.mass_price,h.mass.mono (by karith [meters s])⟩
  exact (m.smul (h.integrals k)).diff.mono (by karith [meters s])

end Ready

/-! ## Recurrence properties -/

theorem Stand.sound (h : Stand t w r) (pos : 0 < r.q) (k : Target s H p) :
    Pattern.Sound s t.keys H p (t.pattern H) r (Ready t w r) where
  start := h.ready pos
  field a := ⟨a.tile.w,a.tile.sym⟩
  source a z := by
    rw [t.drive_eq]
    exact ⟨(h.drive a.tile z).w,(h.drive a.tile z).sym⟩
  step a he := a.step H he
  key a := a.key_read
  response a := a.response k

theorem Setup.recurrences (h : Setup t w) :
    Pattern.Recurrences s t.keys where
  base hr _ :=
    let p := probe hr
    let d : fee s ≤ s.pinLoss := by xpay s.weight_pos []
    ⟨(h.stand hr).tone.ne,((p.route h.toScene).mono d).toPass,
     fun i hi n l => (p.gap h.toValid i hi n l).mono d⟩
  test reg still _ radial :=
    ⟨_,h.order reg still, fun _ hr pos => ⟨_,(h.stand hr).sound pos ⟨reg,still,radial⟩⟩⟩

/-! ## Assembling the mode theory -/

variable [PolyTheory]

theorem Setup.board (h : Setup t (s.fy s.b')) : Board s t.keys where
  toInversions := h.inversions
  playing := h.playing
  calibration hr := (h.stand hr).calibration
  insertions := h.insertions
  liftable := h.liftable
  polynomial := PolyTheory.polynomial h.toValid h.recurrences

theorem ensemble (h : Scene s (s.fy s.b')) : Ensemble s where
  keys pilot := (h.actualSetup pilot).board
  ideal := h.idealSetup.board
  ideal_law hr := (h.idealSetup.stand hr).idealLaw
  thin hw hp _ pilot :=
    ((show Scene s _ from ⟨h.toValid,hw,hp⟩).actualSetup pilot).inversions
  thin_ideal hw hp :=
    (show Scene s _ from ⟨h.toValid,hw,hp⟩).idealSetup.inversions
  comparison pilot := (h.actualSetup pilot).duet.comparison (by xpay s.weight_pos [])
  X_base pilot := (h.actualSetup pilot).base_X
  lipschitz {G G'} pilot pilot' _ lam g :=
    let m : Duet (actual s G) (actual s G') _ _ :=
      ⟨h.actualSetup pilot, h.actualSetup pilot', h.lipschitz pilot pilot' lam g, by
        rw [show (actual s G).skew = (actual s G').skew from rfl,sub_self]; exact .zero⟩
    m.comparison (by eprice [s.weight_pos])
  stability := h.stability

end Mode.Build
end

section

open ZoomCalc Mode

theorem modeTheory
    [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
    [ProfileTheory] [PlaneTheory] [LightTheory] [EnergyTheory] [PolyTheory] :
    ModeTheory where
  hermite := LightTheory.hermite
  size := LightTheory.size
  spectral := LightTheory.spectral
  energy := LightTheory.energy
  plane := LightTheory.plane
  ensemble h := Build.ensemble (Build.scene h)
  emission pos _ hp _ pilot _ ha := Build.Lamp.laws ⟨pos,hp,pilot,ha⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.modeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
