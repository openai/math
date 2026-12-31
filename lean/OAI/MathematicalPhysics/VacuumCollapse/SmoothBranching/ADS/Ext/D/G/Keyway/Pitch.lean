module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Post
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Register
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.SynthesisLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Replaying in a period

Transfer to the slope variable via exact tiling. Tools for reading
the calibrated slope slot and sticker.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow

section

open ZoomCalc
open scoped Classical Matrix

open Head

namespace Pin

open Post
variable [Zoom] {x z : K}

/-! ## Paint and gate on the saw -/

open ZoomCalc.K.smoothTransition in
theorem paint_nonneg (x) : 0 ≤ paint x := mul_nonneg (nonneg _) (nonneg _)

open ZoomCalc.K.smoothTransition in
theorem paint_le_one (x) : paint x ≤ 1 :=
  (mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _)

theorem int_short (hz : IntK z) (h : |z| < 1) : z = 0 := by
  rcases lt_trichotomy z 0 with l | e | l
  · linarith only [hz.add_one_le .zero l, (abs_lt.mp h).1]
  · exact e
  · linarith only [IntK.zero.add_one_le hz l, (abs_lt.mp h).2]

theorem saw_le (x) : |saw x| ≤ 1/2 := (IntK.exists_nearest x).choose_spec.2

theorem wrap_le (x) : |wrap x| ≤ 1/2 := by
  rw [wrap, abs_mul, abs_of_nonneg (paint_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (paint_le_one _)).trans (saw_le _)

theorem wrap_int (h : gate x ≠ 0) : IntK (x - wrap x) := by
  obtain ⟨z,i,_,e⟩ := gate_on h
  rwa [e,sub_sub_cancel]

theorem wrap_tiny (hz : IntK z) (h : x-z ≺ₖ 1) : wrap x = x-z ∧ gate x = 1 :=
  (gate_one hz (by kgrow [h])).symm

variable [Request] [Design] [Forecast] {m : Menu}
  {b : Roll m K} {h : Hue m} {p : Pool m} {ψ : K} {P : Post m K}

/-! ## Slot identities -/

structure Ready (b : Roll m K) (f : ℝ) (P : Post m K) : Prop where
  reg : b.Register f
  cotton (h : Hue m) : 1 ≺ₖ P.cotton h

variable {f : ℝ} {n : K}

namespace Ready

theorem narrow (u : Ready b f P)
    (a : P.pin b h p ψ n z ≲ₖ 1) (v : b.plot h n ≲ₖ 1) :
    ψ - b.pool p - z ≺ₖ 1 ∧ b.mesh h * (ψ - b.pool p - z) - n ≺ₖ 1 := by
  unfold pin at a
  unfold Roll.plot at v
  have g : 1 ≺ₖ b.mesh h := by kgrow [u.reg.mesh_price h, u.reg.grid_pos h]
  have r : b.mesh h * (ψ - b.pool p - z) - n ≺ₖ 1 := by kgrow [a,u.cotton h]
  have rn : b.mesh h * (ψ - b.pool p - z) ≺ₖ b.mesh h := by
    rw [← sub_add_cancel (b.mesh h * _) n]
    apply KStrict.add (r.trans g)
    kgrow [v, g, u.reg.tau_small, u.reg.tau_pos]
  exact ⟨by kgrow [rn], r⟩

end Ready

end Pin

end

/-!
# Schedule in the mask variable

As we average over the mask clock of a packet, use a centered
interval and a time coordinate `t` very nearly the slot pitch.
The would-be slot is extended smoothly into the gaps between slots,
so the entire fixed-point/response experiment can be viewed as a family
on that interval.

* Under satellite support, for the knots in the squarefree experiment
  there is at most one possible tick at each `t`. Near either endpoint
  even that is impossible.
* A mask drift is allowed. The sticker weight factorizes through
  a (slot-scale) periodic pulse times a smooth taper at the decoded
  pitch.

This implements the slot geometry in ADS D, F.C2, F.C12.
-/

section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast] {m : Menu}

namespace Tape

open Head Post

variable [Zoom] (b : Roll m K) (h : Hue m) (P : Post m K)

/-- Half-length of averaging interval. -/
def rad : K := (1/2) / b.tau

def window : Set K := Set.Icc (-(rad b)) (rad b)

/-- Inverse slot spacing, in t units. -/
def teeth : K := b.tau * b.mesh h

/-- Decoded slot and pitch (also defined in gaps). -/
def slot (t : K) : K :=
  teeth b h * t - wrap (teeth b h * t)

def v (t : K) : K := b.plot h (slot b h t)

/-- Periodic shift. -/
def shim (x : K) : K := -(wrap x / teeth b h)

/-- Periodic pulse with a drift D. -/
def pulse (x D : K) : K :=
  gate x * paint (P.cotton h * (wrap x + b.mesh h * D))

/-- Decoded slot weight. -/
def weight (t D : K) : K :=
  pulse b h P (teeth b h * t) D * paint (v b h t)

variable {b h P} {f : ℝ} {t : K}

section
variable (r : b.Register f)
include r

theorem rad_pos : 0 < rad b := div_pos (by norm_num) r.tau_pos

theorem rad_price : ExactPrice 0 (rad b) := by unfold rad; zprice [r.tau]

variable (h)

theorem teeth_pos : 0 < teeth b h :=
  mul_pos r.tau_pos (r.mesh_pos _)

theorem teeth_price : ExactPrice (-(f*h.band.grid)) (teeth b h) := by
  simpa only [teeth, zero_add] using r.tau.mul (r.mesh_price h)

theorem shim_small (x) : shim b h x ≺ₖ 1 := by
  rw [shim]
  kgrow [Pin.wrap_le x, teeth_price h r, r.grid_pos h]

theorem v_eq (t) : v b h t = t + shim b h (teeth b h * t) := by
  rw [v, Roll.plot, ← teeth, slot, shim, sub_div, mul_div_cancel_left₀ _ (teeth_pos h r).ne',
    sub_eq_add_neg]

theorem v_price (ht : t ∈ window b) : Price 0 (v b h t) := by
  rw [v_eq h r]
  exact ((rad_price r).price.of_abs_le ((abs_le.mpr ht).trans (le_abs_self _))).add
    (by kgrow [shim_small h r (teeth b h * t)])

theorem inside (a : v b h t ≲ₖ 1) : |t| < rad b := by
  have c : t ≲ₖ 1 := by
    rw [eq_sub_iff_add_eq.mpr (v_eq h r t).symm]
    exact a.sub (shim_small h r _).bound
  unfold rad
  kgrow [c, r.tau_pos, r.tau_small]

variable {h}

theorem weight_inside {D} (w : weight b h P t D ≠ 0) : |t| < rad b :=
  inside h r (by kgrow [Post.paint_on (mul_ne_zero_iff.mp w).2])

theorem unroll {z} (ht : t ∈ window b) (i : IntK z) (hz : b.tau*t - z ≺ₖ 1) : z = 0 := by
  apply Pin.int_short i
  have a : |b.tau * t| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos r.tau_pos, mul_comm]
    exact (le_div_iff₀ r.tau_pos).mp (abs_le.mpr ht)
  rw [← sub_sub_cancel (b.tau*t) z]
  have q : |b.tau*t - z| < 1/2 := by kgrow [hz]
  exact (abs_sub _ _).trans_lt (by linarith only [a,q])

end

/-! ## Satellite support -/

section
variable (r : b.Register f)
include r

/-- A paid tick at unit knot entry is fixed by t. -/
theorem tick {x : K} {j : ℝ} (ht : t ∈ window b) (hj : f * h.band.grid < j)
    (i : IntK x) (hx : x / b.mesh h ≺ₖ 1)
    (u : Roll.NearTurn j (b.tau*t - x/b.mesh h)) :
    x = slot b h t ∧ |t| < rad b := by
  obtain ⟨z,iz,price⟩ := u
  have tiny : b.tau*t - x/b.mesh h - z ≺ₖ 1 := by
    kgrow [price, (r.grid_pos h).trans hj]
  rw [sub_right_comm] at tiny
  have htz : b.tau*t - z ≺ₖ 1 := by simpa using tiny.add hx
  rw [unroll r ht iz htz, sub_zero] at price htz
  have m : teeth b h*t - x ≺ₖ 1 := by
    rw [teeth, mul_right_comm, ← div_mul_cancel₀ x (r.mesh_pos h).ne', ← sub_mul]
    kgrow [price, r.mesh_price h, hj]
  exact ⟨by rw [slot, (Pin.wrap_tiny i m).1, sub_sub_cancel],
    by unfold rad; kgrow [htz, r.tau_pos]⟩

theorem satellite {n} (g : Ticket m n) {I d} {D : K} {j : ℝ}
    (hs : Solo.Proper I) (ht : t ∈ window b) (hj : f * h.band.grid < j) (hD : Price j D)
    (s : b.Satellite j h d (b.tau*t + b.pool g.pool + D))
    (knot : d.knot = (g.hard I 0).knot) :
    d = g.hard I (slot b h t) ∧ |t| < rad b := by
  have s' : b.Satellite j h d (b.tau*t + b.pool g.pool) :=
    s.shift r (.of_price (by rw [sub_add_cancel_left]; exact hD.neg))
  have k : d.knot g.pool = g.knot I := by rw [knot]; exact Hard.knot_strike ..
  have pivot (i) (ne : d.knot g.pool i ≠ 0) :
      d.tick g.pool i = slot b h t * d.knot g.pool i ∧ |t| < rad b := by
    have u := s'.tick g.pool i
    rw [add_sub_cancel_right] at u
    have a := s.1.int_tick g.pool i
    have c := (s.1.tick_halo r g.pool i).down
    rw [k] at ne u ⊢
    rcases g.knot_cases hs i with w | w | w
    · contradiction
    · rw [w, one_mul] at u
      rw [w, mul_one]
      exact tick r ht hj a c u
    · rw [w, mul_neg_one, ← neg_eq_iff_eq_neg]
      apply tick r ht hj a.neg (by rw [neg_div]; exact c.neg)
      rw [w, neg_one_mul] at u
      rw [neg_div]
      simpa only [neg_sub' , neg_neg] using u.neg
  constructor
  · refine Prod.ext knot (funext fun p => funext fun i => ?_)
    change d.tick p i = slot b h t * (g.hard I 0).knot p i
    rw [← knot]
    by_cases e : d.knot p i = 0
    · rw [e, mul_zero]; exact s.mute r hj e
    by_cases ep : p = g.pool
    · subst p; exact (pivot i e).1
    rw [knot, Ticket.hard, Hard.knot_strike' _ _ _ ep] at e
    exact (e rfl).elim
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (show d.knot g.pool ≠ 0 by rw [k]; exact g.knot_ne hs)
    exact (pivot i hi).2

end

/-! ## Badge decoded -/

variable (r : Pin.Ready b f P) {p : Pool m} {ψ D : K}
include r

section

variable (mask : ψ = b.tau*t + b.pool p + D) (hD : b.mesh h * D ≺ₖ 1) (ht : t ∈ window b)
include mask hD ht

private theorem paid {x z} (i : IntK x) (j : IntK z)
    (pin : P.pin b h p ψ x z ≲ₖ 1) (plot : b.plot h x ≲ₖ 1) :
    note b h p ψ = slot b h t ∧ P.badge b h p ψ = weight b h P t D := by
  obtain ⟨note',badge'⟩ := Post.loose_of_huge r.reg (r.cotton h) j i pin plot
  obtain ⟨g,s⟩ := r.narrow pin plot
  have e : ψ - b.pool p - z = b.tau*t - z + D := by rw [mask]; ring
  rw [e] at g
  have ez : z = 0 := by
    have d : D ≺ₖ 1 := by kgrow [hD, r.reg.mesh_price h, r.reg.grid_pos h]
    exact unroll r.reg ht j (by simpa using g.sub d)
  have ep : b.mesh h * (ψ - b.pool p - z) - x = teeth b h * t - x + b.mesh h * D := by
    rw [e,ez,teeth]
    ring
  rw [ep] at s
  have tiny : teeth b h * t - x ≺ₖ 1 := by simpa using s.sub hD
  obtain ⟨w,a⟩ := Pin.wrap_tiny i tiny
  have read : slot b h t = x := by rw [slot,w,sub_sub_cancel]
  rw [note',badge',weight,pulse,v,a,w,read,one_mul,Post.pin,ep]
  exact ⟨rfl,rfl⟩

theorem decoded :
    P.badge b h p ψ = weight b h P t D ∧
      (P.badge b h p ψ ≠ 0 → note b h p ψ = slot b h t) := by
  by_cases e : P.badge b h p ψ ≠ 0
  · obtain ⟨i,c,z,j,a⟩ := Post.badge_on e
    obtain ⟨n,u⟩ := paid r mask hD ht i j (by kgrow [a]) (by kgrow [c])
    exact ⟨u, fun _ => n⟩
  refine ⟨?_, fun ne => (e ne).elim⟩
  by_cases w : weight b h P t D = 0
  · rw [w,not_ne_iff.mp e]
  simp only [weight, pulse, mul_eq_zero, not_or] at w
  obtain ⟨⟨g,k⟩,u⟩ := w
  have i : IntK (slot b h t) := Pin.wrap_int g
  apply (paid r mask hD ht i .zero ?_ ?_).2
  · rw [pin, slot]
    have ea : b.mesh h * (ψ - b.pool p - 0) - (teeth b h * t - wrap (teeth b h * t)) =
        wrap (teeth b h * t) + b.mesh h * D := by rw [mask, teeth]; ring
    rw [ea]
    kgrow [Post.paint_on k]
  · change v b h t ≲ₖ 1
    kgrow [Post.paint_on u]

end

end Tape

end

/-!
# Tile account

Analyticity on the decoded time coordinate; payment mass and exact
averaging for the mask period.
-/

section

open ZoomCalc
open scoped Classical Matrix

namespace Tape

open Head Post

variable [Zoom]

/-! ## Mass lower bounds -/

section
variable [IntegrationTheory]
variable {p : K → K} {a b c : K}

private theorem more (hp : Lifts p) (nonneg : ∀ x, 0 ≤ p x)
    (hab : a ≤ b) (hbc : b < c)
    (one : ∀ x ∈ Set.Icc a b, p x = 1) :
    b - a ≤ ∫ᶻ x in a..c, p x := by
  rw [← boxZ_add_k (b := b) (hp.restrict _)]
  have m : integralZ (boxZ a b) p = integralZ (boxZ a b) (fun _ => 1) := by
    apply integralZ_congr'
    rw [boxZ_set_k, Set.uIcc_of_le hab]
    exact one
  rw [m, integralZ_const_boxZ, Cart.content_k, smul_eq_mul, mul_one]
  refine le_add_of_nonneg_right
    (boxZ_pos (x := b) (hp.restrict _) ?_ (fun x _ => nonneg x) ?_ ?_).le
  · rw [Cart.content_k]; exact sub_pos.mpr hbc
  · rw [boxZ_set_k]; exact Set.left_mem_uIcc
  · rw [one b ⟨hab,le_rfl⟩]; exact one_pos

private theorem around (hp : Lifts p) (nonneg : ∀ x, 0 ≤ p x)
    (hb : 0 ≤ b) (hbc : b < c)
    (one : ∀ x ∈ Set.Icc 0 b, p x = 1) :
    b ≤ ∫ᶻ x in (-c)..c, p x := by
  rw [← boxZ_add_k (b := 0) (hp.restrict _)]
  have m := more hp nonneg hb hbc one
  rw [sub_zero] at m
  refine m.trans (le_add_of_nonneg_left
    (boxZ_pos (x := 0) (hp.restrict _) ?_ (fun x _ => nonneg x) ?_ ?_).le)
  · rw [Cart.content_k, zero_sub, neg_neg]; exact hb.trans_lt hbc
  · rw [boxZ_set_k]; exact Set.right_mem_uIcc
  · rw [one 0 ⟨le_rfl,hb⟩]; exact one_pos

end

variable [Request] [Design] [Forecast] {m : Menu} (b : Roll m K) (h : Hue m) (P : Post m K)

theorem pulse_nonneg (x D) : 0 ≤ pulse b h P x D :=
  mul_nonneg (Pin.paint_nonneg _) (Pin.paint_nonneg _)

theorem pulse_le (x D) : pulse b h P x D ≤ 1 :=
  (mul_le_of_le_one_left (Pin.paint_nonneg _) (Pin.paint_le_one _)).trans (Pin.paint_le_one _)

theorem weight_price (t D) : Price 0 (weight b h P t D) :=
  Price.one.of_le (mul_nonneg (pulse_nonneg ..) (Pin.paint_nonneg _))
    ((mul_le_of_le_one_left (Pin.paint_nonneg _) (pulse_le ..)).trans (Pin.paint_le_one _))

theorem weight_arc [ElemTheory] (t) {D} (a : Arc D)
    (w : ∀ s ∈ delta, Price 0 (P.cotton h * (b.mesh h * (D s - D 0)))) :
    Arc (fun s => weight b h P t (D s)) := by
  refine .mul (.mul (.const _) (arc_paint
    (.mul (.const _) (.add (.const _) (.mul (.const _) a))) (fun s hs => ?_))) (.const _)
  rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub]
  exact w s hs

theorem slot_lifts : Lifts (slot b h) :=
  let w := ((LiftsOn.const (teeth b h)).mul LiftsOn.id : Lifts _)
  w.sub (w.post model_wrap.lifts)

theorem v_lifts : Lifts (v b h) := by
  unfold v Roll.plot
  simp only [div_eq_mul_inv]
  exact (slot_lifts b h).mul (.const _)

theorem shim_lifts : Lifts (shim b h) := by
  unfold shim
  simp only [div_eq_mul_inv]
  exact (model_wrap.lifts.mul (.const _)).neg

variable {X X' : Type} [Reps X X'] {x D : X → K} {s : Set X}

theorem pulse_lifts (hx : LiftsOn x s) (hd : LiftsOn D s) :
    LiftsOn (fun y => pulse b h P (x y) (D y)) s :=
  (hx.post model_gate.lifts).mul (((LiftsOn.const _).mul ((hx.post model_wrap.lifts).add
    ((LiftsOn.const _).mul hd))).post model_paint.lifts)

theorem weight_lifts (hx : LiftsOn x s) (hd : LiftsOn D s) :
    LiftsOn (fun y => weight b h P (x y) (D y)) s :=
  (pulse_lifts b h P ((LiftsOn.const _).mul hx) hd).mul
    ((hx.post (v_lifts b h)).post model_paint.lifts)

/-- Currency multiplier for n legs. -/
def mass (n : ℕ) : K :=
  ∫ᶻ x, pulse b h P x 0 ^ n ∂unitZ

/-- Pair weight integral, including pitch taper. -/
def pairMass : K :=
  ∫ᶻ t in (-rad b)..rad b, weight b h P t 0 ^ 2

variable {b P} {f : ℝ} (r : Pin.Ready b f P) (c : 0 < P.cotton h)
include r c

theorem plateau {z} (hz : z ∈ Set.Icc 0 (P.cotton h)⁻¹) :
    pulse b h P z 0 = 1 ∧ wrap z = z := by
  have hz' : z - 0 ≺ₖ 1 := by rw [sub_zero]; kgrow [r.cotton h,hz.1,hz.2]
  obtain ⟨w,g⟩ := Pin.wrap_tiny .zero hz'
  rw [sub_zero] at w
  rw [pulse,mul_zero,add_zero,w,g,one_mul]
  refine ⟨paint_one ?_,rfl⟩
  rw [abs_of_nonneg (mul_nonneg c.le hz.1)]
  simpa [c.ne'] using mul_le_mul_of_nonneg_left hz.2 c.le

variable [IntegrationTheory]

theorem mass_lower (n) : (P.cotton h)⁻¹ ≤ mass b h P n := by
  rw [← sub_zero (P.cotton h)⁻¹]
  unfold mass unitZ
  apply more ((pulse_lifts b h P .id (.const _)).pow n)
    (fun _ => pow_nonneg (pulse_nonneg ..) _) (inv_nonneg.mpr c.le) ?_
  · intro z hz
    rw [(plateau h r c hz).1, one_pow]
  · change _ < (1 : K)
    kgrow [r.cotton h]

theorem pairMass_lower : (P.cotton h)⁻¹ / teeth b h ≤ pairMass b h P := by
  have p := teeth_pos h r.reg
  apply around ((weight_lifts b h P .id (.const _)).pow 2)
    (fun _ => sq_nonneg _) (div_nonneg (inv_nonneg.mpr c.le) p.le) ?_
  · intro z hz
    obtain ⟨e,w⟩ := plateau h r c (z := teeth b h * z)
      ⟨mul_nonneg p.le hz.1, (mul_comm _ _).trans_le ((le_div_iff₀ p).mp hz.2)⟩
    rw [weight,e,v,slot,w,sub_self,Roll.plot,zero_div,
      paint_one (by norm_num),one_mul,one_pow]
  · kgrow [r.cotton h, teeth_price h r.reg, r.reg.grid_pos h, rad_price r.reg, rad_pos r.reg]

omit c

/-- Exact mask average of a slope signal supported on the plateau. -/
theorem average [Dict.SynthTheory] (n : ℕ) {g : K → KC} {p q : ℝ}
    (cheap : q < f * h.band.grid)
    (band : PhaseBand p q g)
    (supp : ∀ x, g x ≠ 0 → |x| ≤ 1) :
    (∫ᶻ t in (-rad b)..rad b, (weight b h P t 0 : KC)^n * g (v b h t)) =
      (mass b h P n : KC) * ∫ᶻ x, g x := by
  have z : ¬ Price (-q) (teeth b h) := by
    intro a
    exact (teeth_price h r.reg).low (a.high (neg_lt_neg cheap))
  have pp : PeriodicZ (fun x => ((pulse b h P x 0 ^ n : K) : KC)) := by
    intro x z hz
    rw [cartInt_k] at hz
    simp only [pulse, (Post.periodic x hz).2, (Post.periodic x hz).1]
  have ps : PeriodicZ (shim b h) := by
    intro x z hz
    rw [cartInt_k] at hz
    simp only [shim,(Post.periodic x hz).2]
  rw [mass, coe_integralZ, ← Dict.SynthTheory.tile z
    ((pulse_lifts b h P .id (.const _)).pow n).ofK pp (shim_lifts b h) ps band]
  have eq (t) :
      ((pulse b h P (teeth b h * t) 0 ^ n : K) : KC) *
          g (t + shim b h (teeth b h * t)) =
        (weight b h P t 0 : KC)^n * g (v b h t) := by
    rw [← v_eq h r.reg]
    by_cases e : g (v b h t) = 0
    · rw [e,mul_zero,mul_zero]
    rw [weight, paint_one (supp _ e), mul_one, KC.ofK_pow]
  simp_rw [eq]
  symm
  apply volumeZ_eq_boxZ
  · exact ((weight_lifts b h P .id (.const _)).ofK.pow _).mul
      ((v_lifts b h).post band.lifts)
  · intro _
    exact neg_le_self (rad_pos r.reg).le
  · intro t e
    have lt := inside h r.reg (t := t) (by kgrow [supp _ (mul_ne_zero_iff.mp e).2])
    rw [boxZ_set_k]
    exact Set.Icc_subset_uIcc (abs_le.mp lt.le)

end Tape

end

/-!
# Packet pitch

The detuned squarefree experiment of ADS F.C12, here setting up the
individual phases. We can use vertex phases on the actual chart (as
opposed to displaced chart variables) plus *constant* phases from
wind displacement. Critical for the width check are two cancellations.

* For the product of all legs (payment), on a transaction we just
  have the W phase.
* On any subproduct there's a similar identity after wiping off the
  additive clock phase. This lets us reuse width after stripping.
-/

section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast] {m : Menu}

open DSL D.Geo DSL.Geo Head Tape

variable [Zoom]

/-- Local chart, including a fixed launch offset for evaluating phases. -/
structure Reel (m : Menu) where
  b : Roll m K
  h : Hue m
  a : K4 → Coord K
  center : K
  wind : Launch K

namespace Reel

variable {n : ℕ} (r : Reel m) (g : Ticket m n) (t : K)

abbrev code := slot r.b r.h t

def hz (i : Fin n) : KC :=
  ((g.sign i * r.b.weight r.h g.pool (g.vert i) 1 (r.code t) : K) : KC)

def offset (i : Fin n) : K :=
  r.b.pen r.h g.pool (g.vert i) 1 (r.code t) (r.center,r.wind,0)

/-- Leg phase in radians. -/
def note (i : Fin n) (z : K4) : K :=
  g.sign i * (r.b.vertex r.h g.pool (g.vert i) 1 (r.code t) (r.a z) + r.offset g t i)

def theta (i : Fin n) (z : K4) : KC :=
  KC.phase (r.note g t i z)

def k (i : Fin n) (z : K4) : SW.Vec KC := fun j =>
  ((g.sign i * r.b.nib r.h g.pool (g.vert i) 1 (r.code t) (r.a z) j : K) : KC)

/-- W leg payment (zero for a pair). -/
def chord (z : K4) : K :=
  if solo g.pool then 0
  else contract (r.b.packet r.h (r.a z)).2.2 (r.b.money r.h g.pool 1 (r.code t))

def line (input : Fin n → K4 → SW.Lane KC)
    (Y : Finset (Fin n) → MF) : Solo.Line (Fin n) where
  hz := r.hz g t
  tune := g.refHz r.b
  theta := r.theta g t
  k := r.k g t
  input := input
  Y := Y

/-! ## Phase formulas -/

def packet (z : K4) : Roll.Packet K :=
  let x := r.b.packet r.h (r.a z)
  (x.1,x.2.1+r.wind,x.2.2)

def Here (z : K4) : Prop :=
  (r.b.packet r.h (r.a z)).1 = r.center

variable {z : K4}

theorem note_pen (i) (h : r.Here z) :
    r.note g t i z = g.sign i *
      r.b.pen r.h g.pool (g.vert i) 1 (r.code t) (r.packet z) := by
  rw [note, offset, Roll.vertex]
  congr 1
  unfold Here at h
  simp only [Roll.pen, packet, Pi.add_apply, h, Matrix.zero_mulVec, dotProduct_zero,
    add_div, add_mul, mul_add, add_zero]
  abel

/-- Phase rebase for a secular mode. For its opposite (on the complement),
use the inverse. -/
theorem theta_song (i z) :
    r.theta g t i z =
      KC.phase (r.b.song r.h (g.hard {i} (r.code t)) (r.a z)) *
      KC.phase (g.sign i * r.offset g t i) := by
  rw [Ticket.hard_single, Roll.song_strum _ _ _ _ _ (g.vert_mem i),
    theta, note, mul_add, KC.phase_add]

theorem sum_pair (v : Fin 6) (I) (h : r.Here z) :
    let g := Ticket.pair (m := m) v
    ∑ i ∈ I, r.note g t i z =
      r.b.line r.h (r.packet z) (g.hard I (r.code t)) := by
  intro g
  rw [Ticket.hard, Roll.line_strike, show vertexSet g.pool = {0} from rfl,
    Finset.sum_singleton]
  change _ = (g.knot I).full (Fin.castSucc 0) * _
  rw [Label.full_castSucc, Ticket.knot, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [note_pen _ _ _ _ h, Ticket.key, show g.vert i = Fin.castSucc 0 from rfl,
    Label.single_castSucc, ite_eq_left rfl]
  rfl

theorem sum_24 (p : Ticket m 24) (I) (bal : r.b.Balanced) (h : r.Here z) :
    ∑ i ∈ I, r.note p t i z =
      r.b.line r.h (r.packet z) (p.hard I (r.code t)) +
      (if p.mark ∈ I then r.chord p t z else 0) := by
  have : p.mark = 23 := by cases p <;> rfl
  simp [note_pen _ _ _ _ h, Ticket.hard, p.knot_full, bal.line_counts _ p.full,
    p.vert_full, p.sign_full, Ticket.bit, chord, p.full, packet, this]

theorem sum (I) (bal : r.b.Balanced) (h : r.Here z) :
    ∑ i ∈ I, r.note g t i z =
      r.b.line r.h (r.packet z) (g.hard I (r.code t)) +
      (if g.mark ∈ I then r.chord g t z else 0) := by
  cases g with
  | pair => simp [r.sum_pair t _ I h, chord, Ticket.pool, solo]
  | turn | pole => exact sum_24 _ _ _ _ bal h

theorem wipe (I) (bal : r.b.Balanced) (h : r.Here z) :
    ∏ i ∈ I, r.theta g t i z =
      KC.phase (r.b.line r.h (r.packet z) (g.hard I (r.code t))) *
        KC.phase (if g.mark ∈ I then r.chord g t z else 0) := by
  rw [← KC.phase_add, ← sum _ _ _ _ bal h]
  induction I using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, KC.phase_add,ih]; rfl

theorem payment (bal : r.b.Balanced) (h : r.Here z) :
    ∏ i, r.theta g t i z = KC.phase (r.chord g t z) := by
  rw [wipe _ _ _ _ bal h, ite_eq_left (Finset.mem_univ _), Ticket.hard, Ticket.knot_univ,
    Hard.strike_zero, map_zero, KC.phase_zero, one_mul]

/-! ## Pitch certificate -/

def alphaDir (j : Fin 4) : K := ![r.b.alpha^2, r.b.alpha, r.b.alpha, 1] j

variable [Pen.Press]

/-- Geometry and costs through the scene of one hue. -/
structure Good (f : ℝ) (s : Solo.Scene) : Prop where
  ready : Ticket.Ready r.b f s
  script : r.b.Script f
  copy : ∃ w, r.b.Copy w
  n_eq : s.n = ((r.b.hard r.h : K) : KC)
  screen {x} : x ∈ s.D → s.G x =
    (r.b.gInv r.h (r.a x)).map (algebraMap K KC)
  cp : s.N - s.p ≤ f * Spice.hard m - Roll.yawFee m f
  cn : 2 * s.N ≤ f * Spice.dilation m - Roll.aperture f r.h
  here {x} : x ∈ s.D → r.Here x
  lit {x} : x ∈ s.D → r.b.Lit r.h (r.a x)
  lifts : Lifts r.a
  reg {U} : Hol r.a U
  dif (x j) : HasDifZ r.a x (Pi.single j 1) (r.alphaDir j • Wing.unit j)
  scope (x) : Set.MapsTo r.a (Solo.patch s.R s.w x)
    (disc (Roll.aperture f r.h) (r.a x))
  resonance (p d) : Price 0 (r.b.plot r.h d) →
    Solo.Width s.D s.R s.p (fun x =>
      KC.phase (contract (r.b.packet r.h (r.a x)).2.2 (r.b.money r.h p 1 d)))

namespace Good

variable {r} {f : ℝ} {s : Solo.Scene} (c : r.Good f s)
include c

omit c [Pen.Press] in
private theorem sign (i) : ExactPrice 0 (g.sign i) := by
  rcases g.sign_cases i with h | h <;> rw [h] <;> zprice []

section

variable {X X' : Type} [Reps X X'] {U : Set X} {τ : X → K} {Z : X → K4}

omit c [Pen.Press] in
theorem liftsCode (h : LiftsOn τ U) : LiftsOn (fun x => r.code (τ x)) U :=
  h.post (slot_lifts _ _)

omit c [Pen.Press] in
theorem liftsHz (h : LiftsOn τ U) (i) : LiftsOn (fun x => r.hz g (τ x) i) U :=
  .ofK (.mul (.const _) (.add (.const _) (.add (.const _) ((liftsCode (r := r) h).mul (.const _)))))

theorem liftsK (h : LiftsOn τ U) (z : LiftsOn Z U) (m : Set.MapsTo Z U s.D) (i) :
    LiftsOn (fun x => r.k g (τ x) i (Z x)) U := by
  have l := (c.script.nib_lifts r.h g.pool (g.vert i)).comp
    (((LiftsOn.const 1).pair (liftsCode (r := r) h)).pair (z.post c.lifts))
    (fun _ hx => c.lit (m hx))
  exact .pi fun j => .ofK (.mul (.const _) (l.apply j))

theorem liftsTheta (h : LiftsOn τ U) (z : LiftsOn Z U) (i) :
    LiftsOn (fun x => r.theta g (τ x) i (Z x)) U := by
  obtain ⟨w,q⟩ := c.copy
  have wpen : Lifts (fun y : K × Roll.Packet K =>
      r.b.pen r.h g.pool (g.vert i) 1 y.1 y.2) := by
    refine ⟨fun y => w.pen r.h g.pool (g.vert i) 1 y.1 y.2,
      fun _ _ _ hy => ?_⟩
    exact q.pen _ _ _ .one hy.fst (Set.mem_univ _) hy.snd
  have v := (z.post c.lifts).post (q.packet r.h).lifts
  exact .phase (.mul (.const _) (.add
    (((liftsCode (r := r) h).pair v).post wpen)
    (((liftsCode (r := r) h).pair (.const _)).post wpen)))

end

theorem holNote [ArcTheory] (i) (hz : z ∈ s.D) : HolAt (r.note g t i) z :=
  .mul (.const _) (.add
    (((c.script.vertex _ _ _ _ _ _ (c.lit hz)).at_disc mem_disc_self).comp
      ((c.reg (U := disc 0 z)).at_disc mem_disc_self))
    (.const _))

theorem widthK (i) : Solo.Width s.D s.R s.w (r.k g t i) := by
  intro z hz x hx m j
  have a := (c.script.nib _ g.pool (g.vert i) 1 (r.code t) _ (c.lit hz)).comp
    c.reg (c.scope z) hx m
  exact ((Arc.const _).mul (a.apply j)).ofK

variable {t} (ht : t ∈ window r.b)
include ht

theorem bill : Price 0 (r.b.plot r.h (r.code t)) := v_price _ c.ready.reg ht

theorem chord : Solo.Width s.D s.R s.p (fun x => KC.phase (r.chord g t x)) := by
  unfold Reel.chord
  cases solo g.pool
  · exact c.resonance _ _ (c.bill ht)
  · exact fun _ _ => .const (KC.phase 0)

theorem widthPayment : Solo.Width s.D s.R s.p (fun x => ∏ i, r.theta g t i x) := by
  intro z hz x hx m
  refine (c.chord g ht hz hx m).congr fun y hy => ?_
  exact (r.payment g t c.ready.ink.balanced (c.here (c.ready.scene.slab.stable hz
    (Solo.patch_anti le_rfl c.ready.scene.tariff.g_lt_p.le (m hy))))).symm

theorem hz (i) : ExactPrice 0 (r.hz g t i) := by
  unfold Reel.hz
  zprice [sign g i, c.ready.ink.slot _ g.pool (g.vert i) _ (c.bill ht)]

theorem hz_sub (i) :
    Price (s.N - s.p) (r.hz g t i - g.refHz r.b i) := by
  have p := c.ready.ink.repair _ g.pool (g.vert i) 1 _ .one (c.bill ht)
  rw [one_mul] at p
  rw [Reel.hz, Ticket.refHz, ← KC.ofK_sub, ← mul_sub]
  exact ((sign g i).price.mul p).ofK.mono (by rw [zero_add]; exact c.cp)

theorem detune (i) (hz : z ∈ s.D) :
    Price (2*s.N) (r.k g t i z - s.mom (g.v r.b i) (r.hz g t i) z) := by
  have clean := c.script.clean _ g.pool (g.vert i) 1 _ _ .one (c.bill ht) (c.lit hz)
  unfold Ticket.v
  rw [Solo.Scene.mom, c.screen hz, Reel.hz, Ticket.momCast]
  intro j
  simp only [Reel.k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← KC.ofK_sub, ← mul_sub]
  exact (((sign g i).price.mul (clean.bound.apply j))).ofK.mono (by rw [zero_add]; exact c.cn)

variable [ArcTheory] [ElemTheory]

omit ht in
theorem diff (i) (hz : z ∈ s.D) (j) :
    Cal.D j (r.theta g t i) z =
      KC.I * s.n * r.k g t i z j * r.theta g t i z := by
  let v := r.b.vertex r.h g.pool (g.vert i) 1 (r.code t)
  have hol : HolAt v (r.a z) :=
    (c.script.vertex _ _ _ _ _ _ (c.lit hz)).at_disc mem_disc_self
  have d := ((c.dif z j).comp hol).add (HasDifZ.const (r.offset g t i))
  rw [add_zero, hol.difZ_dir_smul] at d
  have d' := ((HasDifZ.const (g.sign i)).mul d).phase
  have dhard : r.b.hard r.h ≠ 0 := by
    intro h
    exact c.ready.scene.n.ne_zero (by rw [c.n_eq,h,KC.ofK_zero])
  rw [Reel.k, Roll.nib, ← alphaDir, c.n_eq]
  change difZ _ z _ = KC.I * ((r.b.hard r.h : K) : KC) *
    ((g.sign i * (r.alphaDir j * difZ v (r.a z) (Wing.unit j) / r.b.hard r.h) : K) : KC) * _
  rw [mul_assoc KC.I, ← KC.ofK_mul, ← mul_div_assoc, mul_div_cancel₀ _ dhard]
  exact d'.difZ.trans (by rw [zero_mul, zero_add, mul_assoc, mul_comm (KC.phase _)]; rfl)

theorem pitch (input Y) :
    (r.line g t input Y).Pitch s (g.band r.b s) where
  hz i := (c.hz g ht i).price.mono (neg_nonpos.mpr c.ready.scene.tariff.g_pos.le)
  hz_low i := (c.hz g ht i).low.mono c.ready.scene.tariff.g_pos.le
  hz_sub i := c.hz_sub g ht i
  tune i := (g.ref_price c.ready.ink i).price.mono
    (neg_nonpos.mpr c.ready.scene.tariff.g_pos.le)
  tune_low i := (g.ref_price c.ready.ink i).low.mono c.ready.scene.tariff.g_pos.le
  tune_sub i := by
    change Price _ (g.refHz r.b i - g.refHz r.b i)
    rw [sub_self]
    exact .zero
  theta _ _ _ := .phase _
  lifts i := c.liftsTheta g (.const t) .id i
  hol i _ hz := ((hol_phase _).at_disc mem_disc_self).comp (c.holNote g t i hz)
  diff i _ hz := c.diff g i hz
  k i := c.widthK g t i
  k_lifts i := c.liftsK g (.const t) .id (fun _ h => h) i
  detune i _ hz := c.detune g ht i hz
  payment := c.widthPayment g ht

end Good

end Reel

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
