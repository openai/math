module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Sails
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Widths for disk ray geometry and rendering

This finishes the Keel construction. We need width even on remote parts
of the chart. The more stringent *rate* conditions are needed only on
the lit part (or in some cases the larger filled part). They use
the estimates on normalized maps: differentials can be computed by
rescaling their argument by the length unit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped KSolve KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]
open Set Function ZoomCalc.BigZ DSL Stave Relay.Lens Wing

variable {ρ : Type}
local notation "V" => (ρ → K)

variable {w : ℝ} {g : Grade} {c : Setup K} {L : (ρ → K) → Load K}
variable {m : Mount K} {a U : Space K}

/-! ## Width calculus -/

section

variable {X A B R S T : Type} {p q s : ℝ}
  [AddCommGroup X] [Prices X] [Arcs X] [Reps X R] [Arcs A] [Reps A S]
variable {f : X → A}

theorem Reg.uniform (h : Reg p univ f) : UniformZ p f :=
  ⟨h.lifts, fun _ => h.hol trivial⟩

theorem of_uniform (h : UniformZ p f) : Reg p univ f :=
  ⟨.univ, h.lifts, fun {x} _ => h.hol x⟩

theorem Reg.thin (h : Reg p univ f) (hp : p ≤ q) : Reg q univ f :=
  ⟨.univ, h.lifts, fun hx => (h.hol hx).mono (disc_anti hp)⟩

theorem Reg.flat (a : A) : Reg p univ (fun _ : X => a) :=
  Reg.const .univ a

theorem Reg.sigma {ι : Type} [Fintype ι] {f : ι → X → K}
    (h : ∀ i, Reg p univ (f i)) : Reg p univ (fun x => ∑ i, f i x) :=
  ⟨.univ, .sum (fun i _ => (h i).lifts),
    fun hx => .sum (fun i _ => (h i).hol hx)⟩

variable [AddCommGroup A] [Prices A]

structure Sends (p q : ℝ) (f : X → A) : Prop extends Reg p univ f where
  inc {x y} : High p (y-x) → High q (f y - f x)

variable [Arcs B] [Reps B T]

theorem Reg.pullback {f' : A → B} (h : Reg q univ f') (hf : Sends p q f) :
    Reg p univ (fun x => f' (f x)) :=
  ⟨.univ, h.lifts.comp hf.lifts (fun _ _ => trivial),
    fun {x} hx => (h.uniform.hol (f x)).comp (hf.hol hx) (fun _ => hf.inc)⟩

namespace Sends

theorem drop (hf : Sends p q f) (h : s ≤ q) : Sends p s f :=
  ⟨hf.toReg, fun hx => (hf.inc hx).mono h⟩

theorem id : Sends p p (fun x : X => x) :=
  ⟨.id .univ, fun h => h⟩

variable [AddCommGroup B] [Prices B]

theorem compose {f' : A → B} (h : Sends q s f') (hf : Sends p q f) :
    Sends p s (fun x => f' (f x)) :=
  ⟨h.pullback hf, fun hx => h.inc (hf.inc hx)⟩

theorem fst {f : X → A × B} (h : Sends p q f) : Sends p q (fun x => (f x).1) :=
  ⟨h.toReg.fst, fun hx => (h.inc hx).fst⟩

theorem snd {f : X → A × B} (h : Sends p q f) : Sends p q (fun x => (f x).2) :=
  ⟨h.toReg.snd, fun hx => (h.inc hx).snd⟩

theorem pair {f' : X → B} (hf : Sends p q f) (h : Sends p q f') :
    Sends p q (fun x => (f x, f' x)) :=
  ⟨hf.toReg.pair h.toReg, fun hx => (hf.inc hx).pair (h.inc hx)⟩

variable {ι : Type}

theorem apply {f : X → ι → A} (h : Sends p q f) (i : ι) : Sends p q (fun x => f x i) :=
  ⟨h.toReg.apply i, fun hx => (h.inc hx).apply i⟩

theorem pi [Finite ι] [Nonempty ι] {f : X → ι → A}
    (h : ∀ i, Sends p q (fun x => f x i)) : Sends p q f :=
  ⟨.pi (fun i => (h i).toReg), fun hx => high_pi_iff.mpr (fun i => (h i).inc hx)⟩

theorem of_rate [Module K X] [Cart X] [Module K A] [Cart A] [ArcTheory]
    (h : Reg p univ f) (d : ∀ x y, Price 0 y → Price s (difZ f x y))
    (hq : q ≤ s+p) : Sends p q f :=
  ⟨h, fun {x} _ hx =>
    ((h.uniform.hol x).high_sub_of_difZ (fun z _ => d z) hx mem_disc_self hx).mono hq⟩

theorem scale [Module K A] [Cart A] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    (hf : Sends p q f) {c : K} (hc : Price s c) {t} (ht : t ≤ s+q) :
    Sends p t (fun x => c • f x) := by
  refine ⟨(Reg.flat c).smul hf.toReg, fun hx => ?_⟩
  rw [← smul_sub]
  exact (hc.smul_high (hf.inc hx)).mono ht

variable {u : X → K}

theorem divide (h : Sends p q u) {c} (hc : Low s c) {t} (ht : t ≤ -s+q) :
    Sends p t (fun x => u x / c) := by
  simp only [div_eq_inv_mul]
  exact h.scale hc.inv ht

theorem shift (h : Sends p q u) (c : K) : Sends p q (fun x => u x - c) := by
  refine ⟨h.toReg.sub (.flat c), fun hx => ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact h.inc hx

theorem negate (h : Sends p q u) : Sends p q (fun x => -u x) := by
  refine ⟨h.toReg.neg, fun hx => ?_⟩
  rw [neg_sub_neg, ← neg_sub]
  exact (h.inc hx).neg

theorem splice {f : X → Coord K} (h : Sends p q f) :
    Sends p q (fun x => Bow.splice (f x)) :=
  .pi (four (h.fst.apply 0) (h.fst.apply 1) (h.fst.apply 2) h.snd)

theorem split {f : X → Space K} (h : Sends p q f) :
    Sends p q (fun x => splitLabel (f x)) :=
  .pair (.pi (fun i => h.apply i.castSucc)) (h.apply 3)

variable [ElemTheory]

theorem step (h : Sends p 0 u) : Reg p univ (fun x => ops.step (u x)) :=
  Reg.pullback ⟨.univ,
    ⟨Real.smoothTransition, fun _ _ _ hx => hx.smoothTransition⟩,
    fun _ => hol_smoothTransition _⟩ h

theorem ramp (h : Sends p w u) {a b} (hb : Low w (b - a)) :
    Reg p univ (fun x => Bow.ramp ops a b (u x)) :=
  ((h.shift a).divide hb (by karith)).step

theorem cut (h : Sends p w u) {a b} (hb : Low w (a - b)) :
    Reg p univ (fun x => cutoff ops a b (u x)) :=
  (h.ramp hb).mul (h.negate.ramp hb)

end Sends

section
variable {C D : Type} [AddCommGroup B] [Prices B] [Arcs C] [Reps C D] {f' : X → B}

theorem Reg.pull2 (F : A → B → C)
    (h : Reg q univ (uncurry F)) (hf : Sends p q f) (hf' : Sends p q f') :
    Reg p univ (fun x => F (f x) (f' x)) :=
  h.pullback (hf.pair hf')

theorem Sends.compose2 [AddCommGroup C] [Prices C] (F : A → B → C)
    (h : Sends q s (uncurry F)) (hf : Sends p q f) (hf' : Sends p q f') :
    Sends p s (fun x => F (f x) (f' x)) :=
  h.compose (hf.pair hf')
end

namespace Tuned

variable (h : Tuned w g m)
include h
variable {u : X → K} {i j : K}

omit h in
theorem gap (hi : 0.001 ≤ |i-j|) : Low 0 (i-j) :=
  (low_of_pos (c := 0.001) (by karith)).of_abs_le (by rwa [abs_of_pos (by karith)])

theorem gap_scaled (hi : 0.001 ≤ |i-j|) : Low w (i*m.ℓ - j*m.ℓ) := by
  rw [← sub_mul]
  simpa only [zero_add] using (gap hi).mul h.ℓ_low

variable [ElemTheory]

theorem gate_reg (hu : Sends p w u) : Reg p univ (fun x => m.gate ops (u x)) :=
  hu.ramp (h.gap_scaled (by ksolve []))

theorem hinge_reg (hu : Sends p w u) : Reg p univ (fun x => m.hinge ops (u x)) :=
  hu.ramp (h.gap_scaled (by ksolve []))

theorem band_reg {k l d e : K} (hu : Sends p w u)
    (hi : 0.001 ≤ |i-j| ∧ 0.001 ≤ |k-l| ∧ 0.001 ≤ |d-e|) :
    Reg p univ (fun x => m.band ops i j k l d e (u x)) := by
  unfold Mount.band
  split
  · exact hu.cut (h.gap_scaled hi.1)
  exact (hu.negate.ramp (h.gap_scaled hi.2.1)).mul
    (hu.negate.ramp ((gap hi.2.2).mono h.nonneg))

theorem shine_reg (hu : Sends p w u) : Reg p univ (fun x => m.shine ops (u x)) :=
  h.band_reg hu (by ksolve [])

variable {F : X → Space K}

theorem canvas_reg (ha : Sends p w F) : Reg p univ (fun x => m.canvas ops (F x)) :=
  (h.band_reg (ha.apply 2) (by ksolve [])).mul
    ((ha.apply 3).cut ((gap (by ksolve [])).mono h.nonneg))

theorem ink_reg (ha : Sends p w F) : Reg p univ (fun x => m.ink ops (F x)) :=
  (h.band_reg (ha.apply 2) (by ksolve [])).mul
    ((ha.apply 3).cut ((gap (by ksolve [])).mono h.nonneg))

theorem light_reg (ha : Sends p w F) : Reg p univ (fun x => m.light ops (F x)) :=
  (h.band_reg (ha.apply 2) (by ksolve [])).mul
    ((ha.apply 3).cut ((gap (by ksolve [])).mono h.nonneg))

end Tuned
end

theorem radius_reg [ElemTheory] : Reg 0 univ radius := by
  refine ⟨.univ, ((LiftsOn.const _).add (LiftsOn.id.pow 2)).sqrt, fun {x} _ => ?_⟩
  obtain ⟨r, hr⟩ := exists_exact (radius_pos x).ne'
  have hr0 : r ≤ 0 := hr.price.le (low_radius x)
  have hx : Price r x :=
    hr.price.of_abs_le (by ksolve [radius_sq x])
  have hl : Low (r+r) (1000^2 + x^2) := by
    rw [← radius_sq, sq]; exact hr.low.mul hr.low
  refine (hol_sqrt hl).comp (f := fun y => 1000^2 + y^2) (.add (.const _) (.pow .id _)) ?_
  intro y hy
  have d : High r (y-x) := (mem_disc.mp hy).mono hr0
  have yy : Price r y := by simpa only [sub_add_cancel] using d.price.add hx
  apply mem_disc.mpr
  rw [add_sub_add_left_eq_sub, sq_sub_sq]
  exact (yy.add hx).mul_high d

/-! ## Chart and shot widths -/

namespace Commission
variable {D : Set K} {r : Gear}
variable (h : Commission w g c L D r)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕮" v:max => Shot.chart (c.shot (L v))

theorem room : 10 ^ 50 * fee w ≤ r.b := by
  unfold fee
  rw [← mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by karith) (by decide)) h.nn).trans h.kit.room

theorem half_fee : 10^30 * w ≤ fee w / 2 := by unfold fee; karith [h.nn]

theorem fee_half_b : fee w ≤ r.b / 2 := by karith [h.room,h.fee_nn]

theorem fee_b : fee w ≤ r.b := by karith [h.fee_half_b,h.b_nn]

variable {p : ℝ}

theorem half_le (hp : fee w ≤ p) : p/2 ≤ p := by karith [hp,h.fee_nn]

theorem reserve (hp : fee w ≤ p) : p/2 ≤ -w + p := by
  karith [hp,h.half_fee,h.nn]

theorem base (hp : fee w ≤ p) : w ≤ p/2 := by karith [hp,h.half_fee,h.nn]

theorem y_sends : Sends (fee w) w (fun x : V × Launch K => x.2 2 / c.len) :=
  (Sends.id.snd.apply 2).divide h.len_low ((h.base le_rfl).trans (h.reserve le_rfl))

theorem s_sends : Sends (fee w) w (fun x : V × Coord K => x.2.2 / c.len) :=
  Sends.id.snd.snd.divide h.len_low ((h.base le_rfl).trans (h.reserve le_rfl))

theorem into_sends (hp : fee w ≤ p) :
    Sends p (p/2) (fun x : V × Coord K => c.into x.2) :=
  Sends.id.snd.splice.scale h.len_low.inv (h.reserve hp)

theorem out_sends : Sends p p c.out :=
  Sends.id.split.scale h.len_price (by karith)

theorem share_reg (i) : Reg r.b univ (fun x : V × Space K => (𝕮 x.1).share i x.2) :=
  (of_uniform (h.kit.port.share i)).pullback (Sends.id.snd.drop (h.le_fee.trans h.fee_b))

section
variable [ElemTheory]

theorem ink_reg : Reg (fee w) univ (fun x : V × Coord K => (𝕊 x.1).ink x.2) :=
  h.tune.ink_reg ((h.into_sends le_rfl).drop (h.base le_rfl))

theorem plus_reg : Reg (fee w) univ (fun x : V × Coord K => (𝕊 x.1).plus x.2) :=
  h.tune.gate_reg h.s_sends

theorem minus_reg : Reg (fee w) univ (fun x : V × Coord K => (𝕊 x.1).minus x.2) :=
  h.tune.gate_reg h.s_sends.negate

theorem shine_reg : Reg r.b univ (fun x : V × Launch K => (𝕊 x.1).shine x.2) :=
  ((Reg.flat c.awakeVal).mul (h.tune.shine_reg h.y_sends)).thin h.fee_b

theorem hinge_reg : Reg r.b univ (fun x : V × Coord K => (𝕊 x.1).hinge x.2) :=
  (h.tune.hinge_reg h.s_sends).thin h.fee_b

theorem phase_reg :
    Reg (fee w) univ (fun x : K × V × Launch K => (𝕊 x.2.1).u x.1 x.2.2) := by
  have hy := radius_reg.pullback (h.y_sends.drop h.nn)
  have hl : Reg (fee w) univ (fun x : V × Launch K => x.2) := Sends.id.snd.toReg
  exact (((hl.apply 0).sub ((Reg.flat c.mount.b).mul (hl.apply 1))).sub
    ((Reg.flat c.len).mul ((Reg.flat c.mount.speed).mul hy))).pullback Sends.id.snd

end

variable [ArcTheory]

theorem scan_sends (i) : Sends r.b (r.b/2) (c.scan i) :=
  .of_rate ((of_uniform (h.kit.port.scan i)).thin (h.le_fee.trans h.fee_b))
    (h.kit.port.scan_rate i) (h.reserve h.fee_b)

variable [Finite ρ]

theorem trail_sends (hp : fee w ≤ p) :
    Sends (p/2) (p/2) (fun x : V × Space K => (ℱ x.1).trail x.2) :=
  .of_rate ((of_uniform h.law.trail).thin (by karith [hp,h.half_fee]))
    (fun _ _ => h.law.trail_rate _) (by karith)

theorem back_sends (hp : fee w ≤ p) :
    Sends (p/2) (p/2) (fun x : V × Space K => (ℱ x.1).back x.2) :=
  .of_rate ((of_uniform h.law.back).thin (by karith [hp,h.half_fee]))
    (fun _ _ => h.law.back_rate _) (by karith)

theorem pull_sends (hp : fee w ≤ p) :
    Sends p (p/2) (fun x : V × Coord K => (ℱ x.1).trail (c.into x.2)) :=
  Sends.compose2 (fun v => (ℱ v).trail) (h.trail_sends hp)
    (Sends.id.fst.drop (h.half_le hp)) (h.into_sends hp)

theorem base_sends (i) :
    Sends r.b (r.b/2) (fun x : V × Space K => (ℱ x.1).back (c.scan i x.2)) :=
  (h.back_sends h.fee_b).compose ((Sends.id.fst.drop (h.half_le h.fee_b)).pair
    ((h.scan_sends i).compose Sends.id.snd))

theorem pos_reg : Reg (fee w) univ (fun x : V × Coord K => (𝕮 x.1).pos x.2) :=
  (of_uniform h.port).pullback ((h.pull_sends le_rfl).drop (h.base le_rfl))

theorem hit_reg :
    Reg (fee w) univ (fun x : K × V × Coord K => (𝕊 x.2.1).hit x.1 x.2.2) :=
  h.pos_reg.pullback Sends.id.snd

theorem back_reg (i) : Reg r.b univ (fun x : V × Space K => (𝕮 x.1).back i x.2) :=
  h.out_sends.pullback (h.base_sends i)

variable [ElemTheory]

theorem canvas_reg : Reg r.b univ (fun x : V × Coord K => (𝕊 x.1).canvas x.2) :=
  ((Reg.flat c.awakeVal).mul (h.tune.canvas_reg
    ((h.into_sends h.fee_b).drop (h.base h.fee_b)))).mul
    ((of_uniform h.kit.wall).pullback
      ((Sends.id.fst.drop (h.half_le h.fee_b)).pair (h.pull_sends h.fee_b)))

theorem belt_light_reg :
    Reg (r.b/2) univ (fun x : V × Space K => c.light ops (L x.1) (ℱ x.1) x.2) :=
  ((Reg.flat c.awakeVal).mul (h.tune.light_reg
    (Sends.id.snd.drop (h.base h.fee_b)))).mul
    ((of_uniform h.kit.wallLight).pullback (Sends.id.fst.pair (h.trail_sends h.fee_b)))

theorem light_reg : Reg r.b univ (fun x : V × Coord K => (𝕮 x.1).light x.2) :=
  Reg.pull2 (fun v => c.light ops (L v) (ℱ v)) h.belt_light_reg
    (Sends.id.fst.drop (h.half_le h.fee_b)) (h.into_sends h.fee_b)

theorem pad_reg : Reg r.b univ (fun x : V × Space K => (𝕮 x.1).pad x.2) :=
  .sigma (fun i => (h.share_reg i).mul (h.belt_light_reg.pullback
    ((Sends.id.fst.drop (h.half_le h.fee_b)).pair (h.base_sends i))))

end Commission

/-! ## Differential on the lit parts -/

theorem price_splice {u : Coord K} (hu : Price 0 u) : Price 0 (splice u) :=
  price_pi_iff.mpr (four (hu.fst.apply 0) (hu.fst.apply 1) (hu.fst.apply 2) hu.snd)

theorem price_split (ha : Price 0 a) : Price 0 (splitLabel a) :=
  .pair (price_pi_iff.mpr (fun i => ha.apply i.castSucc)) (ha.apply 3)

open Filter in
theorem near_pos [ArcTheory] {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X]
    [Cart X] {f : X → K} {x} (hf : HolAt f x) (h : 0 < f x) : ∀ᶠ y in nhdsZ x, 0 < f y := by
  obtain ⟨p,hp⟩ := exists_exact h.ne'
  obtain ⟨q,hq⟩ := hf.contAtZ p
  refine ⟨q, fun y hy => ?_⟩
  have d := (mem_disc.mp (hq hy)).abs_lt hp.low
  rw [abs_of_pos h] at d
  show 0 < f y
  karith [(abs_lt.mp d).1]

namespace Commission
variable {D : Set K} {r : Gear}
variable (h : Commission w g c L D r)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕮" v:max => Shot.chart (c.shot (L v))

variable [Finite ρ] [ArcTheory]

theorem feed (F : V → Space K → Space K) (hf : ∀ y, HolAt (uncurry F) y)
    (rate : ∀ y t, Price 0 t → Price 0 (difZ (uncurry F) y t))
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : B → Space K} {x d : V × B} (hd : Price 0 d) {a}
    (hs : HasDifZ (fun z : V × B => f z.2) x d a) (ha : Price 0 (c.len • a)) :
    ∃ b, HasDifZ (fun z => F z.1 (f z.2)) x d b ∧ Price 0 (c.len • b) := by
  have e := ((HasDifZ.id (x := x) (v := d)).fst.pair hs).comp (g := uncurry F) (hf _)
  refine ⟨_, e, ?_⟩
  rw [← (hf _).difZ_dir_smul]
  exact rate _ _ (.pair ((h.len_price.smul hd.fst).mono (by karith)) ha)

omit [Finite ρ] in
theorem thru_port {X : Type} [Add X] [SMul K X] {f : X → Space K} {x d b}
    (hf : HasDifZ f x d b) (hx : mer (f x) ≤ 5) :
    Price 0 (difZ (fun y => c.port (f y)) x d) ↔ Price 0 (c.len • b) := by
  rw [(hf.comp (h.port_at _)).difZ, ← jac_vec (h.port_at _),
      ← h.J_scale, Matrix.smul_mulVec, ← Matrix.mulVec_smul]
  refine ⟨fun hp => ?_, fun hp => ((h.J hx).mulVec hp).mono (by karith)⟩
  have t := (inv_price_zero (h.J hx) (h.det hx)).mulVec hp
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (h.det hx).ne_zero), Matrix.one_mulVec, add_zero] at t
  exact t

theorem pos_rate {x d : V × Coord K} (hx : c.mount.Line (c.into x.2)) (hd : Price 0 d) :
    Price 0 (difZ (fun z : V × Coord K => (𝕮 z.1).pos z.2) x d) := by
  have hp : Price 0 (c.len • c.into d.2) := by
    rw [Setup.into, smul_inv_smul₀ h.nz]
    exact price_splice hd.snd
  obtain ⟨b,hb,pb⟩ := h.feed (fun v => (ℱ v).trail)
    (fun _ => ⟨_, h.law.trail.hol _⟩) (fun _ _ => h.law.trail_rate _)
    (x := x) hd (f := c.into) (has_into (HasDifZ.id (x := x) (v := d)).snd c) hp
  exact (h.thru_port hb ((h.diam x.1 hx).trans (by karith))).mpr pb

variable {i : Branch} {x d : (ρ → K) × Space K}

omit [ArcTheory] in
theorem scanned (hx : 0 < (𝕮 x.1).pad x.2) (hi : 0 < (𝕮 x.1).share i x.2) :
    mer (c.scan i x.2) ≤ 3 := by
  have hu : 0 < (𝕮 x.1).light ((𝕮 x.1).back i x.2) := by
    rwa [(h.legal _).light_back hx hi]
  exact (h.scan_range hu).trans (by karith)

variable [ElemTheory]
open Filter

theorem scan_rate (hx : 0 < (𝕮 x.1).pad x.2) (hi : 0 < (𝕮 x.1).share i x.2)
    (hd : Price 0 d) {b} (hb : HasDifZ (fun z : V × Space K => c.scan i z.2) x d b) :
    Price 0 (c.len • b) := by
  have U : mer (c.scan i x.2) ≤ 5 := (h.scanned hx hi).trans (by karith)
  have e : (fun z : V × Space K => c.port (c.scan i z.2)) =ᶠ[nhdsZ x] Prod.snd :=
    ((near_pos (h.pad_reg.atZ trivial) hx).and
      (near_pos ((h.share_reg i).atZ trivial) hi)).mono
        (fun _ hy => h.kit.port.port_scan (h.scanned hy.1 hy.2) hy.2)
  apply (h.thru_port hb U).mp
  have hd' := (HasDifZ.id (x := x) (v := d)).snd.congr e.symm
  rw [hd'.difZ]; exact hd.snd

theorem back_rate (hx : 0 < (𝕮 x.1).pad x.2) (hi : 0 < (𝕮 x.1).share i x.2)
    (hd : Price 0 d) :
    Price 0 (difZ (fun z : V × Space K => (𝕮 z.1).back i z.2) x d) := by
  have s := (HasDifZ.id (x := x) (v := d)).snd.comp ((h.scan_sends i).atZ trivial)
  obtain ⟨b,hb,pb⟩ := h.feed (fun v => (ℱ v).back)
    (fun _ => ⟨_, h.law.back.hol _⟩) (fun _ _ => h.law.back_rate _)
    hd (f := c.scan i) s (h.scan_rate hx hi hd s)
  change Price 0 (difZ (fun z : V × Space K => c.out ((ℱ z.1).back (c.scan i z.2))) x d)
  rw [(has_out hb c).difZ]
  exact price_split pb

theorem chart {η} (hη : 0 ≤ η) : Chart.Quality r.b η (fun v => 𝕮 v) where
  legal := h.legal
  pos := (h.pos_reg.thin h.fee_b).uniform
  back i := (h.back_reg i).uniform
  share i := (h.share_reg i).uniform
  light := h.light_reg.uniform
  pad := h.pad_reg.uniform
  dif_pos {v a} ha _ hd :=
    (h.pos_rate (x := (v,a)) (h.lit ha) hd).mono (neg_nonpos.mpr hη)
  dif_back {v _ x} hx hi _ hd :=
    (h.back_rate (x := (v,x)) hx hi hd).mono (neg_nonpos.mpr hη)

end Commission

/-! ## Shot quality -/

namespace Commission
variable {D : Set K} {r : Gear}
variable (h : Commission w g c L D r)
include h
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕮" v:max => Shot.chart (c.shot (L v))

theorem knit_rate {x d : V × Launch K} (hd : Price 0 d) :
    Price (-r.stitch - r.b) (difZ (fun z : V × Launch K => c.knot z.2) x d) := by
  rw [(c.has_knot (HasDifZ.id (x := x) (v := d)).snd).difZ, ← c.knot_vec]
  exact (h.price_diag.mulVec hd.snd).mono (by karith [h.b_nn])

theorem fine_rate {x d : V × Launch K} (hd : Price 0 d) :
    Price (-r.b) (difZ (fun z : V × Launch K => c.fine ⬝ᵥ z.2) x d) := by
  rw [((HasDifZ.const c.fine).dotZ (HasDifZ.id (x := x) (v := d)).snd).difZ, zero_dotProduct, zero_add]
  exact (h.kit.fine.dotZ hd.snd).mono (by karith)

theorem phase_rate [ElemTheory] {x d : K × V × Launch K} (hd : Price 0 d) :
    Price (-fee w) (difZ (fun z : K × V × Launch K => c.phase ops z.2.2) x d) := by
  let a := c.into (x.2.2,0)
  have t := h.has_phase (a := a)
    (((HasDifZ.id (x := x) (v := d)).snd.snd).pair (.const 0)) (into_y _ _).symm
  have p : Price 0 (c.mount.opt a) :=
    fun i => price_of_abs (by karith [h.tune.opt a i])
  rw [t.difZ]
  exact (p.dotZ (price_splice (hd.snd.snd.pair .zero))).mono (by karith [h.fee_nn])

variable [ArcTheory] [Finite ρ] {v : ρ → K} {u : Coord K}

theorem rates [ElemTheory] (hu : (𝕊 v).Filled u) :
    Shot.Rates (fee w) r (fun t => 𝕊 t) v u where
  knit _ _ hd := h.knit_rate hd
  fine _ _ hd := h.fine_rate hd
  tile _ := by
    change Price _ (difZ (fun _ => (0:K)) _ _)
    rw [(HasDifZ.const _).difZ]
    exact .zero
  hit {μ d} _ hd := by
    change Price _ (difZ (fun z : K × V × Coord K => (𝕮 z.2.1).pos z.2.2) _ d)
    have t := ((HasDifZ.id (x := (μ,v,u)) (v := d)).snd.comp (h.pos_reg.atZ trivial)).difZ
    rw [t]
    exact (h.pos_rate (x := (v,u)) (h.filled hu) hd.snd).mono (neg_nonpos.mpr h.fee_nn)
  u _ hd := h.phase_rate hd

variable [GenericTheory]

theorem hol_g (hu : (𝕊 v).Filled u) :
    Hol (fun x : K × V × Coord K => (L x.2.1).g ((𝕊 x.2.1).hit x.1 x.2.2))
      (disc (fee w) (0, v, u)) := by
  have hv : Hol (fun y : K × V × Coord K => y.2.1) (disc (fee w) (0,v,u)) := Hol.id.snd.fst
  refine (h.metric.hol (v,(𝕮 v).pos u)).comp
    (f := fun x : K × V × Coord K => (x.2.1, (𝕊 x.2.1).hit x.1 x.2.2))
    (hv.pair (h.hit_reg.uniform.hol _)) ?_
  have s := h.stable_port ((h.diam v (h.filled hu)).trans (by karith))
  intro y hy
  have hd : High (fee w) (y.2-(v,u)) := (mem_disc.mp hy).snd
  exact (hd.fst.mono h.le_fee).pair
    (mem_disc.mp (s.maps (((h.pull_sends le_rfl).inc hd).mono (h.base le_rfl))))

variable [ElemTheory] [IntegrationTheory]

theorem quality : Shot.Quality (fee w) r (fun t => 𝕊 t) where
  valid := h.kit.valid
  nonneg := h.fee_nn
  room := h.room
  tau _ _ := rfl
  port _ _ := rfl
  meets := h.meets (h.chart le_rfl)
  chart := h.chart h.b_nn
  shine := h.shine_reg.uniform
  canvas := h.canvas_reg.uniform
  hinge := h.hinge_reg.uniform
  knit := Reg.uniform (.pi (fun i =>
    (Reg.flat (c.diag i)).mul ((Reg.id .univ).snd.apply i)))
  fine := ((Reg.flat c.fine).dot (Reg.id .univ).snd).uniform
  plus := h.plus_reg.uniform
  minus := h.minus_reg.uniform
  q := (Reg.flat (Matrix.single 0 0 1)).uniform
  p := (Reg.flat (Matrix.single 1 1 (-c.len))).uniform
  ink := h.ink_reg.uniform
  tile := (Reg.flat 0).uniform
  lifts_g := h.metric.lifts
  lifts_hit := h.hit_reg.lifts.mono (subset_univ _)
  lifts_u := h.phase_reg.lifts.mono (subset_univ _)
  hol_g := h.hol_g
  hol_hit _ := h.hit_reg.uniform.hol _
  hol_u _ _ := h.phase_reg.uniform.hol _
  rates := h.rates

end Commission

/-! ## Realizing the recipe -/

section
variable {i j x : K} {I J X : Hy ℝ}

theorem read_cell (hx : Reads x X) (m n : Fin 2) :
    Reads (Matrix.single m n x) (Matrix.single m n X) := by
  intro i j
  by_cases h : m = i ∧ n = j
  · simpa only [Matrix.single, Matrix.of_apply, ite_eq_left h] using hx
  · simp only [Matrix.single, Matrix.of_apply, ite_eq_right h]
    exact .zero

theorem read_ramp (hi : Reads i I) (hj : Reads j J) (hx : Reads x X)
    (gap : j-i ≠ 0) : Reads (ramp ops i j x) (ramp rawOps I J X) :=
  ((hx.sub hi).div (hj.sub hi) gap).smoothTransition

theorem read_cut (hi : Reads i I) (hj : Reads j J) (hx : Reads x X)
    (gap : i-j ≠ 0) : Reads (cutoff ops i j x) (cutoff rawOps I J X) :=
  (read_ramp hj hi hx gap).mul (read_ramp hj hi hx.neg gap)

end

structure Capture (w : ℝ) (g : Grade) (c : Setup K) (l : Load K)
    (C : Hy (Setup ℝ)) (G : Hy (Load ℝ)) : Prop where
  tune : Tuned w g c.mount
  nz : c.len ≠ 0
  mountings : c.Renders C
  cargo : l.Renders G
  paths : Charting.Renders (c.path l) (C.rawPath G)

namespace Capture
variable {l : Load K} {C : Hy (Setup ℝ)} {G : Hy (Load ℝ)}
variable (h : Capture w g c l C G)
include h

variable {x : K} {X : Hy ℝ}

theorem ell : Reads c.mount.ℓ C.mount.ℓ := h.mountings.mount.ℓ

theorem len : Reads c.len C.len := h.mountings.len

theorem awake : Reads c.awakeVal C.awakeVal :=
  reads_branch h.mountings.awake .one .zero

theorem hinge (hx : Reads x X) :
    Reads (c.mount.hinge ops x) (C.mount.hinge rawOps X) :=
  read_ramp (reads_dec.neg.mul h.ell) (reads_dec.mul h.ell) hx
    (h.tune.gap_scaled (by ksolve [])).ne_zero

theorem gate (hx : Reads x X) :
    Reads (c.mount.gate ops x) (C.mount.gate rawOps X) :=
  read_ramp (reads_dec.mul h.ell) (reads_dec.mul h.ell) hx
    (h.tune.gap_scaled (by ksolve [])).ne_zero

theorem band {i j k p q s : K} {I J B P Q S : Hy ℝ}
    (hi : Reads i I) (hj : Reads j J) (hk : Reads k B) (hp : Reads p P)
    (hq : Reads q Q) (hs : Reads s S) (hx : Reads x X)
    (gap : 0.001 ≤ |i-j| ∧ 0.001 ≤ |k-p| ∧ 0.001 ≤ |q-s|) :
    Reads (c.mount.band ops i j k p q s x) (C.mount.band rawOps I J B P Q S X) :=
  reads_branch h.mountings.mount.inner
    (read_cut (hi.mul h.ell) (hj.mul h.ell) hx (h.tune.gap_scaled gap.1).ne_zero)
    ((read_ramp (hp.mul h.ell) (hk.mul h.ell) hx.neg (h.tune.gap_scaled gap.2.1).ne_zero).mul
      (read_ramp hs hq hx.neg (Tuned.gap gap.2.2).ne_zero))

theorem shine (hx : Reads x X) :
    Reads (c.mount.shine ops x) (C.mount.shine rawOps X) :=
  h.band reads_dec reads_dec (.ofNat 2) reads_dec reads_dec reads_dec hx (by ksolve [])

variable {A : Hy (Space ℝ)} {u : Coord K} {u' : Hy (Coord ℝ)}

theorem ink (ha : Reads a A) : Reads (c.mount.ink ops a) (C.mount.ink rawOps A) :=
  (h.band reads_dec reads_dec reads_dec reads_dec reads_dec reads_dec (ha.apply 2)
    (by ksolve [])).mul (read_cut reads_dec reads_dec (ha.apply 3) (by ksolve []))

theorem light (ha : Reads a A) : Reads (c.mount.light ops a) (C.mount.light rawOps A) :=
  (h.band reads_dec reads_dec reads_dec reads_dec reads_dec reads_dec (ha.apply 2)
    (by ksolve [])).mul (read_cut reads_dec reads_dec (ha.apply 3) (by ksolve []))

theorem canvas (ha : Reads a A) : Reads (c.mount.canvas ops a) (C.mount.canvas rawOps A) :=
  (h.band reads_dec reads_dec reads_dec reads_dec reads_dec reads_dec (ha.apply 2)
    (by ksolve [])).mul (read_cut reads_dec reads_dec (ha.apply 3) (by ksolve []))

theorem into (hu : Reads u u') : Reads (c.into u) (C.into u') :=
  (h.len.inv h.nz).smul
    (reads_vec (hu.fst.apply 0) (hu.fst.apply 1) (hu.fst.apply 2) hu.snd)

theorem out (ha : Reads a A) : Reads (c.out a) (C.out A) :=
  h.len.smul (.pair (fun i => ha.apply i.castSucc) (ha.apply 3))

theorem belt_light (ha : Reads a A) :
    Reads (c.light ops l (c.path l) a) (C.light rawOps G (C.rawPath G) A) :=
  (h.awake.mul (h.light ha)).mul (h.cargo.wallLight trivial (h.paths.trail trivial ha))

theorem belt_canvas (ha : Reads a A) :
    Reads (c.canvas ops l (c.path l) a) (C.canvas rawOps G (C.rawPath G) A) :=
  (h.awake.mul (h.canvas ha)).mul (h.cargo.wall trivial (h.paths.trail trivial ha))

theorem pos (hu : Reads u u') :
    Reads ((c.shot l).chart.pos u) ((C.raw G).chart.pos u') :=
  h.mountings.port trivial (h.paths.trail trivial (h.into hu))

theorem back (i) (ha : Reads a A) :
    Reads ((c.path l).back (c.scan i a)) ((C.rawPath G).back (C.scan i A)) :=
  h.paths.back trivial (h.mountings.scan i trivial ha)

theorem chart : (c.shot l).chart.Renders (C.raw G).chart where
  pos := fun _ _ _ => h.pos
  back i := fun _ _ _ hx => h.out (h.back i hx)
  share := h.mountings.share
  light := fun _ _ _ hu => h.belt_light (h.into hu)
  pad := fun _ _ _ hx => Reads.sum (s := Finset.univ) fun i _ =>
    (h.mountings.share i trivial hx).mul (h.belt_light (h.back i hx))

theorem phase {j : Launch K} {J : Hy (Launch ℝ)} (hj : Reads j J) :
    Reads (c.phase ops j) (C.phase rawOps J) :=
  have b := h.mountings.mount.b
  ((hj.apply 0).sub (b.mul (hj.apply 1))).sub
    (h.len.mul ((Reads.one.sub (b.pow 2)).sqrt.mul
      (((Reads.ofNat 1000).pow 2).add (((hj.apply 2).div h.len h.nz).pow 2)).sqrt))

theorem shot : (c.shot l).Renders (fee w) (C.raw G) where
  g := h.cargo.metric
  tau := h.mountings.tau
  port := Reads.one.div ((Reads.ofNat 10).pow 9) (by karith)
  chart := h.chart
  ink := fun _ _ _ hu => h.ink (h.into hu)
  tile := fun _ _ _ _ => .zero
  shine := fun _ _ _ hx => h.awake.mul (h.shine ((hx.apply 2).div h.len h.nz))
  canvas := fun _ _ _ hu => h.belt_canvas (h.into hu)
  hinge := fun _ _ _ hu => h.hinge (hu.snd.div h.len h.nz)
  plus := fun _ _ _ hu => h.gate (hu.snd.div h.len h.nz)
  minus := fun _ _ _ hu => h.gate (hu.snd.div h.len h.nz).neg
  knit := fun _ _ _ hx i => (h.mountings.diag i).mul (hx.apply i)
  fine := fun _ _ _ hx => Reads.sum (s := Finset.univ) fun i _ => (h.mountings.fine i).mul (hx.apply i)
  q := fun _ _ _ _ => read_cell .one 0 0
  p := fun _ _ _ _ => read_cell h.len.neg 1 1
  u := fun _ _ _ hx => h.phase hx.snd
  hit := fun _ _ _ hx => h.pos hx.snd

end Capture

variable [TransferTheory] [FilterTheory]

theorem Commission.capture {D : Set K} {r : Gear} (h : Commission w g c L D r)
    (v) {C : Hy (Setup ℝ)} {G : Hy (Load ℝ)} (hc : c.Renders C) (hg : (L v).Renders G) :
    Capture w g c (L v) C G := by
  have p : fee w < r.pitch := by karith [h.fee_b,h.b_nn,h.kit.valid.lt_pitch]
  have hf : Fine w C.tau :=
    ⟨_,_,hc.tau,h.kit.tau,h.fee_nn.trans_lt p, h.le_fee.trans p.le⟩
  have tiny : High (10^30 * w) c.tau :=
    h.kit.tau.price.high (by karith [h.half_fee,h.fee_nn,p])
  exact ⟨h.tune,h.nz,hc,hg,
    h.works.renders v tiny h.kit.tau_pos hc.tau hc.mount (h.models_metric hc hg hf)⟩

/-! ## Conclusion -/

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem Commission.valid [Finite ρ] {D : Set K} {r : Gear}
    (h : Commission w g c L D r) : Valid w c L r where
  quality := h.quality
  sharp := h.chart le_rfl
  footprint _ := h.footprint
  renders v _ _ hc hg := (h.capture v hc hg).shot

theorem ReadyPath.guarantees [Finite ρ] (h : ReadyPath w g c L) :
    Guarantees w g.ε c L where
  warm := h.warm
  works := h.works
  path := h.law
  formulas := h.formulas
  estimates v := h.estimates v
  valid kit := Commission.valid ⟨h,kit⟩

omit [Zoom] in
theorem makeKeel [Pilot] : Keel := by
  refine ⟨min tool.cut (1 / 10 ^ 30), lt_min tool_sound.1 (by karith), min_le_left .., ?_⟩
  intro _ ρ _ w ε c L hw he
  obtain ⟨g,rfl,h⟩ := hw.readyPath he
  exact h.guarantees

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Bow.makeKeel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow
