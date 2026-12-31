module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Rig

/-!
# Glider flights: reservoir for safe travel

We set up stability hypotheses around any path fitting the central
bounds. They hold not just for the ambient metric but for the stationary
one, on a wider tube. Also metric closeness conditions and launch
estimates for siblings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

open Filter Set Meter

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]
variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]

variable [SolveTheory]
open scoped KSolve KArith PairLift

variable (c : Tower)

abbrev g0 : Background K := c.b.gCart
abbrev S := scale c.h

def Core (x : K4) := |c.h.level x| ≤ 100 * tip c.h

theorem core_into {x} (h : c.Core x) : x ∈ c.town :=
  c.town_in (h.trans c.hundred)

/-- We consider two kinds of metrics for flight: the ambient metric
and the pilot's metric. -/
structure Cloud (w : ℝ) (g : Background K) : Prop where
  width : fare c.dw ≤ w
  kind : Air c.h w g ∨ g = c.g0

variable {g g' : Background K} {w w' : ℝ} {x y : K4}

theorem calm (hw : fare c.dw ≤ w) : c.Cloud w c.g0 :=
  ⟨hw,.inr rfl⟩

theorem g0_reg : Rate c.w c.town c.g0 :=
  c.reg.cart_reg.restrict c.town_tube

local macro "fee_le" c:term:max : tactic =>
  `(tactic| price [Tower.weight $c,Tower.wle $c])

namespace Cloud
variable {c} (h : c.Cloud w g)
include h

theorem ample : c.fee 619 ≤ w := h.width
theorem pos : 0 ≤ w := (c.fee_pos _).trans h.ample

theorem chart_width : c.w ≤ w :=
  le_trans (by fee_le c) h.ample

theorem disc_closed (hx : x ∈ c.town) : disc w x ⊆ c.town := by
  intro y hy
  have e : c.fee 602 ≤ w := le_trans (by fee_le c) h.ample
  exact bank_disc hx (disc_anti e hy)

theorem adapted : Adapted w c.town g := by
  rcases h.kind with a|rfl
  · exact ⟨(a.width.lifts).mono (subset_univ _), fun x _ => a.width.hol x⟩
  · exact (c.g0_reg.mono h.chart_width).toAdapted

theorem breathe : Breathes g c.town := by
  refine ⟨w,h.adapted.lifts.mono ?_,h.adapted.hol⟩
  rintro y ⟨x,hx,hy⟩
  exact h.disc_closed hx hy

theorem symm (hx : x ∈ c.town) : (g x).IsSymm := by
  rcases h.kind with a|rfl
  · exact a.symm x
  · exact c.reg.cart_symm (c.town_tube hx)

theorem hol (hx : c.Core x) : HolAt g x := h.adapted.atZ (c.core_into hx)

end Cloud

/-! ## Metric derivatives -/

theorem grad_sub (hg : HolAt g x) (hg' : HolAt g' x) :
    gradG c.S (g-g') x = gradG c.S g x - gradG c.S g' x := by
  funext i
  rw [Pi.sub_apply,gradG,gradG,gradG,← smul_sub,← hg.difZ_sub hg']
  rfl

theorem hess_sub (hg : HolAt g x) (hg' : HolAt g' x) :
    hessG c.S (g-g') x = hessG c.S g x - hessG c.S g' x := by
  have E : gradG c.S (g-g') =ᶠ[nhdsZ x]
      (fun y => gradG c.S g y - gradG c.S g' y) :=
    (hg.eventually.and hg'.eventually).mono fun _ h => c.grad_sub h.1 h.2
  funext i
  rw [Pi.sub_apply,hessG,hessG,hessG,difZ_congr E,
      (grad_hol hg).difZ_sub (grad_hol hg'),smul_sub]

theorem hess_eq (hg : HolAt g x) (i j) :
    hessG c.S g x i j =
      c.U^2 • difZ (fun z => difZ g z (axis j)) x (axis i) := by
  rw [hessG,Pi.smul_apply,← (grad_hol hg).difZ_apply]
  have h : HolAt (fun z => difZ g z (axis j)) x :=
    (hg.holAt_difZ _).comp (f := fun z => (z,axis j)) (.pair .id (.const _))
  unfold gradG
  rw [h.difZ_const_smul,smul_smul,pow_two]
  rfl

section

theorem g0_inv (hx : x ∈ c.town) : c.R.OK 0 (c.g0 x)⁻¹ :=
  c.R.ok _ ((c.slim.inv (c.town_tube hx)).trans c.cap)

theorem g0_det (hx : x ∈ c.town) : (c.g0 x).det ≠ 0 :=
  (c.reg.cart_det (c.town_tube hx)).ne

theorem g0_val (hx : x ∈ c.town) : c.R.OK 0 (c.g0 x) :=
  c.cartR (c.town_tube hx)

theorem g0_slim (hx : x ∈ c.town) (n) (hn : n ≤ 2) (v) (hv : ∀ i, size (v i) ≤ 1) :
    c.R.OK 0 (c.U^n • iterZ n c.g0 x v) := by
  apply c.R.ok
  rw [size_pos_mul (pow_pos c.unitBox.pos _)]
  have r := c.slim.cart (c.town_tube hx) n hn v hv
  rw [c.h_eq] at r
  exact r.trans c.cap

theorem g0_grad (hx : x ∈ c.town) : c.R.OK 0 (gradG c.S c.g0 x) := by
  refine .pi fun i => ?_
  have h := c.g0_slim hx 1 (by decide) (fun _ => axis i) (fun _ => basis_size _)
  rw [pow_one,iterZ_succ] at h
  simp only [iterZ_zero] at h
  exact h

theorem g0_hess (hx : x ∈ c.town) : c.R.OK 0 (hessG c.S c.g0 x) := by
  refine .pi fun i => .pi fun j => ?_
  rw [c.hess_eq (c.g0_reg.atZ hx)]
  have h := c.g0_slim hx 2 le_rfl ![axis i,axis j]
    (fun k => by fin_cases k; exact basis_size i; exact basis_size j)
  simp only [iterZ_succ,iterZ_zero] at h
  exact h

end

variable {ε : K}

/-- First-order closeness, on the actual core. -/
structure Close (ε : K) (g g' : Background K) : Prop where
  nn : 0 ≤ ε
  value {x : K4} : c.Core x → c.M.O ε 0 (g x - g' x)
  deriv {x : K4} : c.Core x → ∀ u, size u ≤ 1 →
    c.M.O ε 0 (difZ g x u - difZ g' x u)

theorem Close.symm {c : Tower} (h : c.Close ε g g') : c.Close ε g' g :=
  ⟨h.nn,fun x => (h.value x).symm,fun x u k => (h.deriv x u k).symm⟩

theorem Close.grad {c : Tower} (h : c.Close ε g g') (hx : c.Core x) :
    c.M.O ε 2 (gradG c.S g x - gradG c.S g' x) := by
  refine .pi fun i => ?_
  rw [Pi.sub_apply,gradG,gradG,← smul_sub]
  exact c.unitBox.ok.smul (h.deriv hx _ (basis_size _))

theorem neighbor (h : Neighbor c.h g g' ε) (left : c.Cloud w g) (right : c.Cloud w' g') :
    c.Close ε g g' := by
  refine ⟨h.1,fun hx => c.M.unit (h.2 hx).1, fun hx u hu => ?_⟩
  rw [← (left.hol hx).difZ_sub (right.hol hx)]
  exact c.M.unit ((h.2 hx).2 u hu)

/-- Close to the stationary metric also at second order. -/
structure Loyal (ε : K) (g : Background K) : Prop extends c.Close ε g c.g0 where
  hess {x : K4} : c.Core x → c.M.O ε 3 (hessG c.S g x - hessG c.S c.g0 x)

theorem pilot_loyal (he : 0 ≤ ε) : c.Loyal ε c.g0 :=
  ⟨⟨he,fun _ => by rw [sub_self]; exact c.M.mod_zero he,
     fun _ _ _ => by rw [sub_self]; exact c.M.mod_zero he⟩,
     fun _ => by rw [sub_self]; exact (c.M.mod_zero he).up⟩

namespace Cloud
variable {c} (h : c.Cloud w g)
include h

attribute [local irreducible] Cart.size
theorem loyal (he : c.tag 649 ≤ ε) : c.Loyal ε g := by
  have nn := (c.tag_pos _).le.trans he
  rcases h.kind with a|rfl
  swap
  · exact c.pilot_loyal nn
  have H {x} (hx : c.Core x) := h.hol hx
  have K {x} (hx : c.Core x) := c.g0_reg.atZ (c.core_into hx)
  have F {x} (hx : c.Core x) (n) (hn : n ≤ 2) (v : Fin n → K4) (hv : ∀ i, size (v i) ≤ 1) :
      c.M.O ε 0 (iterZ n (g-c.g0) x v) :=
    c.M.unit ((a.drift n hn hx v hv).trans he)
  refine ⟨⟨nn,fun hx => ?_, fun hx u hu => ?_⟩,fun hx => ?_⟩
  · have r := F hx 0 (by decide) (fun _ => 0) (fun i => Fin.elim0 i)
    rw [iterZ_zero] at r; exact r
  · rw [← (H hx).difZ_sub (K hx)]
    have r := F hx 1 (by decide) (fun _ => u) (fun _ => hu)
    simp only [iterZ_succ,iterZ_zero] at r
    exact r
  · rw [← c.hess_sub (H hx) (K hx)]
    refine .pi fun i => .pi fun j => ?_
    have hh : HolAt (g-c.g0) _ := (H hx).sub (K hx)
    rw [c.hess_eq hh]
    have r := F hx 2 le_rfl ![axis i,axis j]
      (fun k => by fin_cases k; exact basis_size i; exact basis_size j)
    simp only [iterZ_succ,iterZ_zero] at r
    exact c.unitBox.sq.ok.smul r

end Cloud

/-! ## Pointwise bounds -/

theorem quiet_bounds (hx : x ∈ c.town) :
    Bounds c.S (c.R 1) (c.R 1) c.g0 x :=
  ⟨c.g0_det hx, ((c.g0_val hx).pad 1).sz, ((c.g0_inv hx).pad 1).sz,
    ((c.g0_grad hx).pad 1).sz, ((c.g0_hess hx).pad 1).sz⟩

variable {c}

theorem Cloud.bounds (h : c.Cloud w g) (hx : c.Core x) :
    Bounds c.S (c.R 1) (c.R 1) g x := by
  have t := c.core_into hx
  have l := h.loyal le_rfl
  have s : c.tag 649 ≤ c.tag 600.5 := by ksolve (dial := c.dial) []
  have b : c.tag 600.4 ≤ 1 := by ksolve (dial := c.dial) []
  have xv := c.tiny s (l.value hx)
  have xg := c.tiny s (l.toClose.grad hx)
  have xh := c.tiny s (l.hess hx)
  have e : 32 * c.R 0 * c.tag 600.4 ≤ 1 := by
    ksolve (dial := c.dial) [c.R.pos 0,(c.change 0).trans (c.top _)]
  obtain ⟨d,i⟩ := also_invertible (c.g0_det t) (c.g0_inv t).sz
    ((size_sub_comm ..).trans_le xv) e
  exact ⟨d, ((c.g0_val t).plus_dist (c.R.unit (xv.trans b))).sz,
    i.trans (by rw [two_mul]; exact c.R.next 0),
    ((c.g0_grad t).plus_dist (c.R.unit (xg.trans b))).sz,
    ((c.g0_hess t).plus_dist (c.R.unit (xh.trans b))).sz⟩

namespace Cloud
variable (h : c.Cloud w g)
include h

theorem val (hx : c.Core x) : c.M.OK 0 (g x) :=
  c.M.ok 0 ((h.bounds hx).val.trans (c.change _))

theorem det (hx : c.Core x) : c.M.Box 100 |(g x).det| :=
  ((h.val hx).det_floor
    (c.M.ok 0 ((h.bounds hx).inv.trans (c.change _))) (h.bounds hx).det_ne).up

theorem test (hx : c.Core x) (v) (hv : size v ≤ 1) :
    c.M.OK 2 (difZ g x v) :=
  (c.cart_dep.test (c.core_into hx) v hv).plus_dist
    (((h.loyal le_rfl).deriv hx v hv).relax (by ksolve (dial := c.dial) []))
    |>.up

end Cloud

theorem Close.here (h : c.Close ε g g') (a : c.Cloud w g) (b : c.Cloud w' g')
    (hx : c.Core x) :
    c.M.Slope ε 2 x x g g' :=
  ⟨a.hol hx,b.hol hx,(h.value hx).up,fun v hv =>
    ⟨a.test hx v hv,b.test hx v hv,(h.deriv hx v hv).up⟩⟩

/-! ## Transport across points to the quiet metric -/

theorem Close.move (h : c.Close ε g c.g0) (a : c.Cloud w g)
    (hx : c.Core x) (hs : Seg c.town x y) {n} (d : c.M.O ε n (x-y)) :
    c.M.Slope ε (n+3) x y g c.g0 :=
  ((h.here a (c.calm a.width) hx).trans (c.cart_dep.slope hs d)).up

theorem Slope_grad {n} (h : c.M.Slope ε n x y g g') :
    c.M.O ε (n+2) (gradG c.S g x - gradG c.S g' y) := by
  refine .pi fun i => ?_
  rw [Pi.sub_apply, gradG,gradG,← smul_sub]
  exact (c.unitBox.ok.smul (h.test _ (basis_size i)).gap).up

theorem Loyal.move_hess (h : c.Loyal ε g)
    (hx : c.Core x) (hs : Seg c.town x y) {n} (d : c.M.O ε n (x-y)) :
    c.M.O ε (n+4) (hessG c.S g x - hessG c.S c.g0 y) := by
  have e : c.M.O ε (n+3) (hessG c.S c.g0 x - hessG c.S c.g0 y) := by
    refine .pi fun i => .pi fun j => ?_
    rw [Pi.sub_apply,Pi.sub_apply,c.hess_eq (c.g0_reg.atZ hs.left),
        c.hess_eq (c.g0_reg.atZ hs.right),← smul_sub]
    have r := (((c.cart_dep.dif (basis_size j)).slope hs d).test _ (basis_size i))
    exact (c.unitBox.sq.ok.smul r.gap).up
  exact ((h.hess hx).triangle e).up

/-! ## Fit at the launch -/

variable {l l' : Launch K} (e : Bool)

theorem q_core (c : Tower) (e l) : c.Core (c.tab.q e l) :=
  (c.start_local e l).level

theorem Close.fit (h : c.Close ε g g') (a : c.Cloud w g) (b : c.Cloud w' g')
    (p : c.Hop ε l l') (k : l = l' ∨ g' = c.g0) :
    c.Fit e ε l l' g g' := by
  have L := c.q_core e l
  have R := c.q_core e l'
  refine ⟨p,?_,(b.val R).up,a.det L,b.det R⟩
  rcases k with rfl|rfl
  · exact (h.here a b L).up
  · exact (h.move a L (p.along e).cart_segment (p.launch e).gap).up

theorem Zone.hop (h : c.Zone l) (he : 0 ≤ ε) (hε : ε ≤ c.tag 602) :
    c.Hop ε l l :=
  ⟨h,h,hε,h.self.gap.relax he⟩

theorem Cloud.gleam (a : c.Cloud w g) (z : c.Zone l) :
    c.Gleam e g l := by
  have h := a.loyal le_rfl
  exact (h.toClose.fit e a (c.calm a.width)
    (z.hop h.nn (by ksolve (dial := c.dial) [])) (.inl rfl)).gleam

theorem Close.seed (h : c.Close ε g g') (a : c.Cloud w g) (b : c.Cloud w' g')
    (p : c.Hop ε l l') (k : l = l' ∨ g' = c.g0) :
    c.M.Slope ε 450 l l' (c.seed e g) (c.seed e g') :=
  (h.fit e a b p k).seed_slope (a.gleam e p.lft) (b.gleam e p.rgt)

/-! ## Reservoir -/

/-- A prospective path about which we get tank estimates. -/
structure Pool (c : Tower) (f : K → Phase K) : Prop where
  lifts : LiftsOn f (Icc 0 1)
  level {t : K} : t ∈ Icc 0 1 → |c.h.level (f t).1| ≤ 20 * tip c.h
  mom {t : K} : t ∈ Icc 0 1 → size (f t).2 ≤ K.real c.A * c.U

variable {f : K → Phase K}

theorem Pool.core (h : c.Pool f) {t} (ht : t ∈ Icc 0 1) :
    c.Core (f t).1 :=
  (h.level ht).trans (by karith [c.tip_pos])

/-- Choosing the radius. -/
def Room (c : Tower) (r : K) (g : Background K) : Prop :=
  r = c.tag 613 ∨ r = c.tag 601 ∧ g = c.g0

variable {r : K}

theorem Room.pos (h : c.Room r g) : 0 < r := by
  rcases h with rfl|⟨rfl,_⟩ <;> exact c.tag_pos _

theorem Room.short (h : c.Room r g) : r ≤ c.tag 601 := by
  rcases h with rfl|⟨rfl,_⟩ <;> ksolve (dial := c.dial) []

theorem small_move {n : ℕ} (gap : c.M.O (c.tag 613) n (x-y))
    (hn : n ≤ 99990 := by decide) :
    |c.h.level x| ≤ |c.h.level y| + tip c.h := by
  have l := (c.level_gap gap).abs
  have h : |c.h.level x - c.h.level y| ≤ tip c.h := by
    unfold tip
    ksolve (dial := c.dial) [l,c.top (n+3) (by omega)]
  pairlift [h]

abbrev budget (c : Tower) := K.real c.A

theorem rich (c : Tower) : 100 ≤ c.budget :=
  (c.R.big 0).trans (c.room _)

theorem time (c : Tower) (t) : c.S.time t = t := by
  change c.U / c.U * t = _
  rw [div_self c.unitBox.pos.ne',one_mul]

namespace Pool
variable (p : c.Pool f) (a : c.Cloud w g) (h : c.Room r g)
include p a h

theorem reservoir {t} (ht : t ∈ Icc 0 1)
    (hx : size (x - (f t).1) ≤ r * c.U) :
    x ∈ c.town ∧ Bounds c.S c.budget c.budget g x := by
  have d : c.M.O r 1 (x - (f t).1) :=
    hx.trans <| (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right c.unitBox.2 h.pos.le)
  have m := (c.town_seg (p.core ht) h.short d).left
  refine ⟨m,Bounds.mono ?_ (c.room 1) (c.room 1)⟩
  rcases h with rfl|⟨rfl,rfl⟩
  · exact a.bounds ((small_move d).trans (by karith [p.level ht,c.tip_pos]))
  · exact c.quiet_bounds m

omit p a h in
theorem budget_integral (c : Tower) :
    (∫ᶻ _t in (0 : K)..1, c.budget) ≤ c.budget := by
  simp [integralZ_const_boxZ]

theorem tank {s : K} (hs : |s| ≤ 20) :
    Tank c.S c.budget r (fun _ => c.budget) g f s := by
  have one : 1 ≤ c.budget := by karith [c.rich]
  refine ⟨c.unitBox.pos,c.unitBox.pos,one,h.pos,
    h.short.trans (by ksolve (dial := c.dial) []),fun _ => one,
    .const _,budget_integral c,p.lifts,?_, fun ht => p.mom ht,
    a.breathe.mono ?_,fun ht hx => (p.reservoir a h ht hx).2⟩
  · rw [c.time]; exact hs.trans (by karith [c.rich])
  · rintro _ ⟨_,ht,hx⟩
    exact (p.reservoir a h ht hx).1

end Pool

structure Clear (c : Tower) (g : Background K) (z : Phase K) (s : K) : Prop where
  time : |s| ≤ 20
  reach : Reaches g z s
  pool : c.Pool (track g z s)

namespace Clear
variable {z : Phase K} {s : K} (h : c.Clear g z s) (a : c.Cloud w g)
include h a

theorem safe : Safe w c.S g z s := by
  have t := h.pool.tank a (.inl rfl) h.time
  have e : c.fee 602 ≤ w := le_trans (by fee_le c) a.ample
  have p := (c.cost c.unitBox.ok).mono (neg_le_neg e)
  have l := c.low c.unitBox.mag
  have b := l.mono e
  exact ⟨a.pos,⟨p,p,b,b⟩,h.reach,
    ⟨c.A,_,_,t,fun _ _ => Pool.budget_integral c,
      ((c.tag_exact 613).low.mul l).mono (le_trans (by fee_le c) a.ample)⟩,
    fun _ ht => a.adapted.hol _ (c.core_into (h.pool.core ht))⟩

theorem paid : Budget c.S c.budget (fun _ => c.budget) g (z,s) := by
  have t := h.pool.tank a (.inl rfl) h.time
  exact ⟨⟨_,h.safe a⟩,t.one_le,t.major,t.lifts_major,t.budget,
    t.time,t.momentum,fun ht => t.core ht⟩

end Clear

/-! ## Ordinary stability on a pool -/

theorem un {n} {z} (h : c.M.O ε n z) :
    c.M.O ε (n+2) (c.S.un z) :=
  (c.unitBox.inv.ok.smul h).up

theorem of_un {n} {z} (h : c.M.O ε n (c.S.un z)) :
    c.M.O ε (n+2) z := by
  have d := c.unitBox.ok.smul h
  change c.M.O _ _ (c.U • c.U⁻¹ • z) at d
  rw [smul_smul,mul_inv_cancel₀ c.unitBox.pos.ne',one_smul] at d
  exact d.up

theorem Cok (c : Tower) : c.M.OK 0 (K.real c.C) :=
  c.M.ok_abs _ (by
    have b := Geod.one_real c.stability.one_le
    rw [abs_of_pos (zero_lt_one.trans_le b)]
    exact c.capC)

theorem Dok (c : Tower) : c.M.OK 0 (K.real c.D) :=
  c.M.ok_abs _ (by
    have b := Geod.one_real c.sensitivity.one_le
    rw [abs_of_pos (zero_lt_one.trans_le b)]
    exact c.capD)

/-- We take errors well within the radius budget. -/
theorem find_room (he : ε ≤ c.tag 602)
    (mode : ε ≤ c.tag 645 ∨ g = c.g0) (nn : 0 ≤ ε) :
    ∃ r, c.Room r g ∧ c.M 501 * ε ≤ r := by
  rcases mode with h|rfl
  · exact ⟨_,.inl rfl,by ksolve (dial := c.dial) [h,nn,c.top 501]⟩
  · exact ⟨_,.inr ⟨rfl,rfl⟩,by ksolve (dial := c.dial) [he,nn,c.top 501]⟩

theorem rate_cost (c : Tower) (he : 0 ≤ ε) (n : ℕ) :
    c.M.O ε n (c.M n * ε) :=
  Meter.of_abs (le_of_eq (abs_of_nonneg (mul_nonneg (c.M.pos _).le he)))

theorem Pool.follow {s s' : K} {z}
    (p : c.Pool f) (m : c.Close ε g g')
    (a : c.Cloud w' g') (hs : |s'| ≤ 20)
    (he : ε ≤ c.tag 602) (mode : ε ≤ c.tag 645 ∨ g' = c.g0)
    (eqn : SolvesZ (fun _ y => s • ham g y) f (Icc 0 1))
    (dt : c.M.O ε 20 (s-s'))
    (ini : c.M.O ε 450 (f 0 - z)) :
    Reaches g' z s' ∧ ∀ t ∈ Icc (0 : K) 1,
      c.M.O ε 503 (f t - track g' z s' t) := by
  obtain ⟨r,h,b⟩ := find_room he mode m.nn
  have d : Peer c.S g' f z s' g s (c.M 500 * ε) := by
    refine ⟨eqn,?_,((un ini.symm).pad 500).bd,
      fun _ ht => ((m.value (p.core ht)).pad 500).bd,
      fun _ ht => ((m.grad (p.core ht)).pad 500).bd⟩
    rw [c.time]
    exact (dt.pad 500).abs
  have k : K.real c.C * (c.M 500 * ε) ≤ c.M 501 * ε :=
    (le_abs_self _).trans (c.Cok.mul (c.rate_cost m.nn 500)).abs
  have q := c.stability.peer (p.tank a h hs) d (k.trans b)
  refine ⟨q.reach,fun t ht => (of_un (n := 501) ?_).symm⟩
  exact (q.close t ht).trans (by karith [k,mul_nonneg (c.M.pos 501).le m.nn])

/-! ## Unit traversal -/

variable [Geod.Theory]

abbrev trail (c : Tower) (e : Bool) (g : Background K) (b : Coord K) :=
  track g (c.seed e g b.1) b.2

theorem trail_one (c : Tower) (e : Bool) (g : Background K) (b : Coord K) :
    c.trail e g b 1 = (c.unit e g).ride b :=
  track_one ..

structure Pass (c : Tower) (e : Bool) (g : Background K) (b : Coord K) : Prop
    extends c.Clear g (c.seed e g b.1) b.2 where
  mom {t : K} : t ∈ Icc 0 1 → c.R.O c.U 14 (c.trail e g b t).2
  exact_ray : Still c.h g b.1 → (c.unit e g).ride b = c.keel e b

theorem tiny649 (c : Tower) : c.tag 649 ≤ c.tag 645 :=
  by ksolve (dial := c.dial) []

variable {b : Coord K}

theorem ribbon_level (z : c.Zone b.1) (t : K) :
    |c.h.level (c.ribbon e b t).1| ≤ 10 * tip c.h := by
  rw [ribbon, Zone.level (a := (b.1,b.2*t)) e z]
  exact z.le

theorem ribbon_pool (z : c.Zone b.1) (t : |b.2| ≤ 14) :
    c.Pool (c.ribbon e b) where
  lifts := (c.ribbon_solves e t).lifts
  level := fun {_} _ =>
    (ribbon_level e z _).trans (by karith [c.tip_pos])
  mom := fun {u} _ =>
    (c.keel_momentum e (b.1,b.2*u)).bd.trans
      (mul_le_mul_of_nonneg_right (c.room 12) c.unitBox.pos.le)

theorem exact_of_still (z : c.Zone b.1) (t : |b.2| ≤ 14)
    (reach : Reaches g (c.seed e g b.1) b.2)
    (quiet : Still c.h g b.1) :
    (c.unit e g).ride b = c.keel e b := by
  rw [← c.ribbon_one e b, ← c.trail_one]
  symm
  refine reach.trackFlow.unique (a := 0) (by simp) ?_ ?_
  · rw [uIcc_of_le zero_le_one]
    refine (c.ribbon_solves e t).congr_field fun u _ => ?_
    have E : g =ᶠ[nhdsZ (c.ribbon e b u).1] c.b.gCart :=
      c.still_keel (a := (b.1,b.2*u)) e z quiet
    unfold ham Geod.vel
    simp only [difZ_congr E,eq_of_eventuallyEq_nhdsZ E]
  · rw [track_zero,c.ribbon_zero,← z.quiet_seed e]
    unfold seed
    rw [c.still_socket e z quiet]

theorem Cloud.pass (a : c.Cloud w g) (z : c.Zone b.1) (t : |b.2| ≤ 14) :
    c.Pass e g b := by
  have h := (a.loyal le_rfl).toClose.symm
  have a0 := c.calm a.width
  have tt : |b.2| ≤ 20 := t.trans (by norm_num)
  have hε : c.tag 649 ≤ c.tag 602 := by ksolve (dial := c.dial) []
  have ini := (h.seed e a0 a (z.hop h.nn hε) (.inl rfl)).gap
  change c.M.O _ 450 (c.seed e c.b.gCart b.1 - _) at ini
  rw [z.quiet_seed e, ← c.ribbon_zero e b] at ini
  obtain ⟨reach,near⟩ := (ribbon_pool e z t).follow h a tt hε (.inl c.tiny649)
    (c.ribbon_solves e t) (by rw [sub_self]; exact (c.M.mod_zero h.nn).up) ini
  have tiny : c.tag 649 ≤ c.tag 613 := by ksolve (dial := c.dial) []
  have m {u} (hu : u ∈ Icc (0 : K) 1) : c.R.O c.U 14 (c.trail e g b u).2 := by
    have d := (near u hu).symm.snd
    have k : c.R.O c.U 0 ((c.trail e g b u).2 - (c.ribbon e b u).2) :=
      c.R.unit ((c.tiny (hε.trans (c.tag2.trans c.tag1)) d).trans
        ((c.tiny_le 1).trans c.unitBox.1))
    exact ((c.keel_momentum e (b.1,b.2*u)).plus_dist k).up
  refine ⟨⟨tt,reach,reach.trackFlow.lifts,fun {u} hu => ?_,fun hu =>
      (m hu).bd.trans (mul_le_mul_of_nonneg_right (c.room _) c.unitBox.pos.le)⟩,
    fun hu => m hu, exact_of_still e z t reach⟩
  refine (small_move ((near u hu).symm.fst.relax tiny)).trans ?_
  karith [ribbon_level e z u,c.tip_pos]

/-- Open launch-and-time region for unit travel. -/
structure Port (c : Tower) (b : Coord K) : Prop where
  zone : c.Zone b.1
  time : |b.2| < 14

theorem port (c : Tower) (hb : Base c.h b.1) (ht : |b.2| ≤ 12) : c.Port b :=
  ⟨c.zone hb,ht.trans_lt (by norm_num)⟩

theorem Port.near (h : c.Port b) : ∀ᶠ y in nhdsZ b, c.Port y := by
  have i := LimZ.id (x := b)
  exact ((i.fst.tendsto.eventually h.zone.near).and
    (Spine.pilot_abs_lt i.snd h.time)).mono fun _ h => ⟨h.1,h.2⟩

theorem Port.pass (p : c.Port b) (h : c.Cloud w g) : c.Pass e g b :=
  h.pass e p.zone p.time.le

theorem Port.still_germ (p : c.Port b) (h : c.Cloud w g) (s : Still c.h g b.1) :
    (c.unit e g).ride =ᶠ[nhdsZ b] c.keel e :=
  (p.near.and ((LimZ.id (x := b)).fst.tendsto.eventually (c.still_near s))).mono
    fun _ z => (z.1.pass e h).exact_ray z.2

theorem Port.ref_germ (p : c.Port b) :
    c.tab.ref c.h c.m e =ᶠ[nhdsZ b] c.keel e :=
  p.near.mono fun _ p => p.zone.keel e

structure Split (c : Tower) (ε : K) (b b' : Coord K) : Prop where
  left : c.Port b
  right : c.Port b'
  small : ε ≤ c.tag 602
  gap : c.M.O ε 20 (b-b')

variable {b' : Coord K}

theorem Split.hop (p : c.Split ε b b') : c.Hop ε b.1 b'.1 :=
  ⟨p.left.zone,p.right.zone,p.small,p.gap.fst⟩

theorem Port.split (p : c.Port b) (nn : 0 ≤ ε) (he : ε ≤ c.tag 602) :
    c.Split ε b b :=
  ⟨p,p,he,by rw [sub_self]; exact (c.M.mod_zero nn).up⟩

theorem Close.trail (h : c.Close ε g g') (a : c.Cloud w g) (a' : c.Cloud w' g')
    (p : c.Split ε b b') (k : ε ≤ c.tag 645 ∧ b = b' ∨ g' = c.g0) :
    ∀ t ∈ Icc (0 : K) 1, c.M.O ε 503 (c.trail e g b t - c.trail e g' b' t) := by
  have l := p.left.pass e a
  have i := h.seed e a a' p.hop (k.imp_left (fun z => congrArg Prod.fst z.2))
  exact (l.pool.follow h a' (p.right.pass e a').toClear.time p.small
    (k.imp_left And.left) l.reach.trackFlow.toSolvesZ p.gap.snd
    (by rw [track_zero]; exact i.gap)).2

theorem comparison (a : c.Cloud w g) (a' : c.Cloud w' g')
    (h : Neighbor c.h g g' ε) (he : ε ≤ c.tag 645) (p : c.Port b) :
    size ((c.unit e g).ride b - (c.unit e g').ride b) ≤ toll c.h * ε := by
  have s := p.split h.1 (he.trans (by ksolve (dial := c.dial) []))
  rw [← c.trail_one,← c.trail_one]
  exact ((c.neighbor h a a').trail e a a' s (.inl ⟨he,rfl⟩)
    1 ⟨zero_le_one,le_rfl⟩).bd.trans (mul_le_mul_of_nonneg_right (c.toll_cap _) h.1)

/-- Comparing to a quiet traversal (allows non-coincident input).
This supplies path data even for first-derivative stability. -/
structure Packets (c : Tower) (ε : K) (z z' : Phase K) (g : Background K) : Prop where
  left : c.Core z.1
  right : c.Core z'.1
  gap : c.M.O ε 503 (z-z')
  slope : c.M.Slope ε 510 z.1 z'.1 g c.g0
  hess : c.M.O ε 510 (hessG c.S g z.1 - hessG c.S c.g0 z'.1)

theorem Loyal.packets (h : c.Loyal ε g) (a : c.Cloud w g)
    (p : c.Split ε b b') {t} (ht : t ∈ Icc (0 : K) 1) :
    c.Packets ε (c.trail e g b t) (c.trail e c.g0 b' t) g := by
  have a' := c.calm a.width
  have l := (p.left.pass e a).pool.core ht
  have r := (p.right.pass e a').pool.core ht
  have d := h.toClose.trail e a a' p (.inr rfl) t ht
  have s := c.town_seg r (p.small.trans c.tag2) d.fst
  exact ⟨l,r,d,(h.toClose.move a l s d.fst).up,(h.move_hess l s d.fst).up⟩

theorem Loyal.arrival (h : c.Loyal ε g) (a : c.Cloud w g) (p : c.Split ε b b') :
    c.Packets ε ((c.unit e g).ride b) ((c.unit e c.g0).ride b') g := by
  rw [← c.trail_one,← c.trail_one]
  exact h.packets e a p ⟨zero_le_one,le_rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower
