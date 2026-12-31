module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Tank

/-!
# Trajectory and tangent comparison, higher jets in a halo

Work near a valid trip; compare two actual trajectories obtained by
perturbing launch data and/or metric. The same (integrable) Hessian
budget works in the entire halo. For trajectory (resp. tangent)
comparison we need to compare metric jets through order one (resp.
two) on **one** trajectory. Apply peer stability, then sensitivity
(also budgeting for variation of the spike when passing between
trajectories, here at a very crude Lipschitz rate).

Finally bound higher jets of the flow through order three, a coarse
jet estimate via the higher variation equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

section

variable [Zoom]

theorem units_p : units.p = 1 := by simp [units, scale]

theorem ratio_data [GenericTheory] (b : Data) : units.norm b = size b := by
  rw [Scale.norm, un_units, BigZ.size_prod b, Cart.size_k]
  simp [units, scale, Scale.time]

theorem Fund.budget [GenericTheory] {g : Background K} {b : Data}
    {B : ℝ} {r : K} {L : K → K} (p : Fund units B r L g b.1 b.2) :
    Budget units (K.real B) L g b where
  safe := p.safe
  one_le := p.tank.one_le
  major := p.tank.major
  lifts_major := p.tank.lifts_major
  budget := p.tank.budget
  time := p.tank.time
  momentum := p.tank.momentum
  bounds hu := p.tank.bounds hu (by
    rw [sub_self, Cart.size_zero]
    exact (mul_pos p.tank.pos_r p.tank.pos_x).le)

theorem end_mem (b : Data) : b ∈ path b.1 b.2 :=
  ⟨1, stop, by simp⟩

end

theorem hol_here [Zoom] {A B R₁ R₂ : Type} [Reps A R₁] [Reps B R₂]
    [AddCommGroup A] [Prices A] [PriceGroup A] [Arcs A] [Arcs B]
    {q : A → B} {D : Set A} {x : A} (p : SmoothZ q D) (hx : x ∈ D) :
    HolAt q x :=
  ⟨_, p.choose_spec.hol x hx⟩

section

variable [Zoom] [ArcTheory] {x : K4} {f g : Background K}

theorem grad_sub (h : HolAt f x) (k : HolAt g x) :
    gradG units (f - g) x = gradG units f x - gradG units g x := by
  funext i
  simp only [Pi.sub_apply, gradG, units, scale, one_smul]
  exact h.difZ_sub k _

open Filter

theorem hess_sub (h : HolAt f x) (k : HolAt g x)
    (hf : HolAt (gradG units f) x) (kg : HolAt (gradG units g) x) :
    hessG units (f - g) x = hessG units f x - hessG units g x := by
  have e : gradG units (f - g) =ᶠ[nhdsZ x] fun y => gradG units f y - gradG units g y :=
    (h.eventually.and k.eventually).mono fun _ a => grad_sub a.1 a.2
  funext i
  simp only [Pi.sub_apply, hessG, show units.x = 1 from rfl, one_smul]
  exact (difZ_congr e _).trans (hf.difZ_sub kg _)

variable [TransferTheory] [FilterTheory] {D : Set K4}

theorem smooth_grad (p : SmoothZ f D) : SmoothZ (gradG units f) D := by
  apply SmoothZ.pi
  intro i
  simp only [gradG, show units.x = 1 from rfl, one_smul]
  exact smooth_dif p _

theorem smooth_hess (p : SmoothZ f D) : SmoothZ (hessG units f) D := by
  apply SmoothZ.pi
  intro i
  simp only [hessG, show units.x = 1 from rfl, one_smul]
  exact smooth_dif (smooth_grad p) _

end

theorem size_normal [Zoom] [GenericTheory] {A : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] (x : A) :
    size x • ((size x)⁻¹ • x) = x := by
  by_cases h : size x = 0
  · rw [Cart.size_eq_zero.mp h]; simp
  · exact smul_inv_smul₀ h x

/-! ## Budget, smoothness and first derivative bound -/

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}
  {f : [Drop] → Background K} {b : [Drop] → Data}

namespace Perturb

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

variable (p : Perturb m s E g z t f b)
include p

theorem budget (k : Charter m s E g z t (1e-5 * s)) :
    Fell (Budget units (K.real k.B) k.L f b) :=
  (p.funded k (by cost [p.s0])).mono Fund.budget

theorem field : Fell (SmoothZ (endpoint f) (path b.1 b.2)) :=
  p.safe.mono fun h => smooth_path h.choose_spec

theorem field_ham : Fell (SmoothZ (fun a => ham f (endpoint f a)) (path b.1 b.2)) := by
  have k : Fell (∀ u ∈ U, (endpoint f (b.1, b.2 * u)).1 ∈ band) := by
    drip u hu; exact (p.subtrip hu).there.band
  rainof [p.cf.medium, p.field, k]
  intro _ h c a
  refine h.ham_smooth c (compact_path ..) ?_
  rintro _ ⟨u, hu, rfl⟩; exact a u hu

theorem field_record : Fell (SmoothZ (record f) (path b.1 b.2)) :=
  (p.field.and p.field_ham).mono fun h => h.1.pair h.2.fst

theorem moment : size (endpoint f b).2 ≲ᶜ 1 := by
  have d : size ((endpoint f b).2 - (jetPlane s g z t).2) ≲ᶜ m^1998 := by
    cost +size [p.endpoint_cost]
  have k := plus_cost (d.trans (by cost [p.m0])) p.plane_momentum
  simpa only [sub_add_cancel] using k

theorem hol : Fell (HolAt (endpoint f) b) :=
  p.field.mono fun h => hol_here h (end_mem b)

theorem holRecord : Fell (HolAt (record f) b) :=
  p.field_record.mono fun h => hol_here h (end_mem b)

theorem diff_record (v : [Drop] → Data) :
    Fell (difZ (record f) b v = (tangent f b v, tangentVel f b v)) := by
  rainof [p.hol, p.holRecord]
  intro _ h k
  have l : HolAt (fun a => vel f (endpoint f a)) b := k.snd
  exact h.difZ_pair l v

theorem tangent_costs (v : [Drop] → Data) :
    size (tangent f b v) ≲ᶜ size v ∧ size (tangentVel f b v) ≲ᶜ size v := by
  obtain ⟨C, h⟩ := sensitivity p.charter.B
  have k := (p.budget p.charter).mono fun q => h.bound q v
  simp only [un_units, ratio_data, units_p, mul_one] at k
  cost +size [k, real_cost C]

theorem sensitivity (v : [Drop] → Data) : size (difZ (endpoint f) b v) ≲ᶜ size v :=
  (p.tangent_costs v).1

theorem record_tangent (v : [Drop] → Data) : size (difZ (record f) b v) ≲ᶜ size v := by
  refine cost_eq ?_ ((p.diff_record v).mono Eq.symm)
  cost +size [p.tangent_costs v]

end Perturb

section

variable [GenericTheory] [ArcTheory]

variable {A B : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]

theorem Grade.first_scale {F : [Drop] → A → B} {x : [Drop] → A} {r : HK}
    (h : Grade 1 x 1 r F) (v : [Drop] → A) :
    size (difZ F x v) ≲ᶜ size v * r := by
  let u : [Drop] → A := (size v)⁻¹ • v
  have k : size u ≲ᶜ 1 := by
    unfold u; simp only [Cart.size_smul]; cost []
  have e : Fell (size v • difZ F x u = difZ F x v) :=
    h.hol.mono fun a => (a.difZ_dir_smul _ _).symm.trans (congrArg _ (size_normal v))
  apply cost_eq _ e
  simp only [Cart.size_smul]
  cost [h.first k]

end

section
open scoped ZoomCalc.ZDiff

variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [SolveTheory]
variable {A RA : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup RA] [∀ [Drop], Module ℝ RA]
    [∀ [Drop], Reps A RA] [∀ [Drop], RepsCart A RA]

theorem shell_lip {x y : [Drop] → K4}
    (h : ∀ u : HK, Moment u → Fell (y + u • (x - y) ∈ band))
    {F : [Drop] → K4 → A} {r : HK} (s : Fell (SmoothZ F band))
    (q : ∀ z : [Drop] → K4, Fell (z ∈ band) → Grade 1 z 1 r F) :
    size (F x - F y) ≲ᶜ size (x - y) * r := by
  let w : [Drop] → K → K4 := fun u => y + u • (x - y)
  have k : Fell (∀ u ∈ U, w u ∈ band) := by
    drip u hu; exact h u hu
  have p : Fell (SmoothZ (fun u => F (w u)) U) := by
    rainof [s, k]
    intro _ a b
    exact a.comp (f := w) (.add (.const _) (.smul .id' (.const _))) (KModel.compactZ_Icc ..)
      (fun _ hu => b _ hu)
  let a : HK := |size (x - y) * r|
  have g (u : HK) (hu : Moment u) : size (difZ (fun v => F (w v)) u 1) ≲ᶜ a := by
    have z := q (w u) (h u hu)
    unfold a
    apply CBound.trans _ (by cost [] : size (x - y) * r ≲ᶜ _)
    apply cost_eq (z.first_scale (x - y))
    rainof [z.hol]
    intro _ b
    have d : HasDifZ w u 1 (x - y) := by
      unfold w; zdiff; simp
    exact (d.comp b).difZ.symm
  have j : Bill (size (x - y) * r) (fun _ => a) :=
    (Bill.const (a := a) (.of_forall (abs_nonneg _))).mono (by unfold a; cost [])
  simpa [w] using vary_U p j g

end

section

variable [GenericTheory]
variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]

theorem link {x y z : [Drop] → A} {r : HK}
    (h : size (x - y) ≲ᶜ r) (k : size (y - z) ≲ᶜ r) :
    size (x - z) ≲ᶜ r := by
  simpa only [sub_add_sub_cancel] using plus_cost h k

theorem inv_compare {x y : [Drop] → KMat 4 4}
    (a : Fell ((x).det ≠ 0)) (b : Fell ((y).det ≠ 0))
    (u : size (x⁻¹) ≲ᶜ 1) (v : size (y⁻¹) ≲ᶜ 1) :
    size (x⁻¹ - y⁻¹) ≲ᶜ size (x - y) := by
  apply cost_eq (u := -(x⁻¹ * (x - y) * y⁻¹))
  · cost +size [u, v]
  rainof [a, b]
  intro _ a b
  rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a),
    mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr b),
    mul_one, one_mul, neg_sub]

end

/-! ## Comparing two perturbations -/

structure Couple (m s E : HK) (g : [Drop] → Background K) (z : [Drop] → Phase K)
    (t : HK) (f : [Drop] → Background K) (b : [Drop] → Data)
    (f' : [Drop] → Background K) (b' : [Drop] → Data) (e : HK) : Prop where
  first : Perturb m s E g z t f b
  second : Perturb m s E g z t f' b'
  nn : Fell (0 ≤ e)
  cost : e ≲ᶜ m^2000
  dist : size (b - b') ≲ᶜ e
  metric (u : HK) : Moment u → ∀ j ≤ 1,
    Grade j (track f b.1 b.2 u).1 1 e (f - f')

def Couple.More (f : [Drop] → Background K) (b : [Drop] → Data)
    (f' : [Drop] → Background K) (e : HK) : Prop :=
  ∀ u : HK, Moment u → Grade 2 (track f b.1 b.2 u).1 1 e (f - f')

namespace Couple

variable {f' : [Drop] → Background K} {b' : [Drop] → Data} {e : HK}
    (p : Couple m s E g z t f b f' b' e)
include p

local notation "X" => track f (Prod.fst b) (Prod.snd b)
local notation "Y" => track f' (Prod.fst b') (Prod.snd b')

variable [GenericTheory]

theorem times : b.2 - b'.2 ≲ᶜ e := by cost +size [p.dist]

theorem seeds : size (b'.1 - b.1) ≲ᶜ e := by
  cost +size [p.dist, swap_size b'.1 b.1]

omit [GenericTheory] in
theorem diff0 {u : HK} (hu : Moment u) :
    size (f (X u).1 - f' (X u).1) ≲ᶜ e := (p.metric u hu 0 zero_le_one).val

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [SolveTheory] [Theory]

theorem px {u : HK} (hu : Moment u) : Port m s E f (X u).1 := (p.first.subtrip hu).there

theorem px' {u : HK} (hu : Moment u) : Port m s E f' (X u).1 :=
  p.second.cf.port (p.px hu).band

theorem diff1 {u : HK} (hu : Moment u) :
    size (gradG units f (X u).1 - gradG units f' (X u).1) ≲ᶜ e :=
  cost_eq (p.metric u hu 1 le_rfl).grad.val
    (((p.px hu).hol.and (p.px' hu).hol).mono fun a => grad_sub a.1 a.2)

theorem diff2 (h : More f b f' e) {u : HK} (hu : Moment u) :
    size (hessG units f (X u).1 - hessG units f' (X u).1) ≲ᶜ e := by
  refine cost_eq (h u hu).hess.val ?_
  rainof [(p.px hu).hol, (p.px' hu).hol, (p.px hu).full1.grad.hol, (p.px' hu).full1.grad.hol]
  exact hess_sub

theorem peer {c : HK} (q : Plenty c) :
    Fell (Peer units f' X b'.1 b'.2 f b.2 (c * e)) := by
  rainmk
  · exact p.first.guided.reach.mono fun h => h.trackFlow.toSolvesZ
  · simp [Scale.time, units, scale]
    cost [q.info, p.nn, p.times]
  · simp only [track, mul_zero, sail_zero, un_units]
    cost [q.info, p.nn, p.seeds]
  · drip u hu
    cost [q.info, p.nn, p.diff0 hu]
  · drip u hu
    cost [q.info, p.nn, p.diff1 hu]

theorem approach {u : HK} (hu : Moment u) :
    size (X u - Y u) ≲ᶜ e := by
  let k := p.first.charter
  have t := p.second.center_tank k
    (p.first.track_center (by cost [p.first.s0]) (by cost [p.first.s0]))
  obtain ⟨C, h⟩ := stability k.B
  obtain ⟨a, _, peer⟩ := plenty_exists
    (p := fun a => Peer units f' X b'.1 b'.2 f b.2 (a * e)) fun _ => p.peer
  have m : K.real C * (K.real a * e) ≲ᶜ e := by cost [real_cost a, real_cost C]
  have g : Guided f' b' X e := by
    refine success_bound (a := K.real C * (K.real a * e) / 2) (by cost [m]) ?_
    have r : Fell (K.real C * (K.real a * e) ≤ 1e-5 * s) := by cost [m, p.cost, p.first.s0]
    rainof [t, peer, r]
    exact h.peer
  cost [g.close hu, swap_size (X u) (Y u)]

theorem dx {u : HK} (hu : Moment u) :
    size ((X u).1 - (Y u).1) ≲ᶜ e := by cost +size [p.approach hu]

theorem dp {u : HK} (hu : Moment u) :
    size ((X u).2 - (Y u).2) ≲ᶜ e := by cost +size [p.approach hu]

theorem segment {u : HK} (hu : Moment u) (v : HK) (hv : Moment v) :
    Fell ((Y u).1 + v • ((X u).1 - (Y u).1) ∈ band) := by
  apply (p.first.part hu).near_band
  have d : size ((Y u).1 - (jetPlane s g z (t * u)).1) ≲ᶜ m^1998 :=
    (p.second.subtrip hu).endpoint_dx
  simp_rw [add_sub_right_comm]
  cost +size [d, p.dx hu, hv.info, p.cost, p.first.m0]

theorem compare0 {u : HK} (hu : Moment u) :
    size (f (X u).1 - f' (Y u).1) ≲ᶜ e := by
  apply link (p.diff0 hu)
  exact (shell_lip (p.segment hu) (p.second.cf.medium.mono Medium.smooth)
    (fun _ h => (p.second.cf.port h).full1)).trans (by cost [p.dx hu])

theorem compare1 {u : HK} (hu : Moment u) :
    size (gradG units f (X u).1 - gradG units f' (Y u).1) ≲ᶜ e / m^1004 := by
  apply link ((p.diff1 hu).trans (by cost [p.first.m0]))
  exact (shell_lip (p.segment hu) (p.second.cf.medium.mono fun q => smooth_grad q.smooth)
    (fun _ h => (p.second.cf.port h).crude2.grad)).trans (by cost [p.dx hu, p.first.m0])

theorem compare2 (h : More f b f' e) {u : HK} (hu : Moment u) :
    size (hessG units f (X u).1 - hessG units f' (Y u).1) ≲ᶜ e / m^1004 := by
  apply link ((p.diff2 h hu).trans (by cost [p.first.m0]))
  exact (shell_lip (p.segment hu) (p.second.cf.medium.mono fun q => smooth_hess q.smooth)
    (fun _ h => (p.second.cf.port h).full3.hess)).trans (by cost [p.dx hu])

theorem tether (h : More f b f' e) {u L : HK} (hu : Moment u) (hL : Fell (1 ≤ L)) :
    Fell (Tether units L f (X u) f' (Y u) (e / m^1005)) := by
  rainmk
  · simp only [units_p, mul_one]
    cost [p.nn, p.first.m0, p.dp hu]
  · cost [p.nn, p.first.m0, p.compare0 hu]
  · cost [p.nn, p.first.m0, hL, p.compare1 hu]
  · cost [p.nn, p.first.m0, hL, p.compare2 h hu]

theorem traj :
    size (record f b - record f' b') ≲ᶜ e := by
  let x : [Drop] → Phase K := endpoint f b
  let y : [Drop] → Phase K := endpoint f' b'
  let A : [Drop] → KMat 4 4 := f x.1
  let D : [Drop] → KMat 4 4 := f' y.1
  have i : size (x - y) ≲ᶜ e := by simpa only [track, mul_one] using! p.approach evening
  have k : size (A - D) ≲ᶜ e := by simpa only [track, mul_one] using! p.compare0 evening
  have a := p.first.there
  have d := p.second.there
  have ax : size (A⁻¹) ≲ᶜ 1 := a.inverse
  have dy : size (D⁻¹) ≲ᶜ 1 := d.inverse
  have u : size x.2 ≲ᶜ 1 := p.first.moment
  have v : size y.2 ≲ᶜ 1 := p.second.moment
  have l : size (A⁻¹ - D⁻¹) ≲ᶜ e :=
    (inv_compare (x := A) (y := D) a.regular d.regular ax dy).trans k
  change size ((x, -(A⁻¹ *ᵥ x.2)) - (y, -(D⁻¹ *ᵥ y.2))) ≲ᶜ e
  cost +size [i, l, u, v, ax, dy]

theorem diff (h : More f b f' e) (v : [Drop] → Data) :
    size (difZ (record f) b v - difZ (record f') b' v) ≲ᶜ
      e * size v / m^1015 := by
  let k := p.first.charter
  have a := p.first.budget k
  have d := p.second.budget k
  let ε : HK := e / m^1005
  have t : Fell (∀ u ∈ U, Tether units (k.L u) f (X u) f' (Y u) ε) := by
    drip u hu
    apply p.tether h hu
    rainof [a, hu]
    intro _ h hu; exact h.major hu
  have q : Fell (|units.time (b.2 - b'.2)| ≤ ε) := by
    simp only [Scale.time, units, scale, abs_one, div_one, one_mul]
    unfold ε
    cost [p.first.m0, p.nn, p.times]
  have vv : Fell (units.norm (v - v) ≤ ε * units.norm v) := by
    simp only [sub_self, ratio_data, Cart.size_zero]
    unfold ε
    cost +size [p.first.m0, p.nn]
  obtain ⟨C, s⟩ := sensitivity k.B
  have g := ((((a.and d).and q).and t).and vv).mono fun ⟨⟨⟨⟨a, d⟩, q⟩, t⟩, vv⟩ =>
    s.compare a d q t le_rfl le_rfl vv
  simp only [un_units, ratio_data, units_p, mul_one, ε] at g
  apply cost_eq (u := (tangent f b v, tangentVel f b v) - (tangent f' b' v, tangentVel f' b' v))
  · cost +size [g, k.last, p.first.m0, real_cost C]
  rainof [p.first.diff_record v, p.second.diff_record v]
  intro _ x y; rw [x, y]

theorem traj_le {c : HK} (q : Plenty c) :
    Fell (size (record f b - record f' b') ≤ c * e) := by cost [p.traj, p.nn, q.info]

theorem near {c : HK} (q : Plenty c) (h : More f b f' e) :
    Fell (Near c m f f' b b' e) := by
  rainmk
  · exact p.traj_le q
  · drip v
    cost +size [p.diff h v, p.first.m0, p.nn]

end Couple

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

variable {f' : [Drop] → Background K} {e : HK} {a : [Drop] → Data}

namespace Perturb

variable (p : Perturb m s E g z t f b)
    (q : Climate m s E f') (k : Fell (e ≤ m^2000)) (d : Fell (size (b - a) ≤ e))
include p q

theorem row_close {u : HK} (hu : Moment u) (j : ℕ)
    (h : Fell (∀ v, size v ≤ 1 →
      size (iterZ j (f - f') (track f b.1 b.2 u).1 v) ≤ e)) :
    Grade j (track f b.1 b.2 u).1 1 e (f - f') :=
  let x := (p.subtrip hu).there
  .from_unit ((x.hol.and (q.port x.band).hol).mono fun h => h.1.sub h.2) h

include k d

omit [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [SolveTheory] [Theory] in
theorem couple
    (h : ∀ u : HK, Moment u → ∀ j ≤ 1,
      Grade j (track f b.1 b.2 u).1 1 e (f - f')) :
    Couple m s E g z t f b f' a e := by
  refine ⟨p, ⟨p.toTrip, q, ?_⟩, ?_, ?_, ?_, h⟩
  · exact link (by cost +size [swap_size a b, d, k]) p.offset
  all_goals cost +size [d, k]

theorem along
    (h : Fell (∀ u ∈ uIcc 0 b.2, ∀ j ≤ 1, ∀ v, size v ≤ 1 →
      size (iterZ j (f - f') (sail f b.1 u).1 v) ≤ e)) :
    Couple m s E g z t f b f' a e :=
  p.couple q k d fun _ hu j hj =>
    p.row_close q hu j ((h.and hu.fell).mono fun r => r.1 _ (part _ r.2) j hj)

theorem close (h : Fell (jetClose f f' e)) :
    Couple m s E g z t f b f' a e ∧ Couple.More f b f' e := by
  have r (u : HK) (hu : Moment u) (j : ℕ) (hj : j ≤ 2) :
      Grade j (track f b.1 b.2 u).1 1 e (f - f') :=
    p.row_close q hu j ((h.and (p.subtrip hu).there.band).mono fun r => r.1 _ r.2 j hj)
  exact ⟨p.couple q k d fun u hu j hj => r u hu j (by omega),
    fun u hu => r u hu 2 le_rfl⟩

end Perturb

end

/-! ## Higher derivatives in a halo

Adjoin the horizon as a frozen variable so that the flow equations are
autonomous even for horizon variations.
-/

section

variable [Zoom]

section

variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem comm_iter [ArcTheory] {F : A → B} {x : A} (h : HolAt F x) {n}
    (v : Fin n → A) (w : A) :
    difZ (fun y => iterZ n F y v) x w = iterZ n (fun y => difZ F y w) x v := by
  have k := h.iterZ_succAbove (Fin.snoc v w) (Fin.last n)
  rw [iterZ_succ'] at k
  simpa only [Fin.succAbove_last, Fin.snoc_last, Fin.snoc_castSucc] using k.symm

omit [Prices A] [Arcs A] [Cart A] in
theorem dif_right (F : A × K → B) (x : A) (t : K) :
    difZ (fun u => F (x, u)) t 1 = difZ F (x, t) (0, 1) := by
  rw [← difZ_line, ← difZ_line (f := F)]
  simp

end

def walk (f : Background K) (u : K) (b : Data) : Data :=
  (endpoint f (b.1, b.2 * u), b.2)

def jointWalk (f : Background K) (a : Data × K) := walk f a.2 a.1

def evolve (f : Background K) (a : Data) : Data :=
  (a.2 • ham f a.1, 0)

def striding (f : Background K) (a : Data) := vel f a.1

open Filter

variable {f : Background K} {b : Data} {h : ℝ} {w : Scale}

theorem walk_start (f : Background K) : walk f 0 = fun b => b := by
  funext b; simp [walk, endpoint]

theorem walk_iter {n} (u : K) (v : Fin n → Data) :
    iterZ n (walk f u) b v = iterZ n (jointWalk f) (b, u) (fun i => (v i, 0)) :=
  iterZ_change (P := fun a => (a, u)) (by intros; simp) (jointWalk f) b

variable [TravelAPI]

theorem safe_tick (p : Safe h w f b.1 b.2) :
    difZ (endpoint f) b (0, 1) = ham f (endpoint f b) :=
  (dif_right (endpoint f) b.1 b.2).symm.trans p.ode.2

theorem safe_near (p : Safe h w f b.1 b.2) :
    ∀ᶠ a in nhdsZ b, Safe h w f a.1 a.2 :=
  ⟨_, fun _ ha => (p.perturb.2 _ ha).1⟩

variable [ArcTheory]

theorem safe_dif (p : Safe h w f b.1 b.2) :
    HasDifZ (sail f b.1) b.2 1 (ham f (endpoint f b)) := by
  have k := p.ode.1.hasDifZ (0, 1)
  rw [safe_tick p (b := b)] at k
  exact k.congr_line (.of_forall fun _ => by simp [endpoint])

theorem walk_dif {u} (p : Safe h w f b.1 (b.2 * u)) :
    HasDifZ (fun t => walk f t b) u 1 (evolve f (walk f u b)) :=
  (dt_prefix (safe_dif (b := (b.1, b.2 * u)) p)).pair (.const _)

variable [GenericTheory]

omit [ArcTheory] in
theorem walk_smooth (p : Safe h w f b.1 b.2) :
    SmoothZ (jointWalk f) ((fun u => (b, u)) '' U) := by
  have k : SmoothZ (fun u => (b, u)) U := .pair (.const b) .id'
  refine ((smooth_path p).comp (f := fun a : Data × K => (a.1.1, a.1.2 * a.2))
    (.pair SmoothZ.id'.fst.fst (.mul SmoothZ.id'.fst.snd SmoothZ.id'.snd))
    ((KModel.compactZ_Icc ..).image k.liftsOn) ?_).pair SmoothZ.id'.fst.snd
  rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

theorem walk_hol (p : Safe h w f b.1 b.2) {u} (hu : u ∈ U) : HolAt (walk f u) b :=
  (hol_here (walk_smooth (b := b) p) (x := (b, u)) ⟨u, hu, rfl⟩).comp
    (f := fun x => (x, u)) (.pair .id (.const _))

theorem walk_smooth_iter [TransferTheory] [FilterTheory]
    (p : Safe h w f b.1 b.2) {n} (v : Fin n → Data) :
    SmoothZ (fun t => iterZ n (walk f t) b v) U := by
  simp only [walk_iter]
  exact (smooth_iter (walk_smooth (b := b) p) _).comp
    (.pair (.const b) .id') (KModel.compactZ_Icc ..) fun _ hu => ⟨_, hu, rfl⟩

theorem walk_dif_iter (p : Safe h w f b.1 b.2) {u} (hu : u ∈ U) {n}
    (v : Fin n → Data) :
    difZ (fun t => iterZ n (walk f t) b v) u 1 =
      iterZ n (evolve f ∘ walk f u) b v := by
  have k := hol_here (walk_smooth (b := b) p) (x := (b, u)) ⟨u, hu, rfl⟩
  simp only [walk_iter]
  rw [dif_right (fun a => iterZ n (jointWalk f) a _), comm_iter k]
  refine (iterZ_change (v := v) (w := fun i => (v i, 0))
    (P := fun a => (a, u)) (by intros; simp) _ b).symm.trans (iterZ_congr ?_ _ _)
  filter_upwards [safe_near (b := b) p] with a pa
  exact (dif_right (jointWalk f) a u).symm.trans (walk_dif (b := a) (pa.subtime hu)).difZ

end

variable [Overcast]

omit [Overcast] in
theorem nest_mulU [Zoom] {x y : K} (p : x ∈ U) (q : y ∈ U) : x * y ∈ U :=
  ⟨mul_nonneg p.1 q.1, (mul_le_of_le_one_left q.1 p.2).trans q.2⟩

theorem Moment.mul {x y : HK} (p : Moment x) (q : Moment y) : Moment (x * y) :=
  (p.fell.and q.fell).mono fun h => nest_mulU h.1 h.2

theorem prefix_end [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory]
    {A RA : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup RA] [∀ [Drop], Module ℝ RA]
    [∀ [Drop], Reps A RA] [∀ [Drop], RepsCart A RA]
    {y : [Drop] → K → A} {u a : HK} (p : Fell (SmoothZ y U))
    (z : size (y 0) ≲ᶜ a) (hu : Moment u)
    {L F : [Drop] → K → K} (l : Bill 1 L) (q : Bill a F)
    (h : ∀ t : HK, Moment t →
      u * size (difZ y (u * t) 1) ≲ᶜ L t * size (y (u * t)) + F t) :
    size (y u) ≲ᶜ a := by
  have m : Fell (SmoothZ (fun t => y (u * t)) U) :=
    (p.and hu.fell).mono fun e =>
      e.1.comp (.mul (.const u) .id') (KModel.compactZ_Icc ..) fun _ ht => nest_mulU e.2 ht
  suffices size (y (u * 1)) ≲ᶜ a by simpa only [mul_one]
  apply through_U (m.mono fun h => leg_of h) (by simpa only [mul_zero]) l q
  intro t ht
  have k := (p.and (hu.mul ht).fell).mono fun e =>
    (dt_prefix ((hol_here e.1 e.2).hasDifZ 1)).difZ.symm
  refine cost_eq ?_ k
  simp only [Cart.size_smul]
  cost [h t ht]

section

variable [GenericTheory] [ArcTheory]
variable {A B C : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
    [∀ [Drop], AddCommGroup C] [∀ [Drop], Module K C]
    [∀ [Drop], Prices C] [∀ [Drop], Arcs C] [∀ [Drop], Cart C]
    {r d : HK} {x : [Drop] → A} {n : ℕ} {f : [Drop] → A → B}

theorem Grade.pair (h : Grade n x d r f) {g : [Drop] → A → C} (k : Grade n x d r g) :
    Grade n x d r (fun y => (f y, g y)) := by
  refine ⟨(h.hol.and k.hol).mono (fun e => e.1.pair e.2), fun v hv => ?_⟩
  refine cost_eq ?_ ((h.hol.and k.hol).mono fun e => (e.1.iterZ_pair e.2 n v).symm)
  cost +size [h.test v hv, k.test v hv]

theorem Grade.fst {f : [Drop] → A → B × C} (h : Grade n x d r f) :
    Grade n x d r (fun y => (f y).1) := by
  refine ⟨h.hol.mono HolAt.fst, fun v hv => ?_⟩
  refine cost_eq ?_ (h.hol.mono fun e => (e.iterZ_fst n v).symm)
  cost +size [h.test v hv]

omit [ArcTheory] in
theorem grade_id (n : ℕ) (hn : 1 ≤ n) :
    Grade n x 1 1 (fun y => y) := by
  refine ⟨.of_forall .id, fun v hv => ?_⟩
  obtain _|(_|n) := n
  · omega
  · simpa only [iterZ_succ, iterZ_zero, difZ_id] using hv 0
  simp only [iterZ_succ', difZ_id, difZ_const, iterZ_const_zero, Cart.size_zero]
  cost []

/-- A chain-rule estimate with the top-order term fed back. -/
structure Feedback (n : ℕ) (x : [Drop] → A) (L r : HK) (F : [Drop] → B → C)
    (f : [Drop] → A → B) : Prop where
  hol : Fell (HolAt (F ∘ f) x)
  bound (v : [Drop] → Fin n → A) (hv : ∀ i, size (v i) ≲ᶜ 1) :
    size (iterZ n (F ∘ f) x v) ≲ᶜ |L| * size (iterZ n f x v) + |r|

namespace Feedback

variable {L : HK} {F : [Drop] → B → C}

omit [GenericTheory] [ArcTheory] in
theorem close (h : Feedback n x L r F f) (k : Grade n x 1 r f) (l : 1 ≲ᶜ L) :
    Grade n x 1 (L * r) (F ∘ f) :=
  ⟨h.hol, fun v hv => (h.bound v hv).trans (by cost [k.test v hv, l])⟩

theorem one (h : Fell (HolAt f x)) (k : Grade 1 (f x) 1 L F) :
    Feedback 1 x L r F f := by
  refine ⟨(h.and k.hol).mono (fun e => e.2.comp e.1), fun v _ => ?_⟩
  simp only [iterZ_one]
  refine cost_eq ?_ ((h.and k.hol).mono fun e => (e.2.difZ_comp e.1 (v 0)).symm)
  exact (k.first_scale _).trans (by cost +size [])

theorem two (h : Grade 1 x 1 1 f) (k : Grade 1 (f x) 1 L F)
    (j : Grade 2 (f x) 1 r F) :
    Feedback 2 x L r F f := by
  refine ⟨(h.hol.and k.hol).mono (fun e => e.2.comp e.1), fun v hv => ?_⟩
  refine cost_eq ?_ ((h.hol.and k.hol).mono fun e => (e.1.iterZ_two_comp e.2 v).symm)
  apply plus_cost
  · exact (j.test _ fun i => h.first (hv i)).trans (by cost +size [])
  · exact (k.first_scale _).trans (by cost +size [])

omit [GenericTheory] [ArcTheory] in
theorem pair_est {u v : [Drop] → A} (a : size u ≲ᶜ d) (b : size v ≲ᶜ d) :
    ∀ i : Fin 2, size (![u, v] i) ≲ᶜ d := by
  intro i
  fin_cases i
  · exact a
  · exact b

theorem three (h : Grade 1 x 1 1 f) (q : Grade 2 x 1 d f) (d1 : 1 ≲ᶜ d)
    (k : Grade 1 (f x) 1 L F)
    (s : Grade 2 (f x) 1 d F) (j : Grade 3 (f x) 1 r F)
    (dr : d^3 ≲ᶜ r) :
    Feedback 3 x L r F f := by
  refine ⟨(h.hol.and k.hol).mono (fun e => e.2.comp e.1), fun v hv => ?_⟩
  refine cost_eq ?_ ((h.hol.and k.hol).mono fun e => (e.1.iterZ_three_comp e.2 v).symm)
  refine plus_cost (CBound.trans (y := r) ?_ (by cost +size []))
    ((k.first_scale _).trans (by cost +size []))
  have p : Grade 2 (f x) d r F :=
    (s.dilate d (by cost [d1]) (by cost [])).mono (by cost [dr])
  refine plus_cost (plus_cost (plus_cost (j.test _ fun i => h.first (hv i)) ?_) ?_) ?_
  · exact p.test _ (pair_est (q.test _ (pair_est (hv _) (hv _))) ((h.first (hv _)).trans d1))
  · exact p.test _ (pair_est (q.test _ (pair_est (hv _) (hv _))) ((h.first (hv _)).trans d1))
  · exact p.test _ (pair_est ((h.first (hv _)).trans d1) (q.test _ (pair_est (hv _) (hv _))))

end Feedback

end

section

variable [GenericTheory] [ArcTheory]
variable {A B C : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
    [∀ [Drop], AddCommGroup C] [∀ [Drop], Module K C]
    [∀ [Drop], Prices C] [∀ [Drop], Arcs C] [∀ [Drop], Cart C]
    {r : HK} {w : Spot A} {p : [Drop] → A → B × C}

theorem Flex.fst (h : Flex w r p) : Flex w r (fun y => (p y).1) := h.delta.fst

theorem Flex.snd (h : Flex w r p) : Flex w r (fun y => (p y).2) := h.delta.snd

theorem Flex.tiny {f : [Drop] → A → B} (h : Flex w r f) (k : size (f w.x) ≲ᶜ r) :
    Tiny w r f := by
  simpa only [sub_add_cancel] using h.delta.add (.const k)

end

variable {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}
    {f : [Drop] → Background K} {b : [Drop] → Data}

/-!
## Feeding the variation equations

For each jet order 1–3:

* Coefficient estimates (`Wind`): through a tiny test jet, charging
  for possible largeness of the jet of the gradient.
* Variation RHS estimate (`Echo`): chain rule plus lower variation
  estimates; allows linear feedback of the top derivative with
  coefficient the integrable `overhead`.
* Variation estimate (`echo_grade`, `echo_record`): pay the feedback
  by Gronwall.
-/

structure Wind (n : ℕ) (f : [Drop] → Background K) (a : [Drop] → Data) (r : HK) : Prop where
  rate : Grade n a 1 r (evolve f)
  stride : Grade n a 1 r (striding f)

structure FlowAt (m s E : HK) (f : [Drop] → Background K) (a : [Drop] → Data) : Prop
    extends Port m s E f a.1.1 where
  moment : size a.1.2 ≲ᶜ 1
  time : a.2 ≲ᶜ 1

namespace FlowAt

variable [GenericTheory] [ArcTheory] [ElemTheory]
  {a : [Drop] → Data} (p : FlowAt m s E f a)
  {r L d : HK} {n : ℕ}
include p

theorem wind (hd : Fell (d ≠ 0)) (sm : d ≲ᶜ 1) (large : 1 ≲ᶜ L)
    (pay : d⁻¹^n * L ≲ᶜ r)
    (read : ∀ i ≤ n, Grade i a.1.1 d 1 f ∧ Grade i a.1.1 d L (gradG units f)) :
    Wind n f a r := by
  have k (ds) (len : ds.length ≤ n) (c : Cheap ⟨a, ds⟩ d) :
      Tiny ⟨a, ds⟩ L (evolve f) ∧ Tiny ⟨a, ds⟩ L (striding f) := by
    have x := c.flex.fst.fst
    have b := (c.flex.fst.snd.mono sm).tiny p.moment
    have t := (c.flex.snd.mono sm).tiny (by change size a.2 ≲ᶜ 1; cost +size [p.time])
    have m := (x.post hd fun i h => (read i (h.trans len)).1).like 1
    have g := x.post hd fun i h => (read i (h.trans len)).2
    have v : Tame ⟨a, ds⟩ (striding f) :=
      ((m.mi p.invertible p.invertible).mv (b.like 1)).neg.fstT
    unfold evolve
    simp only [ham_write]
    refine ⟨?_, v.mono large⟩
    unfold striding at v
    apply Tiny.pair _ .zero
    apply t.smulL
    apply (v.mono large).pair
    apply Tiny.pi
    intro i
    refine ((Tiny.constK (-1 / 2) (by cost [])).smulL ((g.apply i).bil v v)).congr
      (.of_forall fun y => ?_)
    simp only [gradG, push, Geod.bil, show units.x = 1 from rfl, one_smul, smul_eq_mul]
    ring
  exact ⟨((tiny_grade (fun _ h c => (k _ h c).1)).dilate d⁻¹ (by cost [hd]) (by cost [hd])).mono pay,
    ((tiny_grade (fun _ h c => (k _ h c).2)).dilate d⁻¹ (by cost [hd]) (by cost [hd])).mono pay⟩

theorem wind1 (h : 1 ≲ᶜ L) (k : Grade 2 a.1.1 1 L f) :
    Wind 1 f a L := by
  apply p.wind (d := 1) (by cost []) (by cost []) h (by cost [])
  intro i hi
  interval_cases i
  · exact ⟨p.full0, p.full1.grad.mono h⟩
  · exact ⟨p.full1, k.grad⟩

theorem scaled (h : 1 ≲ᶜ L) (i : ℕ) (hi : i ≤ 2) :
    Grade i a.1.1 (m^520) 1 f ∧ Grade i a.1.1 (m^520) L (gradG units f) := by
  have d : m^520 ≲ᶜ 1 := by cost [p.m0]
  have ne : Fell (m^520 ≠ 0) := by cost [p.m0]
  have c : m^520 ≲ᶜ m^520 * 1 := by cost []
  interval_cases i
  · exact ⟨p.full0.shrink d, (p.full1.grad.shrink d).mono h⟩
  · exact ⟨p.full1.shrink d, (p.crude2.grad.dilate _ ne c).mono (by cost [p.m0, h])⟩
  · exact ⟨(p.crude2.dilate _ ne c).mono (by cost [p.m0]),
      (p.full3.grad.dilate _ ne c).mono (by cost [p.m0, h])⟩

theorem wind2 : Wind 2 f a (1 / m^1040) :=
  p.wind (by cost [p.m0]) (by cost [p.m0]) (L := 1) (by cost [])
    (by cost [p.m0]) (p.scaled (by cost []))

theorem wind3 (h : 1 ≲ᶜ L) (k : Grade 4 a.1.1 1 L f) :
    Wind 3 f a (L / m^3120) := by
  have d : m^520 ≲ᶜ 1 := by cost [p.m0]
  have ne : Fell (m^520 ≠ 0) := by cost [p.m0]
  apply p.wind ne d h (by cost [p.m0])
  intro i hi
  rcases hi.eq_or_lt with rfl|sm
  · exact ⟨(p.full3.dilate _ ne (by cost [])).mono (by cost [p.m0]), k.grad.shrink d⟩
  · exact p.scaled h i (by omega)

end FlowAt

structure Echo (n : ℕ) (f : [Drop] → Background K) (b : [Drop] → Data)
    (u L r : HK) : Prop where
  ode : Feedback n b L r (evolve f) (walk f u)
  stride : Feedback n b L r (striding f) (walk f u)

namespace Perturb

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]
  (p : Perturb m s E g z t f b)
  {r u B : HK} {n : ℕ}
include p

local notation "O[" v "]" => overhead m s g z (t * v)

theorem hol_walk (hu : Moment u) : Fell (HolAt (walk f u) b) :=
  (p.safe.and hu.fell).mono fun e => walk_hol e.1.choose_spec e.2

theorem flow (hu : Moment u) : FlowAt m s E f (walk f u b) :=
  ⟨(p.subtrip hu).there, (p.subtrip hu).moment,
    by change b.2 ≲ᶜ 1; cost [p.horizon, p.time]⟩

theorem graded : Grade 2 (endpoint f b).1 1 (overhead m s g z t) f := by
  refine (p.shell_grade p.cf (r := 1e-5 * s) ?_ (by cost [p.endpoint_dx, p.s0])).2
  unfold room
  cost [p.s0]

theorem wind1 (hu : Moment u) : Wind 1 f (walk f u b) O[u] :=
  (p.flow hu).wind1 (by cost [(p.part hu).overhead_info]) (p.subtrip hu).graded

theorem echo_grade (hn : 1 ≤ n) (hr : 1 ≲ᶜ r)
    (h : ∀ u : HK, Moment u → Echo n f b u O[u] r)
    (hu : Moment u) :
    Grade n b 1 r (walk f u) := by
  refine ⟨p.hol_walk hu, fun v hv => ?_⟩
  have l : Bill 1 (fun w => O[u * w]) := by
    simp only [← mul_assoc]
    exact (p.part hu).overhead_bill
  have q : Bill r (fun _ => |r|) := (Bill.const (by cost [])).mono (by cost [])
  apply prefix_end (p.safe.mono fun e => walk_smooth_iter e.choose_spec v) _ hu l q
  · intro w hw
    have j := hu.mul hw
    have k := (p.safe.and j.fell).mono fun e =>
      (walk_dif_iter (b := b) e.1.choose_spec e.2 v).symm
    have c := cost_eq ((h _ j).ode.bound v hv) k
    cost +size [c, hu.info, (p.part j).overhead_info]
  · simp only [walk_start]
    exact ((grade_id n hn).test v hv).trans hr

theorem echo_record (hn : 1 ≤ n) (hr : 1 ≲ᶜ r)
    (h : ∀ u : HK, Moment u → Echo n f b u O[u] r) :
    Grade n b 1 (r / m^10) (record f) := by
  have k := p.echo_grade hn hr h evening
  have l := (p.part evening).overhead_info
  have j := (h _ evening).stride.close k (by cost [l])
  refine ((k.fst.mono (by cost [p.m0])).pair (j.mono (by cost [l, p.m0]))).congr ?_
  intro _ a
  simp [record, striding, walk]

theorem grade1 (hu : Moment u) : Grade 1 b 1 1 (walk f u) :=
  p.echo_grade le_rfl (by cost []) (fun _ hv =>
    ⟨.one (p.hol_walk hv) (p.wind1 hv).rate, .one (p.hol_walk hv) (p.wind1 hv).stride⟩) hu

theorem echo2 (u : HK) (hu : Moment u) : Echo 2 f b u O[u] (1 / m^1040) :=
  ⟨.two (p.grade1 hu) (p.wind1 hu).rate (p.flow hu).wind2.rate,
    .two (p.grade1 hu) (p.wind1 hu).stride (p.flow hu).wind2.stride⟩

theorem echo3 (k : 1 ≲ᶜ B) (hu : Moment u)
    (h : Grade 4 (walk f u b).1.1 1 B f) :
    Echo 3 f b u O[u] (B / m^3120) :=
  have d : 1 ≲ᶜ 1 / m^1040 := by cost [p.m0]
  have dr : (1 / m^1040)^3 ≲ᶜ B / m^3120 := by cost [k, p.m0]
  have g := p.echo_grade (by decide) d p.echo2 hu
  have y := (p.flow hu).wind2
  have z := (p.flow hu).wind3 k h
  ⟨.three (p.grade1 hu) g d (p.wind1 hu).rate y.rate z.rate dr,
    .three (p.grade1 hu) g d (p.wind1 hu).stride y.stride z.stride dr⟩

theorem halo {c : HK} (q : Plenty c) : Fell (Halo c m f b) := by
  rainmk
  · exact p.safe
  · exact p.holRecord
  · drip w
    cost +size [p.record_tangent w, q.info]
  · exact (p.echo_record (by decide) (by cost [p.m0]) p.echo2).show_bound
      (by cost [p.m0]) (by cost [p.m0])
  · drip B k h
    refine (p.echo_record (r := B / m^3120) (by decide) (by cost [p.m0, k]) ?_).show_bound
      (by cost [p.m0, k]) (by cost [p.m0, k])
    intro u hu
    apply p.echo3 (by cost [k]) hu
    apply Grade.from_unit (p.flow hu).hol
    rainof [hu.fell, h]
    intro _ hu h; exact h _ (part _ hu)

end Perturb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
