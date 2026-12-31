module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Repair.Loom

/-!
# Repairing pencils in the AdS iteration

Using the tools in `Loom`. The main result is at the end:
`Repair.established`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Repair

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

/-!
# Exact label chart, Eikonal and transport

For one leg and one tilt, we start from the archived pencil
and first get exact inverse charts `entry`, `readOut`
on the working aperture (`ticket₀`). Next we solve the
Eikonal to *change* the time labels to give exact null
hypersurfaces over the pulses, and solve for new angular
labels ruling them. Both PDE solves are perturbative in
the function spaces `Drape`, using the label chart.

For these steps, we use:

* `poised`, `solid`: preserved low-order controls;
* `ticket`: inverting small perturbations of the archive;
* `residual`: price of the defect from having
  exact null rulings in the initial label chart;
* `firstD`, `stripeD`: wall data;
* `eikonal`, `script`: solution.

-/

/-!
# Metric in the repair problem
-/

section

open ZoomCalc AxK Set
open Cal (Jac)
open scoped FastAdd FastOrder Matrix

variable [Zoom]

namespace Work

section

open Porch

omit [Zoom] in
lemma raw_width : σG/1000 ≤ ρ := by unfold ρ; eprice []

/-- Low derivatives at the repair rate, for small perturbations. -/
lemma modest [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {x : KV 4} {f : KV 4 → A} (h : Hol f (disc ρ x)) (w : ∀ y ∈ disc ρ x, Price 1 (f y))
    {n : ℕ} (k : n ≤ 1000) {v : Fin n → KV 4} (hv : Price 0 v) :
    High 0 (iterZ n f x v) := by
  have e := h.price_iterZ_disc w mem_disc_self n (q:=fun _ => 0) hv
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  exact e.high (by unfold ρ; eprice [show (n:ℝ) ≤ 1000 by exact_mod_cast k])

variable (s : Work) {x : KV 4}

lemma slack_mono {j l : ℕ} (e : j ≤ l) : s.b.slack^l ≤ s.b.slack^j :=
  pow_le_pow_of_le_one s.ticks.slack_pos.le (by karith [s.ticks.slack_le]) e

lemma forgive {u v : K} (w : |v| ≤ s.b.slack ^ 8) (d : High 0 (u-v)) :
    |u| ≤ s.b.slack ^ 6 := by
  have e : 0 < s.b.slack^6 := pow_pos s.ticks.slack_pos _
  have a : |u-v| ≤ s.b.slack^6/2 := by kgrow [d, e, s.slack]

  have b : |v| ≤ s.b.slack^7 := w.trans (s.slack_mono (by decide))
  nth_rw 1 [← sub_add_cancel u v]
  exact (abs_add_le ..).trans (by karith [a, b, e, s.ticks.slack_le*e])

lemma probe_price (hx : x ∈ s.D) (i) : Price 0 (probe x i) := by
  intro j
  rw [probe, Pi.single_apply]
  split
  · cases i == 0
    · exact (s.radius hx).price
    · exact .one
  · exact .zero

lemma gD : s.Drape 0 s.g :=
  .store s.cloth.stored (by unfold ρ; eprice [])

lemma seedD : s.Drape 0 s.seed.g :=
  let b := Drape.store s.good.ready.cloth raw_width
  ((Drape.const (show Price 0 (2:K)⁻¹ by kgrow [])).smul (b.add b.transpose)).mono
    (by rw [zero_add])

lemma gap_metric (x) : Price s.p (s.g x - s.seed.g x) :=
  (s.cloth.near x).mono s.near

lemma seed_solid (hx : x ∈ s.D) : Solid s.b.toTicks x (s.seed.g x) :=
  ⟨s.bank hx, by
    constructor
    · unfold Matrix.IsSymm Seed.g evenM
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    · exact fun i j => (s.likely.poised.ann x (s.wide hx) 0 (by decide) Fin.elim0 i j).trans
        (s.slack_mono (by decide))⟩

variable [ArcTheory] [SpoolTheory] [AxK.Theory] [ElemTheory]

lemma ann (hx : x ∈ s.D) : AnnBound (s.b.slack ^ 6) 2 (s.g - s.b.sch) x := by
  intro n l v i j
  apply s.forgive (s.likely.poised.ann x (s.wide hx) n l v i j)
  have u : HolAt (s.g - s.b.sch) x := (s.gD.hol hx).sub (s.bank hx).sch_hol
  have w : HolAt (s.seed.g - s.b.sch) x := (s.seedD.hol hx).sub (s.bank hx).sch_hol
  suffices k : High 0 (iterZ n (s.g - s.b.sch) x (probe x ∘ v) -
      iterZ n (s.seed.g - s.b.sch) x (probe x ∘ v)) from k.entry i j
  rw [← u.iterZ_sub w,
    show (fun y => (s.g - s.b.sch) y - (s.seed.g - s.b.sch) y) =
      (fun y => s.g y - s.seed.g y) from funext fun _ => sub_sub_sub_cancel_right ..]
  exact modest ((s.gD.sub s.seedD).disc hx)
    (fun y _ => (s.gap_metric y).mono (by eprice [s.heavy]))
    (l.trans (by decide)) (fun _ => s.probe_price hx _)

lemma poised : Poised s.b s.g s.ret (s.b.slack^6) :=
  ⟨fun _ hx => s.ann (s.targetD hx),
    fun _ hx i => (s.likely.poised.T _ (s.wide (s.targetD hx)) i).trans
      (s.slack_mono (by decide))⟩

lemma solid (hx : x ∈ s.D) : Solid s.b.toTicks x (s.g x) :=
  ⟨s.bank hx, s.cloth.symm _, fun i j =>
    (s.ann hx 0 (by decide) Fin.elim0 i j).trans (s.slack_mono (by decide))⟩

lemma invD : s.Drape 0 (fun x => (s.g x)⁻¹) :=
  ⟨s.gD.fng.invMatrix (fun _ hx => (s.solid hx).firm.det.low),
   fun ht hx => by rw [s.gD.per ht hx]⟩

lemma inv_gap (hx : x ∈ s.D) : Price s.p ((s.g x)⁻¹ - (s.seed.g x)⁻¹) := by
  have a := (s.solid hx).firm
  have b := (s.seed_solid hx).firm
  have h := (a.inv.matMul (s.gap_metric x).sub_symm).matMul b.inv
  rwa [zero_add, add_zero, mul_sub, sub_mul, mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a.det.ne_zero),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr b.det.ne_zero),
    mul_one, one_mul] at h

end

/-!
# Archive and small perturbations of it

An `entry` map labels events by (time label, χ times
angular label); it is made out of the approximate
pencil. Here we show it has an inverse `readOut`.
Moreover small perturbations of the archive are
invertible in the same sense.
-/

section

variable (s : Work) (i : Bool)

abbrev P := s.seed.pen.P
abbrev Q := s.seed.pen.Q
abbrev q := s.seed.pen.q

lemma tall_p : 1 ≤ s.p := by eprice [s.heavy]

lemma stamp : ρ < s.p := by eprice [s.heavy, width₁]

section
variable [ArcTheory]

lemma old_art {f : KV 4 → Bool → KV 4} (store : Stored 0 (σG/1000) s.b.spacePer f)
    (calm : Calm f) {L : KV 4 → KV 4}
    (e : ∀ x, f x i = L x - x)
    (rad : ∀ x, x ∈ s.b.Dom s.e → Price s.p (srad (L x) - srad x)) :
    s.Artisan L where
  off := ((Drape.store store raw_width).apply i).congr fun x _ => e x
  maps _ hx := s.radial hx ((rad _ (s.dom hx)).high (by eprice [s.heavy]))
  mild _ hv := ((Porch.Link.offset store calm i e).turn _ hv).price trivial

lemma post : s.Artisan (s.P i) :=
  s.old_art i s.good.ready.send s.good.low.send (fun x => (add_sub_cancel_left x _).symm)
    (s.score.p_rad i)

lemma check : s.Artisan (s.Q i) :=
  s.old_art i s.good.ready.recv s.good.low.recv (fun x => (add_sub_cancel_left x _).symm)
    (s.score.q_rad i)

end

structure Ticket (i : Bool) (p : ℝ) (R S : KV 4 → KV 4) : Prop where
  check : s.Artisan R
  post : s.Artisan S
  receiver : s.Drape p (fun x => R x - s.Q i x)
  sender : s.Drape p (fun x => S x - s.P i x)
  radial {x} : x ∈ s.D → srad (R x) = srad x
  send {x} : x ∈ s.D → R (S x) = x
  recv {x} : x ∈ s.D → S (R x) = x

lemma Ticket.radius {s : Work} {i p R S} (h : s.Ticket i p R S) {x} (hx : x ∈ s.D) :
    srad (S x) = srad x := by
  rw [← h.radial (h.post.maps hx), h.send hx]

lemma ticket [ArcTheory] [SpoolTheory] {d R} (w : 1 ≤ d) (v : d ≤ s.p)
    (δ : s.Drape d (fun x => R x - s.Q i x))
    (rad : ∀ {x}, x ∈ s.D → srad (R x) = srad x) :
    ∃ S, s.Ticket i d R S := by
  have t : ρ < d := by eprice [width₁, w]
  have r := (s.check i).perturb δ t
  have g := s.post i
  obtain ⟨S, p, l, b, a⟩ := r.recover g w
    (fun hx => (δ.price (g.maps hx)).sub_trans ((s.score.qp i _ (s.dom hx)).mono v))
    (fun hx => (g.lip ((s.check i).maps hx) t (δ.price hx)).sub_trans
      ((s.score.pq i _ (s.dom hx)).mono v))
  exact ⟨S, r, p, δ, l, rad, b, a⟩

variable {x : KV 4}

lemma polar_ktx {r t : K} {u : KV 3} (h : 0 < r) (w : u ⬝ᵥ u = 1) :
    srad (ktx t (r • u)) = r ∧ sdir (ktx t (r • u)) = u := by
  have a : srad (ktx t (r • u)) = r := by
    rw [srad, ksp_ktx, smul_dotProduct, dotProduct_smul, w, smul_eq_mul, smul_eq_mul, mul_one,
      ← sq, K.sqrt_sq h.le]
  exact ⟨a, by rw [sdir, a, ksp_ktx, inv_smul_smul₀ h.ne']⟩

lemma polar_delta (h : 0 < srad x) (t r : K) (v : KV 3) :
    ktx t (r • v) - x = ktx (t-x 0) (r • v - srad x • sdir x) := by
  rw [ktx_sub, sdir, smul_inv_smul₀ h.ne', ktx_ksp]

lemma dr_unit [AxK.Theory] (h : 0 < srad x) : sdir x ⬝ᵥ sdir x = 1 := by
  have a := dr_dot_self h
  rw [dr, ktx_dotProduct, mul_zero, zero_add] at a
  exact a

def entry (x : KV 4) := ktx (s.q i x) (srad x • sdir (s.Q i x))

def readOut := Classical.epsilon (s.Ticket i s.p (s.entry i))

lemma entry_t (x) : s.entry i x 0 = s.q i x := ktx_zero ..

variable [ArcTheory] [AxK.Theory]

lemma entry_polar (hx : x ∈ s.D) :
    srad (s.entry i x) = srad x ∧ sdir (s.entry i x) = sdir (s.Q i x) :=
  polar_ktx (s.bank hx).rad (dr_unit (s.bank ((s.check i).maps hx)).rad)

lemma entry_dr (hx : x ∈ s.D) : dr (s.entry i x) = dr (s.Q i x) :=
  congrArg (ktx 0) (s.entry_polar i hx).2

variable [SpoolTheory]

lemma ticket₀ : s.Ticket i s.p (s.entry i) (s.readOut i) := by
  have c := s.check i
  have u := s.dirD.pull c
  have d := (s.radiusD.sub (s.radiusD.pull c)).reprice (q:=s.p)
    (fun hx => (s.score.q_rad i _ (s.dom hx)).sub_symm)
  refine Classical.epsilon_spec (s.ticket i s.tall_p le_rfl ?_
    (fun hx => (s.entry_polar i hx).1))
  refine (Drape.zero.ktx ((d.smul u).mono (by rw [add_zero]))).congr fun x hx => ?_
  dsimp only
  rw [entry, polar_delta (s.bank (c.maps hx)).rad,
    show s.q i x - s.Q i x 0 = 0 from sub_self _, sub_smul]

end

/-!
# Coefficients in the label chart

We transfer the inverse metric by `entry`, using `readOut` as
its inverse. Key facts on pulse windows are that the field
represented by d(time label) is almost radial and has
nonvanishing speed. We get a cutoff reciprocal of this speed
and use it to treat the Eikonal as a small perturbation
of radial transport.
-/

section

open Porch

variable (s : Work) (i : Bool)

abbrev J := Jac (s.entry i)
abbrev dq := s.seed.pen.dq
abbrev ray := s.seed.pen.ray s.seed.g
abbrev speed := s.seed.pen.speed s.seed.g

def co (ξ : KV 4) :=
  let x := s.readOut i ξ
  s.J i x * (s.g x)⁻¹ * (s.J i x)ᵀ

def a (ξ : KV 4) :=
  s.speed i (s.readOut i ξ)

/-- Decompose the raised vector `co dt` in label coordinates
as `a • dr + rest`. The precise definition of `a`
is immaterial (here we use radial speed in the old metric);
what matters is `rest` is small on pulse windows, and `a`
is bounded away from zero there. -/
def rest (ξ : KV 4) :=
  s.co i ξ *ᵥ dt - s.a i ξ • dr ξ

def denom (ξ : KV 4) := s.a i ξ * s.a i ξ + (1 - s.gate ξ)

/-- Inverse speed on smaller pulse windows. -/
def cut (ξ : KV 4) := s.gate ξ * s.a i ξ * (s.denom i ξ)⁻¹

def shift (ξ : KV 4) := s.cut i ξ • s.rest i ξ

variable {x ξ : KV 4}

lemma sym (ξ) : (s.co i ξ).IsSymm := by
  unfold Matrix.IsSymm co
  dsimp only
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (s.cloth.symm _).inv.eq, Matrix.mul_assoc]

lemma seed_spark (hx : x ∈ s.D) (hc : s.b.Close s.e (s.q i x)) :
    Spark s.b.toTicks x (s.seed.g x) i (s.dq i x) :=

  ⟨s.seed_solid hx, fun j =>
    (s.likely.fair.dq i x (s.wide hx) (s.close_wide hc) j).trans
      (s.slack_mono (by decide))⟩

variable [SpoolTheory] [ArcTheory]

lemma Artisan.jac {s : Work} {f} (h : s.Artisan f) :
    s.Drape 0 (Jac f) := by
  have d (j) : s.Drape 0 (fun x => difZ f x (E j)) := by
    have a := h.off.col j
    have w : Price (0-ρ) (E j) := (price_E j).mono (by eprice [width₀])
    have b : s.Drape (0-ρ) (fun x => difZ f x (E j)) :=
      (a.add (.const w)).congr (fun x hx => by
        dsimp only [E]
        rw [(h.hol hx).difZ_sub .id, difZ_id, sub_add_cancel])
    exact b.reprice fun hx => h.mild hx (price_E j)
  exact .matrix fun k j => ((d j).apply k).congr fun _ hx =>
    (jac_entry (h.hol hx) _ _).symm

variable [AxK.Theory]

lemma time (hξ : ξ ∈ s.D) : s.q i (s.readOut i ξ) = ξ 0 := by
  rw [← s.entry_t, (s.ticket₀ i).send hξ]

lemma co_here (hx : x ∈ s.D) :
    s.co i (s.entry i x) = s.J i x * (s.g x)⁻¹ * (s.J i x)ᵀ := by
  rw [co, (s.ticket₀ i).recv hx]

omit [SpoolTheory] [ArcTheory] in
lemma Jdt (x) : (s.J i x)ᵀ *ᵥ dt = s.dq i x := by
  rw [dt_eq, Matrix.mulVec_single_one]
  rfl

lemma JD : s.Drape 0 (s.J i) :=
  (s.ticket₀ i).check.jac

lemma dqD : s.Drape 0 (s.dq i) :=
  (((s.JD i).transpose.mulVec (.const price_dt)).mono (by rw [zero_add])).congr
    fun _ _ => s.Jdt i _

omit [SpoolTheory] in
lemma invSeedD : s.Drape 0 (fun x => (s.seed.g x)⁻¹) :=
  ⟨s.seedD.fng.invMatrix (fun _ hx => (s.seed_solid hx).firm.det.low),
   fun ht hx => by rw [s.seedD.per ht hx]⟩

lemma rayD : s.Drape 0 (s.ray i) :=
  (s.invSeedD.mulVec (s.dqD i)).mono (by rw [zero_add])

lemma aD : s.Drape 0 (s.a i) :=
  ((s.drD.dot (s.rayD i)).pull (s.ticket₀ i).post).mono (by rw [zero_add])

lemma a_low (hξ : ξ ∈ s.D) (hc : s.b.Close s.e (ξ 0)) : ExactPrice 0 (s.a i ξ) :=
  (s.seed_spark i ((s.ticket₀ i).post.maps hξ) (by rwa [s.time i hξ])).sharp

variable [ElemTheory]

lemma coD : s.Drape 0 (s.co i) :=
  let j := s.JD i
  ((((j.matMul s.invD).matMul j.transpose).pull (s.ticket₀ i).post)).mono (by eprice [])

lemma restD : s.Drape 0 (s.rest i) :=
  (((s.coD i).mulVec (.const price_dt)).sub ((s.aD i).smul s.drD)).mono (by eprice [])

lemma residual (hx : x ∈ s.D) (hc : s.b.Close s.e (s.q i x)) :
    Price (s.p-ρ) (s.rest i (s.entry i x)) := by
  have j := s.ticket₀ i
  have old : Price s.p
      (difZ (s.Q i) x (s.ray i x) - s.speed i x • dr (s.Q i x)) :=
    s.score.null i x (s.dom hx) hc
  have w := (j.receiver.diff (s.rayD i)).price hx
  rw [(j.check.hol hx).difZ_sub ((s.check i).hol hx),
      ← jac_mv (j.check.hol hx), add_zero] at w
  have t : s.p-ρ ≤ s.p := by eprice [width₀]
  have r : Price s.p ((s.g x)⁻¹ *ᵥ s.dq i x - s.ray i x) := by
    have r := (s.inv_gap hx).mulVec ((s.dqD i).price hx)
    rwa [add_zero, Matrix.sub_mulVec] at r
  have k := ((s.JD i).price hx).mulVec r
  rw [zero_add, Matrix.mulVec_sub] at k
  rw [rest, s.co_here i hx, a, j.recv hx, s.entry_dr i hx,
      ← Matrix.mulVec_mulVec, s.Jdt, ← Matrix.mulVec_mulVec]
  exact (k.mono t).sub_trans (w.sub_trans (old.mono t))

omit [ElemTheory] in
lemma denom_low (hξ : ξ ∈ s.D) : Low 0 (s.denom i ξ) := by
  unfold denom
  by_cases hc : s.b.Close s.e (ξ 0)
  · have l : 0 ≤ 1-s.gate ξ := sub_nonneg.mpr (s.gate_bounds ξ).2
    kgrow [s.a_low i hξ hc, l, mul_self_nonneg (s.a i ξ)]
  · rw [s.gate_zero hc]
    kgrow [mul_self_nonneg (s.a i ξ)]

lemma cutD : s.Drape 0 (s.cut i) :=
  let a := s.aD i
  have d : s.Drape 0 (s.denom i) :=
    ((a.mul a).mono (by rw [zero_add])).add ((Drape.const .one).sub s.gateD)
  ((s.gateD.mul a).mul (d.inv (s.denom_low i))).mono (by eprice [])

omit [ElemTheory] in
lemma cut_one (hξ : ξ ∈ s.D) (hc : s.b.Close s.mid (ξ 0)) :
    s.a i ξ * s.cut i ξ = 1 := by
  have ne := (s.denom_low i hξ).ne_zero
  rw [cut, s.gate_one hc, one_mul, ← mul_assoc,
    show _ * s.a i ξ = s.denom i ξ by rw [denom, s.gate_one hc, sub_self, add_zero]]
  exact mul_inv_cancel₀ ne

lemma shiftD : s.Drape (s.p-ρ) (s.shift i) := by
  refine ((s.cutD i).smul (s.restD i)).reprice fun {ξ} hξ => ?_
  by_cases hc : s.b.Close s.e (ξ 0)
  · have r := s.residual i ((s.ticket₀ i).post.maps hξ) (by rwa [s.time i hξ])
    rw [(s.ticket₀ i).send hξ] at r
    exact (((s.cutD i).price hξ).smul r).mono (by rw [zero_add])
  · rw [cut, s.gate_zero hc, zero_mul, zero_mul, zero_smul]; exact .zero

end

/-!
# Initial data on the wall

In label coordinates, the change in wall time label is the
tilt applied to the angular label, up to the archive price.
The change in angular label is entirely at archive price.
-/

section

variable (s : Work) (i : Bool) (t : Tilt)

def v := if t = Tilt.flat then s.p-0.25 else 2

lemma v_min : 2 ≤ s.v t := by
  unfold v; split
  · eprice [s.heavy]
  · exact le_rfl

lemma v_max : s.v t ≤ s.p-0.25 := by
  unfold v; split
  · exact le_rfl
  · eprice [s.heavy]

lemma v_flat : s.v .flat = s.p-0.25 := ite_eq_left rfl

lemma ell : Price 0 t.ell := by
  intro j
  unfold Tilt.ell
  cases t j with
  | none => exact .zero
  | some i => cases i; exact Price.one.neg; exact .one

lemma amount {u} {y z : KV 3} (h : Price u (y-z)) :
    Price (2+u) (t.amount y - t.amount z) := by
  rw [Tilt.amount, Tilt.amount, ← mul_sub, ← dotProduct_sub]
  exact ((Price.mon 2).mul ((ell t).dotZ h)).mono (by rw [zero_add])

lemma flat (y : KV 3) : Tilt.flat.amount y = 0 := by
  rw [Tilt.amount, show Tilt.flat.ell = (0:KV 3) from rfl, zero_dotProduct, mul_zero]

lemma amountD {y} (h : s.Drape 0 y) : s.Drape (s.v t) (fun ξ => t.amount (y ξ)) := by
  unfold v
  split
  · subst t
    exact Drape.zero.congr fun _ _ => (flat _).symm
  · exact ((Drape.const (.mon 2)).mul ((Drape.const (ell t)).dot h)).mono (by eprice [])

/-- Wall time discrepancy, without tilt. -/
def delay (ξ : KV 4) := s.b.qWall (s.readOut i ξ) - ξ 0

def mark (ξ : KV 4) := s.b.yWall (s.readOut i ξ)

def first (ξ : KV 4) := s.delay i ξ + t.amount (s.mark i ξ)

def stripe (ξ : KV 4) := s.mark i ξ - sdir ξ

lemma wall_time (ξ) :
    ξ 0 + s.first i t ξ = (s.b.leaning t).qWall (s.readOut i ξ) := by
  unfold first mark delay Booth.qWall Booth.leaning
  dsimp only
  karith

variable [ArcTheory] [AxK.Theory] [SpoolTheory]

lemma delayD : s.Drape 0 (s.delay i) :=
  let p := (s.ticket₀ i).post
  ((p.off.apply 0).add ((Drape.store s.good.ready.wall raw_width).pull p)).congr
    fun ξ _ => by dsimp only [delay, Booth.qWall, Pi.sub_apply]; karith

lemma seam {ξ} (w : srad ξ = K.pi/2) :
    Price s.p (s.delay i ξ) ∧ Price s.p (s.stripe i ξ) := by
  have h := s.targetD (s.wall w)
  let x := s.readOut i ξ
  have k := s.ticket₀ i
  have hx : x ∈ s.D := k.post.maps h
  have u := (k.receiver.price hx).sub_trans
    (s.score.wall i x ((k.radius h).trans w))
  change Price s.p (s.entry i x - _) at u
  rw [show s.entry i x = ξ from k.send h, show srad x = _ from k.radius h] at u

  refine ⟨u.sub_symm 0, ?_⟩
  have g := ((s.radius h).low.inv.smul u.sub_symm.ksp)
  rw [ksp_sub, ksp_ktx, smul_sub, inv_smul_smul₀ (s.radius h).ne_zero] at g
  exact g.mono (by eprice [])

lemma lead_gap {ξ} (hξ : ξ ∈ s.D) :
    Price s.p (s.first i t (atWall ξ) - t.amount (sdir ξ)) := by
  obtain ⟨a, b⟩ := s.seam i (s.shore_rad hξ)
  rw [first, add_sub_assoc, ← s.dir_wall hξ]
  exact a.add ((amount t b).mono (by eprice []))

variable [ElemTheory]

lemma markD : s.Drape 0 (s.mark i) :=
  s.yWallD.pull (s.ticket₀ i).post

lemma firstD : s.Drape (s.v t) (fun ξ => s.first i t (atWall ξ)) :=
  have a : s.Drape s.p (fun ξ => s.delay i (atWall ξ)) :=
    ((s.delayD i).pull s.wall_art).reprice fun hx => (s.seam i (s.shore_rad hx)).1
  (a.mono (by eprice [s.v_max t])).add ((s.amountD t (s.markD i)).pull s.wall_art)

lemma stripeD : s.Drape s.p (fun ξ => s.stripe i (atWall ξ)) :=
  (((s.markD i).sub s.dirD).pull s.wall_art).reprice fun hx =>
    (s.seam i (s.shore_rad hx)).2

end

/-!
# Solving the Eikonal and transport equations for the pencil

Work in label coordinates `ξ`, where the archived chart is
straightened. The exact new time label is `ξ 0 + h`. To
find h, we need dt + dh null in the cometric of these
coordinates. Using that `co dt = a dr + rest`, this
becomes (W is `wind`, N is `source`)

* W = a⁻¹ rest + a⁻¹ co dh
* 2 N = a⁻¹ dt · rest + dh · (a⁻¹ rest + W)
* ∂(-dr) h = N.

We use a cutoff version of a⁻¹ in the first two formulas,
unchanged on relevant pulse windows, and solve on the
whole working aperture.

The new angular label Y is transported by dr + W.
-/

section

open Porch

section
variable {ξ : KV 4}

def grad (h : KV 4 → K) (ξ : KV 4) : KV 4 :=
  fun j => difZ h ξ (E j)

lemma grad_dot [ArcTheory] {h} (d : HolAt h ξ) (v) :
    grad h ξ ⬝ᵥ v = difZ h ξ v := by
  rw [rebuild_d d v, dotProduct_comm]; rfl

variable (s : Work) (i : Bool) (t : Tilt)

abbrev clocked (h : KV 4 → K) (ξ : KV 4) := ξ 0 + h ξ

def wind (h : KV 4 → K) (ξ : KV 4) :=
  s.shift i ξ + s.cut i ξ • (s.co i ξ *ᵥ grad h ξ)

def source (h : KV 4 → K) (ξ : KV 4) :=
  (1/2:K)*(dt ⬝ᵥ s.shift i ξ + grad h ξ ⬝ᵥ (s.shift i ξ + s.wind i h ξ))

def uplift (h : KV 4 → K) (ξ : KV 4) :=
  s.co i ξ *ᵥ (dt + grad h ξ)

structure Eikonal (t : Tilt) (h : KV 4 → K) : Prop where
  drape : s.Drape (s.v t) h
  accuracy {ξ : KV 4} : ξ ∈ s.D → Price 3.8 (h ξ - t.amount (sdir ξ))
  start {ξ : KV 4} : srad ξ = K.pi/2 → h ξ = s.first i t ξ
  eqn {ξ : KV 4} : ξ ∈ s.D → difZ h ξ (-dr ξ) = s.source i h ξ

variable [ArcTheory] [SpoolTheory]

lemma Drape.grad {s : Work} {p h} (d : s.Drape p h) : s.Drape (p-ρ) (grad h) :=
  .pi d.col

variable [AxK.Theory] [ElemTheory]

variable {h k : KV 4 → K}

lemma shift_v : s.Drape (s.v t-ρ) (s.shift i) :=
  (s.shiftD i).mono (by eprice [s.v_max t])

lemma windD (d : s.Drape (s.v t) h) : s.Drape (s.v t-ρ) (s.wind i h) :=
  (s.shift_v i t).add (((s.cutD i).smul ((s.coD i).mulVec d.grad)).mono (by eprice []))

lemma sourceD (d : s.Drape (s.v t) h) :
    s.Drape (max (s.v t) 3.8) (s.source i h) := by
  let c := Drape.const (s:=s) (show Price 0 (1/2:K) by kgrow [])
  have a := (Drape.const price_dt).dot (s.shiftD i)
  have b := d.grad.dot ((s.shift_v i t).add (s.windD i t d))
  have r : max (s.v t) 3.8 ≤ 0+(s.p-ρ) :=
    max_le (by eprice [s.v_max t, width₁]) (by eprice [s.heavy, width₁])
  exact (c.mul ((a.mono r).add (b.mono (max_le
    (by eprice [s.v_min t, width₁]) (by eprice [s.v_min t, width₁]))))).mono (by rw [zero_add])

lemma source_gain (u : s.Drape (s.v t) h) (v : s.Drape (s.v t) k)
    {p} (δ : s.Drape p (fun ξ => h ξ - k ξ)) :
    s.Drape (p+1/2) (fun ξ => s.source i h ξ - s.source i k ξ) := by
  have g : s.Drape (p-ρ) (fun ξ => grad h ξ - grad k ξ) :=
    δ.grad.congr fun _ hx => funext fun _ => (u.hol hx).difZ_sub (v.hol hx) _
  have w : s.Drape (p-ρ) (fun ξ => s.wind i h ξ - s.wind i k ξ) :=
    (((s.cutD i).smul ((s.coD i).mulVec g)).mono (by eprice [])).congr fun _ _ => by
      dsimp only [wind]
      rw [add_sub_add_left_eq_sub, Matrix.mulVec_sub, smul_sub]
  let a := g.dot ((s.shift_v i t).add (s.windD i t u))
  let b := v.grad.dot w
  let c := Drape.const (s:=s) (show Price 0 (1/2:K) by kgrow [])
  refine ((c.mul (a.add (b.mono (by eprice [])))).mono
    (by eprice [s.v_min t, width₁])).congr fun _ _ => ?_
  dsimp only [source]
  rw [← mul_sub, add_sub_add_left_eq_sub, sub_dotProduct, dotProduct_sub]
  simp only [dotProduct_add]
  karith

lemma eikonal [GenericTheory] [IntegrationTheory] : ∃ h, s.Eikonal i t h :=
  let ⟨h, d, δ, w, e⟩ := s.radial_solve (le_max_left ..) (s.first i t) (s.source i)
    (s.firstD i t) (s.sourceD i t) (s.source_gain i t)
  ⟨h, d, fun hx => ((δ.price hx).mono (le_max_right ..)).sub_trans
    ((s.lead_gap i t hx).mono (by eprice [s.heavy])), fun g => w _ g,
    fun hx => (e _ hx).difZ⟩

omit [ElemTheory] in
lemma scale_shift (hx : ξ ∈ s.D) (hc : s.b.Close s.mid (ξ 0)) :
    s.a i ξ • s.shift i ξ = s.rest i ξ := by
  rw [shift, smul_smul, s.cut_one i hx hc, one_smul]

omit [ElemTheory] in
lemma scale_wind (hx : ξ ∈ s.D) (hc : s.b.Close s.mid (ξ 0)) :
    s.a i ξ • s.wind i h ξ = s.rest i ξ + s.co i ξ *ᵥ grad h ξ := by
  rw [wind, smul_add, s.scale_shift i hx hc, smul_smul, s.cut_one i hx hc, one_smul]

omit [ElemTheory] in
lemma uplift_eq (hx : ξ ∈ s.D) (hc : s.b.Close s.mid (ξ 0)) :
    s.uplift i h ξ = s.a i ξ • (dr ξ + s.wind i h ξ) := by
  rw [smul_add, s.scale_wind i hx hc, rest, ← add_assoc, add_sub_cancel, uplift, Matrix.mulVec_add]

variable {s i t}

omit [ElemTheory] in
lemma Eikonal.null (d : s.Eikonal i t h) (hx : ξ ∈ s.D) (hc : s.b.Close s.mid (ξ 0)) :
    (dt + grad h ξ) ⬝ᵥ s.uplift i h ξ = 0 := by
  have r : dt ⬝ᵥ dr ξ = 0 := by
    rw [dt_eq, single_dotProduct, one_mul]; rfl
  have e := d.eqn hx
  rw [← grad_dot (d.drape.hol hx), dotProduct_neg, source, dotProduct_add] at e
  have a := congrArg (dotProduct dt) (s.scale_shift i hx hc)
  have b := congrArg (dotProduct (grad h ξ)) (s.scale_shift i hx hc)
  have w := congrArg (dotProduct (grad h ξ)) (s.scale_wind (h:=h) i hx hc)
  rw [dotProduct_add] at w
  rw [dotProduct_smul, rest, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul] at a b w
  rw [r, mul_zero] at a
  rw [uplift, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      sym_pair (s.sym i ξ) dt (grad h ξ)]
  karith [e*s.a i ξ, a, b, w]

end

/-! ## Transport -/

variable [ArcTheory] [SpoolTheory] [IntegrationTheory] [GenericTheory]
  {s : Work} {ξ : KV 4}

lemma transported_zero {w : KV 4 → KV 4} (hw : s.Drape 1.5 w)
    {f : KV 4 → K} (d : s.Drape 0 f)
    (e : ∀ {ξ}, ξ ∈ s.D → HasDifZ f ξ (dr ξ + w ξ) 0)
    (a : ∀ {ξ}, srad ξ = K.pi/2 → f ξ = 0)
    (hx : ξ ∈ s.D) : f ξ = 0 := by
  have b (n : ℕ) : s.Drape n f := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact d
    | succ n ih =>
      have k := ih.diff hw
      refine (k.rake.mono (by rw [Nat.cast_succ]; eprice [width₁])).congr fun y hy => ?_
      have step {z} (hz : z ∈ s.D) : HasDifZ f z (-dr z) (difZ f z (w z)) := by
        have h := d.hol hz
        have m := (e hz).difZ
        rw [h.difZ_dir_add] at m
        have u := h.hasDifZ (-dr z)
        rw [h.difZ_dir_neg, (eq_neg_of_add_eq_zero_left m), neg_neg] at u
        exact u
      rw [s.belt.draw_of_eq s.anchor hy d.fng.lift k.fng.lift (fun _ => step),
          a (s.shore_rad hy), sub_zero]
  exact zero_of_price fun p =>
    let ⟨n, w⟩ := exists_nat_gt p
    ((b n).price hx).mono w.le

/-- Solution for one leg, one tilt. -/
structure Script (s : Work) (i : Bool) (t : Tilt) where
  h : KV 4 → K
  Y : KV 4 → KV 3
  eik : s.Eikonal i t h
  delta : s.Drape (s.v t - 0.1) (fun ξ => Y ξ - sdir ξ)
  unit {ξ : KV 4} : ξ ∈ s.D → Y ξ ⬝ᵥ Y ξ = 1
  mark {ξ : KV 4} : srad ξ = K.pi/2 → Y ξ = s.mark i ξ
  advect {ξ : KV 4} : ξ ∈ s.D → s.b.Close s.mid (ξ 0) →
    HasDifZ Y ξ (s.uplift i h ξ) 0

variable [AxK.Theory] [ElemTheory]

lemma script (s : Work) (i : Bool) (t : Tilt) : Nonempty (s.Script i t) := by
  obtain ⟨h, eik⟩ := s.eikonal i t
  have w := s.windD i t eik.drape
  have lo : 0 ≤ s.v t - 0.1 := by eprice [s.v_min t]
  obtain ⟨Y, d, gap, seam, eqn⟩ := s.radial_solve lo (s.mark i)
    (fun Y ξ => difZ Y ξ (s.wind i h ξ))
    ((s.markD i).pull s.wall_art)
    (fun k => (k.diff w).mono (by eprice [width₁]))
    (fun {_ _} a b {_} c =>
      ((c.diff w).mono (by eprice [width₁, s.v_min t])).congr
        (fun _ hx => (a.hol hx).difZ_sub (b.hol hx) _))

  have carry {ξ} (hξ : ξ ∈ s.D) : HasDifZ Y ξ (dr ξ + s.wind i h ξ) 0 := by

    have j := d.hol hξ
    have r := j.hasDifZ (dr ξ + s.wind i h ξ)
    rw [j.difZ_dir_add, ← (eqn _ hξ).difZ, j.difZ_dir_neg, add_neg_cancel] at r
    exact r

  refine ⟨h, Y, eik, ?_, ?_, fun e => seam _ e, ?_⟩
  · have a := (s.stripeD i).mono (show s.v t-0.1 ≤ _ by eprice [s.v_max t])
    refine (gap.add a).congr fun ξ hξ => ?_
    dsimp only [stripe]
    rw [sub_add_sub_cancel, s.dir_wall hξ]
  · intro ξ hξ
    apply sub_eq_zero.mp
    refine transported_zero (w.mono (by eprice [s.v_min t, width₁]))
      (((d.dot d).mono (by rw [zero_add])).sub (Drape.const .one)) ?_ ?_ hξ
    · intro y hy
      have r := ((carry hy).dotZ (carry hy)).sub (.const 1)
      rw [zero_dotProduct, dotProduct_zero, zero_add, sub_zero] at r
      exact r
    · intro y e
      rw [seam y e, mark, Ticks.yWall]
      have m := (s.ticket₀ i).post.maps (s.targetD (s.wall e))
      exact sub_eq_zero.mpr (dr_unit (by rw [srad_rot]; exact (s.bank m).rad))
  · intro ξ hξ c
    rw [s.uplift_eq i hξ c]
    have j := d.hol hξ
    have r := j.hasDifZ (s.a i ξ • (dr ξ + s.wind i h ξ))
    rw [j.difZ_dir_smul, (carry hξ).difZ, smul_zero] at r
    exact r

end
end Work
end

/-!
# Repairing the pencils

Completes the stage-wise construction of a fleet given
the appropriate low bounds. See `Repair.established`.

* `manifest`: from the new labels, exact chart pair
  satisfying the new pencil conditions, with precise
  price controls.
* `Coat.pen`: stored pencil.
* `hear`: speaker-band condition for optical control.
-/

/-!
# Changing labels

Use `Script` to set up the new receiving maps;
verify that null propagation holds in the window,
and record a precise first variation of the time label.
-/

open ZoomCalc AxK Set
open Cal (Jac)
open scoped FastAdd FastOrder Matrix

variable [Zoom]

namespace Work

section

open Porch

def mile (s : Work) (t : Tilt) := s.v t - 0.1

lemma reach (s : Work) (t : Tilt) : 1.9 ≤ s.mile t := by
  unfold mile; eprice [s.v_min t]

structure Manifest (s : Work) (i : Bool) (t : Tilt) where
  R : KV 4 → KV 4
  S : KV 4 → KV 4
  ticket : s.Ticket i (s.mile t) R S
  wall {x : KV 4} : srad x = K.pi/2 →
    R x = ktx ((s.b.leaning t).qWall x) (srad x • s.b.yWall x)
  null {x : KV 4} : x ∈ s.D → s.b.Close s.ret (R x 0) →
    ∀ v, v = (s.g x)⁻¹ *ᵥ grad (fun z => R z 0) x →
      difZ R x v = (dr x ⬝ᵥ v) • dr (R x)
  lead {x : KV 4} : x ∈ s.D →
    Price 3.8 (R x 0 - s.q i x - t.amount (sdir (s.Q i x)))

namespace Script

variable {s : Work} {i : Bool} {t : Tilt} (u : s.Script i t)

def dial (x : KV 4) := clocked u.h (s.entry i x)

def map (x : KV 4) := ktx (u.dial x) (srad x • u.Y (s.entry i x))

variable [ArcTheory] [AxK.Theory] [SpoolTheory] {x : KV 4}

lemma near : s.Drape (s.mile t) (fun x => u.map x - s.Q i x) := by
  have k := s.ticket₀ i
  have a := (u.eik.drape.pull k.check).mono (show s.mile t ≤ _ by unfold mile; eprice [])
  have b := s.radiusD.smul (u.delta.pull k.check)
  have c : s.Drape (s.mile t) (fun x => u.map x - s.entry i x) :=
    (a.ktx (b.mono (by rw [zero_add]; exact le_rfl))).congr fun x hx => by
      dsimp only [map, dial, clocked]
      rw [polar_delta (s.bank (k.check.maps hx)).rad, add_sub_cancel_left,
          k.radial hx, smul_sub]
  exact (c.add (k.receiver.mono (by unfold mile; eprice [s.v_max t]))).congr
    fun _ _ => sub_add_sub_cancel ..

lemma art : s.Artisan u.map :=
  (s.check i).perturb u.near (by eprice [width₁, s.reach t])

lemma polar (hx : x ∈ s.D) :
    srad (u.map x) = srad x ∧ sdir (u.map x) = u.Y (s.entry i x) :=
  polar_ktx (s.bank hx).rad (u.unit ((s.ticket₀ i).check.maps hx))

lemma wall (w : srad x = K.pi/2) :
    u.map x = ktx ((s.b.leaning t).qWall x) (srad x • s.b.yWall x) := by
  have hx := s.targetD (s.wall w)
  have k := s.ticket₀ i
  have b := (k.radial hx).trans w
  rw [map, dial, clocked, u.mark b, Work.mark, u.eik.start b, s.wall_time, k.recv hx]

lemma lead (hx : x ∈ s.D) :
    Price 3.8 (u.map x 0 - s.q i x - t.amount (sdir (s.Q i x))) := by
  rw [map, ktx_zero, dial, clocked, ← s.entry_t, add_sub_cancel_left, ← (s.entry_polar i hx).2]
  exact u.eik.accuracy ((s.ticket₀ i).check.maps hx)

lemma window (hx : x ∈ s.D) (hc : s.b.Close s.ret (u.map x 0)) :
    s.b.Close s.mid (s.entry i x 0) := by
  refine s.close hc (High.sub_symm ?_)
  rw [map, ktx_zero, dial, clocked, add_sub_cancel_left]
  exact (u.eik.drape.price ((s.ticket₀ i).check.maps hx)).high (by eprice [s.v_min t])

lemma dd (hx : x ∈ s.D) (v) :
    difZ u.dial x v = (dt + grad u.h (s.entry i x)) ⬝ᵥ (s.J i x *ᵥ v) := by
  have k := (s.ticket₀ i).check
  have d := k.hol hx
  have h := u.eik.drape.hol (k.maps hx)
  unfold dial clocked
  rw [(d.apply 0).difZ_add (h.comp d), h.difZ_comp d, d.difZ_apply,
      add_dotProduct, grad_dot h, dt_eq, single_dotProduct, one_mul, J, jac_mv d]

lemma push (hx : x ∈ s.D) :
    s.J i x *ᵥ ((s.g x)⁻¹ *ᵥ grad u.dial x) = s.uplift i u.h (s.entry i x) := by
  have e : grad u.dial x = (s.J i x)ᵀ *ᵥ (dt + grad u.h (s.entry i x)) := by
    funext j
    rw [grad, u.dd hx, transpose_pair, E, dotProduct_single, mul_one]

  rw [uplift, s.co_here i hx, e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma null (hx : x ∈ s.D) (hc : s.b.Close s.ret (u.map x 0))
    (v) (e : v = (s.g x)⁻¹ *ᵥ grad u.dial x) :
    difZ u.map x v = (dr x ⬝ᵥ v) • dr (u.map x) := by
  have c := u.window hx hc
  have k := (s.ticket₀ i).check
  have b := k.maps hx
  have p : s.J i x *ᵥ v = s.uplift i u.h (s.entry i x) := e.symm ▸ u.push hx
  have d : HolAt u.Y (s.entry i x) := by
    have w := (u.delta.hol b).add (s.dirD.hol b)
    simpa only [sub_add_cancel] using w

  have a := ((s.radiusD.hol hx).hasDifZ v).smul ((d.comp (k.hol hx)).hasDifZ v)
  rw [d.difZ_comp (k.hol hx), ← jac_mv (k.hol hx),
      show Jac _ x *ᵥ v = _ from p, (u.advect b c).difZ,
      smul_zero, add_zero, difZ_srad (s.bank hx).rad] at a

  have dir : dr (u.map x) = ktx 0 (u.Y (s.entry i x)) :=
    congrArg (ktx 0) (u.polar hx).2
  funext j
  rw [dir, Pi.smul_apply, ← (u.art.hol hx).difZ_apply]
  induction j using Fin.cases with
  | zero =>
    rw [ktx_zero, smul_zero]
    change difZ u.dial x v = _
    rw [u.dd hx, p, u.eik.null b c]
  | succ j => exact (a.apply j).difZ

end Script

lemma manifest [ArcTheory] [ElemTheory] [SpoolTheory] [AxK.Theory]
    [IntegrationTheory] [GenericTheory]
    (s : Work) (i : Bool) (t : Tilt) : Nonempty (s.Manifest i t) :=
  let ⟨u⟩ := s.script i t
  let ⟨S, k⟩ := s.ticket i (by eprice [s.reach t]) (by unfold mile; eprice [s.v_max t])
    u.near (fun hx => (u.polar hx).1)
  ⟨u.map, S, k, u.wall, u.null, u.lead⟩

end

/-!
# A working pencil

Combining two `Manifest` results for the two legs, and
storing the corrections at full price, we get the exact
pencils of a fleet.
-/

section

open Porch

structure Coat (s : Work) (t : Tilt) where
  leg (i : Bool) : s.Manifest i t

variable {s : Work} {t : Tilt} {x : KV 4}

namespace Coat

variable (c : s.Coat t)

def push := s.roll (fun x i => (c.leg i).S x - s.P i x)
def pull := s.roll (fun x i => (c.leg i).R x - s.Q i x)

def pen : Pencil K where
  P i x := s.P i x + c.push x i
  Q i x := s.Q i x + c.pull x i

section Local

variable [SpoolTheory] (i : Bool)

lemma Ps (hx : x ∈ s.b.Dom s.ret) {y} (hy : y ∈ disc 0 x) :
    c.pen.P i y = (c.leg i).S y := by
  change s.P i y + c.push y i = _
  rw [push, s.roll_eq _ hx hy, add_sub_cancel]

lemma Qs (hx : x ∈ s.b.Dom s.ret) {y} (hy : y ∈ disc 0 x) :
    c.pen.Q i y = (c.leg i).R y := by
  change s.Q i y + c.pull y i = _
  rw [pull, s.roll_eq _ hx hy, add_sub_cancel]

lemma P (hx : x ∈ s.b.Dom s.ret) : c.pen.P i x = (c.leg i).S x :=
  c.Ps i hx mem_disc_self

lemma Q (hx : x ∈ s.b.Dom s.ret) : c.pen.Q i x = (c.leg i).R x :=
  c.Qs i hx mem_disc_self

lemma dP (hx : x ∈ s.b.Dom s.ret) (v) :
    difZ (c.pen.P i) x v = difZ (c.leg i).S x v :=
  difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ 0) fun _ => c.Ps i hx) _

lemma dQ (hx : x ∈ s.b.Dom s.ret) (v) :
    difZ (c.pen.Q i) x v = difZ (c.leg i).R x v :=
  difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ 0) fun _ => c.Qs i hx) _

lemma dq (hx : x ∈ s.b.Dom s.ret) :
    c.pen.dq i x = grad (fun y => (c.leg i).R y 0) x :=
  funext fun _ =>
    difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ 0) fun _ h =>
      congrFun (c.Qs i hx h) _) _

lemma score :
    ScoreP (s.b.leaning t) s.g c.pen s.ret (· = 0) (· = 0) := by
  have rad {x y} (hx : x ∈ s.b.Dom s.ret) (e : srad y = srad x) :
      y ∈ s.b.Dom s.ret :=
    ⟨e.symm ▸ hx.1, e.symm ▸ hx.2⟩
  constructor
  · intro i x hx
    rw [c.P i hx, (c.leg i).ticket.radius (s.targetD hx), sub_self]
  · intro i x hx
    rw [c.Q i hx, (c.leg i).ticket.radial (s.targetD hx), sub_self]
  · intro i x hx
    have k := (c.leg i).ticket
    rw [c.Q i hx, c.P i (rad hx (k.radial (s.targetD hx))), k.recv (s.targetD hx), sub_self]
  · intro i x hx
    have k := (c.leg i).ticket
    rw [c.P i hx, c.Q i (rad hx (k.radius (s.targetD hx))), k.send (s.targetD hx), sub_self]
  · intro i x w
    rw [c.Q i (s.wall w), (c.leg i).wall w]
    exact sub_self _

  · intro i x hx hc
    rw [Pencil.q, c.Q i hx] at hc
    rw [Pencil.defect, c.dQ i hx, c.Q i hx]
    exact sub_eq_zero.mpr ((c.leg i).null (s.targetD hx) hc _
      (by rw [Pencil.ray, c.dq i hx]))

end Local

variable [SpoolTheory] [ArcTheory] [ElemTheory]

lemma stored_push : Stored (s.mile t) ρ s.b.spacePer c.push :=
  (Drape.pi (fun i => (c.leg i).ticket.sender)).roll

lemma stored_pull : Stored (s.mile t) ρ s.b.spacePer c.pull :=
  (Drape.pi (fun i => (c.leg i).ticket.receiver)).roll

lemma anchor : c.pen.Near s.seed.pen (s.mile t) where
  P i x := by
    change Price _ (s.P i x + c.push x i - s.P i x)
    rw [add_sub_cancel_left]; exact c.stored_push.price x i
  Q i x := by
    change Price _ (s.Q i x + c.pull x i - s.Q i x)
    rw [add_sub_cancel_left]; exact c.stored_pull.price x i

omit [SpoolTheory] [ElemTheory] in
lemma patched {a b : KV 4 → Bool → KV 4}
    (ha : Stored 0 (σG/1000) s.b.spacePer a) (h : Calm a)
    (hb : Stored (s.mile t) ρ s.b.spacePer b) :
    Stored 0 ρ s.b.spacePer (fun x => a x + b x) ∧ Calm (fun x => a x + b x) := by
  refine ⟨⟨fun x => (ha.price x).add ((hb.price x).mono (by eprice [s.reach t])),
    fun x => ((ha.hol x).mono (fun _ hy => (mem_disc.mp hy).mono raw_width)).add (hb.hol x),
    fun _ ht _ => by rw [ha.tile ht, hb.tile ht], ha.lift.add hb.lift⟩, ?_⟩
  intro n hn x v hv
  have A : HolAt a x := ⟨_, ha.hol x⟩
  have B : HolAt b x := ⟨_, hb.hol x⟩
  rw [A.iterZ_add B]
  exact (h hn x hv).add (modest (hb.hol x)
    (fun y _ => (hb.price y).mono (by eprice [s.reach t])) hn hv).price

lemma send : Stored 0 ρ s.b.spacePer c.pen.send ∧ Calm c.pen.send := by
  have e : c.pen.send = fun x => s.seed.send x + c.push x := by
    funext x i
    change x + s.seed.send x i + c.push x i - x = s.seed.send x i + c.push x i
    rw [add_assoc, add_sub_cancel_left]
  rw [e]
  exact patched s.good.ready.send s.good.low.send c.stored_push

lemma recv : Stored 0 ρ s.b.spacePer c.pen.recv ∧ Calm c.pen.recv := by
  have e : c.pen.recv = fun x => s.seed.recv x + c.pull x := by
    funext x i
    change x + s.seed.recv x i + c.pull x i - x = s.seed.recv x i + c.pull x i
    rw [add_assoc, add_sub_cancel_left]
  rw [e]
  exact patched s.good.ready.recv s.good.low.recv c.stored_pull

lemma anchor₀ : c.pen.Near s.seed.pen 1.8 :=
  have w : 1.8 ≤ s.mile t := by eprice [s.reach t]
  ⟨fun i x => (c.anchor.P i x).mono w, fun i x => (c.anchor.Q i x).mono w⟩

lemma q_gap (i) (x) : Price 1.8 (c.pen.q i x - s.q i x) :=
  c.anchor₀.Q i x 0

lemma near (b : s.Coat .flat) : c.pen.Near b.pen 1.8 :=
  ⟨fun i x => (c.anchor₀.P i x).sub_trans (b.anchor₀.P i x).sub_symm,
   fun i x => (c.anchor₀.Q i x).sub_trans (b.anchor₀.Q i x).sub_symm⟩

lemma flat_anchor (b : s.Coat .flat) : b.pen.Near s.seed.pen (0.27*s.k/HG) :=
  have w : 0.27*s.k/HG ≤ s.mile .flat := by rw [mile, s.v_flat]; eprice [s.target]
  ⟨fun i x => (b.anchor.P i x).mono w, fun i x => (b.anchor.Q i x).mono w⟩

omit [ElemTheory] in
lemma dr_gap (hx : x ∈ s.D) {y} (v : Price 1.8 (y-x)) : Price 1.7 (dr y - dr x) :=
  have w := s.drD
  ((w.disc hx).price_sub_disc (fun _ h => w.price (s.sat hx h))
    (mem_disc.mpr (v.high (by eprice [width₁]))) mem_disc_self v).mono (by eprice [width₁])

omit [ElemTheory] [ArcTheory] in
lemma lead (i) (hx : x ∈ s.b.Dom s.ret) :
    Price 3.8 (c.pen.q i x - s.q i x - t.amount (sdir (s.Q i x))) := by
  rw [Pencil.q, c.Q i hx]
  exact (c.leg i).lead (s.targetD hx)

lemma variation (b : s.Coat .flat) (i) (hx : x ∈ s.b.Dom s.ret) :
    Price 3.5 (c.pen.q i x - b.pen.q i x - t.amount (b.pen.y i x)) := by
  have a := c.lead i hx
  have r := b.lead i hx
  rw [flat, sub_zero] at r
  have k := (dr_gap ((s.check i).maps (s.targetD hx)) (b.anchor₀.Q i x)).ksp
  rw [ksp_sub, dr_dir, dr_dir] at k
  have m := amount t k
  have v := a.sub r
  rw [sub_right_comm _ (t.amount _), sub_sub_sub_cancel_right] at v
  exact ((v.mono (by eprice [])).sub_trans (m.sub_symm.mono (by eprice [])))

omit [ElemTheory] in
lemma diff_gap {R Q : KV 4 → KV 4} (r : s.Artisan R) (q : s.Artisan Q)
    (h : s.Drape (s.mile t) (fun x => R x - Q x))
    (hx : x ∈ s.D) {v} (hv : Price 0 v) :
    High 0 (difZ R x v - difZ Q x v) := by
  rw [← (r.hol hx).difZ_sub (q.hol hx)]
  exact ((h.diff (.const hv)).price hx).high (by eprice [width₁, s.reach t])

omit [ElemTheory] in
lemma dq_gap (i) (hx : x ∈ s.b.Dom s.ret) (j) :
    High 0 (c.pen.dq i x j - s.seed.pen.dq i x j) := by
  have k := (c.leg i).ticket
  have d := s.targetD hx
  have h := diff_gap k.check (s.check i) k.receiver d (price_E j)
  rw [c.dq i hx]
  change High 0 (difZ (fun y => (c.leg i).R y 0) x (E j)
    - difZ (fun y => s.Q i y 0) x (E j))
  rw [(k.check.hol d).difZ_apply, ((s.check i).hol d).difZ_apply]
  exact h.apply 0

omit [ElemTheory] in
lemma angular_gap (i) (hx : x ∈ s.b.Dom s.ret) {v} (hv : AbsV 1 v) :
    High 0 (c.pen.angular i x v - s.seed.pen.angular i x v) := by
  have k := (c.leg i).ticket
  have p : Price 0 v := fun j =>
    Price.one.of_abs_le ((hv j).trans (le_abs_self _))
  rw [Pencil.angular, c.dP i hx]
  exact diff_gap k.post (s.post i) k.sender (s.targetD hx) (Price.zero.ktx p)

lemma fair : Fair s.b c.pen s.ret (s.b.slack ^ 6) := by
  have k := s.likely.fair
  have wide {x} (hx : x ∈ s.b.Dom s.ret) := s.wide (s.targetD hx)
  have close {ξ} (hc : s.b.Close s.ret ξ) : s.b.Close (-1/8) ξ :=
    s.close_wide (s.close_e (s.close hc (by rw [sub_self]; exact .zero)))
  have bridge {u v w : K} (a : |v-w| ≤ s.b.slack ^ 8) (h : High 0 (u-v)) :
      |u-w| ≤ s.b.slack ^ 6 :=
    s.forgive a (by rwa [sub_sub_sub_cancel_right])
  have g i x := (c.q_gap i x).high (show 0 < (1.8:ℝ) by eprice [])
  constructor
  · exact fun i x hx => bridge (k.q i x (wide hx)) (g i x)
  · intro i x hx hc j
    have a := s.close_wide (s.close_e (s.close hc (g i x).sub_symm))
    exact bridge (k.dq i x (wide hx) a j) (c.dq_gap i hx j)
  · intro i ξ h hc j
    have u := dr_gap ((s.post i).maps (s.targetD h)) (c.anchor₀.P i ξ)
    exact bridge (k.radial i ξ (wide h) (close hc) j) ((u j).high (by eprice []))
  · exact fun i ξ h hc v a b j => bridge (k.angular i ξ (wide h) (close hc) v a b j)
      ((c.angular_gap i h b).apply j)

end Coat
end

/-!
# Common band

Choose a point near the center and a time yielding time label
`start`. The label stays very close to `start` in the near-center
region for an interval of compact times.

This is a low-order property of the old pencil that will
transfer immediately to the new pencils. We prove it by
differentiation along segments; to localize to pulse windows
we track a bump function of the time label.
-/

section

open Porch

variable {x y v : KV 4}

def part (t : K) := max t 0 * max t 0

lemma part_d {f : KV 4 → K} {a} (h : HasDifZ f x v a) :
    HasDifZ (fun y => part (f y)) x v (2*a*max (f x) 0) := by
  have w := (h.mul h).limZ
  rw [show a*f x + f x*a = 2*a*f x by karith] at w
  rw [hasDifZ_iff_limZ]
  dsimp only [part]
  rcases eq_or_ne (f x) 0 with e | e
  · rw [e, mul_zero, mul_zero] at w
    rw [e, max_self, mul_zero, mul_zero]
    intro p
    refine (w p).mono fun t ht => ?_
    dsimp only
    rcases le_total 0 (f (x+t • v)) with l|l
    · rwa [max_eq_left l]
    · rw [max_eq_right l, mul_zero, sub_zero, sub_zero, smul_zero]
      exact .zero
  · obtain ⟨p, r⟩ := exists_exact e
    rcases le_total 0 (f x) with l|l
    · rw [max_eq_left l]
      refine w.congr ((h.limZ_value.high p).mono fun t ht => ?_)
      dsimp only
      rw [max_eq_left (by kgrow [l, r, ht])]
    · rw [max_eq_right l, mul_zero, mul_zero]
      refine (LimZ.const 0).congr ((h.limZ_value.high p).mono fun t ht => ?_)
      dsimp only
      rw [max_eq_right (by kgrow [l, r, ht]), mul_zero, sub_zero, smul_zero]

variable (s : Work)

def tune := 200/s.b.pitch
def step (x : KV 4) := s.tune * (s.q true x - s.b.start)
def fill (x : KV 4) := 1 - s.step x * s.step x
def chime (x : KV 4) := part (s.fill x)

lemma step_bound (h : 0 ≤ s.fill x) : Cap 1 (s.step x) :=
  show |s.step x| ≤ 1 from abs_le.mpr (abs_le_of_sq_le_sq' (by rw [fill] at h; karith [h]) zero_le_one)

lemma close_step (h : 0 ≤ s.fill x) : |s.q true x - s.b.start| ≤ 0.005*s.b.pitch := by
  have a := (s.step_bound h).abs
  rw [step, tune, abs_mul, abs_of_pos (div_pos (by karith) s.ticks.pitch_pos),
      div_mul_eq_mul_div, div_le_iff₀ s.ticks.pitch_pos] at a
  karith [a]

lemma tiny_time : s.b.m ≤ s.b.pitch * 0.000000000001 := by
  have a : s.b.slack ^ 10 ≤ 0.001 ^ 10 :=
    pow_le_pow_left₀ s.ticks.slack_pos.le s.ticks.slack_le 10
  exact s.likely.tiny.m.trans (mul_le_mul_of_nonneg_left (by karith [a]) s.ticks.pitch_pos.le)

lemma lift_q : LiftsOn (s.q true) univ :=
  (LiftsOn.id.add (s.good.ready.recv.lift.apply true)).apply 0

lemma lift_chime : LiftsOn s.chime univ :=
  have t : LiftsOn s.step univ := (.mul (.const _) (s.lift_q.sub (.const _)))
  have u : LiftsOn s.fill univ := (.sub (.const _) (t.mul t))
  (u.max (.const 0)).mul (u.max (.const 0))

section
variable [ArcTheory] [SpoolTheory] [AxK.Theory]

lemma chime_slow (hx : x ∈ s.D) (hv : Cap (10000*s.b.m) v) :
    ∃ a, HasDifZ s.chime x v a ∧ Cap 0.1 a := by
  let d := s.tune*(s.dq true x ⬝ᵥ v)
  have q : HolAt (s.q true) x := ((s.check true).hol hx).apply 0
  have f : HasDifZ s.fill x v (-(2*s.step x*d)) := by
    have w : HasDifZ s.step x v d := by
      have h := ((HasDifZ.const s.tune).mul ((q.hasDifZ v).sub (.const s.b.start)))
      rw [zero_mul, zero_add, sub_zero, ← grad_dot q] at h
      exact h
    exact ((HasDifZ.const 1).sub (w.mul w)).congr_value (by karith)
  refine ⟨_, part_d f, ?_⟩
  rcases le_total 0 (s.fill x) with h|h
  · rw [max_eq_left h]
    have c : s.b.Close s.e (s.q true x) := by
      refine ⟨0, .zero, ?_⟩
      rw [Ticks.center, zero_mul, add_zero]
      exact (s.close_step h).trans
        (mul_le_mul_of_nonneg_right (by karith [s.good.e_mem.2]) s.ticks.pitch_pos.le)

    have l : Cap 0.01 d := by
      change |s.tune*_| ≤ 0.01
      have a : |s.dq true x ⬝ᵥ v| ≤ 240000*s.b.m := by
        have r := ((s.seed_spark true hx c).small.dot hv).abs
        rw [Nat.cast_ofNat] at r
        karith [r]
      rw [tune, div_mul_eq_mul_div, abs_div, abs_mul, abs_of_pos s.ticks.pitch_pos,
        abs_of_pos (show (0:K)<200 by karith), div_le_iff₀ s.ticks.pitch_pos]
      karith [a, s.tiny_time, s.ticks.pitch_pos]
    have g : Cap 1 (s.fill x) :=
      .both (by karith [h]) (by rw [fill]; karith [mul_self_nonneg (s.step x)])
    have k : Cap 2 (2:K) := .both (by karith) le_rfl
    exact ((k.mul ((k.mul (s.step_bound h)).mul l).neg).mul g).mono (by karith)
  · rw [max_eq_right h, mul_zero]
    exact Cap.zero.mono (by karith)

lemma ring [IntegrationTheory]
    (hv : Cap (10000*s.b.m) v) (h : ∀ r ∈ Icc (0:K) 1, x+r • v ∈ s.D) :
    |s.chime (x+v) - s.chime x| ≤ 0.1 := by
  let g (r : K) := s.chime (x+r • v)
  have l : LiftsOn g (Icc 0 1) :=
    s.lift_chime.comp ((LiftsOn.const x).add (LiftsOn.id.smul (.const v))) (mapsTo_univ ..)
  have d r (hr : r ∈ Ioo (0:K) 1) :
      HasDifZ g r 1 (difZ g r 1) ∧ |difZ g r 1| ≤ 0.1 := by
    obtain ⟨a, f, b⟩ := s.chime_slow (h _ ⟨hr.1.le, hr.2.le⟩) hv
    have e : HasDifZ g r 1 a :=
      f.congr_line (.of_forall (fun t => by
        dsimp only [g]; rw [smul_eq_mul, mul_one, add_smul, add_assoc]))
    rw [e.difZ]
    exact ⟨e, b⟩
  obtain ⟨r, hr, e⟩ := mean_valueZ zero_lt_one l (fun r h => (d r h).1)
  dsimp only [g] at e
  rw [one_smul, zero_smul, add_zero, sub_zero, mul_one] at e
  rw [e]
  exact (d r hr).2

end

/-! ## A polygon through the near-center region -/

def Heart := {x | x ∈ s.b.Dom s.ret ∧ srad x ≤ 6*s.b.m}

lemma cells (hx : x ∈ s.Heart) (j : Fin 3) : |x j.succ| ≤ 6*s.b.m :=
  (abs_coord_srad _ _).trans hx.2

def pivot (t : K) := vec4 t (5*s.b.m) 0 0

variable [AxK.Theory]

lemma pivot_rad (t) : srad (s.pivot t) = 5*s.b.m := by
  have e := srad_sq (s.pivot t)
  change _ = (5*s.b.m)^2+0^2+0^2 at e
  apply (sq_eq_sq₀ (srad_nonneg _) (by karith [s.ticks.m_pos])).mp
  karith [e]

lemma anchor_heart (t) : s.pivot t ∈ s.Heart := by
  obtain ⟨a, b⟩ := s.cuts s.ret_mem
  refine ⟨⟨a.2.trans ?_, le_trans ?_ b.1⟩, ?_⟩ <;> rw [s.pivot_rad]
  · karith [s.ticks.m_pos]
  · karith [s.ticks.m_le, Porch.piL]
  · karith [s.ticks.m_pos]

lemma box (h : ∀ j : Fin 3, |x j.succ| ≤ 26*s.b.m) (l : s.lo s.ret ≤ srad x) : x ∈ s.D := by
  have u j : (x (Fin.succ j))^2 ≤ (26*s.b.m)^2 :=
    sq_le_sq.mpr ((h j).trans (le_abs_self _))

  have w : srad x ≤ 50*s.b.m := by
    apply (sq_le_sq₀ (srad_nonneg _) (by karith [s.ticks.m_pos])).mp
    rw [srad_sq]
    karith [(show x 1 ^ 2 ≤ _ from u 0), (show x 2 ^ 2 ≤ _ from u 1),
      (show x 3 ^ 2 ≤ _ from u 2), sq_nonneg s.b.m]
  exact s.targetD ⟨l, le_trans (by karith [w, s.ticks.m_le, Porch.piL]) (s.cuts s.ret_mem).2.1⟩

def strut (a : K) := vec4 0 0 a 0

variable {a : K}

omit [AxK.Theory] in
lemma strut_width (ha : |a| ≤ 20*s.b.m) : Cap (20*s.b.m) (strut a) := by
  have z : |(0:K)| ≤ 20*s.b.m := by rw [abs_zero]; karith [s.ticks.m_pos]
  intro j
  fin_cases j
  · exact z
  · exact z
  · exact ha
  · exact z

lemma rise (hx : x ∈ s.Heart) (ha : |a| ≤ 20*s.b.m) (p : 0 ≤ x 2*a)
    (r) (h : r ∈ Icc (0:K) 1) : x+r • strut a ∈ s.D := by
  apply s.box
  · intro j
    have w : |r*strut a j.succ| ≤ 20*s.b.m := by
      rw [abs_mul, abs_of_nonneg h.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (s.strut_width ha _)
    exact (abs_add_le ..).trans (by karith [s.cells hx j, w])

  · refine hx.1.1.trans ((sq_le_sq₀ (srad_nonneg _) (srad_nonneg _)).mp ?_)
    rw [srad_sq, srad_sq]
    change _ ≤ (x 1 + r*0)^2 + (x 2 + r*a)^2 + (x 3 + r*0)^2
    karith [h.1*p, sq_nonneg (r*a)]

lemma span (hx : x ∈ s.Heart) (hy : y ∈ s.Heart) (ha : |a| = 20*s.b.m)
    (r) (h : r ∈ Icc (0:K) 1) : x + strut a + r • (y-x) ∈ s.D := by
  rw [add_right_comm]
  have b (j : Fin 3) : |(x + r • (y-x)) j.succ| ≤ 6*s.b.m := by
    change |x j.succ + r*(y j.succ - x j.succ)| ≤ _
    obtain ⟨l, u⟩ := abs_le.mp (s.cells hx j)
    obtain ⟨m, v⟩ := abs_le.mp (s.cells hy j)
    exact abs_le.mpr ⟨by karith [h.2*l, h.1*m], by karith [h.2*u, h.1*v]⟩
  apply s.box
  · exact fun j => (abs_add_le ..).trans
      ((add_le_add (b j) (s.strut_width ha.le j.succ)).trans (by karith))
  · refine (s.cuts s.ret_mem).1.2.trans (le_trans ?_ (abs_coord_srad _ 1))
    change _ ≤ |(x+r • (y-x)) 2 + a|
    let u := (x+r • (y-x)) 2
    change _ ≤ |u+a|
    have w := abs_sub_le (u+a) 0 u
    rw [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] at w
    karith [w, (show |u| ≤ _ from b 1), ha, s.ticks.m_pos]

omit [AxK.Theory] in
lemma select (p : K) : ∃ a, |a| = 20*s.b.m ∧ 0 ≤ p*a := by
  have u : 0 ≤ 20*s.b.m := by karith [s.ticks.m_pos]
  rcases le_total 0 p with l|l
  · exact ⟨_, abs_of_nonneg u, mul_nonneg l u⟩

  · exact ⟨-(20*s.b.m), by rw [abs_neg, abs_of_nonneg u], by karith [l*u]⟩

variable [IntegrationTheory]

lemma sounds : ∃ t, s.chime (s.pivot t) = 1 := by
  let f t := s.q true (s.pivot t)
  have w t : |f t - t| ≤ 10 := by
    have hx := s.wide (s.targetD (s.anchor_heart t).1)
    have k := (s.likely.fair.q true _ hx).trans (s.slack_mono (j:=1) (by decide))
    rw [s.pivot_rad, pow_one] at k
    change |f t - (t-1*(5*s.b.m-K.pi/2))| ≤ s.b.slack at k
    exact abs_le.mpr ⟨by karith [(abs_le.mp k).1, s.ticks.m_le, s.ticks.slack_le, Porch.piL],
      by karith [(abs_le.mp k).2, s.ticks.m_pos, s.ticks.slack_le, Porch.piU]⟩
  have m : s.b.start ∈ uIcc (f (s.b.start-10)) (f (s.b.start+10)) :=
    mem_uIcc.mpr (.inl ⟨by karith [(abs_le.mp (w (s.b.start-10))).2],
      by karith [(abs_le.mp (w (s.b.start+10))).1]⟩)
  have l (U) : LiftsOn s.pivot U := by
    refine .pi fun i => ?_
    fin_cases i
    · exact .id
    all_goals exact .const _
  obtain ⟨t, _, e⟩ := intermediate_valueZ (s.lift_q.comp (l _) (mapsTo_univ ..)) m
  change s.q true (s.pivot t) = _ at e
  exact ⟨t, by rw [chime, part, fill, step, e, sub_self, mul_zero, mul_zero, sub_zero,
    max_eq_left zero_le_one, mul_one]⟩

variable [ArcTheory] [SpoolTheory]

lemma hear {t : K} (h : s.chime (s.pivot t) = 1) (hx : x ∈ s.Heart)
    (l : |x 0 / s.b.m - t / s.b.m| ≤ 10000) :
    |s.q true x - s.b.start| ≤ 0.005*s.b.pitch := by
  obtain ⟨a, ha, p⟩ := s.select (x 2)
  have k := s.anchor_heart t
  have w : Cap (10000*s.b.m) (strut a) :=
    (s.strut_width ha.le).mono (by karith [s.ticks.m_pos])
  have b : Cap (10000*s.b.m) (x-s.pivot t) := by
    intro j
    induction j using Fin.cases with
    | zero =>
      rw [← sub_div, abs_div, abs_of_pos s.ticks.m_pos, div_le_iff₀ s.ticks.m_pos] at l
      exact l
    | succ j =>
      exact (abs_sub ..).trans ((add_le_add (s.cells hx j) (s.cells k j)).trans
        (by karith [s.ticks.m_pos]))
  have u := (abs_le.mp (s.ring w (s.rise k ha.le (by change 0 ≤ 0*a; rw [zero_mul])))).1
  have v := (abs_le.mp (s.ring b (s.span k hx ha))).1
  rw [add_right_comm (s.pivot t), add_sub_cancel] at v
  have z := (abs_le.mp (s.ring w (s.rise hx ha.le p))).2
  apply s.close_step
  by_contra! neg
  have e : s.chime x = 0 := by rw [chime, part, max_eq_right neg.le, mul_zero]
  karith [e, z, v, u, h]

/-! ## Completing the repair -/

variable [ElemTheory] [GenericTheory]

lemma recover :
    ∃ f, Ground s.b s.g f s.ret ∧ f.base.Near s.seed.pen (0.27*s.k/HG) := by
  let c t : s.Coat t := ⟨fun i => (s.manifest i t).some⟩
  obtain ⟨u, hu⟩ := s.sounds
  let f : Fleet K := ⟨fun t => (c t).pen, u / s.b.m⟩
  have big : Stored 0 (σG/100) s.b.spacePer s.b.T :=
    let h := s.good.ready.T
    ⟨h.price, fun x => (h.hol x).mono (fun _ hy => (mem_disc.mp hy).mono (by eprice [])),
      h.tile, h.lift⟩
  refine ⟨f, ⟨s.ticks, s.likely.tiny, s.cheap, s.likely.slack, s.cloth.symm, s.cloth.stored,
    big, s.poised, ?_, s.ret_mem⟩, (c .flat).flat_anchor⟩
  refine ⟨fun t => (c t).send.1, fun t => (c t).recv.1,
    fun t => (c t).send.2, fun t => (c t).recv.2, fun t => (c t).fair,
    fun t => (c t).score, fun t => (c t).near (c .flat),
    fun t i _ hx _ => (c t).variation (c .flat) i hx, ?_⟩
  intro t x hx hr l
  have a : |(c t).pen.q true x - s.q true x| ≤ 0.005*s.b.pitch := by
    kgrow [(c t).q_gap true x, s.pitch, s.ticks.pitch_pos]
  exact (abs_sub_le _ (s.q true x) _).trans
    ((add_le_add a (s.hear hu ⟨hx, hr⟩ l)).trans (by karith))

end
end Work

lemma established [ArcTheory] [ElemTheory] [AxK.Theory] [SpoolTheory]
    [IntegrationTheory] [GenericTheory] {m : Model}
    (h : Established m (fun s => s.Likely)) :
    Established m (fun s => s.Repair) :=
  (h.and (.high (HG * 10000))).mp fun s good pair g cloth score =>
    Work.recover ⟨s, g, good, pair.2, pair.1, cloth, score⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Repair
