module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.CartoonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop.Comic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.Comp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecODE
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Finite execution of the short front primitives

All coordinates and sample computations here use a reference time
origin (`o`). Given access to a well-conditioned wave operator at
computable events, we execute ray and transport ODEs and the
projection inverse, and get the phase and leading amplitude at
order-one momentum.

We recurse on the transport series via its seam correction
and wave residual; and use homogeneity to extend beyond order-one
momentum. Finally we apply this computation in a family of wave
operators using the clean drum, and execute also the linearization
for the swatch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Feas WJ WJ.LC Filter Set WKB
open scoped ContDiff Topology

local notation "sm" => Budget.level YY

/-! ## Some execution rules -/

section
variable {P : Plan} {W : Work}

lemma comp_sp {z : Var (V 4)} (h : Comp P W z) :
    Comp P W (sp z) :=
  .pi_fixed fun i => h.app i.succ

lemma comp_tx {o t : Var ℝ} {x : Var (V 3)}
    (ht : Comp P W (t - o)) (hx : Comp P W x) :
    Comp P W (tx t x - tx o 0) := by
  simp only [← tx_sub, sub_zero]
  exact .pi_fixed (Fin.cases ht (fun i => hx.app i))

lemma comp_dot {n : ℕ} {x y : Var (V n)} (h : Comp P W x) (g : Comp P W y) :
    Comp P W (x ⬝ᵥ y) :=
  .sum_univ (fun i => x i * y i) fun i => (h.app i).mul (g.app i)

/-- If an event is computable relative to an origin, so are shifts. -/
lemma comp_add_rel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Coords E] [CoordSpace E] {o x y : Var E}
    (h : Comp P W (x - o)) (g : Comp P W y) :
    Comp P W (x + y - o) :=
  (h.add g).congr (here_all by abel)

lemma comp_cast {x : Var RealM} (h : Comp P W x) : Comp P W (castM x) :=
  .matrix_fixed fun i j => (h.entry i j).ofReal

lemma comp_cmul {z : Var ℂ} {x : Var Mtx} (g : Comp P W z) (h : Comp P W x) :
    Comp P W (z • x) :=
  .matrix_fixed fun i j => g.mul_complex (h.entry i j)

lemma comp_bar {x : Var Mtx} (h : Comp P W x) : Comp P W (bar x) :=
  .matrix_fixed fun i j => (h.entry i j).conj

end

section
open SmoothBranching.Extensions
variable {l : Hy Coeff} {z : Hy (V 4)} {k : Hy (V 3)}

lemma First.safe_met (h : First l z) : SafeSlice (met l z) where
  sliced := h.good.mono Core.sliced
  shadow := by
    have w : Warm Sliced (met l z) := warm_map Inv.inv h.warm (.of_forall fun _ g =>
      ⟨Core.sliced g, ((contDiffAt_id (n := ∞)).matrix_inv g.1.det_ne).continuousAt⟩)
    obtain ⟨m, s, a, b⟩ := w
    exact ⟨m,a,s,(nearAt_nhds_iff s).mpr b⟩

lemma First.jet_ham (h : First l z) (hk : ‖k‖ ≐[sm] 1) :
    JetAt sm 7 1 (fun y => ham (met l y) k) z := by
  refine low_jet (fun [_] [_] => ?_) (.const _)
  exact ((Hue.of_low h.low).fst.prod
    (.const (by simpa only [Real.rpow_zero] using hk.1.mono level_le_sub))).post
    Core.ham0 (h.warm_core hk) (h.core_nice hk) (.of_forall fun _ h => h.cd_ham)

lemma order_rad (hk : ‖k‖ ≐[sm] 1) : rad k ≐[sm] 1 := by
  obtain ⟨y,s,a,b⟩ := warm_ne_iff.mpr hk
  exact rad_order_iff.mpr ⟨y,a,s,(nearAt_nhds_iff s).mpr b⟩

end

/-! ## From a wave-coefficient oracle to the ODE right-hand side -/

variable [Session]
variable {p : Precision} {W U : Work}
local notation "P" => plan p

lemma small_le (p : Precision) [Point] : sm ≤ (plan p).poly :=
  le_trans level_le_sub p.sub_le

lemma comp_inverse {I : Type} [Fintype I] [DecidableEq I] {x : Var (Matrix I I ℝ)}
    (h : Comp P W x) (g : ∀ [Point], Active W → Warm (fun y => y.det ≠ 0) x) :
    Comp P W x⁻¹ :=
  h.mat_inv fun a =>
    (warm_ne (warm_map Matrix.det (g a)
      (.of_forall fun _ h => ⟨h,continuous_id.matrix_det.continuousAt⟩))).2.mono (small_le p)

section
open scoped Ultra.LocalTactic
variable [Gait]

/-- Slab control throughout and sample access at any computable displacement. -/
structure Script (p : Precision) (W : Work) (o : Var ℝ) (l : Var Coeff) : Prop where
  plain [Point] : Active W → ∀ s : Hy ℝ, Plain l s
  oracle {U : Work} (r : U ⊒[model] W) (z : Var (V 4)) :
    Comp (plan p) U (z - tx o 0) → Comp (plan p) U (l z)

variable {l : Var Coeff} {o s t : Var ℝ} {x k : Var (V 3)} {z : Var (V 4)}

namespace Script

lemma mono (h : Script p W o l) (r : U ⊒[model] W) : Script p U o l where
  plain a := h.plain (a.up r)
  oracle r' := h.oracle (r'.trans r)

variable (h : Script p W o l)
include h

lemma room [Point] (a : Active W) (s : Hy ℝ) : Room l s :=
  (h.plain a s).room

lemma first [Point] (a : Active W) (z : Hy (V 4)) : First l z :=
  (h.room a _).deck.now

lemma value (c : Comp P W (z - tx o 0)) : Comp P W (l z) :=
  h.oracle .rfl _ c

lemma div (c : Comp P W (z - tx o 0)) : Comp P W (divA l z) := by
  have d (i : Fin 4) : Comp P W (pd i (fun y => (l y).a) z) :=
    Comp.fderiv (fun y => (l y).a) (.spike i)
      (fun a _ _ => ((h.first a _).low.fst.of_le
        (.of_forall (by intro; decide))).mono_budget (small_le p))
      (fun _ cv _ => (h.value (comp_add_rel c cv)).fst)
  exact .pi_fixed fun _ => .sum_univ _ fun i => (d i).entry i _

lemma metric (c : Comp P W (z - tx o 0)) : Comp P W (met l z) :=
  comp_inverse (h.value c).fst fun a =>
    (h.first a z).warm.mono (.of_forall fun _ h => h.1.det_ne)

variable [ExecRayAPI]
variable (ck : Comp (plan p) W k) (hk : ∀ [Point], Active W → ‖k‖ ≐[sm] 1)
include ck hk

lemma slice (c : Comp P W (z - tx o 0)) : CompSlice p W (met l z) k :=
  comp_slice (h.metric c) ck
    (fun a => (h.first a _).safe_met)
    (fun a => order_rad (hk a))

lemma drive (c : Comp P W (z - tx o 0)) : Comp P W (key l z k).drive := by
  have f : Comp P W (force (met l) z k) :=
    .neg (comp_sp (.pi_fixed fun i =>
      Comp.fderiv (fun y => ham (met l y) k) (.spike i)
        (fun a _ _ => (((h.first a _).jet_ham (hk a)).of_le
          (.of_forall (by intro; decide))).mono_budget (small_le p))
        (fun _ cv _ => (h.slice ck hk (comp_add_rel c cv)).ham)))
  exact ((h.slice ck hk c).vel.pair f).congr
    (.of fun a => ((h.first a z).drive (norm_ne (hk a))).mono Eq.symm)

variable (ct : Comp (plan p) W (t - o)) (cx : Comp (plan p) W x)

omit [ExecRayAPI] ck in
lemma speed_sep [Point] (a : Active W) :
    1 ≲[(P).poly] speed l t (x,k) := by
  have w := (h.first a (tx t x)).speed_same (e := (x,k)) (norm_ne (hk a))
  exact ((hk a).2.trans w.2).mono (small_le p)

include ct cx

lemma covector : Comp P W (cov (met l) t (x,k)) :=
  (h.slice ck hk (comp_tx ct cx)).wav

lemma spd : Comp P W (speed l t (x,k)) :=
  (((h.value (comp_tx ct cx)).fst.mulVec (h.covector ck hk ct cx)).app 0).neg

lemma token : Comp P W (coin l t (x,k)) := by
  refine (Comp.I.mul_complex (.ofReal (.mul .ofNat (h.spd ck hk ct cx)))).inv_complex ?_
  intro _ a
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  ugrow [h.speed_sep (t := t) (x := x) hk a]

lemma fee : Comp P W (key l (tx t x) k).fee := by
  have cv := h.covector ck hk ct cx
  have cl := h.value (comp_tx ct cx)
  suffices Comp P W (fiberRate l t (x,k)) from
    this.congr (here_all key_fee.symm)
  dsimp only [fiberRate,rate]
  refine .smul (.inv (.mul .ofNat ((cl.fst.mulVec cv).app 0)) ?_)
    (.sub (.smul (comp_dot (h.div (comp_tx ct cx)) cv) .mat_one)
      (.sum_univ _ fun i => (cv.app i).smul (cl.snd.fst.app i)))
  intro _ a
  have b := h.speed_sep (t := t) (x := x) hk a
  unfold speed at b
  ugrow [b]

end Script

/-! ## Executing the ODE -/

/-- Regular computable query. Momentum of order one here. -/
structure Seat (p : Precision) (W : Work) (o s t : Var ℝ) (x k : Var (V 3)) : Prop where
  cs : Comp (plan p) W (s - o)
  ct : Comp (plan p) W (t - o)
  cx : Comp (plan p) W x
  ck : Comp (plan p) W k
  d [Point] : Active W → Brief s t
  hk [Point] : Active W → ‖k‖ ≐[sm] 1

namespace Seat
variable (v : Seat p W o s t x k)
include v

lemma mono (r : U ⊒[model] W) : Seat p U o s t x k :=
  ⟨v.cs.mono r,v.ct.mono r,v.cx.mono r,v.ck.mono r,
   fun a => v.d (a.up r),fun a => v.hk (a.up r)⟩

lemma move {y : Var (V 3)} (c : Comp P W y) : Seat p W o s t y k :=
  { v with cx := c }

lemma ne [Point] (a : Active W) : Ev (k ≠ 0) := norm_ne (v.hk a)

lemma neg : Seat p W o s t x (-k) :=
  { v with ck := v.ck.neg, hk := fun a => by simpa only [norm_neg] using v.hk a }

lemma now [Tempo] : Seat p W o s s x k := { v with ct := v.cs, d := fun _ => .refl }

lemma duration : Comp P W (t-s) := by simpa only [sub_sub_sub_cancel_right] using v.ct.sub v.cs

lemma line {u : Var ℝ} (c : Comp P W u) : Comp P W (Loop.line s t u - o) :=
  comp_add_rel v.cs (c.mul v.duration)

end Seat

omit [Gait] [Session] in
lemma Loop.Ready.near {y z : Hy State} (h : Loop.Ready y) (g : ‖z-y‖ ≺[sm] 1) :
    Loop.Ready z := by
  have d : ‖z.1.2 - y.1.2‖ ≺[sm] 1 := (vbTiny (vbTiny g).1).2
  have e : ‖z.2 - y.2‖ ≺[sm] 1 := (vbTiny g).2
  have f : Ev (|‖z.1.2‖-‖y.1.2‖| ≤ ‖z.1.2-y.1.2‖) := .of_forall (abs_norm_sub_norm_le ..)
  exact ⟨by ugrow [d,f,h.nonzero],
    by simpa only [sub_add_cancel] using vbAdd e.bound h.bound⟩

namespace Script

open Loop

variable (h : Script p W o l) (v : Seat p W o s t x k)
include h v

lemma rhs_exec [ExecRayAPI] {u : Var ℝ} {y : Var State}
    (cu : Comp P W u) (cy : Comp P W y)
    (r : ∀ [Point], Active W → Ready y) :
    Comp P W (rhs l s t u y) := by
  unfold rhs engine
  have c := v.line cu
  have d := h.drive cy.fst.snd (fun a => (r a).nonzero) (comp_tx c cy.fst.fst)
  have f := h.fee cy.fst.snd (fun a => (r a).nonzero) c cy.fst.fst
  exact v.duration.smul (d.pair (f.mat_mul cy.snd))

variable [Tempo]

lemma ready_at [Point] (a : Active W) {u : Hy ℝ} (hu : Ev (u ∈ Icc (0:ℝ) 1)) :
    Ready (scene l s t (x,k) u) :=
  ready (h.room a _).deck (v.d a).soon (v.hk a) hu

variable [ExecRayAPI]

/-- Euler method, on a unit interval, for both the ray and transport. -/
lemma endpoint : Comp P W (atEnd l s t (x,k)) := by
  suffices Comp P W (scene l s t (x,k) 1) from by simpa only [scene_one]
  refine Comp.ode_jet (s := 0) P (k := YY) ?_ (scene l s t (x,k))
    (fun w => rhs l s t w.1 w.2) ?_ (.sub .one .zero) (fun _ => by ugrow []) ?_ ?_ ?_
  · exact YY_le_TicketLvl
  · simp only [scene_zero]
    exact .pair (v.cx.pair v.ck) .mat_one
  · simp only [uIcc_of_le zero_le_one]
    exact .of fun a => (solution (h.room a _).deck (v.d a).soon (v.ne a)).mono
      fun d u hu => (d u hu).hasDerivWithinAt
  · simp only [uIcc_of_le zero_le_one]
    exact fun a _ _ hu hy => rhs_low (v.d a).soon (unitLim hu) (h.first a _)
      ((h.ready_at v a hu).near hy)
  · simp only [sub_zero,uIcc_of_le zero_le_one]
    exact fun _ r _ _ cu cy hu hy => (h.mono r).rhs_exec (v.mono r) cu cy fun a =>
      (h.ready_at v (a.up r) (hu.ev a)).near (hy a)

lemma travel : Comp P W (ray (met l) s (x,k) t) := (h.endpoint v).fst

lemma arrive :
    Seat p W o s t (ray (met l) s (x,k) t).1 (ray (met l) s (x,k) t).2 where
  cs := v.cs
  ct := v.ct
  d a := v.d a
  cx := (h.travel v).fst
  ck := (h.travel v).snd
  hk a :=
    have e := (h.room a _).deck.freq (e := (x,k)) (v.ne a) (v.d a).soon
    ⟨e.1.trans (v.hk a).1,(v.hk a).2.trans e.2⟩

lemma transport : Comp P W (transport0 l s (x,k) t) := by
  have v' := h.arrive v
  unfold transport0
  let q : Var Phase := ray (met l) s (x,k) t
  have b := (h.spd v.ck v.hk v.cs v.cx).div (h.spd v'.ck v'.hk v'.ct v'.cx)
    (fun a => h.speed_sep (x := q.1) (k := q.2) (t := t) v'.hk a)
  exact b.sqrt.smul (h.endpoint v).snd

end Script

/-! ## Inverting the projection -/

omit [Gait] [Session] in
lemma residual_bound {l : Coeff} {s t : ℝ} {x k y : V 3} (h : Clear l s t k) :
    ‖project l s t k y - x‖ ≤ 2*‖y - label l (s,t,x,k)‖ := by
  have d (z : V 3) : ‖fderiv ℝ (project l s t k) z‖ ≤ 2 := by
    let L := fderiv ℝ (project l s t k) z
    have a := norm_sub_le (1 : V 3 →L[ℝ] V 3) (1 - L)
    rw [sub_sub_cancel,norm_one] at a
    linarith [h.small z]
  have a := (convex_univ ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.diff z) (fun z _ => d z)
    (mem_univ (label l (s,t,x,k))) (mem_univ y)
  rwa [h.forward] at a

omit [Gait] in
lemma Hue.plan_jet [Point] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : Hy (E → F)} {z : Hy E} (p : Precision) (h : Hue ivory n 0 f z) :
    JetAt (plan p).poly n 1 f z := by
  simpa only [Real.rpow_zero] using
    (Jet.zero_iff.mp (h.jet (.const _))).mono_budget p.sub_le

namespace Script

variable [Tempo] (h : Script p W o l) (v : Seat p W o s t x k)
include h v

lemma label_bound [Point] (a : Active W) {y : Hy (V 3)} (hy : ‖y‖ ≲[(P).poly] 1) :
    ‖label l (s,t,y,k)‖ ≲[(P).poly] 1 := by
  have d : Ev (‖y - label l (s,t,y,k)‖ ≤ 0.000001) :=
    ((h.room a _).rad_label (v.d a) (v.ne a)).mono fun e => (norm_le_rad _).trans e
  have b : ‖y - label l (s,t,y,k)‖ ≲[(P).poly] 1 := by ugrow [d]
  simpa only [sub_sub_cancel] using vbSub hy b

lemma test [Point] (a : Active W) (y : Hy (V 3)) :
    ‖y - label l (s,t,x,k)‖ ≺[(P).poly] 1 ↔
      ‖project l s t k y - x‖ ≺[(P).poly] 1 := by
  have b := (h.room a _).clear (v.d a) (v.ne a)
  have c := b.mono (fun h => residual_bound (x := x) (y := y) h)
  have e := b.mono (fun h => h.residual (x := x) (y := y))
  constructor <;> intro g <;> ugrow [c,e,g]

/-- The label, by a mesh search with residual the ray-position error. -/
lemma ticket [ExecRayAPI] : Comp P W (label l (s,t,x,k)) :=
  .of_residual P (fun a => h.label_bound v a (v.cx.bound_norm a)) univ id
    (fun y => project l s t k y - x) (here_all fun _ => trivial)
    (fun _ _ _ c => c)
    (fun _ r _ c _ => ((h.mono r).travel ((v.mono r).move c)).fst.sub (v.cx.mono r))
    (fun _ _ e => e)
    (fun a y _ => h.test v a y)

lemma label_jet [Point] (a : Active W) {y : Hy (V 3)} (hy : ‖y‖ ≲[(P).poly] 1) :
    JetAt (P).poly 2 1 (fun y => label l (s,t,y,k)) y := by
  have := session_ok.fact
  have d := ((h.room a _).parade (θ := (0:Hy ℝ))).label_edge (x := y) (v.d a) (v.hk a)
  have e : Edge ivory 2 (fun y => label l (s,t,y,k)) y :=
    (d.lower (.of_forall (by intro; decide))).pull
      (.prod .const (.prod .const (.prod .const (.prod .id .const))))
  simpa only [sub_add_cancel] using
    (e.center.plan_jet p).add (.const (h.label_bound v a hy))

lemma unit [Point] (a : Active W) : Warm IsUnit (decal l (s,t,x,k)) :=
  (h.room a _).decal_warm (v.d a) (v.ne a)

variable [ExecRayAPI]

lemma board : Seat p W o s t (label l (s,t,x,k)) k :=
  v.move (h.ticket v)

/-- Jacobian by finite differences. -/
lemma det : Comp P W (roll l (s,t,x,k)) := by
  have b (j : Fin 3) : Comp P W (gauge l (s,t,x,k) (Pi.single j 1)) :=
    Comp.fderiv (fun y => label l (s,t,y,k)) (.spike j)
      (fun a _ e => h.label_jet v a
        (vbAdd (v.cx.bound_norm a) (e.bound.mono (P).stage_le_poly)))
      (fun _ c _ => h.ticket (v.move (v.cx.add c)))
  have m : Comp P W (LinearMap.toMatrix' (gauge l (s,t,x,k)).toLinearMap) :=
    .matrix_fixed fun i j => by
      simp only [LinearMap.toMatrix'_apply]
      exact (b j).app i
  unfold roll
  exact m.det.congr (here_all LinearMap.det_toMatrix' _)

lemma icon : Comp P W (decal l (s,t,x,k)) := by
  unfold decal
  exact (h.det v).abs.sqrt.smul (h.transport (h.board v))

lemma badge_comp : Comp P W (badge l (s,t,x,k)) := by
  simp only [badge_decal]
  exact comp_cast (h.icon v)

lemma badge_inv : Comp P W (badge l (s,t,x,k))⁻¹ := by
  simp only [badge_decal]
  refine (comp_cast (comp_inverse (h.icon v)
    (fun a => (h.unit v a).mono (.of_forall fun _ g =>
      ((Matrix.isUnit_iff_isUnit_det _).mp g).ne_zero)))).congr (.of fun a => ?_)
  have u := (h.unit v a).ev (.const IsUnit)
    (.of_forall fun _ g => unit_open.mem_nhds g)
  exact u.mono fun g => (cast_inverse g).symm

omit [Tempo] in
lemma take : Comp P W (coin l s (x,k)) :=
  h.token v.ck v.hk v.cs v.cx

end Script

omit [Gait] in
lemma comp_bool {E : Type} [Coords E] {b : Hy Bool} {x y : Var E}
    (c : Comp P W x) (d : Comp P W y) : Comp P W (if b then x else y) := by
  by_cases g : Ev (b = true)
  · exact c.congr (here_all (ite_eq_left ¡g).symm)
  · exact d.congr (here_all (ite_eq_right ¡(ev_not.mpr g)).symm)

variable {imp : Hy Bool}

lemma Script.head [Tempo] [ExecRayAPI] (h : Script p W o l) (v : Seat p W o s t x k) :
    Comp P W (note l imp 0 (s,t,x,k)) := by
  simp only [note_zero]
  exact comp_cmul (comp_bool (h.take (h.board v)) .one_complex) (h.badge_comp v)

/-! ## Executing the transport series

The coefficients of this series are computed recursively.
Differentiations (`res`, seam jump) use the jet bounds we proved
for the short wave symbols.
-/

section
omit [Gait]

local notation "tinyBudget" => Budget.level TicketLvl

/-- Stencil controlling the differentiation in a wave residual. -/
structure Stencil (p : Precision) (W : Work) (n : ℕ)
    (f : Var (V 4 → Mtx)) (z : Var (V 4)) : Prop where
  jet [Point] : Active W → ∀ d : Hy (V 4), ‖d‖ ≺[tinyBudget] 1 →
    JetAt (plan p).poly n 1 f (z + d)
  play (d : Var (V 4)) : Comp (plan p) W d →
    (∀ [Point], Active W → ‖d‖ ≺[tinyBudget] 1) →
    Comp (plan p) W (f (z+d))

namespace Stencil
variable {n : ℕ} {f : Var (V 4 → Mtx)}

lemma value (h : Stencil p W n f z) : Comp P W (f z) := by
  simpa only [add_zero] using h.play 0 .zero (fun _ => by simp only [norm_zero]; ugrow [])

lemma partials (h : Stencil p W (n+1) f z) (one : 1 ≤ n) (i : Fin 4) :
    Stencil p W n (pd i f) z where
  jet a d e := (h.jet a d e).pd i
  play d c e := by
    refine Comp.fderiv f (.spike i) ?_ ?_
    · intro _ a y b
      change ‖y‖ ≺[tinyBudget] 1 at b
      simpa only [add_assoc] using
        (h.jet a (d+y) (by vgrow [e a,b])).of_le
          (show Ev (2 ≤ n+1) from .of_forall (by omega))
    · intro y b g
      simpa only [add_assoc] using
        h.play (d+y) (c.add b) (fun a => by vgrow [e a,g a])

lemma residual (h : Stencil p W 3 f z) (c : Comp P W (l z)) :
    Comp P W (res l f z) := by
  unfold res boxJet hess
  have d (i : Fin 4) := h.partials (by decide) i
  have b (i : Fin 4) : Comp P W ((l z).toComplex.b i) :=
    comp_cast (c.snd.fst.app i)
  have r : Comp P W (l z).toComplex.c := comp_cast c.snd.snd
  exact .neg (.add
    (.sum_univ _ fun i => .sum_univ _ fun j =>
      (c.fst.entry i j).smul ((d j).partials (by decide) i).value)
    (.add (.sum_univ _ fun i => (b i).mat_mul (d i).value) (r.mat_mul h.value)))

end Stencil

end

/-- Execution at all seats and on all refinements. -/
def Played (p : Precision) (W : Work) (o : Var ℝ) (l : Var Coeff)
    (imp : Hy Bool) (j : Hy ℕ) : Prop :=
  ∀ {U : Work} {s t : Var ℝ} {x k : Var (V 3)}, U ⊒[model] W →
    Seat p U o s t x k → Comp (plan p) U (note l imp j (s,t,x,k))

variable {j : Hy ℕ}

lemma seat_iff :
    Seat p W o s t x k ↔
      Comp P W (s - o) ∧ Comp P W (t - o) ∧ Comp P W x ∧ Comp P W k ∧
      (∀ [Point], Active W → Brief s t) ∧ (∀ [Point], Active W → ‖k‖ ≐[sm] 1) := by
  constructor <;> rintro ⟨a,b,c,d,e,f⟩ <;> exact ⟨a,b,c,d,e,f⟩

private lemma local_played : Local (P).k
    (fun j => Ev (j ≤ penDepth) → Played p W o l imp j) := by
  simp only [Played,seat_iff,Brief]
  show_local
  · exact (P).early.le
  all_goals exact p.max

omit [Session] [Gait] in
lemma precision_depth (p : Precision) : Std p.level penDepth :=
  ((std_giant (by decide)).mono ((show _ ≤ ReaderLvl from by decide).trans p.min)).map (10 * ·)

lemma Played.mono (g : Played p W o l imp j) (r : U ⊒[model] W) :
    Played p U o l imp j :=
  fun r' => g (r'.trans r)

omit [Session] [Gait] in
lemma space_three (hj : Ev (j ≤ penDepth)) : Ev (3+1 + 2*j ≤ paper) := by
  filter_upwards [hj,depth_small] with _ a b
  unfold paper margin
  omega

omit [Session] in
lemma Brief.jiggle {s t : Hy ℝ} {x : Hy (V 3)} {d : Hy (V 4)}
    (v : Brief s t) (e : ‖d‖ ≺[Budget.level TicketLvl] 1) :
    Brief s ((tx t x + d) 0) := by
  refine v.move (by simp only [sub_self,norm_zero]; ugrow []) ?_
  simp only [Pi.add_apply,tx_zero,add_sub_cancel_left]
  have a : ‖d‖ ≺[sm] 1 := fun g => e (g.mono (Budget.level_mono YY_le_TicketLvl))
  have b : Ev (‖d 0‖ ≤ ‖d‖) := .of_forall (norm_le_pi_norm d 0)
  ugrow [a,b]

variable [Tempo]

namespace Script

section
variable (h : Script p W o l) (g : Played p W o l imp j) (hj : Ev (j ≤ penDepth))
    (v : Seat p W o s t x k)
include h g hj v

/-- To advance the transport series, we will have to differentiate
`note` (the term we know how to compute) at the output event.
This sets up the stencil. The brief span condition allows
infinitesimal perturbations, so we can compute also at the nearby
events required by the stencil. -/
lemma stencil : Stencil p W 3 (note l imp j ∘ weave s k) (tx t x) where
  jet a d e := by
    have := session_ok.fact
    let z : Hy (V 4) := tx t x + d
    have b : Hue ivory 3 0 (fun w => note l imp j w.2) ((0:ℝ),s,z 0,sp z,k) := by
      simpa only [toll,ivory,mul_zero,neg_zero] using
        (h.plain a s).phrase (x := sp z) (imp := imp)
          (depth_std.of_le hj) (space_three hj) ((v.d a).jiggle (x := x) e) (v.hk a)
    exact (b.pull (.prod .const (.weave .const .const .id))).plan_jet p
  play d c e :=
    g .rfl
      { v with
        d := fun a => (v.d a).jiggle (e a)
        ct := by simpa only [Pi.add_apply, tx_zero] using comp_add_rel v.ct (c.app 0)
        cx := by simpa only [sp_add, sp_tx] using v.cx.add (comp_sp c) }

lemma react_comp : Comp P W (react l (note l imp j) (s,t,x,k)) := by
  unfold react
  exact (h.stencil g hj v).residual (h.value (comp_tx v.ct v.cx))

lemma fault_comp : Comp P W (fault (note l imp j) (s,t,x,k)) := by
  unfold fault tap
  exact .add ((h.stencil g hj v).partials (by decide) 0).value
    (comp_bar ((h.stencil g hj v.neg).partials (by decide) 0).value)

variable [ExecRayAPI]

lemma repair_comp : Comp P W (repair l imp j (s,t,x,k)) :=
  comp_bool (.neg (comp_cmul (h.take v) (h.fault_comp g hj v))) .zero

lemma feed_comp : Comp P W (loaded l imp j (s,t,x,k)) := by
  have r := h.arrive v
  have b := v.move r.cx
  simp only [load_eq]
  exact comp_cmul (h.token r.ck r.hk r.ct r.cx)
    ((h.badge_inv b).mat_mul (h.react_comp g hj b))

end

section
variable (h : Script p W o l) (g : Played p W o l imp j) (hj : Ev (j+1 ≤ penDepth))
    (v : Seat p W o s t x k)
include h hj v

lemma feed_jet [Point] (a : Active W) (u : Hy ℝ) (hu : Ev (u ∈ Icc (0:ℝ) 1)) :
    JetAt (P).poly 1 1 (fun u => loaded l imp j (s,Loop.line s t u,x,k)) u := by
  have := session_ok.fact
  have b : Hue ivory 1 0 (fun w => loaded l imp j w.2) ((0:ℝ),s,Loop.line s t u,x,k) := by
    simpa only [toll,ivory,mul_zero,neg_zero] using
      (h.plain a s).loaded_hue (x := x) (imp := imp) (j := j) (m := 1)
        (depth_std.of_le (hj.mono fun e => (Nat.le_succ _).trans e))
        ((space_three hj).mono fun _ => by omega)
        ((v.d a).line hu) (v.hk a)
  have d : Edge ivory 1 (Loop.line s t) u :=
    (Loop.line_edge (v.d a).soon (unitLim hu)).pull (.prod .const (.prod .const .id))
  exact (b.pull (.prod .const (.prod .const (.prod d .const)))).plan_jet p

include g
variable [ExecRayAPI]

/-- Quadrature for the ray integral of the residual source.
This, and the seam jump repair, give the next correction. -/
lemma preload_comp : Comp P W (preload l imp j (s,t,x,k)) := by
  have e := hj.mono fun b => (Nat.le_succ _).trans b
  unfold preload
  refine .sub (h.repair_comp g e v.now) (v.duration.smul
    (.intervalIntegral_jet .zero .one _ ?_ ?_))
  · simp only [uIcc_of_le zero_le_one]
    exact fun a => h.feed_jet hj v a
  · simp only [uIcc_of_le zero_le_one]
    intro U r u c d
    exact (h.mono r).feed_comp (g.mono r) e
      { v.mono r with
        d := fun a => (v.d (a.up r)).line (d.ev a)
        ct := (v.mono r).line c }

omit v in
lemma next_comp : Played p W o l imp (j+1) := by
  intro U s t x k r v
  have a := h.mono r
  simp only [note_succ]
  exact (a.badge_comp v).mat_mul (a.preload_comp (g.mono r) hj (a.board v))

end

lemma play [ExecRayAPI] (h : Script p W o l) (hj : Ev (j ≤ penDepth)) :
    Played p W o l imp j := by
  refine local_played.induction ?_ ?_ j ((precision_depth p).of_le hj) hj
  · intro _ _ _ _ _ _ r v
    exact (h.mono r).head v
  · intro _ _ g hj
    exact h.next_comp (g (hj.mono fun e => (Nat.le_succ _).trans e)) hj

end Script

/-! ## Subpower frequencies -/

omit [Session] [Gait] [Tempo] in
lemma roll_scale {l : Coeff} {s t r : ℝ} {x k : V 3} (hr : 0 < r) :
    roll l (s,t,x,r • k) = roll l (s,t,x,k) := by
  simp only [roll,label_smul hr]

variable [Cal.Device] {i : Var ℤ}

namespace Script
variable (h : Script p W (cal.time i) l) (v : CartVisit p W i s t x k)

local notation "k'" => ‖k‖⁻¹ • k

include v
section
omit [Tempo]

lemma pos : Here W (0 < ‖k‖) :=
  .of fun a => (look (v.asking a)).ne.mono norm_pos_iff.mpr

lemma unscale : Here W (‖k‖ • k' = k) :=
  here_all (smul_inv_smul₀ (¿(pos v)).ne' k)

lemma inv_norm : Comp P W ‖k‖⁻¹ :=
  v.k.norm.inv fun a => (look (v.asking a)).band.2.mono p.sub_le

lemma seat : Seat p W (cal.time i) s t x k' where
  cs := v.s
  ct := v.t
  cx := v.x
  ck := (inv_norm v).smul v.k
  d a := (look (v.asking a)).d
  hk a := by
    have b : Ev (‖k'‖ = 1) := ((pos v).ev a).mono (by
      intro _ e
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr e.le),inv_mul_cancel₀ e.ne'])
    ugrow [b]

end
include h

lemma stance : Here W (Stanza l s t k) :=
  .of fun a => (h.room a _).stanza ((seat v).d a) (look (v.asking a)).ne

variable [ExecRayAPI]

lemma address : Comp P W (label l (s,t,x,k)) :=
  (h.ticket (seat v)).congr (here_all label_smul (inv_pos.mpr ¿(pos v)))

lemma arrival : Comp P W ((tone l).p s t x k) := by
  have r := h.travel ((seat v).move (h.address v))
  exact (v.k.norm.smul r.snd).congr (here_all by
    dsimp only
    rw [(¿(h.stance v)).mom]
    let e := (label l (s,t,x,k),k')
    change (rescale ‖k‖ (ray (met l) s e t)).2 = _
    rw [← ray_rescale (¿(pos v)), show rescale ‖k‖ e = (label l (s,t,x,k),k) from
      Prod.ext rfl (¿(unscale v))])

lemma sound : Comp P W (tone l s t x k) :=
  (comp_dot (h.address v) v.k).congr (here_all tone_eq.symm)

lemma J : Comp P W ((tone l).J s t x k) := by
  have b : Comp P W (roll l (s,t,x,k)) :=
    (h.det (seat v)).congr (here_all roll_scale (inv_pos.mpr ¿(pos v)))
  exact b.abs.sqrt.congr (here_all (¿(h.stance v)).J.symm)

/-- Compute a term using order-one momentum. -/
lemma term (imp : Hy Bool) (hj : Ev (j ≤ penDepth)) :
    Comp P W (note l imp j (s,t,x,k)) := by
  have c := h.play (imp := imp) hj .rfl (seat v)
  exact (((inv_norm v).pow_std ((precision_depth p).of_le hj)).mul
    (comp_bool (b := imp) (inv_norm v) .one)).smul c |>.congr (here_all by
      dsimp only
      rw [← note_smul (¿(pos v)), (¿(unscale v))])

lemma music {w : Var ℝ} (cw : Comp P W w) :
    Comp P W (tune l imp penDepth w⁻¹ (s,t,x,k)) := by
  simp only [tune,inv_inv]
  refine Comp.sum_range_std
    (((precision_depth p).map Nat.succ).mono (P).early.le) fun j hj => ?_
  have a := hj.mono Nat.le_of_lt_succ
  exact (cw.pow_std ((precision_depth p).of_le a)).smul (h.term v imp a)

end Script

attribute [local instance] makeMaster

lemma Script.front_exec [ExecRayAPI]
    (h : Script p W (cal.time i) (clip l))
    (v : CartVisit p W i s t x k) :
    FrontExec p W l s t x k where
  phase := h.sound v
  y := (h.address v).congr (here_all (¿(h.stance v)).pos.symm)
  p := h.arrival v
  J := h.J v
  lead imp := (h.term v imp (.of_forall (Nat.zero_le _))).congr
    (here_all (lead_eq (¿(h.stance v))).symm)

end

/-! ## Applying the drum oracle -/

open Stab

variable {o : Var ℝ} {z : Var (V 4)}

lemma sp_rel (c : Comp P W (z - tx o 0)) : Comp P W (sp z) := by
  simpa only [sp_sub,sp_tx,sub_zero] using comp_sp c

lemma spot_rel (c : Comp P W (z - tx o 0)) :
    Comp P W (spot z - tx o 0) := by
  unfold spot
  exact comp_tx (c.app 0) ((sp_rel c).clipRad_const (by norm_num) .decimal .decimal)

variable [Cal.Device] {i : Var ℤ}

lemma drum (c : Comp P W (z - tx (cal.time i) 0)) : DrumVisit p W (spot z) :=
  ⟨here_all (spot_lt _).le.trans (by norm_num), i, spot_rel c⟩

variable [Cal.Program] [Built] [Bench] [Stock] [Scope] [DrumExec]
  {τ : Var Trial} {m : Var Fld}

lemma stage_clean (ht : Trial.Feasible p W τ)
    (c : Comp P W (z - tx (cal.time i) 0)) : Comp P W (clip (clean τ) z) := by
  unfold clip clean
  exact (drum c).lin ht.req

lemma stage_dot (ht : Trial.Feasible p W τ) (hm : ReadExec p W (cal.time i) m)
    (c : Comp P W (z - tx (cal.time i) 0)) : Comp P W (dot τ m z) := by
  unfold dot clipMark clip
  exact .smul ((sp_rel (spot_rel c)).cutRad (.const _) (.const _)
    (.of_forall (by intro; norm_num)) .decimal .decimal)
    ((drum c).dlin ht.req (hm.voice (spot_rel c)))

attribute [local instance] makeGait makeTempo makeMaster

variable [Attic] [VaultOK] [DrumClean] [CleanLease]

lemma clean_script (i : Var ℤ) (ht : Trial.Feasible p W τ) :
    Script p W (cal.time i) (clip (clean τ)) where
  plain a _ := by
    have := session_ok.fact
    exact Seed.plain (ht.live a).tiny
  oracle r _ c := stage_clean (ht.mono r) c

/-! ## Computing the linearization -/

section
variable {s t w : Var ℝ} {x k : Var (V 3)}
  (v : CartVisit p W i s t x k) (ht : Trial.Feasible p W τ)
  (cw : Comp (plan p) W w)
  (hw : ∀ [Point], Active W → Ev (0 < w) ∧ w ≐[sub] hh)
  (hm : ReadExec p W (cal.time i) m)

include hw
omit [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [DrumExec]
  [Attic] [VaultOK] [DrumClean] [CleanLease] in
lemma radius_cost (p : Precision) [Point] (a : Active W) :
    w ≺[sub] 1 ∧ 1 ≲[(plan p).poly] w :=
  ⟨by ugrow [(hw a).2, session_ok.strict],
    p.hh_same.2.trans ((hw a).2.2.mono p.sub_le)⟩

local notation "baseInk" => clip (clean τ)
local notation "nib" => w • dot τ m
include ht hm

omit [DrumExec] [Attic] [VaultOK] [CleanLease] in
lemma nib_cost [Point] (a : Active W) (s : Hy ℝ) : Dye nib s 0 := by
  have := session_ok.fact
  exact (Seed.dye (ht.live a).tiny (hm.unit a)).scale (radius_cost hw p a).1.bound

include cw

lemma bent {y : Var ℝ} (cy : Comp P W y) (e : Here W (‖y‖ ≤ |w|)) :
    Script p W (cal.time i) (bend baseInk nib y) where
  plain a s := by
    have := session_ok.fact
    have g : y ≺[sub] 1 := by ugrow [(radius_cost hw p a).1, e.ev a]
    exact ((Seed.dew (ht.live a).tiny).spritz (nib_cost ht hw hm a s) g).plain gate
  oracle r _ c := (stage_clean (ht.mono r) c).add
    ((cy.mono r).smul ((cw.mono r).smul (stage_dot (ht.mono r) (hm.mono r) c)))

/-- We have to execute the variation of several quantities along
the family of operators. To realize it by finite differences,
we can call the computation for perturbed operators (`bent`),
using the estimates along the line to justify the stencil.
The step scale `w` separates this test from the precision limit. -/
lemma linearize {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [CoordSpace F]
    (f : Var (Coeff → Args → F))
    (good : ∀ [Point], Active W → Still s (s,t,x,k) f)
    (sample : ∀ l : Var Coeff, Script p W (cal.time i) l → Comp P W (f l (s,t,x,k))) :
    Comp P W (variation baseInk nib (fun l => f l (s,t,x,k))) := by
  refine Comp.fderiv_ball (fun y => f (bend baseInk nib y) (s,t,x,k))
    .one w (fun a => (radius_cost hw p a).2) ?_ ?_
  · simp only [zero_add]
    intro _ a y b
    have := session_ok.fact
    have g : Glint 0 y := glint_zero.mpr (by ugrow [p.sub_le,b])
    have d := good a (((Seed.dew (ht.live a).tiny).line gate (nib_cost ht hw hm a s)).move g)
    exact ((d.pull (.prod .id .const)).lower (.of_forall (by unfold margin; omega))).plan_jet p
  · simp only [zero_add]
    exact fun _ c e => sample _ (bent ht cw hw hm c e)

include v

lemma paint [ExecRayAPI] (imp : Hy Bool) : Comp P W (swatch τ w m imp (s,t,x,k)) := by
  have a : Comp P W (shade baseInk nib (s,t,x,k)) := by
    unfold shade
    refine linearize ht cw hw hm (fun l => (tone l).all) ?_ (fun _ h => h.sound v)
    intro _ a
    have := session_ok.fact
    exact (look (v.asking a)).tones
  have b : Comp P W (stroke baseInk nib imp penDepth w⁻¹ (s,t,x,k)) := by
    unfold stroke
    refine linearize ht cw hw hm (fun l => tune l imp penDepth w⁻¹) ?_
      (fun _ h => h.music v cw)
    intro _ a
    have := session_ok.fact
    exact (look (v.asking a)).tunes (by simpa only [inv_inv] using (radius_cost hw p a).1.bound)
  have d : Comp P W (dial baseInk nib imp penDepth w⁻¹ (s,t,x,k)) := by
    have c := (clean_script i ht).music (imp := imp) v cw
    have g := cw.inv fun a => (radius_cost hw p a).2
    unfold dial
    exact (c.add b).add ((g.mul a).smul (comp_cmul .I c))
  exact d.congr (.of fun a => filter_all _ => congrFun (swatch_eq _ ¡((hw a).1) _ _).symm _)

end

variable [ExecRayAPI]

omit [Session] in
theorem makeCartoonExec : CartoonExec where
  front := by
    intro _ _ _ _ _ _ _ _ v _ ht
    exact (clean_script _ ht).front_exec v
  swatch := by
    intro _ _ _ _ _ _ _ _ v _ ht _ cw hw _ hm imp
    exact paint v ht cw hw hm imp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeCartoonExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
