module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalFog
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Propagation of bounded variation in longitude

Reflecting proof, ADS hcell. In estimating profiles sliced at a
particular longitude one needs to control second longitude derivatives
in L¹. We use covariance and only *scalar* bounds on response maps.
This avoids extra variation norms in constructing principal states.

Main lemma `Air.sail`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

section
open ZoomCalc Ultra

variable [Zoom]

/-- A periodic input in allowed bandwidth and size. -/
structure Bolt (p : ℝ) (b : Budget) (M : K) (V : K → K) : Prop where
  ribbon : Ribbon p V
  half (x) : V (x + K.pi) = V x
  val (x) : V x ≲ₖ[b] M

def slide (V : K → K) (t x : K) := V (x+t)

/-- Controlled response as a function of a periodic input.
Size and the first two derivatives on every line suffice. -/
structure Air (p : ℝ) (b : Budget) (M : K) (G : (K → K) → K) : Prop where
  lifts {V : K → K → K} : Lifts (Function.uncurry V) → (∀ t, Bolt p b 1 (V t)) →
    Lifts (fun t => G (V t))
  test {V W} : Bolt p b 1 V → Bolt p b 1 W →
    Fog b 2 M (fun t => G (V + t • W))

def bend (f : K → K) := ∫ᶻ x, |slope (slope f) x| ∂circleZ

variable {b : Budget} {p : ℝ} {M N : K} {V W : K → K}

namespace Bolt

theorem zero : Bolt p b M 0 := ⟨.zero, fun _ => rfl, fun _ => .zero⟩

theorem mono (v : Bolt p b M V) (h : M ≲ₖ[b] N) : Bolt p b N V :=
  ⟨v.ribbon, v.half, fun x => (v.val x).trans h⟩

theorem add (v : Bolt p b M V) (w : Bolt p b M W) : Bolt p b M (V+W) :=
  ⟨v.ribbon.add w.ribbon, fun x => congrArg₂ (·+·) (v.half x) (w.half x),
    fun x => (v.val x).add (w.val x)⟩

theorem sub (v : Bolt p b M V) (w : Bolt p b M W) : Bolt p b M (V-W) :=
  ⟨v.ribbon.sub w.ribbon, fun x => congrArg₂ (·-·) (v.half x) (w.half x),
    fun x => (v.val x).sub (w.val x)⟩

theorem mul (v : Bolt p b M V) (c : K) : Bolt p b (c*M) (c • V) :=
  ⟨(Ribbon.const c).mul v.ribbon, fun x => congrArg (c * ·) (v.half x),
    fun x => .mul .rfl (v.val x)⟩

theorem small (v : Bolt p b M V) {c : K} (hc : c ≲ₖ[b] 1) : Bolt p b M (c • V) :=
  (v.mul c).mono (hc.mul_left .rfl)

theorem slide' (v : Bolt p b M V) (t) : Bolt p b M (slide V t) :=
  ⟨v.ribbon.translate t,
    fun x => by dsimp only [slide]; rw [add_right_comm, v.half], fun x => v.val _⟩

end Bolt

/-! ### Affineness to first order

On bounded inputs with small variations of size `h`, the response
preserves affine relations modulo errors of size `M*h²`. We don't
need to define or represent the actual differential. Use line
restriction for homogeneity, and the midpoint trick for additivity.
-/

namespace Air

variable [GenericTheory] [ArcTheory] [Wispy b] {G : (K → K) → K}

omit [ArcTheory] [Wispy b] in
theorem val (a : Air p b M G) (v : Bolt p b 1 V) : G V ≲ₖ[b] M := by
  simpa only [zero_smul, add_zero] using (a.test v Bolt.zero).zero_val

variable (a : Air p b M G)
include a

variable {h : K}

theorem step (hd : h ∈ delta) (ne : h ≠ 0) (v : Bolt p b 1 V) (w : Bolt p b h W) :
    G (V+W) - G V ≲ₖ[b] h*M := by
  have t := w.mul h⁻¹
  rw [inv_mul_cancel₀ ne] at t
  have d := (a.test v t).shift.val hd
  have r := KBound.mul (show h ≲ₖ[b] h from .rfl) d
  rw [← smul_eq_mul, smul_shiftZ, smul_inv_smul₀ ne, zero_smul, add_zero] at r
  exact r

omit a [GenericTheory] [ArcTheory] [Wispy b] in
theorem asK {x y : K} (hy : y ≲ₖ[b] M) (e : x=y) : x ≲ₖ[b] M := e.symm ▸ hy

private theorem chord (hd : h ∈ delta) (ne : h ≠ 0) (v : Bolt p b 1 V) (w : Bolt p b h W)
    {c : K} (hc : c ≲ₖ[b] 1) :
    (G (V + c • W) - G V) - c*(G (V+W) - G V) ≲ₖ[b] h^2*M := by
  have t := w.mul h⁻¹
  rw [inv_mul_cancel₀ ne] at t
  have ch : c*h ∈ delta := by kgrow [hd, hc, wisp_le b]
  let F (x : K) := G (V + x • (h⁻¹ • W))
  have hf : Fog b 2 M F := a.test v t
  have d := (hf.shift.dd hd).val ch
  have e := smul_ddZ (shiftZ F) h (c*h)
  rw [smul_eq_mul] at e
  have x := smul_shiftZ F (c*h)
  have y := smul_shiftZ F h
  rw [smul_eq_mul] at x y
  have goal : (F (c*h)-F 0)-c*(F h-F 0) ≲ₖ[b] h^2*M := by
    refine asK ((show c*h*(c*h-h) ≲ₖ[b] h^2 by kgrow [hc]).mul d) ?_
    karith [x, y*c, e*(c*h)]
  simpa only [F, mul_smul, smul_inv_smul₀ ne, zero_smul, add_zero] using goal

-- approximate first jet

private structure Pair (a : Air p b M G) (h : K) (V W : K → K) (d : K) : Prop where
  hd : h ∈ delta
  ne : h ≠ 0
  base : Bolt p b 1 V
  small : Bolt p b h W
  err : d - (G (V+W)-G V) ≲ₖ[b] h^2*M

variable {a} {Y : K → K} {d e : K}

private theorem Pair.smul (x : Pair a h V W d) {c} (hc : c ≲ₖ[b] 1) :
    Pair a h V (c • W) (c*d) :=
  ⟨x.hd, x.ne, x.base, x.small.small hc, asK
    ((hc.mul_left x.err).sub (a.chord x.hd x.ne x.base x.small hc)) (by karith)⟩

private theorem Pair.add (x : Pair a h V W d) (y : Pair a h V Y e) :
    Pair a h V (W+Y) (d+e) := by
  refine ⟨x.hd, x.ne, x.base, x.small.add y.small, ?_⟩
  have half : (1:K)/2 ≲ₖ[b] 1 := by kgrow []
  have t := a.chord x.hd x.ne x.base (x.small.add y.small) half
  have u := a.chord x.hd x.ne
    (x.base.add (x.small.mono (Fog.small x.hd))) (y.small.sub x.small) half
  rw [show V+W+(1/2:K) • (Y-W) = V+(1/2:K) • (W+Y) by module,
    show V+W+(Y-W)=V+Y by abel] at u
  -- g_W+g_Y−g0−g_WY = 2t−2u
  have k := (show (2:K) ≲ₖ[b] 1 by kgrow []).mul_left (t.sub u)
  exact asK ((x.err.add y.err).add k) (by karith)

private theorem Pair.sub (x : Pair a h V W d) (y : Pair a h V Y e) :
    Pair a h V (W-Y) (d-e) := by
  simpa only [sub_eq_add_neg, neg_one_smul, neg_one_mul] using
    x.add (y.smul (show (-1:K) ≲ₖ[b] 1 from KBound.rfl.neg))

private theorem Pair.flush (x : Pair a h V W d) (w : ∀ t, W t ≲ₖ[b] h^2) :
    d ≲ₖ[b] h^2*M := by
  have v := a.step (h := h^2) (by kgrow [x.hd]) (pow_ne_zero _ x.ne)
    x.base { x.small with val := w }
  simpa only [sub_add_cancel] using x.err.add v

omit [GenericTheory] [ArcTheory] [Wispy b] in
private theorem pair (hd : h ∈ delta) (ne : h ≠ 0) (v : Bolt p b 1 V) {T}
    (t : Bolt p b h (T-V)) :
    Pair a h V (T-V) (G T - G V) :=
  ⟨hd, ne, v, t, by rw [add_sub_cancel, sub_self]; exact .zero⟩

end Air

/-! ### Longitude calculus -/

theorem slide_per (v : PeriodicAngle V) : PeriodicAngle (slide V) :=
  fun t _ h => funext fun x => v.translate' x t h

theorem slide_lift (v : Lifts V) : Lifts (Function.uncurry (slide V)) :=
  (LiftsOn.id.snd.add LiftsOn.id.fst).post v

theorem slope_zero : slope 0 = 0 :=
  funext fun _ => (HasDifZ.const 0).difZ

def hop (h : K) (f : K → K) (x : K) := (f (x+h)-f x)+(f (x-h)-f x)

private theorem wig {x h z : K} (m : z ∈ Set.uIcc x (x+h)) : z-x ≲ₖ[b] h :=
  .of_abs_le (by simpa only [add_sub_cancel_left] using Set.abs_sub_left_of_mem_uIcc m)

open Filter

theorem rslope [RibbonTheory] (v : Ribbon p V) : Ribbon p (slope V) := v.deriv

theorem chordZ [IntegrationTheory] {f d : K → K} (hf : Lifts f)
    (hd : ∀ x, HasDifZ f x 1 (d x)) (x y : K) :
    ∃ t ∈ Set.uIcc x y, f y - f x = d t * (y-x) := by
  rcases lt_trichotomy x y with l|rfl|l
  · obtain ⟨t, h, e⟩ := mean_valueZ l (hf.restrict _) (fun t _ => hd t)
    exact ⟨t, Set.Icc_subset_uIcc ⟨h.1.le, h.2.le⟩, e⟩
  · exact ⟨x, Set.left_mem_uIcc, by karith⟩
  · obtain ⟨t, h, e⟩ := mean_valueZ l (hf.restrict _) (fun t _ => hd t)
    rw [Set.uIcc_comm]
    exact ⟨t, Set.Icc_subset_uIcc ⟨h.1.le, h.2.le⟩, by karith [e]⟩

section
variable [ArcTheory]

theorem rhas (v : Ribbon p V) (x) : HasDifZ V x 1 (slope V x) :=
  (v.holAt x).hasDifZ 1

theorem rshift (v : Ribbon p V) (x t) :
    HasDifZ (fun y => V (y+t)) x 1 (slope V (x+t)) := by
  have f : HasDifZ (fun y => y+t) x 1 1 := by
    simpa only [add_zero] using HasDifZ.id.add (HasDifZ.const (x := x) (v := 1) t)
  exact f.comp (v.holAt _)

theorem slope_period (v : Ribbon p V) {h} (e : ∀ x, V (x+h) = V x) (x) :
    slope V (x+h) = slope V x := by
  rw [←(rshift v x h).difZ, funext e]
  rfl

variable [RibbonTheory] [IntegrationTheory]

theorem tiny (v : Ribbon p V) (nz : M ≠ 0) :
    ∀ᶠ r in atTop, ∀ x y, y-x ≲ₖ[b] mon r → V y - V x ≲ₖ[b] M := by
  obtain ⟨t, pt⟩ := (rslope v).exists_price
  obtain ⟨m, l⟩ := exists_exact nz
  filter_upwards [eventually_gt_atTop (m-t)] with r hr x y d
  obtain ⟨z, _, e⟩ := chordZ v.lifts (rhas v) x y
  rw [e]
  kgrow [pt.apply z, l, d, hr]

theorem hop_small (v : Ribbon p V) (nz : M ≠ 0) :
    ∀ᶠ r in atTop, ∀ x,
      hop (mon r) V x - mon r^2 * slope (slope V) x ≲ₖ[b] mon r^2 * M := by
  filter_upwards [tiny (b := b) (rslope (rslope v)) nz] with r d x
  set h := mon r
  obtain ⟨z, hz, e⟩ := chordZ (v.lifts.sub (v.translate (-h)).lifts)
    (fun y => (rhas v y).sub (rshift v y (-h))) x (x+h)
  rw [add_sub_cancel_left, add_neg_cancel_right] at e
  obtain ⟨w, hw, f⟩ := chordZ (rslope v).lifts (rhas (rslope v)) z (z + -h)
  rw [add_sub_cancel_left] at f
  have t : w-x ≲ₖ[b] h :=
    Air.asK (((wig hw).trans KBound.rfl.neg).add (wig hz)) (by karith)
  refine Air.asK (KBound.rfl.mul (d x w t)) ?_
  rw [hop, sub_eq_add_neg x]
  karith [e, f*h]

variable [ElemTheory]

/-- Approximate the sign of `V` with bandwidth allowed to increase. -/
theorem signRibbon (v : Ribbon p V) {c : K} (hc : 0 < c) :
    ∃ q s, Ribbon q s ∧ (∀ x, |s x| ≤ 1) ∧ (∀ x, |V x| ≤ s x * V x + c) := by
  let T (x : K) := V x * V x + c^2
  let g (x : K) := K.sqrt (T x)
  have t : Ribbon p T := (v.mul v).add (.const _)
  have t₀ x : c^2 ≤ T x := le_add_of_nonneg_left (mul_self_nonneg _)
  have c2 := sq_pos_of_pos hc
  have tpos x := c2.trans_le (t₀ x)
  have gp x : 0 < g x := K.sqrt_pos.mpr (tpos x)
  obtain ⟨r, lr⟩ := exists_exact c2.ne'
  obtain ⟨d, dd⟩ := (rslope t).exists_price
  let q := max p (r-d)
  have l := le_max_left p (r-d)
  have sqg x : g x^2 = T x := K.sq_sqrt (tpos x).le
  have lg x : |V x| ≤ g x := by
    apply le_of_sq_le_sq _ (gp x).le
    rw [sq_abs, sqg, sq]
    exact le_add_of_nonneg_right c2.le
  let s x := V x / g x
  refine ⟨q, s, ⟨v.periodic.div (t.periodic.post _), ?_, ?_⟩, ?_, ?_⟩
  · exact v.lifts.div t.lifts.sqrt (fun x _ => (gp x).ne')
  · intro x
    have low : Low r (T x) := by kgrow [c2, t₀ x, lr]
    have dist : Set.MapsTo T (disc q x) (disc r (T x)) := by
      intro y hy
      obtain ⟨z, _, e⟩ := chordZ t.lifts (rhas t) x y
      rw [mem_disc, e]
      kgrow [dd.apply z, hy, show r-d ≤ q from le_max_right ..]
    obtain ⟨a, ax⟩ := exists_exact (tpos x).ne'
    refine ((v.mono l).hol x).div ((hol_sqrt low).comp ((t.mono l).hol x) dist)
      (p := a/2) ?_
    intro y hy
    exact ExactPrice.sqrt (by kgrow [ax, dist hy, low]) (tpos y).le
  · intro x
    rw [show s x = _ from rfl, abs_div, abs_of_pos (gp x), div_le_one (gp x)]
    exact lg x
  · intro x
    have lc : c ≤ g x := le_of_sq_le_sq (by rw [sqg]; exact t₀ x) (gp x).le
    rw [show s x = _ from rfl, div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ (gp x)]
    have e : g x^2 = V x * V x + c^2 := sqg x
    karith [e, hc*lc, gp x*lg x]

end

/-! ### Budget bounds on integrals -/

variable [GenericTheory] [Wispy b]

theorem gleam {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Pos] {F G : α → K}
    (f : IntegrableZ F μ) (g : IntegrableZ G μ)
    (pos : ∀ x ∈ μ.set, 0 ≤ G x) (h : ∀ x ∈ μ.set, F x ≲ₖ[b] G x) :
    integralZ μ F ≲ₖ[b] integralZ μ G := by
  have gap {X Y : K} (hY : 0 ≤ Y) (l : Y ≺ₖ[b] X) :
      ∃ c : K, 1 ≺ₖ[b] c ∧ 0 < c ∧ c * Y < |X| := by
    rcases eq_or_lt_of_le hY with rfl|p
    · exact ⟨mon (-1), by kgrow [wisp_le b], by kgrow [], by kgrow [l]⟩
    · exact ⟨|X|/Y/2, by kgrow [p, l], by kgrow [p, l], by kgrow [p, l]⟩
  rw [← not_kstrict]
  intro l
  obtain ⟨c, k, p, w⟩ := gap (integralZ_nonneg g pos) l
  apply w.not_ge
  refine (abs_integralZ_le_integralZ_abs f).trans ?_
  rw [← integralZ_const_mul]
  refine integralZ_mono (f.comp (g := fun x => |x|) LiftsOn.id.abs abs_zero) (g.mul_left (.const _)) ?_
  intro x hx
  kgrow [h x hx, pos x hx, p, k]

variable [IntegrationTheory]

theorem clint (v : Lifts V) : IntegrableZ V circleZ := (v.restrict _).integrableZ

theorem glow (v : Lifts V) (h : ∀ x, V x ≲ₖ[b] M) : integralZ circleZ V ≲ₖ[b] M := by
  have e := gleam (clint v) (IntegrableZ.const _ |M|) (fun _ _ => abs_nonneg _)
    (b := b) (fun x _ => (h x).trans (ksame_abs M).2)
  rw [circleZ_const] at e
  exact e.trans (.abs .rfl)

theorem rake (v : Lifts V) (p : PeriodicAngle V) (x : K) :
    saw V x ≲ₖ[b] ∫ᶻ y, |V y| ∂circleZ := by
  have t : Lifts (fun y => V (x+y)) := ((LiftsOn.const x).add .id).post v
  rw [← circleZ_translate' x (p.post (fun z => |z|)) v.abs]
  refine gleam (clint ((LiftsOn.id.sub (.const _)).mul t)) (clint t.abs)
    (fun _ _ => abs_nonneg _) ?_
  rw [circleZ_set]
  intro y hy
  kgrow [hy.1, hy.2]

variable [RibbonTheory]

theorem bend_nonneg (v : Ribbon p V) : 0 ≤ bend V :=
  integralZ_nonneg (clint (rslope (rslope v)).lifts.abs) (fun _ _ => abs_nonneg _)

variable [ArcTheory]

theorem speed (v : Ribbon p V) (x) : slope V x ≲ₖ[b] bend V := by
  have d := rslope (rslope v)
  have e : saw (slope (slope V)) x = slope V x - integralZ circleZ (slope V) :=
    (rslope v).saw_difZ x
  rw [circleZ_dif v.periodic v.lifts (rslope v).lifts (rhas v), sub_zero] at e
  rw [← e]
  exact rake d.lifts d.periodic _

omit [Wispy b] in
theorem bend_dual [ElemTheory] (v : Ribbon p V)
    (h : ∀ {q s}, Ribbon q s → (∀ x, s x ≲ₖ[b] 1) →
      (∫ᶻ x, s x * slope (slope V) x ∂circleZ) ≲ₖ[b] M) :
    bend V ≲ₖ[b] M := by
  by_contra k
  have c : 0 < bend V := by kgrow [k, bend_nonneg v]
  have d := rslope (rslope v)
  obtain ⟨q, s, sr, sv, w⟩ := signRibbon d (half_pos c)
  have le := integralZ_mono (clint d.lifts.abs)
    (clint ((sr.lifts.mul d.lifts).add (.const _))) (fun x _ => w x)
  rw [integralZ_add, circleZ_const, ← bend] at le
  have l : bend V/2 ≤ ∫ᶻ x, s x * slope (slope V) x ∂circleZ := by karith [le]
  kgrow [c, k, l, h sr (fun x => by kgrow [sv x])]

theorem slide_small (v : Bolt p b 1 V) (bv : bend V ≲ₖ[b] 1)
    {h t u : K} (e : u-t ≲ₖ[b] h) :
    Bolt p b h (slide V u - slide V t) := by
  refine { (v.slide' u).sub (v.slide' t) with val := fun x => ?_ }
  obtain ⟨y, _, k⟩ := chordZ v.ribbon.lifts (rhas v.ribbon) (x+t) (x+u)
  exact Air.asK (((speed v.ribbon y).trans bv).mul_left e)
    (by simp only [Pi.sub_apply, slide, k, add_sub_add_left_eq_sub])

/-! ### A bounded antiderivative modulo bounded errors

Given a bounded test `s`, write the (potentially large)
`s t * V'' (t+x)` as a bounded term plus the time derivative of `Z`.
It's bounded as a functional of x in just the requisite way:
`Z t` is itself an allowed input.
-/

private theorem correction (v : Bolt p b 1 V) (bv : bend V ≲ₖ[b] 1)
    {q s} (r : Ribbon q s) (sv : ∀ t, s t ≲ₖ[b] 1) :
    ∃ Z, PeriodicAngle Z ∧ Lifts (Function.uncurry Z) ∧
      (∀ t, Bolt p b 1 (Z t)) ∧
      ∀ᶠ n in atTop, ∀ t x,
        (Z (t+mon n) x - Z t x) - mon n * (s t * slope (slope V) (t+x)) ≲ₖ[b] mon n := by
  let D := slope (slope V)
  have d : Ribbon p D := rslope (rslope v.ribbon)
  let k x t := s t * D (t+x)
  have kr x : Ribbon (max q p) (k x) :=
    (r.mono (le_max_left ..)).mul ((d.translate x).mono (le_max_right ..))
  have kl x : (∫ᶻ t, |k x t| ∂circleZ) ≲ₖ[b] 1 := by
    refine KBound.trans ?_ bv
    change _ ≲ₖ[b] ∫ᶻ t, |D t| ∂circleZ
    rw [← circleZ_translate x (d.periodic.post (fun a => |a|)) d.lifts.abs]
    exact gleam (clint (kr x).lifts.abs) (clint (d.translate x).lifts.abs)
      (fun _ _ => abs_nonneg _) (fun t _ => ((sv t).mul_left (ksame_abs _).2).abs)
  have km x : integralZ circleZ (k x) ≲ₖ[b] 1 :=
    (gleam (clint (kr x).lifts) (clint (kr x).lifts.abs)
      (fun _ _ => abs_nonneg _) (fun _ _ => (ksame_abs _).2)).trans (kl x)
  refine ⟨fun t x => saw (k x) t, fun t _ h => funext fun x =>
    (kr x).saw_ribbon.periodic _ h, ?_, ?_, ?_⟩
  · exact LiftsOn.integralZ_finite ((LiftsOn.id.snd.sub (.const _)).mul
      (((LiftsOn.id.fst.fst.add LiftsOn.id.snd).post r.lifts).mul
      (((LiftsOn.id.fst.fst.add LiftsOn.id.snd).add LiftsOn.id.fst.snd).post d.lifts)))
  · intro t
    refine ⟨?_, ?_, fun x => (rake (kr x).lifts (kr x).periodic _).trans (kl x)⟩
    · refine ribbon_integral
        (f := fun y x => (y-K.pi) * (s (t+y) * D (t+y+x))) ?_ ?_
      · exact (LiftsOn.id.fst.sub (.const _)).mul
          ((((LiftsOn.const t).add LiftsOn.id.fst).post r.lifts).mul
          ((((LiftsOn.const t).add LiftsOn.id.fst).add LiftsOn.id.snd).post d.lifts))
      · intro y _
        refine (Ribbon.const _).mul ((Ribbon.const _).mul ?_)
        simpa only [add_comm (t+y)] using (d.translate (t+y))
    · have half := slope_period (rslope v.ribbon) (slope_period v.ribbon v.half)
      intro x
      have ke : k (x+K.pi) = k x := by
        funext y
        simp only [k, D, ← add_assoc, half]
      simp only [ke]
  · obtain ⟨g, pg⟩ := r.exists_price
    obtain ⟨m, pm⟩ := d.exists_price
    filter_upwards [eventually_gt_atTop (-(g+m-max q p))] with n hn t x
    obtain ⟨y, hy, e⟩ := chordZ (kr x).saw_ribbon.lifts (kr x).hasDifZ_saw t (t+mon n)
    rw [add_sub_cancel_left] at e
    obtain ⟨z, _, f⟩ := chordZ (kr x).lifts (rhas (kr x)) t y
    have u : Price (g+m-max q p) (slope (k x)) := (kr x).price_deriv
      (price_pi_iff.mpr fun _ => (pg.apply _).mul (pm.apply _))
    have w : k x y - k x t ≲ₖ[b] 1 := by
      rw [f]
      kgrow [wig (b := b) hy, u.apply z, hn, wisp_le b]
    rw [e]
    change _ - _ * k x t ≲ₖ[b] _
    exact Air.asK ((w.sub (km x)).mul_left .rfl) (by karith)

namespace Air

variable {G : (K → K) → K}

private theorem trail (a : Air p b M G) (v : Bolt p b 1 V) (bv : bend V ≲ₖ[b] 1)
    {Z : K → K → K} (zb : ∀ t, Bolt p b 1 (Z t))
    {h} (hd : h ∈ delta) (ne : h ≠ 0)
    (hv : ∀ x, hop h V x - h^2 * slope (slope V) x ≲ₖ[b] h^2)
    (t : K) {s} (sv : s ≲ₖ[b] 1)
    (hz : ∀ x, (Z (t+h) x - Z t x) - h * (s * slope (slope V) (t+x)) ≲ₖ[b] h) :
    let f u := G (slide V u)
    let g u := G (slide V u + h • Z u) - f u
    s * hop h f t - (g (t+h)-g t) ≲ₖ[b] h^2*M := by
  intro f g
  have pairF {u} (d : u-t ≲ₖ[b] h) :=
    pair (a := a) hd ne (v.slide' t) (slide_small v bv d)
  have pairG {u} (d : u-t ≲ₖ[b] h) :
      Pair a h (slide V t) (h • Z u) (g u) := by
    have m := (zb u).mul h
    rw [mul_one] at m
    have w : Bolt p b h (slide V u + h • Z u - slide V t) := by
      rw [add_sub_right_comm]
      exact (slide_small v bv d).add m
    have x := (pair hd ne (v.slide' t) w).sub (pairF d)
    simpa only [sub_sub_sub_cancel_right, add_sub_cancel_left] using x
  have hp : t+h-t ≲ₖ[b] h := asK .rfl (by karith)
  have hm : t-h-t ≲ₖ[b] h := asK (.neg .rfl) (by karith)
  have ht : t-t ≲ₖ[b] h := asK .zero (by karith)
  refine ((((pairF hp).add (pairF hm)).smul sv).sub
    ((pairG hp).sub (pairG ht))).flush (fun x => ?_)
  have w : h * ((Z (t+h) x - Z t x) - h * (s * slope (slope V) (x+t))) ≲ₖ[b] h^2 := by
    rw [add_comm x t, sq]
    exact .mul .rfl (hz x)
  refine asK ((sv.mul_left (hv (x+t))).sub w) ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, slide, hop,
    ← add_assoc, ← add_sub_assoc]
  karith

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [RibbonTheory] [Wispy b] in
theorem mono (a : Air p b M G) (h : M ≲ₖ[b] N) : Air p b N G :=
  ⟨a.lifts, fun x y => (a.test x y).mono h⟩

/-- If a response is controlled on bounded inputs through two
derivatives, sliding a bounded-bend input produces bounded bend.
No operator kernels nor vector-valued measure theory are needed.

Think of TWO differences of the output with a bounded coefficient.
By line estimates this is approximately the linear response to the
corresponding second difference on the input side. The latter side
admits a bounded antiderivative (modulo bounded errors), so we
integrate by parts. We implement with difference steps chosen tiny
enough that all Taylor errors here are harmless.
-/
theorem sail [ElemTheory] (a : Air p b M G) (v : Bolt p b 1 V) (bv : bend V ≲ₖ[b] 1)
    {q} (r : Ribbon q (fun t => G (slide V t))) :
    bend (fun t => G (slide V t)) ≲ₖ[b] M := by
  by_cases e : M = 0
  · subst M
    have x : (fun t => G (slide V t)) = 0 := funext (fun t =>
      kbound_zero_iff.mp (a.val (v.slide' t)))
    rw [x, bend, slope_zero, slope_zero]
    simp only [Pi.zero_apply, abs_zero, circleZ_const]
    exact .zero
  set f : K → K := fun t => G (slide V t)
  apply bend_dual r
  intro d s sr sv
  obtain ⟨Z, zp, zl, zb, cz⟩ := correction v bv sr sv
  have vf := hop_small (b := b) r e
  have vv := hop_small (b := b) v.ribbon one_ne_zero
  simp only [mul_one] at vv
  obtain ⟨n, ⟨⟨z, wf⟩, wv⟩, npos⟩ := (((cz.and vf).and vv).and (eventually_gt_atTop 0)).exists
  set h := mon n
  have hd : h ∈ delta := by unfold h; kgrow [npos]
  have ne : h ≠ 0 := by unfold h; kgrow []
  let g t := G (slide V t + h • Z t) - f t
  have gl : Lifts g :=
    (a.lifts (V := fun t => slide V t + h • Z t)
      ((slide_lift v.ribbon.lifts).add ((LiftsOn.const h).mul zl))
      (fun t => (v.slide' t).add ((zb t).small (Fog.small hd)))).sub r.lifts
  have gp : PeriodicAngle g :=
    (((slide_per v.ribbon.periodic).add (zp.post (h • ·))).post G).sub r.periodic
  have bnd (t) :
      h^2 * (s t * slope (slope f) t) - (g (t+h)-g t) ≲ₖ[b] h^2 * M := by
    have est : s t * hop h f t - (g (t+h)-g t) ≲ₖ[b] h^2*M :=
      trail a v bv zb hd ne wv t (sv t) (z t)
    exact asK (est.sub ((sv t).mul_left (wf t))) (by karith)
  have x := glow
    (((LiftsOn.const _).mul (sr.lifts.mul (rslope (rslope r)).lifts)).sub
      (((LiftsOn.id.add (.const h)).post gl).sub gl)) bnd
  rw [integralZ_sub, integralZ_const_mul, integralZ_sub,
    circleZ_translate h gp gl, sub_self, sub_zero] at x
  kgrow [x, ne]

end Air
end

/-!
## A norm for longitudes with cusps

Reflecting proof, ADS hcell. For profile algebra and integration we use
a shorthand (`Fret`) for three levels of longitude control. We express
these using differences so we don't have to pass extra derivatives through
operations like integration.
-/

open ZoomCalc Ultra

variable [Zoom]

/-- An L¹ bound with budget. -/
structure Toll (b : Budget) (M : K) (f : K → K) : Prop where
  lifts : Lifts f
  cost : (∫ᶻ x, |f x| ∂circleZ) ≲ₖ[b] M

/-- Level 0 is pointwise control, level 1 adds Lipschitz, level 2 adds
L¹-control of second derivatives (equivalently second differences on
periodic ribbons). -/
structure Fret (b : Budget) (n : ℕ) (M : K) (f : K → K) : Prop where
  lifts : Lifts f
  val (x) : f x ≲ₖ[b] M
  step : 1 ≤ n → ∀ h x, f (x+h) - f x ≲ₖ[b] M*h
  cost : 2 ≤ n → ∀ h, Toll b (M*h^2) (hop h f)

variable {b : Budget} {m n : ℕ} {M N : K} {f g : K → K}

namespace Toll

theorem mono (h : Toll b M f) (k : M ≲ₖ[b] N) : Toll b N f := ⟨h.lifts, h.cost.trans k⟩

theorem up (h : Toll b M f) {c} (k : b ≤ c) : Toll c M f := ⟨h.lifts, h.cost.mono k⟩

theorem eq (h : Toll b M f) (e : ∀ x, g x = f x) : Toll b M g := funext e ▸ h

theorem abs (h : Toll b M f) : Toll b M (fun x => |f x|) :=
  ⟨h.lifts.abs, by simpa only [abs_abs] using h.cost⟩

theorem neg (h : Toll b M f) : Toll b M (fun x => -f x) :=
  ⟨h.lifts.neg, by simpa only [abs_neg] using h.cost⟩

theorem scale (h : Toll b M f) (c : K) : Toll b (c*M) (fun x => c*f x) :=
  ⟨(LiftsOn.const _).mul h.lifts, by
    simp only [abs_mul, integralZ_const_mul]
    exact (KBound.rfl.abs).mul h.cost⟩

theorem const {c : K} (h : c ≲ₖ[b] M) : Toll b M (fun _ => c) :=
  ⟨.const _, by rw [circleZ_const]; exact h.abs⟩

end Toll

namespace Fret

theorem mono (h : Fret b n M f) (k : M ≲ₖ[b] N) : Fret b n N f :=
  ⟨h.lifts, fun x => (h.val x).trans k,
    fun i a x => (h.step i a x).trans (k.mul .rfl),
    fun i a => (h.cost i a).mono (k.mul .rfl)⟩

theorem up (h : Fret b n M f) {c} (k : b ≤ c) : Fret c n M f :=
  ⟨h.lifts, fun x => (h.val x).mono k, fun i a x => (h.step i a x).mono k,
    fun i a => (h.cost i a).up k⟩

theorem eq (h : Fret b n M f) (e : ∀ x, g x = f x) : Fret b n M g := funext e ▸ h

theorem down (h : Fret b n M f) (k : m ≤ n) : Fret b m M f :=
  ⟨h.lifts, h.val, fun i => h.step (i.trans k), fun i => h.cost (i.trans k)⟩

theorem ofVal (l : Lifts f) (h : ∀ x, f x ≲ₖ[b] M) : Fret b 0 M f :=
  ⟨l, h, by simp, by simp⟩

theorem ofLip (l : Lifts f) (h : ∀ x, f x ≲ₖ[b] M)
    (k : ∀ a x, f (x+a) - f x ≲ₖ[b] M*a) : Fret b 1 M f :=
  ⟨l, h, fun _ => k, by simp⟩

theorem const {c : K} (h : c ≲ₖ[b] M) : Fret b n M (fun _ => c) :=
  ⟨.const _, fun _ => h, fun _ _ _ => Air.asK .zero (by karith),
    fun _ _ => (Toll.const .zero).eq (by intro; rw [hop]; karith)⟩

theorem zero : Fret b n M (fun _ => 0) := const .zero

theorem vanishes (h : Fret b n 0 f) : f = 0 :=
  funext (fun x => kbound_zero_iff.mp (h.val x))

end Fret

theorem hop_lift (l : Lifts f) (h : K) : Lifts (hop h f) :=
  (((LiftsOn.id.add (.const _)).post l).sub l).add
    (((LiftsOn.id.sub (.const _)).post l).sub l)

variable [IntegrationTheory] [GenericTheory]

namespace Toll

theorem avg (h : Toll b M f) : integralZ circleZ f ≲ₖ[b] M := by
  kgrow [h.cost, abs_integralZ_le_integralZ_abs (clint h.lifts)]

omit [GenericTheory] in
theorem translate (h : Toll b M f) (p : PeriodicAngle f) (a : K) :
    Toll b M (fun x => f (x+a)) :=
  ⟨(LiftsOn.id.add (.const _)).post h.lifts, by
    rw [circleZ_translate a (p.post _) h.lifts.abs]; exact h.cost⟩

theorem add (h : Toll b M f) (k : Toll b M g) : Toll b M (fun x => f x + g x) := by
  refine ⟨h.lifts.add k.lifts, ?_⟩
  refine (KBound.of_le (integralZ_nonneg (clint (h.lifts.add k.lifts).abs) (fun _ _ =>
    abs_nonneg _)) (integralZ_mono (clint (h.lifts.add k.lifts).abs)
    (clint (h.lifts.abs.add k.lifts.abs)) (fun _ _ => abs_add_le ..))).trans ?_
  rw [integralZ_add]
  exact h.cost.add k.cost

theorem sub (h : Toll b M f) (k : Toll b M g) : Toll b M (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

variable [Wispy b]

theorem cover (h : Toll b M f) (l : Lifts g) (k : ∀ x, g x ≲ₖ[b] f x) : Toll b M g :=
  ⟨l, (gleam (clint l.abs) (clint h.lifts.abs) (fun _ _ => abs_nonneg _)
    (fun x _ => (k x).abs.trans (ksame_abs _).2)).trans h.cost⟩

theorem ofVal (l : Lifts f) (k : ∀ x, f x ≲ₖ[b] M) : Toll b M f :=
  (const .rfl).cover l k

theorem mul (h : Toll b N f) (l : Lifts g) (k : ∀ x, g x ≲ₖ[b] M) :
    Toll b (M*N) (fun x => g x * f x) :=
  (h.scale M).cover (l.mul h.lifts) (fun x => (k x).mul .rfl)

end Toll

namespace Fret

theorem add (h : Fret b n M f) (k : Fret b n M g) : Fret b n M (fun x => f x + g x) :=
  ⟨h.lifts.add k.lifts, fun x => (h.val x).add (k.val x),
    fun i a x => Air.asK ((h.step i a x).add (k.step i a x)) (by karith),
    fun i a => ((h.cost i a).add (k.cost i a)).eq (by intro; simp only [hop]; karith)⟩

theorem sub (h : Fret b n M f) (k : Fret b n M g) : Fret b n M (fun x => f x - g x) :=
  ⟨h.lifts.sub k.lifts, fun x => (h.val x).sub (k.val x),
    fun i a x => Air.asK ((h.step i a x).sub (k.step i a x)) (by karith),
    fun i a => ((h.cost i a).sub (k.cost i a)).eq (by intro; simp only [hop]; karith)⟩

theorem neg (h : Fret b n M f) : Fret b n M (fun x => -f x) := by
  simpa only [zero_sub] using zero.sub h

theorem sum {ι : Type*} {s : Finset ι} {u : ι → K → K}
    (h : ∀ i ∈ s, Fret b n M (u i)) : Fret b n M (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Wispy b]

theorem mul (h : Fret b n M f) (k : Fret b n N g) :
    Fret b n (M*N) (fun x => f x * g x) := by
  refine ⟨h.lifts.mul k.lifts, fun x => (h.val x).mul (k.val x), ?_, ?_⟩
  · intro i a x
    rw [show _ - _ = f x * (g (x+a) - g x) + g (x+a) * (f (x+a) - f x) by karith]
    kgrow [h.step i a x, k.step i a x, h.val x, k.val (x+a)]
  · intro i a
    have t := ((k.cost i a).mul h.lifts h.val)
    have u := ((h.cost i a).mul k.lifts k.val)
    rw [← mul_assoc] at t
    rw [← mul_assoc, mul_comm N M] at u
    let c r x := (f (x+r)-f x) * (g (x+r)-g x)
    have v (r) (hr : r ≲ₖ[b] a) : Toll b (M*N*a^2) (c r) := by
      have j : 1 ≤ n := by omega
      refine Toll.ofVal ((((LiftsOn.id.add (.const r)).post h.lifts).sub h.lifts).mul
        (((LiftsOn.id.add (.const r)).post k.lifts).sub k.lifts)) ?_
      intro x
      exact ((h.step j r x).mul (k.step j r x)).trans (by kgrow [hr])
    refine ((t.add u).add ((v a .rfl).add (v (-a) (.neg .rfl)))).eq ?_
    intro x
    simp only [hop, c, sub_eq_add_neg]
    karith

end Fret

/-! ### Integration -/

omit [GenericTheory] in
theorem Fret.translate (h : Fret b n M f) (hp : PeriodicAngle f) (t) :
    Fret b n M (fun x => f (x+t)) := by
  refine ⟨(LiftsOn.id.add (.const _)).post h.lifts, fun x => h.val _,
    fun i a x => by simpa only [add_right_comm x t a] using h.step i a (x+t),
    fun i a => ?_⟩
  have p : PeriodicAngle (hop a f) := by
    intro x k hk
    simp only [hop, sub_eq_add_neg, hp _ hk, add_right_comm x (2*K.pi*k)]
  exact ((h.cost i a).translate p t).eq (by
    intro x
    simp only [hop, sub_eq_add_neg, add_right_comm _ _ t])

variable [Wispy b]

section

variable {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Finite] [μ.Pos]
  {F : K → α → K} {w : α → K}

theorem cash_le (l : LiftsOn (Function.uncurry F) (Set.univ ×ˢ μ.set)) :
    (∫ᶻ t, |integralZ μ (F t)| ∂circleZ) ≤ ∫ᶻ x, ∫ᶻ t, |F t x| ∂circleZ ∂μ := by
  have ll : Lifts (fun t => integralZ μ (F t)) := LiftsOn.integralZ_finite l
  have la : Lifts (fun t => ∫ᶻ x, |F t x| ∂μ) := LiftsOn.integralZ_finite l.abs
  have le := integralZ_mono (clint ll.abs) (clint la)
    (fun t _ => abs_integralZ_le_integralZ_abs (show IntegrableZ (F t) μ from
      (l.comp ((LiftsOn.const t).pair .id) (fun _ h => ⟨trivial, h⟩)).integrableZ))
  rw [integralZ_swap_finite (f := fun t x => |F t x|)
    (l.abs.mono (fun _ h => ⟨trivial, h.2⟩))] at le
  exact le

theorem toll_integral (l : LiftsOn (Function.uncurry F) (Set.univ ×ˢ μ.set))
    (h : ∀ x ∈ μ.set, Toll b (w x) (fun t => F t x)) (lw : LiftsOn w μ.set) :
    Toll b (∫ᶻ x, |w x| ∂μ) (fun t => integralZ μ (F t)) := by
  have ll : Lifts (fun t => integralZ μ (F t)) := LiftsOn.integralZ_finite l
  have le := cash_le l
  refine ⟨ll, (KBound.of_le (integralZ_nonneg (clint ll.abs) (fun _ _ => abs_nonneg _))
    le).trans (gleam ?_ lw.abs.integrableZ (fun _ _ => abs_nonneg _)
      (fun x hx => (h x hx).cost.trans (ksame_abs _).2))⟩
  exact (LiftsOn.integralZ_finite
    (l.abs.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ h => ⟨trivial, h.1⟩))).integrableZ

theorem fret_integral (l : LiftsOn (Function.uncurry F) (Set.univ ×ˢ μ.set))
    (h : ∀ x ∈ μ.set, Fret b n (w x) (fun t => F t x)) (lw : LiftsOn w μ.set) :
    Fret b n (∫ᶻ x, |w x| ∂μ) (fun t => integralZ μ (F t)) := by
  have s (t) : LiftsOn (F t) μ.set :=
    l.comp ((LiftsOn.const t).pair .id) (fun _ h => ⟨trivial, h⟩)
  refine ⟨LiftsOn.integralZ_finite l, fun t => gleam (s t).integrableZ lw.abs.integrableZ
    (fun _ _ => abs_nonneg _) (fun x hx => ((h x hx).val t).trans (ksame_abs _).2),
    ?_, ?_⟩
  · intro i a t
    rw [← integralZ_sub]
    refine (gleam ((s (t+a)).sub (s t)).integrableZ
      ((lw.mul (.const a)).abs.integrableZ)
      (fun _ _ => abs_nonneg _) (fun x hx => ((h x hx).step i a t).trans (ksame_abs _).2)).trans ?_
    simp only [abs_mul, integralZ_mul_const]
    exact .mul .rfl (.abs .rfl)
  · intro i a
    have lt : LiftsOn (fun z => hop a (fun t => F t z.2) z.1) (Set.univ ×ˢ μ.set) :=
      ((l.comp ((LiftsOn.id.fst.add (.const a)).pair LiftsOn.id.snd)
        (fun _ h => ⟨trivial, h.2⟩)).sub l).add
        ((l.comp ((LiftsOn.id.fst.sub (.const a)).pair LiftsOn.id.snd)
          (fun _ h => ⟨trivial, h.2⟩)).sub l)
    have v := toll_integral (F := fun t x => hop a (fun y => F y x) t) lt
      (fun x hx => (h x hx).cost i a) (lw.mul (.const _))
    simpa only [abs_mul, abs_of_nonneg (sq_nonneg a), integralZ_mul_const, hop,
      integralZ_add, integralZ_sub] using! v

end

omit [GenericTheory] in
theorem meltZ (l : Lifts f) (m : Lifts g) (d : ∀ x, HasDifZ f x 1 (g x)) (x a : K) :
    f (x+a) - f x = a * ∫ᶻ t, g (x+a*t) ∂unitZ := by
  rw [← integralZ_eq_sub (l.restrict _) (m.restrict _) (fun x _ => d x),
    boxZ_eq_unitZ (m.restrict _)]
  have e (t) : Cart.boxMap x (x+a) t = x + ((x+a)-x)*t :=
    Cart.coord_boxMap x (x+a) t ()
  simp only [Cart.content_k, e, add_sub_cancel_left, smul_eq_mul]

theorem melt_le (l : Lifts f) (d : ∀ x, HasDifZ f x 1 (g x))
    (p : PeriodicAngle g) (m : Lifts g) (a : K) :
    (∫ᶻ x, |f (x+a)-f x| ∂circleZ) ≤ |a| * ∫ᶻ x, |g x| ∂circleZ := by
  simp only [meltZ l m d, abs_mul, integralZ_const_mul]
  refine mul_le_mul_of_nonneg_left ((cash_le
    ((LiftsOn.id.fst.add ((LiftsOn.const a).mul LiftsOn.id.snd)).post m)).trans ?_)
    (abs_nonneg _)
  have e (t) := circleZ_translate (a*t) (p.post (fun z => |z|)) m.abs
  simp only [e, unitZ_const, le_refl]

section
variable [ArcTheory] [RibbonTheory] {p : ℝ}

theorem hop_le (r : Ribbon p f) (a) :
    (∫ᶻ x, |hop a f x| ∂circleZ) ≤ bend f * a^2 := by
  have s := rslope r
  have d := rslope s
  have t := melt_le s.lifts (rhas s) d.periodic d.lifts (-a)
  have u := melt_le ((r.translate (-a)).lifts.sub r.lifts)
    (fun x => (rshift r x (-a)).sub (rhas r x))
    ((s.periodic.translate (-a)).sub s.periodic)
    ((s.translate (-a)).lifts.sub s.lifts) a
  have e x :
      hop a f x = -((f (x+a + -a)-f (x+a)) - (f (x + -a)-f x)) := by
    rw [hop, add_neg_cancel_right, sub_eq_add_neg x a]
    karith
  simp only [e, abs_neg]
  refine u.trans ((mul_le_mul_of_nonneg_left t (abs_nonneg _)).trans ?_)
  rw [abs_neg, ← mul_assoc, ← sq, sq_abs, mul_comm]
  exact le_rfl

theorem hop_sq_le (r : Ribbon p f) (s : ∀ x, |slope f x| ≤ M) {a} (ha : 0 ≤ a) :
    (∫ᶻ x, hop a f x ^ 2 ∂circleZ) ≤ 2*M*bend f*a^3 := by
  have d (a x) : |f (x+a)-f x| ≤ M * |a| := by
    obtain ⟨z, _, e⟩ := chordZ r.lifts (rhas r) x (x+a)
    rw [e, add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_right (s _) (abs_nonneg _)
  have v x : |hop a f x| ≤ 2*M*a := by
    rw [hop, sub_eq_add_neg x]
    refine (abs_add_le ..).trans ((add_le_add (d ..) (d ..)).trans ?_)
    rw [abs_neg, abs_of_nonneg ha]
    karith
  have l := hop_lift r.lifts a
  have t x : hop a f x ^ 2 ≤ 2*M*a*|hop a f x| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (v _) (abs_nonneg _)
  have w := integralZ_mono (clint (l.pow 2)) (clint ((LiftsOn.const _).mul l.abs))
    (fun x _ => t x)
  rw [integralZ_const_mul] at w
  exact w.trans ((mul_le_mul_of_nonneg_left (hop_le r a)
    ((abs_nonneg _).trans (v 0))).trans (by karith))

omit [Wispy b] in
theorem toll_hop (r : Ribbon p f) (h : bend f ≲ₖ[b] M) (a) :
    Toll b (M*a^2) (hop a f) := by
  have l := hop_lift r.lifts a
  exact ⟨l, (KBound.of_le (integralZ_nonneg (clint l.abs) (fun _ _ => abs_nonneg _))
    (hop_le r a)).trans (h.mul .rfl)⟩

theorem fret_bend (r : Ribbon p f) (v : ∀ x, f x ≲ₖ[b] M) (h : bend f ≲ₖ[b] M) :
    Fret b n M f := by
  refine ⟨r.lifts, v, ?_, fun _ => toll_hop r h⟩
  intro _ a x
  obtain ⟨z, _, e⟩ := chordZ r.lifts (rhas r) x (x+a)
  rw [e, add_sub_cancel_left]
  exact ((speed r z).trans h).mul .rfl

namespace Fret

omit [GenericTheory] [Wispy b] in
theorem speed' (h : Fret b n M f) (r : Ribbon p f) (i : 1 ≤ n) (x) :
    slope f x ≲ₖ[b] M := by
  by_cases e : M = 0
  · subst M
    rw [h.vanishes, slope_zero]
    exact .zero
  obtain ⟨d, hd⟩ := (tiny (b := b) (rslope r) e).exists
  obtain ⟨z, hz, t⟩ := chordZ r.lifts (rhas r) x (x+mon d)
  rw [add_sub_cancel_left] at t
  have hz := Set.abs_sub_left_of_mem_uIcc hz
  rw [add_sub_cancel_left] at hz
  have a := h.step i (mon d) x
  rw [t] at a
  have az : slope f z ≲ₖ[b] M := by kgrow [a]
  exact Air.asK (az.sub (hd x z (.of_abs_le hz))) (by karith)

theorem bend' (h : Fret b n M f) (r : Ribbon p f) (i : 2 ≤ n) :
    bend f ≲ₖ[b] M := by
  by_cases e : M = 0
  · subst M
    simp only [h.vanishes, bend, slope_zero, Pi.zero_apply, abs_zero, circleZ_const]
    exact .zero
  obtain ⟨d, hd⟩ := (hop_small (b := b) r e).exists
  rw [mul_comm _ M] at hd
  have t := (h.cost i _).sub (Toll.ofVal ((hop_lift h.lifts _).sub
    ((LiftsOn.const _).mul (rslope (rslope r)).lifts)) hd)
  have w := t.cost
  simp only [sub_sub_cancel, abs_mul, integralZ_const_mul] at w
  unfold bend
  kgrow [w]

end Fret

end

/-! ### Derivative absorption -/

omit [Wispy b] in
private theorem toll_dual (l : Lifts f)
    (h : ∀ s, Lifts s → (∀ x, s x ≲ₖ[b] 1) →
      (∫ᶻ x, s x * f x ∂circleZ) ≲ₖ[b] M) : Toll b M f := by
  let I := ∫ᶻ x, |f x| ∂circleZ
  refine ⟨l, ?_⟩
  change I ≲ₖ[b] M
  have j : 0 ≤ I := integralZ_nonneg (clint l.abs) (fun _ _ => abs_nonneg _)
  by_contra k
  let c := I/2
  have p : 0 < c := by unfold c; kgrow [j, k]
  have pos x := add_pos_of_nonneg_of_pos (abs_nonneg (f x)) p
  let s x := f x / (|f x| + c)
  have ls : Lifts s := l.div (l.abs.add (.const _)) (fun x _ => (pos x).ne')
  have w x : |f x| - c ≤ s x * f x := by
    unfold s
    rw [div_mul_eq_mul_div, le_div_iff₀ (pos _)]
    karith [sq_abs (f x), p*p]
  have e := integralZ_mono (clint (l.abs.sub (.const c))) (clint (ls.mul l))
    (fun x _ => w x)
  rw [integralZ_sub, circleZ_const] at e
  change I - I/2 ≤ _ at e
  rw [sub_half] at e
  kgrow [j, k, e, h s ls (fun x => by unfold s; kgrow [p])]

variable [ArcTheory]

omit [IntegrationTheory] in
private theorem softArc (a : Arc f) (v : ∀ t ∈ delta, f t ≲ₖ[b] M)
    {η : K} (he : η ∈ delta) {z} (d : HasDifZ f 0 η z) : z ≲ₖ[b] M := by
  have q : Fog thin 1 M f := Fog.of_thin a (fun t h =>
    by rw [Cart.size_k]; exact ((v t h).mono (wisp_le b)).abs)
  have r : z = η * difZ f 0 1 :=
    d.difZ.symm.trans ((a.atZ zero_mem_delta).difZ_eq_smul η)
  rw [r]
  kgrow [he, q.deriv.zero_val]

private theorem toll_arc {F : K → K → K}
    (a : ∀ x, Arc (fun t => F t x)) (v : ∀ t ∈ delta, Toll b M (F t))
    {η : K} (he : η ∈ delta) (l : Lifts g)
    (d : ∀ x, HasDifZ (fun t => F t x) 0 η (g x)) :
    Toll b M g := by
  apply toll_dual l
  intro s ls sv
  have y x (_ : x ∈ circleZ.set) : Arc (fun t => s x * F t x) :=
    (Arc.const _).mul (a x)
  have t t ht := ((v t ht).mul ls sv)
  simp only [one_mul] at t
  apply softArc (arc_integralZ y (fun x h => clint (t x h).lifts)) (fun x h => (t x h).avg) he
  have h := hasDifZ_integralZ_arc η y (fun x h => clint (t x h).lifts) zero_mem_delta
  have e x : difZ (fun t => s x * F t x) 0 η = s x * g x := by
    simpa using ((HasDifZ.const (s x)).mul (d x)).difZ
  simpa only [e] using h

theorem fret_arc {F : K → K → K}
    (a : ∀ x, Arc (fun t => F t x)) (v : ∀ t ∈ delta, Fret b n M (F t))
    {η : K} (he : η ∈ delta) (l : Lifts g)
    (d : ∀ x, HasDifZ (fun t => F t x) 0 η (g x)) :
    Fret b n M g :=
  ⟨l, fun x => softArc (a x) (fun _ h => (v _ h).val x) he (d x),
    fun i c x => softArc ((a _).sub (a x))
      (fun _ h => (v _ h).step i c x) he ((d _).sub (d _)),
    fun i c => toll_arc (F := fun t => hop c (F t))
      (fun _ => ((a _).sub (a _)).add ((a _).sub (a _)))
      (fun _ h => (v _ h).cost i c)
      he (hop_lift l _) (fun _ => ((d _).sub (d _)).add ((d _).sub (d _)))⟩

variable [RibbonTheory] {p : ℝ}

theorem Fret.absorb (h : Fret b n M f) (r : Ribbon p f)
    {c : K} (hc : High p c) :
    Fret b n M (fun x => c * slope f x) := by
  refine fret_arc (F := fun t x => f (x+t*mon p)) (η := c / mon p) ?_
    (fun _ _ => h.translate r.periodic _) (by kgrow [hc])
    ((LiftsOn.const _).mul (rslope r).lifts) ?_
  · intro x
    exact r.hol x ((Arc.const _).add (.id |>.mul (.const _)))
      (fun t ht => by rw [mem_disc, add_sub_cancel_left]; kgrow [ht])
  · intro x
    have d : HasDifZ (fun t => x + t*mon p) 0 (c/mon p) c := by
      simpa only [zero_add, zero_mul, add_zero, div_mul_cancel₀ _ (mon_pos p).ne'] using
        (HasDifZ.const x).add ((HasDifZ.id (x := 0) (v := c/mon p)).mul (.const (mon p)))
    rw [slope, ← smul_eq_mul, ←(r.holAt x).difZ_eq_smul]
    simpa only [zero_mul, add_zero] using d.comp (r.holAt _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
