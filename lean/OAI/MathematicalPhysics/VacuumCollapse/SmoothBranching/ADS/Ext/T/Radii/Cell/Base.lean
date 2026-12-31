module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell.Tail

/-!
# Positive radial states and uniqueness

Here `Ground p L` says we have a pair of positive radial profiles, lying
on the translation slice prescribed by the parameters, and solving the
stationary equations of ADS (ttorus). Such pairs are unique
(`Ground.unique`) by a sliding/Wronskian argument on the line.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology

abbrev Params := (Hand2 → ℝ) × ℝ × ℝ

def Q (p : Params) := p.1
def a (p : Params) (i : Hand2) := if i = 0 then p.2.1 else 1 - p.2.1
def center (p : Params) := p.2.2

theorem a_rev (p : Params) (i : Hand2) : a p i.rev = 1 - a p i := by
  fin_cases i <;> simp [a,Fin.rev]

structure Valid (p : Params) : Prop where
  qpos (i : Hand2) : 0 < Q p i
  apos (i : Hand2) : 0 < a p i

def mass (f : Line) := money fun x => f x ^ 2

def firstMoment (f : Line) := money fun x => x * (f x ^ 2)

@[ext] structure Data where
  f : Hand2 → Line
  E : Hand2 → ℝ

def W (p : Params) (L : Data) (i : Hand2) (x : ℝ) :=
  pit (fun t => L.f i.rev t ^ 2) x - a p i * x - L.E i

structure Ground (p : Params) (L : Data) : Prop extends Valid p where
  pos (i : Hand2) (x : ℝ) : 0 < L.f i x
  normed (i : Hand2) : mass (L.f i) = 1
  sliced : firstMoment (L.f 0) = center p
  small (i : Hand2) : Tame 2 (L.f i)
  hom (i : Hand2) : Hom (fun x => Q p i * W p L i x) (L.f i)

variable {p : Params} {L K : Data}

theorem Valid.alf (h : Valid p) (i : Hand2) : 0 < 1 - a p i :=
  (a_rev p i) ▸ h.apos i.rev

def wedge (p : Params) (i : Hand2) (x : ℝ) := max x 0 - a p i * x

theorem Valid.wedge_low (h : Valid p) (i : Hand2) :
    ∃ c > 0, ∀ x, c * |x| ≤ wedge p i x := by
  refine ⟨min (a p i) (1-a p i), lt_min (h.apos i) (h.alf i),fun x => ?_⟩
  rcases le_total x 0 with e|e
  · rw [abs_of_nonpos e, wedge, max_eq_right e]
    linarith [mul_le_mul_of_nonneg_right (min_le_left (a p i) (1-a p i)) (neg_nonneg.mpr e)]
  · rw [abs_of_nonneg e, wedge, max_eq_left e]
    linarith [mul_le_mul_of_nonneg_right (min_le_right (a p i) (1-a p i)) e]

theorem tame_W (i : Hand2) (h : Tame 2 (L.f i.rev)) : Tame (-1) (W p L i) :=
  ((h.sq.pit_tame).sub (Tame.arg.scale _)).sub ((Tame.const _).mono (by decide))

theorem W_d (i : Hand2) (h : Tame 2 (L.f i.rev)) (x : ℝ) :
    HasDerivAt (W p L i) (cumul (fun t => L.f i.rev t ^ 2) x - a p i) x := by
  have e : HasDerivAt (fun x => a p i * x) (a p i) x := by
    simpa using (hasDerivAt_id' x).const_mul (a p i)
  exact ((h.sq.pit_d x).sub e).sub_const _

namespace Ground
variable (h : Ground p L) (i : Hand2)
include h

theorem ne : L.f i ≠ 0 := Function.ne_iff.mpr ⟨0,(h.pos i 0).ne'⟩

theorem wall : Tame (-1) (W p L i) := tame_W i (h.small _)

theorem discrepancy : ∃ B, ∀ x, |W p L i x - wedge p i x| ≤ B := by
  obtain ⟨C,q⟩ := (h.small i.rev).sq.bound
  refine ⟨C * bulk + |L.E i|,fun x => ?_⟩
  have u := q.pit_asym (h.small i.rev).sq.ct x
  have e := h.normed i.rev
  unfold mass at e
  rw [e, mul_one] at u
  unfold W wedge
  rw [show ∀ b c d e : ℝ, b-c-d-(e-c)=(b-e)-d by intros; ring]
  exact (abs_sub ..).trans (add_le_add_left u _)

theorem grows : Grows (W p L i) := by
  obtain ⟨B,g⟩ := h.discrepancy i
  obtain ⟨c,p,l⟩ := h.toValid.wedge_low i
  exact ⟨c,p,c+B, fun x => by unfold w; linarith [l x, (abs_le.mp (g x)).1]⟩

theorem fleeting : Fleeting (L.f i) :=
  ((h.grows i).scale (h.qpos i)).hom_fleeting (h.hom i)
    ((h.small i).mono (by decide))

theorem fleeting_d : Fleeting (deriv (L.f i)) :=
  Hom.fleeting_d (h.hom i) ((h.wall i).scale _) (h.fleeting i)

theorem bend : Bend (W p L i) (fun x => L.f i.rev x ^ 2) :=
  Bend.of (W_d i (h.small _)) (fun x => ((h.small _).sq.cumul_d x).sub_const _)

theorem slope : deriv (W p L i) = fun x => cumul (fun t => L.f i.rev t ^ 2) x - a p i :=
  funext fun x => (W_d i (h.small _) x).deriv

theorem tame_d : Tame 0 (deriv (W p L i)) := by
  rw [h.slope]
  exact ((h.small _).sq.cumul_tame).sub (Tame.const _)

theorem slope_left : Tendsto (deriv (W p L i)) atBot (𝓝 (-a p i)) := by
  rw [h.slope, ← zero_sub]
  exact (cumul_left _).sub_const _

theorem slope_right : Tendsto (deriv (W p L i)) atTop (𝓝 (1-a p i)) := by
  rw [h.slope, ← h.normed i.rev]
  exact ((h.small _).sq.cumul_right).sub_const _

end Ground

/-! ## Affine covariance -/

def zoom (p : Params) (r b : ℝ) : Params :=
  ((fun i => r^3 * Q p i), p.2.1, (center p - b)/r)

def resize (p : Params) (L : Data) (r b : ℝ) : Data where
  f i x := √r * L.f i (r*x+b)
  E i := (L.E i - (1-a p i)*b) / r

namespace Ground
variable (h : Ground p L) {r : ℝ} (hr : 0 < r) (b : ℝ)
include h hr

omit h in
theorem resize_sq (i) :
    (fun x => (resize p L r b).f i x ^ 2) = fun x => r * (L.f i (r*x+b) ^ 2) := by
  funext x
  simp [resize,mul_pow,Real.sq_sqrt hr.le]

theorem resized_W (i) (x : ℝ) :
    W (zoom p r b) (resize p L r b) i x = W p L i (r*x+b)/r := by
  have e := h.normed i.rev
  unfold mass at e
  unfold W
  rw [resize_sq hr, pit_pull (h.small i.rev).sq hr, e,
    show a (zoom p r b) i = a p i by rfl]
  simp only [resize]
  field_simp
  ring

theorem resized : Ground (zoom p r b) (resize p L r b) where
  qpos i := mul_pos (pow_pos hr _) (h.qpos i)
  apos i := h.apos i
  pos i x := mul_pos (Real.sqrt_pos.mpr hr) (h.pos ..)
  normed i := by
    have e := h.normed i
    unfold mass at *
    rw [resize_sq hr, money_scale,(h.small i).sq.money_pull hr, e]
    field_simp
  sliced := by
    have e := h.normed 0
    unfold mass at e
    change _ = (center p - b)/r
    conv_rhs => rw [← h.sliced, ← mul_one b, ← e]
    unfold firstMoment
    have s := (h.small 0).sq
    have t := (Tame.arg.mul s).sub ((s.scale b).mono (j := -1+(2+2)) (by decide))
    rw [← money_scale b, ← money_sub, div_eq_inv_mul, ← t.money_pull hr b]
    exact money_congr fun x => by
      simp only [resize,mul_pow,Real.sq_sqrt hr.le]
      ring
  small i := ((h.small i).pull hr b).scale _
  hom i := by
    refine (((h.hom i).pull r b).mul (√r)).change fun x => ?_
    dsimp only
    rw [h.resized_W hr]
    simp only [Q, zoom,resize]
    field_simp

end Ground

/-! ## Sliding -/

namespace Shift

def shift (f : Line) (r x : ℝ) := f (x-r)

def jump (p : Params) (L K : Data) (r : ℝ) (i) (x : ℝ) :=
  W p K i (x-r) - W p L i x

def rel (L K : Data) (r : ℝ) (i) (x : ℝ) :=
  shift (K.f i) r x / L.f i x - 1

def flux (L K : Data) (r : ℝ) (i : Hand2) : Line :=
  wr (shift (K.f i) r) (L.f i)

private theorem bend {f g} (h : Bend f g) (r : ℝ) :
    Bend (shift f r) (shift g r) := by
  simpa only [shift, one_mul,one_pow,sub_eq_add_neg] using! h.pull 1 (-r)

private theorem slope {f g} (h : Bend f g) (r x : ℝ) :
    HasDerivAt (shift f r) (deriv f (x-r)) x := by
  simpa only [shift,one_mul,mul_one,sub_eq_add_neg] using! h.pull_d 1 (-r) x

private theorem fleeting {f} (h : Fleeting f) (r : ℝ) :
    Fleeting (shift f r) := by
  simpa only [shift,one_mul,sub_eq_add_neg] using! h.pull zero_lt_one (-r)

variable (h : Ground p L) (g : Ground p K)
include h g

theorem bend_jump (r) (i) : Bend (jump p L K r i)
    (fun x => K.f i.rev (x-r)^2 - L.f i.rev x ^ 2) :=
  (bend (g.bend i) r).sub (h.bend i)

theorem deriv_jump (r) (i) : deriv (jump p L K r i) =
    fun x => deriv (W p K i) (x-r) - deriv (W p L i) x :=
  funext fun x => ((slope (g.bend i) r x).sub ((h.bend i).d x)).deriv

theorem braid (r : ℝ) : Braid (flux L K r) (jump p L K r) (rel L K r) where
  wr i := by
    have k : Hom (fun x => Q p i * W p K i (x-r)) (shift (K.f i) r) :=
      bend (g.hom i) r
    have df : Fleeting (deriv (shift (K.f i) r)) := by
      have e : deriv (shift (K.f i) r) = shift (deriv (K.f i)) r :=
        funext fun x => (slope (g.hom i) r x).deriv
      rw [e]
      exact fleeting (g.fleeting_d i) r
    have v : Tame 2 (flux L K r i) :=
      ((df 1).mul (h.fleeting i 1)).sub
        ((fleeting (g.fleeting i) r 1).mul (h.fleeting_d i 1))
    exact ⟨Hom.cross k (h.hom i) (fun x => g.pos ..) (h.pos _) (h.qpos i)
      (by simp [jump,mul_sub]), v.left, v.right⟩
  rel i := (bend (g.hom i) r).ratio_cross (h.hom i) (h.pos i) 1
  pot i := (bend_jump h g _ _).diff
  back i := by
    refine ⟨.of fun x => ?_, ?_, ?_⟩
    · refine ⟨(K.f i.rev (x-r)+L.f i.rev x) * L.f i.rev x,
        mul_pos (add_pos (g.pos ..) (h.pos ..)) (h.pos ..), ?_⟩
      convert! ((bend_jump h g r i).sec x).neg using 1
      simp only [rel, Pi.neg_apply,shift]
      field_simp [(h.pos i.rev x).ne']
      ring
    · rw [deriv_jump h g]
      simpa only [sub_self, neg_zero] using!
        (((g.slope_left i).comp (tendsto_atBot_add_const_right atBot (-r) tendsto_id)).sub
          (h.slope_left i)).neg
    · rw [deriv_jump h g]
      simpa only [sub_self, neg_zero] using!
        (((g.slope_right i).comp (tendsto_atTop_add_const_right atTop (-r) tendsto_id)).sub
          (h.slope_right i)).neg

theorem starts (i : Hand2) : ∀ᶠ r in atTop, ∀ x, 0 ≤ flux L K r i x := by
  obtain ⟨M,l⟩ := eventually_atTop.mp
    ((h.slope_right i).eventually (eventually_gt_nhds (h.toValid.alf i)))
  obtain ⟨N,k⟩ := eventually_atBot.mp
    ((g.slope_left i).eventually (eventually_lt_nhds (neg_neg_of_pos (g.apos i))))
  obtain ⟨B,b⟩ := h.discrepancy i
  obtain ⟨C,c⟩ := g.discrepancy i
  unfold wedge at b c
  filter_upwards [eventually_ge_atTop ((B+C+max M 0)/a p i),
    eventually_ge_atTop ((B+C+max (-N) 0)/(1-a p i))] with r rl rk
  rw [div_le_iff₀ (h.apos i)] at rl
  rw [div_le_iff₀ (h.toValid.alf i)] at rk
  refine ((braid h g r).wr i).nonneg ?_
  intro u v e s
  by_contra! t
  have mu : M ≤ u := by
    by_contra! n
    unfold jump at s
    linarith [(abs_le.mp (b u)).2,(abs_le.mp (c (u-r))).1,
      le_max_right (u-r) 0, max_le_max n.le (le_refl (0:ℝ))]
  have nv : v-r ≤ N := by
    by_contra! n
    have g : max (v-r) 0 ≤ (v-r) + max (-N) 0 := max_le
      (le_add_of_nonneg_right (le_max_right _ _)) (by linarith [le_max_left (-N) 0])
    unfold jump at t
    linarith [(abs_le.mp (b v)).1,(abs_le.mp (c (v-r))).2,le_max_left v 0]
  obtain ⟨x,⟨a,b⟩,j⟩ := mvt (bend_jump h g r i).d e
  rw [deriv_jump h g] at j
  have z := (k (x-r) (by linarith)).trans (l x (mu.trans a.le))
  exact (sub_pos.mpr (s.trans t)).not_ge (j.symm ▸
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.le) (sub_nonneg.mpr e.le))

theorem slides : ∃ r, jump p L K r = 0 ∧ rel L K r = 0 := by
  refine Braid.slide (braid h g) ?_ ?_ (eventually_all.mpr (starts h g)).exists ?_
  · intro i
    have e (z : ℝ × ℝ) := (slope (g.hom i) z.1 z.2).deriv
    unfold flux wr
    simp only [e]
    have x : Continuous (fun z : ℝ × ℝ => z.2-z.1) := continuous_snd.sub continuous_fst
    exact (((g.hom i).ct'.comp x).mul ((h.hom i).ct.comp continuous_snd)).sub
      (((g.hom i).ct.comp x).mul ((h.hom i).ct'.comp continuous_snd))
  · intro r i ε e
    obtain ⟨B,b⟩ := (g.tame_d i).bound
    have uc := (lipschitzWith_of_nnnorm_deriv_le (C := ⟨B,b.nonneg⟩)
      (g.bend i).diff b.bounded).uniformContinuous
    obtain ⟨d,d0,j⟩ := Metric.uniformContinuous_iff.mp uc ε e
    refine Metric.eventually_nhds_iff.mpr ⟨d,d0,fun {q} n x => ?_⟩
    unfold jump
    rw [sub_sub_sub_cancel_right, ← Real.dist_eq]
    exact (j (by rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq]; exact n)).le
  · intro k
    obtain ⟨x,l⟩ := ((h.slope_left 0).eventually
      (eventually_lt_nhds (neg_neg_of_pos (h.apos 0)))).exists
    obtain ⟨y,r⟩ := ((g.slope_right 0).eventually
      (eventually_gt_nhds (g.toValid.alf 0))).exists
    specialize k (x-y) 0 x
    simp only [deriv_jump h g, sub_sub_cancel] at k
    exact (sub_pos.mpr (l.trans r)).not_ge k

end Shift

open Shift in
theorem Ground.unique (h : Ground p L) (g : Ground p K) : L = K := by
  obtain ⟨r,d,e⟩ := slides h g
  have m i x : K.f i (x-r) = L.f i x := by
    have w := congrFun (congrFun e i) x
    change K.f i (x-r) / L.f i x - 1 = 0 at w
    exact (div_eq_one_iff_eq (h.pos i x).ne').mp (sub_eq_zero.mp w)
  have q := (g.resized zero_lt_one (-r)).sliced
  have t : (resize p K 1 (-r)).f 0 = L.f 0 := by
    funext x
    simpa [resize, sub_eq_add_neg] using m 0 x
  change _ = (center p - -r) / 1 at q
  rw [t,h.sliced] at q
  have r0 : r = 0 := by linarith
  subst r
  have f : L.f = K.f := by
    funext i x; simpa using (m i x).symm
  refine Data.ext f (funext fun i => ?_)
  have w := congrFun (congrFun d i) 0
  simp [jump,W,f] at w
  linarith

/-! ## Ward identity -/

abbrev DD (y : Line) := deriv (deriv y)

/-- Domain of our confining operators in the weighted continuous category. -/
structure Dom (y : Line) : Prop where
  bend : Bend y (DD y)
  tame : Tame 3 y
  cost : Tame 2 (DD y)

/-- Schrödinger operator. -/
def ham (b : ℝ) (V y : Line) (x : ℝ) := -DD y x / b + V x * y x

def free (p : Params) (i : Hand2) := ham (Q p i) (fun x => -(a p i * x))

variable {b : ℝ} {V y z : Line}

theorem Bend.dd (h : Bend y z) : DD y = z := funext fun x => (h.sec x).deriv

theorem Bend.dom (h : Bend y z) (a : Tame 3 y) (c : Tame 2 z) : Dom y :=
  ⟨by rw [h.dd]; exact h, a, by rwa [h.dd]⟩

theorem Bend.diff_bend {u : Line} (h : Bend y z) (d : ∀ x, HasDerivAt z (u x) x) :
    Bend (deriv y) u :=
  Bend.of h.sec d

theorem Hom.ham_zero (h : Hom (fun x => b * V x) y) (ne : b ≠ 0) :
    ham b V y = 0 := by
  funext x
  change -DD y x / b + _ = 0
  rw [h.dd]
  field_simp
  ring

namespace Dom

theorem small (h : Dom y) : Tame 2 y := h.tame.mono (by decide)

theorem tame_d (h : Dom y) : Tame 2 (deriv y) :=
  h.bend.tame_d h.small h.cost

theorem hom (h : Dom y) (ne : b ≠ 0) (e : ham b V y = 0) :
    Hom (fun x => b * V x) y := by
  refine h.bend.change fun x => ?_
  have z : -DD y x / b + V x * y x = 0 := congrFun e x
  field_simp at z
  linarith

theorem tame_ham (h : Dom y) (b : ℝ) (v : Tame (-1) V) : Tame 2 (ham b V y) :=
  (h.cost.neg.div_const b).add (v.mul h.tame)

theorem symmetry (h : Dom y) (g : Dom z) (b : ℝ) (V : Line) :
    money (fun x => y x * ham b V z x) = money (fun x => ham b V y x * z x) := by
  have t := h.bend.exchange g.bend (h.bend.wr_tame g.bend h.small g.small h.cost g.cost)
  rw [← sub_eq_zero, ← money_sub, ← zero_div b, ← sub_eq_zero.mpr t, ← money_sub, ← money_div]
  exact money_congr fun x => by unfold ham; ring

theorem push {d : Line} (h : Dom y) (v : Tame (-1) V)
    (s : ∀ x, HasDerivAt V (d x) x) :
    2 * money (fun x => deriv y x * (V x * y x)) =
      -money (fun x => y x ^ 2 * d x) := by
  rw [eq_neg_iff_add_eq_zero, ← money_scale, ← money_add]
  refine (h.small.sq.mul v).money_d fun x => ?_
  convert! ((h.bend.d x).fun_pow 2).mul (s x) using 1
  ring

theorem translate (h : Dom y) :
    2 * money (fun x => deriv y x * (x * y x)) = -mass y := by
  simpa only [mul_one,mass] using! h.push Tame.arg (hasDerivAt_id')

theorem drive (h : Dom y) (p : Params) (i : Hand2) :
    2 * money (fun x => deriv y x * free p i y x) = a p i * mass y := by
  have t := h.tame_d.sq.money_d fun x => (h.bend.sec x).pow 2
  rw [← neg_neg (mass y), ← h.translate, ← sub_eq_zero, ← zero_div (Q p i), ← neg_zero, ← t]
  simp only [← money_scale, ← money_neg, ← money_div, ← money_sub]
  exact money_congr fun x => by unfold free ham; ring

end Dom

/-- Extend the equation by a shared scalar shift of the bare coefficient. -/
def residual (p : Params) (L : Data) (d : ℝ) (i : Hand2) (x : ℝ) :=
  ham (Q p i) (W p L i) (L.f i) x + d * free p i (L.f i) x

theorem residual_exact (h : ∀ i, Dom (L.f i)) (m : ∀ i, mass (L.f i) = 1)
    {d : ℝ} (r : residual p L d = 0) : d = 0 := by
  have t (i) : money (fun x => L.f i x ^ 2 * cumul (fun t => L.f i.rev t ^ 2) x) =
      (1+d) * a p i := by
    have u := (h i.rev).small.sq
    have ib := (h i).push (u.pit_tame.sub ((Tame.const (L.E i)).mono (by decide)))
      (fun x => (u.pit_d x).sub_const _)
    have j := (h i).drive p i
    rw [m, mul_one] at j
    rw [← neg_neg (money _), ← ib, ← j, ← sub_eq_zero]
    simp only [← money_scale, ← money_neg, ← money_sub]
    rw [← money_zero]
    refine money_congr fun x => ?_
    have e : residual p L d i x = 0 := congrFun (congrFun r i) x
    simp only [residual,free,ham,W] at *
    linear_combination -2 * deriv (L.f i) x * e
  have e := ward (h 0).small.sq (h 1).small.sq
  change _ = mass _ * mass _ at e
  rw [m,m] at e
  have j := congrArg₂ (·+·) (t 0) (t 1)
  rw [show a p 1 = 1 - a p 0 from a_rev p 0] at j
  linarith [j.symm.trans e]

def density (L Z : Data) (i : Hand2) (x : ℝ) := 2 * L.f i x * Z.f i x
def bump (L Z : Data) (i : Hand2) (x : ℝ) := pit (density L Z i.rev) x - Z.E i
def weight (L Z : Data) (i : Hand2) := money (density L Z i)
def load (L Z : Data) := money fun x => x * density L Z 0 x

def linear (p : Params) (L Z : Data) (d : ℝ) (i : Hand2) (x : ℝ) :=
  ham (Q p i) (W p L i) (Z.f i) x + bump L Z i x * L.f i x + d * free p i (L.f i) x

namespace Ground

variable (h : Ground p L)
include h

theorem dom (i) : Dom (L.f i) :=
  (h.hom i).dom (h.fleeting i 3)
    ((h.fleeting i).left_mul ((h.wall i).scale _) 2)

theorem ham_zero (i) : ham (Q p i) (W p L i) (L.f i) = 0 :=
  (h.hom i).ham_zero (h.qpos i).ne'

theorem residual_zero : residual p L 0 = 0 := by
  funext i x; simp [residual,h.ham_zero]

theorem shift_hom (i) : Bend (deriv (L.f i)) (fun x =>
    Q p i * (W p L i x * deriv (L.f i) x + deriv (W p L i) x * L.f i x)) := by
  refine (h.hom i).diff_bend fun x => ?_
  convert (((h.bend i).d x).const_mul (Q p i)).fun_mul ((h.hom i).d x) using 1;
    first | rfl | ring

theorem shift_dom (i) : Dom (deriv (L.f i)) :=
  (h.shift_hom i).dom (h.fleeting_d i 3)
    ((((h.fleeting_d i).left_mul (h.wall i) 2).add
      ((h.fleeting i).left_mul (h.tame_d i) 2)).scale _)

theorem shift_ham (i) (x : ℝ) :
    ham (Q p i) (W p L i) (deriv (L.f i)) x =
      (a p i - cumul (fun t => L.f i.rev t^2) x) * L.f i x := by
  rw [ham,(h.shift_hom i).dd,h.slope]
  field_simp [(h.qpos i).ne']
  ring

variable {Z : Data} (g : ∀ i, Dom (Z.f i))
include g

theorem density_fleeting (i) : Fleeting (density L Z i) :=
  ((h.fleeting i).scale 2).right_mul (g i).small

theorem bump_tame (i) : Tame (-1) (bump L Z i) :=
  ((h.density_fleeting g _ 3).pit_tame).sub ((Tame.const _).mono (by decide))

theorem bump_d (i) (x) :
    HasDerivAt (bump L Z i) (cumul (density L Z i.rev) x) x :=
  ((h.density_fleeting g _ 3).pit_d x).sub_const _

theorem linear_pay (d : ℝ) (i) :
    2 * money (fun x => deriv (L.f i) x * linear p L Z d i x) +
      money (fun x => density L Z i x * cumul (fun t => L.f i.rev t ^ 2) x) +
      money (fun x => L.f i x ^ 2 * cumul (density L Z i.rev) x) =
      a p i * weight L Z i + d * a p i := by
  have s := (h.shift_dom i).symmetry (g i) (Q p i) (W p L i)
  simp only [h.shift_ham] at s
  have e := (h.dom i).drive p i
  rw [h.normed,mul_one] at e
  unfold linear
  simp only [mul_add, money_add, s]
  have b := (h.dom i).push (h.bump_tame g i) (h.bump_d g i)
  rw [b, ← congrArg (d * ·) e]
  unfold weight
  simp only [← money_scale, ← money_neg, ← money_add]
  exact money_congr fun x => by unfold density; ring

theorem linear_ward (d : ℝ) :
    2 * (∑ i, money fun x => deriv (L.f i) x * linear p L Z d i x) =
      (∑ i, (a p i - 1) * weight L Z i) + d := by
  have pay := congrArg₂ (· + ·) (h.linear_pay g d 0) (h.linear_pay g d 1)
  have w (i) := ward (h.density_fleeting g i 2) (h.small i.rev).sq
  change ∀ i, _ = weight L Z i * mass _ at w
  simp only [h.normed,mul_one] at w
  simp only [Fin.sum_univ_two]
  linear_combination (norm := ring_nf!) pay - w 0 - w 1 + d * a_rev p 0

end Ground

/-! ## Linear sliding -/

structure Drift (p : Params) (L : Data) (y D : Hand2 → Line) : Prop where
  hom (i) : Bend (y i) (fun x =>
    Q p i * (W p L i x * y i x + D i x * L.f i x))
  pot (i) : Bend (D i) (fun x => 2 * L.f i.rev x * y i.rev x)
  value (i) : Tame 2 (y i)
  deriv_y (i) : Tame 2 (deriv (y i))
  tame (i) : Tame 0 (D i)
  left (i) : Tendsto (deriv (D i)) atBot (𝓝 0)
  right (i) : Tendsto (deriv (D i)) atTop (𝓝 0)

theorem Ground.drift (h : Ground p L) :
    Drift p L (fun i => deriv (L.f i)) (fun i => deriv (W p L i)) where
  hom := h.shift_hom
  pot i := (h.bend i).diff_bend fun x => by simpa using! ((h.hom i.rev).d x).pow 2
  value i := h.fleeting_d i 2
  deriv_y i := (h.shift_dom i).tame_d
  tame := h.tame_d
  left i := by rw [show deriv (deriv _) = _ from (h.bend i).dd]; exact (h.small _).sq.left
  right i := by rw [show deriv (deriv _) = _ from (h.bend i).dd]; exact (h.small _).sq.right

namespace Drift

def arc (y z : Hand2 → Line) (t : ℝ) (i : Hand2) (x : ℝ) :=
  t * y i x + (1-t^2) * z i x

variable {y z D E : Hand2 → Line}

theorem deriv_arc (i) (hy : Differentiable ℝ (y i)) (hz : Differentiable ℝ (z i)) (t) :
    deriv (arc y z t i) = arc (fun i => deriv (y i)) (fun i => deriv (z i)) t i :=
  funext fun x => (((hy x).hasDerivAt.const_mul t).add
    ((hz x).hasDerivAt.const_mul _)).deriv

theorem combo (g : Drift p L y D) (k : Drift p L z E) (t) :
    Drift p L (arc y z t) (arc D E t) where
  hom i := (((g.hom i).mul _).add ((k.hom i).mul _)).change fun x => by unfold arc; ring
  pot i := (((g.pot i).mul _).add ((k.pot i).mul _)).change fun x => by unfold arc; ring
  value i := ((g.value i).scale _).add ((k.value i).scale _)
  deriv_y i := by
    rw [deriv_arc i (g.hom i).diff (k.hom i).diff]
    exact ((g.deriv_y i).scale _).add ((k.deriv_y i).scale _)
  tame i := ((g.tame i).scale _).add ((k.tame i).scale _)
  left i := by
    rw [deriv_arc i (g.pot i).diff (k.pot i).diff]
    simpa using! ((g.left i).const_mul t).add ((k.left i).const_mul (1-t^2))
  right i := by
    rw [deriv_arc i (g.pot i).diff (k.pot i).diff]
    simpa using! ((g.right i).const_mul t).add ((k.right i).const_mul (1-t^2))

theorem ct_arc (i) (hy : Continuous (y i)) (hz : Continuous (z i)) :
    Continuous (fun tx : ℝ × ℝ => arc y z tx.1 i tx.2) :=
  (continuous_fst.mul (hy.comp continuous_snd)).add
    ((continuous_const.sub (continuous_fst.pow 2)).mul (hz.comp continuous_snd))

theorem ct_uni (i) (hy : Tame 0 (y i)) (hz : Tame 0 (z i))
    (t) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x, |arc y z s i x - arc y z t i x| ≤ ε := by
  obtain ⟨A,a⟩ := hy.bound
  obtain ⟨B,b⟩ := hz.bound
  have c : Continuous (fun s : ℝ => |s - t| * A + |t^2 - s^2| * B) := by fun_prop
  filter_upwards [c.continuousAt (x := t) |>.eventually
    (eventually_le_nhds (by simpa using e))] with s h x
  rw [show arc y z s i x - arc y z t i x =
      (s-t) * y i x + (t^2-s^2) * z i x by unfold arc; ring]
  exact ((a.scale (s-t)).add (b.scale (t^2-s^2))).bounded x |>.trans h

theorem braid (h : Ground p L) (g : Drift p L y D) :
    Braid (fun i => wr (y i) (L.f i)) D (fun i x => y i x / L.f i x) where
  wr i := by
    have t : Tame 4 (wr (y i) (L.f i)) :=
      ((g.deriv_y i).mul (h.small i)).sub ((g.value i).mul (h.fleeting_d i 2))
    refine ⟨.of fun x => ?_, t.left, t.right⟩
    refine ⟨Q p i * L.f i x ^ 2, mul_pos (h.qpos i) (pow_pos (h.pos i x) _), ?_⟩
    convert (g.hom i).wr_d (h.hom i) x using 1
    ring
  rel i := by simpa using (g.hom i).ratio_cross (h.hom i) (h.pos i) 0
  pot i := (g.pot i).diff
  back i := by
    refine ⟨.of fun x => ?_, by simpa using! (g.left i).neg, by simpa using! (g.right i).neg⟩
    refine ⟨2 * L.f i.rev x ^ 2, mul_pos (by norm_num) (pow_pos (h.pos _ _) _), ?_⟩
    convert! ((g.pot i).sec x).neg using 1
    simp only [Pi.neg_apply]
    field_simp [(h.pos i.rev x).ne']

theorem slides (h : Ground p L) (g : Drift p L z E) :
    ∃ t, arc (fun i => deriv (L.f i)) z t = 0 ∧ arc (fun i => deriv (W p L i)) E t = 0 := by
  let y i := deriv (L.f i)
  let D i := deriv (W p L i)
  have k : Drift p L y D := h.drift
  have b t := braid h (k.combo g t)
  refine Exists.elim (Braid.slide b ?_ ?_ ?_ ?_) ?_
  rotate_right
  · rintro t ⟨d,e⟩
    refine ⟨t,funext fun i => funext fun x => ?_, d⟩
    have j : arc y z t i x / L.f i x = 0 := congrFun (congrFun e i) x
    simpa [(h.pos i x).ne'] using! j
  · intro i
    unfold wr
    simp only [deriv_arc i (k.hom i).diff (g.hom i).diff]
    exact ((ct_arc i (k.hom i).ct' (g.hom i).ct').mul
        ((h.hom i).ct.comp continuous_snd)).sub
      ((ct_arc i (k.hom i).ct (g.hom i).ct).mul ((h.hom i).ct'.comp continuous_snd))
  · exact fun t i _ e => ct_uni i (k.tame i) (g.tame i) t e
  · refine ⟨-1,fun i => ((b _).wr i).rule ?_⟩
    have m : Monotone (D i) :=
      monotone_of_deriv_nonneg (k.pot i).diff fun x =>
        ((h.bend i).sec x).deriv.symm ▸ sq_nonneg _
    unfold arc
    simpa using! show Antitone (fun x => -D i x) from m.neg
  · intro w
    specialize w 1 0 0
    rw [show arc D E 1 0 = D 0 by funext x; simp [arc]] at w
    unfold D at w
    rw [((h.bend 0).sec 0).deriv] at w
    exact (pow_pos (h.pos _ _) _).not_ge w

end Drift

/-- Nondegeneracy, including slice and extra scalar column. -/
theorem Ground.kernel (h : Ground p L) {Z : Data} (g : ∀ i, Dom (Z.f i))
    {d : ℝ} (r : linear p L Z d = 0) (m : weight L Z = 0) (s : load L Z = 0) :
    Z.f = 0 ∧ Z.E = 0 ∧ d = 0 := by
  have d0 : d = 0 := by simpa [m,r,money_zero] using (h.linear_ward g d).symm
  subst d
  have val i : money (density L Z i) = 0 := congrFun m i
  have bs i : deriv (bump L Z i) = cumul (density L Z i.rev) :=
    funext fun x => (h.bump_d g i x).deriv
  have dft : Drift p L Z.f (bump L Z) := {
    hom i := (g i).bend.change fun x => by
      have e : linear p L Z 0 i x = 0 := congrFun (congrFun r i) x
      unfold linear ham at e
      field_simp [(h.qpos i).ne'] at e
      linarith
    pot i := Bend.of (h.bump_d g i) (fun x => (h.density_fleeting g _ 2).cumul_d x)
    value i := (g i).small
    deriv_y i := (g i).tame_d
    tame i := by
      have f := h.density_fleeting g i.rev 3
      obtain ⟨B,c⟩ := f.bound
      have b := fun x => c.pit_asym f.ct x
      simp only [val,mul_zero,sub_zero] at b
      exact ((Cost.of_bounded b).tame f.pit_tame.ct).sub (Tame.const _)
    left i := by rw [bs]; exact cumul_left _
    right i := by rw [bs,← val i.rev]; exact (h.density_fleeting g _ 2).cumul_right
  }
  obtain ⟨t,y,b⟩ := dft.slides h
  have t0 : t = 0 := by
    have e := (h.dom 0).translate
    have j : t * -mass (L.f 0) + (1-t^2) * load L Z = 0 := by
      rw [← e,load,← money_scale, ← money_scale, ← money_scale, ← money_add, ← money_zero]
      refine money_congr fun x => ?_
      have z := congrFun (congrFun y (0:Hand2)) x
      simp only [Drift.arc,Pi.zero_apply] at z
      unfold density
      linear_combination 2*x*L.f 0 x*z
    simpa [h.normed,s] using j
  subst t
  unfold Drift.arc at y b
  have z : Z.f = 0 := by simpa using y
  refine ⟨z, funext fun i => ?_, rfl⟩
  have e := congrFun (congrFun b i) 0
  simpa [bump,density,z,pit,money_zero] using e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell
