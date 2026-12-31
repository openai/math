module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour.Core

/-!
# Exterior tiles

Part of the escape function construction (ADS `yescape`).
Here we furnish tickets (see `Tile`) in the remaining case,
the exterior of the core.

We still need to account for derivatives too large to simply apply
the background transport result. But here the packet bounds give a
stripe geometry for them. In particular:

* An angular defect in the metric derivative estimate costs an
  angle **squared** in transport.
* A stripe weight gives a gain with the same angle squared,
  with room in the powers.
* An additional fee depending only on time will pay the
  mean-square packet errors; it also covers losses on the
  stripe at the wall.

After the core case of `Core` and the exterior case here,
we give the resulting theorem `tickets`: a family of
tile data to be used in our frequency weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix Ultra.Auction
open Action WGeo.Ray Micro RM Ultra Years Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Edge
open scoped Ultra.JPrice
open Leak.Rays

/-! ### Saving a time fee for mean-square errors

We charge the square of the error function in `Debt` (a packet
estimate). To pay smoothly, mollify a primitive. The resulting
slope covers the cost at some nearby representative time,
which can be taken outside the exceptional set.
-/

namespace Bank

open MeasureTheory

def balance (f : ℝ → ℝ) (t : ℝ) := ∫ s in Set.Iic t, f s

variable {f : ℝ → ℝ} (hf : Integrable f volume) (hn : ∀ t, 0 ≤ f t)
include hf

lemma increment {t s : ℝ} (h : t ≤ s) :
    balance f s - balance f t = ∫ x in Set.Ioc t s, f x := by
  exact (intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn).trans
    (intervalIntegral.integral_of_le h)

include hn

lemma limit (t : ℝ) : |balance f t| ≤ ∫ s, f s := by
  rw [balance, abs_of_nonneg (integral_nonneg hn)]
  exact setIntegral_le_integral hf (.of_forall hn)

lemma tiny (l : ∫ s, f s ≤ 1) : Smoother.Tiny (balance f) where
  meas := Monotone.measurable fun _ _ h => sub_nonneg.mp
    ((increment hf h).symm ▸ integral_nonneg hn)
  abs t := (limit hf hn t).trans l

variable (l : ∫ s, f s ≤ 1) {δ : ℝ} (pos : 0 < δ)
include l pos

lemma lower {t b : ℝ} (h : ∀ᵐ s : ℝ, |s-t| ≤ 2*δ → b ≤ f s) :
    b ≤ deriv (Smoother.blur δ (balance f)) t := by
  refine Smoother.rise (tiny hf hn l) pos (x := t) (v := 1) ?_
  intro y hy r p d
  rw [smul_eq_mul,mul_one,increment hf (by aprice [p])]
  have mass : r*b = ∫ _ : ℝ in Set.Ioc y (y+r), b := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (by aprice [p]),add_sub_cancel_left]; rfl
  rw [mass]
  refine integral_mono_ae (integrable_const _) hf.integrableOn ?_
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (h.mono fun s hs w =>
    hs (by aprice [hy,d,w.1,w.2]))

lemma pick (P : ℝ → Prop) (h : ∀ᵐ s, P s) (t : ℝ) :
    ∃ s, |s-t| ≤ 2*δ ∧ P s ∧ f s ≤ deriv (Smoother.blur δ (balance f)) t + δ := by
  by_contra! q
  have g := lower hf hn l pos (t := t) (h.mono fun s hs d => (q s d hs).le)
  aprice [g,pos]

end Bank

/-! ### Ticket formulas

Modulate the frequency by a factor, close to 1. We use the
stripe geometry of `Leak.Rays`. When in polar coordinates
we include a step across each stripe, oriented to gain in
our transport estimate. This is where the angle gain will
come from.

The fee includes a special pulse covering the stripe times
at the wall (there we want a pointwise bound on derivatives
without restricting to null flow). It also includes the
accumulated `Bank` fee. We choose its mollification scale
to ensure coverage: we want `Due` (derivative estimate from
the packet bounds) to hold everywhere using as envelope
the fee slope, with some room. We will verify the coverage
test `Test` holds for any negligible scale, then use
underspill to take an affordable one.
-/

variable [Request] [Design]

section
variable [Moment] [Horizon] [Tempo] (C : Cabin)

def sharp := C.Λ ^ (0.08:ℝ) / C.R

def token (s : Sense) (p : ESU) :=
  cu s p * step (sharp C * su s p)

def factor (p : ESU) : ℝ := by
  classical
  exact if Polar C.c C.R then
    1 - C.Λ ^ (-0.06:ℝ) * (token C .pos p + token C .neg p) else (1 : ℝ)

def modulate (F : Weight) : Weight :=
  fun p ζ => factor C p * F p ζ

/-- Wall pulse at large multiples of the stripe width. -/
def prompt (t : ℝ) :=
  C.Λ ^ (-0.03:ℝ) * (t + Real.sin t * step (-(sharp C)/4 * Real.cos t))

variable [StagePt] (a : Legs)

def tab : ℝ → ℝ := by
  classical
  exact Classical.epsilon (Debt C a)

def rate (t : ℝ) :=
  (C.Λ ^ (0.012:ℝ)/C.R) * (tab C a t)^2

def fee (δ : ℝ) :=
  dues C + prompt C + Smoother.blur δ (Bank.balance (rate C a))

/-- Envelope for both debt and stripe losses. -/
def slack (f : ℝ → ℝ) (p : ESU) :=
  C.Λ ^ (-0.003:ℝ)*(1+C.R * deriv f p.1)

def Test (δ : ℝ) : Prop :=
  ∀ p, aboard C p → ∀ b, side b p →
    Due C a b p (slack C (fee C a δ) p) (-0.09) (-0.03)

def bill := fee C a (tune (Test C a))

public def ticket (F : Weight) : Ticket :=
  ⟨modulate C F, bill C a, factor C⟩

end

/-! ### The fee -/

section
variable [Moment] [Horizon] [Tempo] (C : Cabin)

lemma prompt_deriv (t : ℝ) : HasDerivAt (prompt C)
    (let s := -(sharp C)/4 * Real.cos t
     C.Λ ^ (-0.03:ℝ) * (1 + Real.cos t * step s +
       Real.sin t ^ 2 * deriv step s * (sharp C/4))) t := by
  have h := (smooth_step.differentiable (by simp) _).hasDerivAt.comp t
    ((Real.hasDerivAt_cos t).const_mul (-sharp C/4))
  apply HasDerivAt.const_mul
  convert! (hasDerivAt_id' t).add ((Real.hasDerivAt_sin t).mul h) using 1
  dsimp
  ring

lemma prompt_pos (l : 0 < C.Λ) (r : 0 < C.R) (t : ℝ) :
    C.Λ ^ (-0.03:ℝ) * (Real.sin t ^ 2 * deriv step (-sharp C/4 * Real.cos t) * (sharp C/4))
      ≤ deriv (prompt C) t ∧ 0 ≤ deriv (prompt C) t := by
  have s : 0 < sharp C := by unfold sharp; positivity
  rw [(prompt_deriv ..).deriv]
  dsimp only
  let x := -sharp C/4 * Real.cos t
  aprice [l,s,Real.abs_cos_le_one t, step_range x,step_slope x]

open MeasureTheory

variable [StagePt]

/-- Data paying all the fees (for any choice of mollifier radius). -/
structure Ledger (a : Legs) : Prop where
  high : 1 ≤ C.Λ
  pos : 0 < C.R
  source : Debt C a (tab C a)

namespace Ledger
variable {C} {a : Legs} (h : Ledger C a)
include h

lemma lo : 0 < C.Λ := zero_lt_one.trans_le h.high

lemma nonneg (t : ℝ) : 0 ≤ rate C a t := by
  have := h.lo; have := h.pos; unfold rate; positivity

lemma int : Integrable (rate C a) volume :=
  Integrable.const_mul (by simpa using h.source.1.integrable_norm_rpow (by norm_num) (by norm_num)) _

lemma limit : ∫ t, rate C a t ≤ C.Λ ^ (-0.008:ℝ) := by
  have q := h.source.2.1
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    h.source.1.aestronglyMeasurable] at q
  norm_num at q
  have w : 0 ≤ ∫ t, tab C a t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold rate; rw [integral_const_mul]
  aprice [q,w,h.lo,h.pos]

lemma lim : ∫ t, rate C a t ≤ 1 := by aprice [h.limit,h.high]

lemma tiny : Smoother.Tiny (Bank.balance (rate C a)) :=
  Bank.tiny h.int h.nonneg h.lim

lemma boost {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    deriv (dues C) t ≤ deriv (fee C a δ) t ∧
    deriv (prompt C) t ≤ deriv (fee C a δ) t ∧
    deriv (Smoother.blur δ (Bank.balance (rate C a))) t ≤ deriv (fee C a δ) t ∧
    0 ≤ deriv (fee C a δ) t := by
  have q := Bank.lower h.int h.nonneg h.lim hd (t := t) (.of_forall fun s _ => h.nonneg s)
  have d := (dues_deriv C t).differentiableAt
  have p := (prompt_deriv C t).differentiableAt
  rw [fee, deriv_add (d.add p) ((Smoother.cd h.tiny).differentiable (by simp) t),deriv_add d p]
  aprice [q, dues_nonneg h.pos t, (prompt_pos C h.lo h.pos t).2]

lemma small {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    |fee C a δ t| ≤ N ^ (-2*kap) + C.Λ ^ (-0.03:ℝ)*(|t|+1) + C.Λ ^ (-0.008:ℝ) := by
  have q := Smoother.bound (Bank.limit h.int h.nonneg) hd t
  have p : |prompt C t| ≤ C.Λ ^ (-0.03:ℝ)*(|t|+1) := by
    unfold prompt
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h.lo.le _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h.lo.le _)
    aprice [Real.abs_sin_le_one t,step_range (-sharp C/4 * Real.cos t)]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (dues_size C t) p)) (q.trans h.limit))

lemma sample {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    ∃ s : ℝ, |s-t| ≤ 2*δ ∧
      (∀ p ∈ C.spot, p.1 = s → ∀ b, side b p →
        Due C a b p (tab C a s) (-0.10) (-0.05)) ∧
      rate C a s ≤ deriv (fee C a δ) t + δ := by
  obtain ⟨s,d,q,w⟩ := Bank.pick h.int h.nonneg h.lim hd _ h.source.2.2 t
  exact ⟨s,d,q,w.trans (by aprice [(h.boost hd t).2.2.1])⟩

end Ledger
end

omit [Request] [Design] in
lemma mv_diff (A B : Hy (Mat 4 4)) (v w : Hy (V 4)) :
    Ev (A *ᵥ v - B *ᵥ w = (A-B) *ᵥ v + B *ᵥ (v-w)) := by
  exact .of_forall (by intro; rw [sub_mulVec,mulVec_sub,sub_add_sub_cancel])

/-! ### Near on a time line -/

section
variable [Scene]

section
variable [LocalGeoAPI] {p q : Hy ESU}

def Tandem (p q : Hy ESU) :=
  ∃ (s : Hy Patch) (x y : Hy (V 4)),
    Roomy x ∧ Roomy y ∧ Ev (s.pt x = p ∧ s.pt y = q ∧ s.freq x = s.freq y) ∧
      ‖x-y‖ ≺[coarse] 1

lemma tandem (p : Hy ESU) (t : Hy ℝ) (ht : t-p.1 ≺[coarse] 1) :
    Tandem p (t,p.2) := by
  obtain ⟨s,x,h⟩ : ∃ (s : Hy Patch) (x : Hy (V 4)), Ev (‖x‖ ≤ 1/16 ∧ s.pt x = p) := by
    have w : Ev (∃ (s : Patch) (x : V 4), ‖x‖ ≤ 1/16 ∧ s.pt x = p) :=
      .of_forall (Patch.cover _)
    obtain ⟨s,j⟩ := ev_exists.mp w; exact ⟨s,ev_exists.mp j⟩
  let y : Hy (V 4) := x + Pi.single 0 ((t-p.1)/8)
  have d : ‖x-y‖ ≺[coarse] 1 := by
    simp only [y,sub_add_eq_sub_sub, sub_self, zero_sub,norm_neg,Pi.norm_single]
    let r : Hy ℝ := t - p.1
    change ‖r / 8‖ ≺[coarse] 1
    change r ≺[coarse] 1 at ht
    aprice [ht]
  refine ⟨s,x,y,by aprice [h.left], by hprice [d,h.left],?_,d⟩
  filter_upwards [h.right] with i e
  have z : space y = space x := by funext j; simp [space,y]
  refine ⟨e,Prod.ext ?_ ?_,by simp only [Patch.freq,z]⟩
  · have g := congrArg Prod.fst e
    dsimp only [Patch.pt] at g ⊢
    simp only [y,Pi.add_apply,Pi.single_eq_same]
    rw [← g]; ring
  · simpa only [Patch.pt,z] using congrArg Prod.snd e

lemma Tandem.compare (h : Tandem p q)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (ESU → E)}
    (j : ∀ (s : Hy Patch) (x : Hy (V 4)), Roomy x →
      JetAt coarse 2 1 (fun y => f (s.pt y)) x) (i : Fin 4) :
    (‖f p-f q‖ ≺[coarse] 1) ∧
    (‖Ederiv i f p - Ederiv i f q‖ ≺[coarse] 1) ∧
    (‖Ederiv i f q‖ ≲[coarse] 1) := by
  obtain ⟨s,x,y,hx,hy,e,d⟩ := h
  change Ev (s.pt x = p ∧ s.pt y = q ∧ s.freq x = s.freq y) at e
  let g : Hy (V 4 → E) := fun z => f (s.pt z)
  have k (z : Hy (V 4)) (hz : Ev (z ∈ segment ℝ x y)) : JetAt coarse 2 1 g z :=
    j _ _ (hx.segment hy hz)
  constructor
  · have a : Ev (f p-f q = g x-g y) :=
      e.mono fun r => by rw [← r.1,← r.2.1]
    aprice [sz a,mvt_one (fun z hz => (k z hz).of_le (.of_forall (by intro; decide))),d]
  let v : Hy (V 4) := dx s y (Pi.single i 1)
  have a : Ev (Ederiv i f q = fderiv ℝ g y v ∧
      Ederiv i f p - Ederiv i f q = (fderiv ℝ g x - fderiv ℝ g y) v) := by
    filter_upwards [e,(j _ _ hx).cd,(j _ _ hy).cd] with _ e cx cy
    have mx := (dx_single (cx.of_le (by norm_num)) i).eq
    have my := (dx_single (cy.of_le (by norm_num)) i).eq
    rw [e.2.1] at my
    rw [e.1,dx,e.2.2] at mx
    exact ⟨my.symm,congrArg₂ (· - ·) mx.symm my.symm⟩
  have c : ‖fderiv ℝ g y‖ ≲[coarse] 1 :=
    (JetAt.fderiv (k := 1) (k y (.of_forall (right_mem_segment ..)))).val
  have b : ‖v‖ ≲ 1 := by
    unfold v dx; hprice [(Patch.jet_freq s .base hy).val]
  hprice [sz a.left,sz a.right,c,b,mvt_one (fun z hz => (k z hz).fderiv),d]

end

variable [Pace] [Stage] [Span] {C : Hy Cabin} {a : Hy Legs}

structure Route (a : Hy Legs) (C : Hy Cabin) extends Deck a where
  valid : Valid C
  edge : Ev (¬ C.Core)
  control : Ev (Control C a)

namespace Route

variable (h : Route a C)
include h

lemma radius : Ev (0 < C.R ∧ C.R ≤ 1) := Hour.radius h.valid

open scoped RM.BudgetPrice

open scoped Years.TimePrice in
lemma high : Ev (1 ≤ C.Λ) ∧ 1 ≺[faint] C.Λ ∧
    Ev (0 < N ∧ N ^ (100000*kap) ≤ C.Λ) ∧ 1 ≺[faint] N ^ kap := by
  have k := h.edge
  unfold Cabin.Core at k
  price [k,Null.Bcore_pos]

open scoped Years.TimePrice in
lemma geo : Ev (Leak.Rays.Edge C.c C.R) := by
  have lower := h.edge
  unfold Cabin.Core at lower
  rcases h.valid.annulus with l|r
  · exfalso; price [lower,Null.Bcore_pos,l]
  filter_upwards [r,h.valid.shape] with i r v using ⟨v.pos,v.le,r,v.width⟩

lemma ledger : Ev (Ledger C a) := by
  filter_upwards [h.high.1,h.radius.left,h.control] with i x y z using
    ⟨x,y,Classical.epsilon_spec z.debt⟩

variable [Timing] [GoodSpan]

lemma units : C.R ≐[coarse] 1 ∧ C.Λ ≐[coarse] 1 :=
  ⟨radius_coarse h.valid,(bandwidth h.valid).2.1⟩

end Route

/-! ### Geometry and metric costs -/

structure Stop (a : Hy Legs) (C : Hy Cabin) (p : Hy ESU) extends Route a C where
  aboard : Ev (aboard C p)

namespace Stop

variable {p : Hy ESU} (h : Stop a C p)
include h

lemma spot : Ev (p ∈ C.spot) := h.aboard.mono Hour.aboard.spot

variable [LocalGeoAPI] [Stripe]

lemma axis_lower (hc : Ev (Polar C.c C.R)) :
    Ev (0 < axis p ∧ C.R/200 ≤ axis p) := by
  filter_upwards [h.geo,h.aboard,hc] with i g hp hc
  unfold Hour.aboard at hp
  have l := (Stripe.polar g ((cdist_le_dist p C.c).trans (by aprice [hp,g.pos]))).1 hc
  aprice [g.pos,l]

lemma radial (hc : Ev (Polar C.c C.R)) (s : Hy Sense) :
    ‖nun s p‖ ≐ 1 := by
  hprice [(h.axis_lower hc).left.mono fun e => Stripe.nun_rad s e]

end Stop

variable [Sparse] [StageCost] [LocalGeoAPI]

omit [Pace] [Span] in
lemma split_solder (b : Bool) (s : Hy Patch) {x : Hy (V 4)} (hx : Roomy x) :
    AllJetAt .base 1 (fun y => splitSolder b (s.pt y)) x := by
  have j := (coeff_jet (s := s) hx (StageCost.solder b)).mono (B := 1) (by aprice [kit_tiny])
  simpa only [sub_add_cancel] using j.add (AllJetAt.const (c := 1) (by aprice []))

namespace Route

variable (h : Route a C) (b : Bool) (s : Hy Patch) {x : Hy (V 4)}
include h

lemma gap_jet (hx : Roomy x) :
    JetAt coarse 2 1 (fun y => gap a b (s.pt y)) x := by
  simp only [gap,Pi.sub_apply]; ajprice [h.jet b s hx,split_solder b s hx]

lemma hole_jet (hx : Roomy x) :
    JetAt coarse 2 1 (fun y => hole a b (s.pt y)) x := by
  simp only [hole,Pi.sub_apply]; ajprice [h.metric_jet b s hx,split_jet b s hx]

end Route

/-! ### Payment by sampling -/

namespace Stop
variable {p : Hy ESU} (h : Stop a C p)
variable (b : Bool)

open scoped RM.BudgetPrice
include h

lemma move_ray [Stripe] {s : Hy Sense} (hc : Ev (Polar C.c C.R))
    (t : Hy ℝ) (eq : t-p.1 ≺[coarse] 1) :
    ‖ray b p s - ray b (t,p.2) s‖ ≺[coarse] 1 := by
  have e := ((tandem p t eq).compare (f := splitMetric b)
    (fun s _ hx => by ajprice [split_jet b s hx]) 0).1
  have r := h.radial hc s
  have d := (stable_ray (split_close b p) r).diff (stable_ray (split_close b (t,p.2)) r)
  simp only [Prod.mk_sub_mk,sub_self] at d
  change ‖ray b p s - ray b (t,p.2) s‖ ≲ _ at d
  hprice [d,e]

variable [Stripe] [Timing] [GoodSpan]

lemma move {r t w : Hy ℝ} (d : t-p.1 ≺[coarse] 1)
    (big : Ev (0 < w) ∧ (1 ≲[coarse] w)) (tiny : r ≺ w)
    (q : Ev (Due C a b (t,p.2) r (-0.10) (-0.05))) :
    Ev (Due C a b p w (-0.09) (-0.03)) := by
  have td := tandem p t d
  unfold Due at q ⊢
  rw [ev_or] at q ⊢
  rcases q with full | striped
  · left
    refine eventually_all.mpr fun i => ?_
    have e := (td.compare (fun s _ hx => h.gap_jet b s hx) i).2.1
    change Ev (C.R * ‖Ederiv i (gap a b) p‖ ≤ w)
    hprice [e,big,tiny,full.mono fun q => q i,h.radius]
  obtain ⟨s,hs⟩ := ev_exists.mp striped
  right
  refine ev_exists.mpr ⟨s,Ev.and ?_ ?_⟩
  · unfold stripe at hs ⊢
    have g : Ev (|su s (t,p.2) - su s p| ≤ 10*|t-p.1|) :=
      .of_forall (by
        intro i
        apply (Stripe.su_dist ..).trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (cdist_le_dist ..).trans
        rw [Prod.dist_eq,dist_self,Real.dist_eq]
        exact max_le le_rfl (abs_nonneg _))
    exact hs.left.left.and (by price [g,hs.left.right,d,h.radius,h.high,h.units])
  · refine eventually_all.mpr fun i => ?_
    have hc : Ev (Polar C.c C.R) := hs.left.mono fun q => q.1
    have e := (td.compare (fun s _ hx => h.hole_jet b s hx) i).2
    have rn : ‖ray b p s‖ ≲ 1 :=
      (stable_ray (split_close b p) (h.radial hc s)).bound
    change Ev (C.R * ‖Ederiv i (hole a b) p *ᵥ ray b p s‖ ≤ w + C.Λ ^ (-0.03:ℝ))
    hprice [e,rn,sz (mv_diff (Ederiv i (hole a b) p) (Ederiv i (hole a b) (t,p.2))
      (ray b p s) (ray b (t,p.2) s)),
      h.move_ray b (s := s) hc t d,hs.right.mono fun q => q i,big,tiny,h.radius,h.high]

lemma paid (side : Ev (side b p)) (δ : Hy ℝ) (pos : Ev (0 < δ)) (tiny : δ ≺[coarse] 1) :
    Ev (Due C a b p (slack C (fee C a δ) p) (-0.09) (-0.03)) := by
  obtain ⟨t,j⟩ := ev_exists.mp ((h.ledger.and pos).mono fun q => q.1.sample q.2 p.1)
  let x : Hy ℝ := t-p.1
  have n : Ev (|x| ≤ 2*δ) := j.left
  have d : x ≺[coarse] 1 := by aprice [n,tiny]
  have hi := j.right.right
  unfold rate at hi
  have boost := (h.ledger.and pos).mono fun q => (q.1.boost q.2 p.1).2.2.2
  unfold slack
  refine h.move b (r := tab C a t) (t := t) d
    (by price [h.units,h.high,h.radius,boost])
    (by price [hi,h.high,h.radius,boost,tiny]) ?_
  have m : Ev (|x| ≤ 0.0000003*C.R) := by aprice [d,h.radius,h.units]
  filter_upwards [m,h.aboard,side,j.right.left] with i m w s j
  refine j _ ?_ rfl b s
  have e : dist (t,p.2) p = |x| := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_left (abs_nonneg _)]
  change dist (t,p.2) C.c ≤ 0.0000015*C.R
  unfold Hour.aboard at w
  exact (dist_triangle _ p _).trans (by rw [e]; aprice [w,m])

end Stop

namespace Route
variable [Stripe] [Timing] [GoodSpan]
variable (h : Route a C)
include h

lemma tunedFee :
    Ev (0 < tune (Test C a) ∧ tune (Test C a) ≤ 1) ∧
    tune (Test C a) ≐[coarse] 1 ∧
    Ev (Test C a (tune (Test C a))) := by
  refine tuned _ fun δ pos tiny => ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  exact eventually_all.mpr fun b => ev_imp.mpr fun hs => Stop.paid ⟨h,hp⟩ b hs δ pos tiny

lemma boost (t : Hy ℝ) :
    Ev (deriv (dues C) t ≤ deriv (bill C a) t ∧ deriv (prompt C) t ≤ deriv (bill C a) t) :=
  (h.ledger.and h.tunedFee.1.left).mono fun q => (q.1.boost q.2 t).imp_right And.left

open scoped Years.TimePrice RM.BudgetPrice in
lemma charge : Charge C (bill C a) where
  small t ht := by
    have e := (h.ledger.and h.tunedFee.1.left).mono fun q => q.1.small q.2 t
    unfold bill; price [e,h.high,ht]
  jet t ht := by
    have s : sharp C ≲[coarse] 1 := by unfold sharp; aprice [h.units,h.high]
    have p := Smoother.jet (h.ledger.mono fun l => l.tiny)
      (b := coarse) (δ := tune (Test C a)) (by aprice [h.tunedFee.2.1]) t
    have j : AllJetAt coarse 1 (prompt C) t := by
      unfold prompt
      have g (f : ℝ → ℝ) (c : ContDiff ℝ ∞ f) (d : ∀ n x, |iteratedDeriv n f x| ≤ 1) :
          AllJetAt .base 1 f t := by
        refine full_jet (.of_forall c.contDiffAt) fun n => ?_
        have b : Ev (‖iteratedFDeriv ℝ n f t‖ ≤ 1) :=
          .of_forall ((norm_iteratedFDeriv_eq_norm_iteratedDeriv).trans_le (d n t))
        aprice [b]
      have sn := g _ Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
      have cs := g _ Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
      jprice [sn,cs,ht,s,h.units,h.high,step_jet (-sharp C/4 * Real.cos t)]
    exact ((dues_charge h.valid).jet t ht).add j |>.add p
  nonneg := by
    refine ev_forall.mpr fun t => ?_
    exact (((dues_charge h.valid).nonneg).and (h.boost t).left).mono fun q => (q.1 t).trans q.2
  floor := by
    refine ev_forall.mpr fun p => ?_
    filter_upwards [(dues_charge h.valid).floor,(h.boost p.1).left,h.radius.left]
      with i q t r using fun hp => (q _ hp).trans (mul_le_mul_of_nonneg_left t r.le)

end Route

/-! ### Stripe estimates -/

namespace Stop

variable [Stripe] [Timing] [GoodSpan] {p : Hy ESU}
variable (h : Stop a C p)
include h

lemma due (b : Bool) (hs : Ev (side b p)) :
    Ev (Due C a b p (slack C (bill C a) p) (-0.09) (-0.03)) := by
  filter_upwards [h.tunedFee.2.2,h.aboard,hs] with i test hp hs using test p hp b hs

lemma funded : Ev (N ^ (-3*kap) ≤ C.R * deriv (bill C a) p.1) :=
  (h.charge.floor.and h.aboard).mono fun q => q.1 _ q.2

end Stop

end

section
variable [Moment] [Horizon] [Tempo] (C : Cabin) (r : Sense)

def normal (p : ESU) := vecT 1 (-nun r p)

/-- Directional derivative of the stripe token. -/
def incline (p : ESU) (v : V 4) :=
  ((cu r p)^2 * deriv step (sharp C * su r p) * sharp C -
      su r p * step (sharp C * su r p)) * (normal r p ⬝ᵥ v)

/-- Negative directional derivative of the whole modulation factor. -/
def brake (p : ESU) (v : V 4) : ℝ := by
  classical
  exact if Polar C.c C.R then C.Λ ^ (-0.06:ℝ) *
    (incline C .pos p v + incline C .neg p v) else 0

variable [LocalGeoAPI] [Stripe] (s : Patch) {x : V 4}

lemma token_tan (hp : 0 < axis (s.pt x)) (v : V 4) :
    HasTan x (dx s x v) (fun y => token C r (s.pt y)) (incline C r (s.pt x) v) := by
  have m {f : ESU → ℝ} (hf : CmAt ESU ∞ f (s.pt x)) (a : ℝ)
      (d : ∀ i, Ederiv i f (s.pt x) = a * normal r (s.pt x) i) :
      HasTan x (dx s x v) (fun y => f (s.pt y)) (a * (normal r (s.pt x) ⬝ᵥ v)) := by
    simpa only [d,smul_eq_mul,dotProduct,Finset.mul_sum,
      mul_comm,mul_left_comm,mul_assoc] using!
      dx_tan ((s.cmAt_pt (by simp)).mp (hf.of_le (by simp))) v
  have c := Stripe.cm r hp
  have k (z w : ℝ) : HasTan z w step (w * deriv step z) :=
    ⟨smooth_step.differentiable (by simp) _, fderiv_eq_smul_deriv _⟩
  have t := (m c.2.1 _ (fun i => (Stripe.deriv r hp i).2)).mul
    (((HasTan.const _ _ (sharp C)).mul
      (m c.1 _ (fun i => (Stripe.deriv r hp i).1))).comp (k ..))
  unfold token
  rw [t.certificate]
  unfold incline
  ring

lemma factor_tan (hp : Polar C.c C.R → 0 < axis (s.pt x)) (v : V 4) :
    HasTan x (dx s x v) (fun y => factor C (s.pt y)) (-brake C (s.pt x) v) := by
  by_cases h : Polar C.c C.R
  · simp only [factor,brake,ite_eq_left h]
    simpa only [zero_mul,zero_add,zero_sub] using!
      (HasTan.const _ _ 1).sub ((HasTan.const _ _ (C.Λ ^ (-0.06:ℝ))).mul
        ((token_tan C .pos s (hp h) v).add (token_tan C .neg s (hp h) v)))
  simp only [factor,brake,ite_eq_right h,neg_zero]
  exact HasTan.const ..

lemma ride_eq {g : ESU → Mat 4 4} {ζ : V 4} {F : Weight}
    (hp : Polar C.c C.R → 0 < axis (s.pt x))
    (hg : Clean g (s.pt x) ζ)
    (hf : ContDiffAt ℝ 1 (over s F) (x,ζ))
    (hm : ContDiffAt ℝ 1 (over s (modulate C F)) (x,ζ)) :
    ride g (modulate C F) (s.pt x) ζ =
      -brake C (s.pt x) (speed g (s.pt x) ζ) * F (s.pt x) ζ +
        factor C (s.pt x) * ride g F (s.pt x) ζ := by
  have d := ((HasTan.id (x,ζ) (wake g s x ζ)).fst.comp
    (factor_tan C s hp (speed g (s.pt x) ζ))).mul (hg.transport hf)
  exact (hg.transport hm).eq.symm.trans d.eq

end

section
omit [Request] [Design]
variable [Stripe]

lemma unit (s : Hy Sense) (p : Hy ESU) :
    Ev (su s p ^ 2 + cu s p ^ 2 = 1) := .of_forall (Stripe.su_sq ..)

end

variable [Scene] [Pace] [Stage] [Span] [Stripe]
variable {a : Hy Legs} {C : Hy Cabin} {p : Hy ESU}

lemma Route.small_factor (h : Route a C) (p : Hy ESU) :
    factor C p - 1 ≲ C.Λ ^ (-0.06:ℝ) := by
  have b (s : Sense) : token C s p ≲ 1 := by
    have e : Ev (0 ≤ step (sharp C * su s p) ∧ step (sharp C * su s p) ≤ 1) :=
      .of_forall (step_range _)
    unfold token
    aprice [e,unit s p]
  have w : Ev (factor C p - 1 = 0 ∨
      factor C p - 1 = -(C.Λ ^ (-0.06:ℝ) * (token C .pos p + token C .neg p))) :=
    .of_forall (by intro; unfold factor; split <;> simp)
  rcases ev_or.mp w with e|e <;> aprice [e,b .pos,b .neg,h.high]

variable [LocalGeoAPI]
section
variable [Timing] [GoodSpan]

namespace Stop
variable (s : Hy Patch) {x : Hy (V 4)}

omit [Timing] [GoodSpan] in
lemma zone (h : Stop a C p) : Ev (Polar C.c C.R → 0 < axis p) :=
  ev_imp.mpr fun hc => (h.axis_lower hc).left

lemma factor_jet (hx : Roomy x) (h : Stop a C (s.pt x)) :
    AllJetAt coarse 1 (fun y => factor C (s.pt y)) x := by
  by_cases hc : Ev (Polar C.c C.R)
  swap
  · exact (AllJetAt.const (c := 1) (by aprice [])).congr
      ((ev_not.mpr hc).mono fun n => .of_forall fun _ => by simp only [factor,ite_eq_right n])
  let p : Hy ESU := s.pt x
  have ax := h.axis_lower hc
  have shp : sharp C ≲[coarse] 1 := by unfold sharp; aprice [h.high,h.units]
  have j (r : Sense) : AllJetAt coarse 1 (fun y => token C r (s.pt y)) x := by
    have w (l : List (Fin 4)) :
        Ederivs l (su r) p ≲[coarse] 1 ∧ Ederivs l (cu r) p ≲[coarse] 1 := by
      induction l using List.reverseRecOn with
      | nil =>
        change su r p ≲[coarse] 1 ∧ cu r p ≲[coarse] 1
        aprice [unit r p]
      | append_singleton l i =>
        obtain ⟨K,k⟩ := Stripe.cost l
        unfold p
        aprice [ax,h.units,h.radius,ax.left.mono fun pos => (k r _ pos).2 i]
    unfold p at w
    have m : AllJetAt coarse 1 (fun y => su r (s.pt y)) x :=
      fun k => patch_jet hx (ax.left.mono fun pos =>
        (Stripe.cm r pos).1.of_le (WithTop.coe_le_coe.mpr le_top))
        (fun l _ => by aprice [w l])
    have n : AllJetAt coarse 1 (fun y => cu r (s.pt y)) x :=
      fun k => patch_jet hx (ax.left.mono fun pos =>
        (Stripe.cm r pos).2.1.of_le (WithTop.coe_le_coe.mpr le_top))
        (fun l _ => by aprice [w l])
    unfold token
    ajprice [m,n,step_jet (sharp C * su r (s.pt x)),shp]
  have k : AllJetAt coarse 1
      (fun y => 1 - C.Λ ^ (-0.06:ℝ) *
        (token C .pos (s.pt y) + token C .neg (s.pt y))) x := by
    ajprice [j .pos,j .neg,h.units,h.high]
  exact k.congr (hc.mono fun q => .of_forall fun _ => by simp only [factor,ite_eq_left q])

lemma cm_deriv (h : Stop a C p) :
    Ev (CmAt ESU 1 (factor C) p ∧
      ∀ i, Ederiv i (factor C) p = -brake C p (Pi.single i 1)) := by
  obtain ⟨s,x,hx,rfl⟩ := cover @p
  filter_upwards [cd1 (h.factor_jet s hx),h.zone] with i j q
  exact ⟨(s.cmAt_pt (by simp)).mpr j,
    fun k => (dx_single j k).eq.symm.trans (factor_tan C s q _).eq⟩

open scoped RM.BudgetPrice

lemma jet (hx : Roomy x) (h : Stop a C (s.pt x))
    {F : Hy Weight} (hf : Base F) {ζ : Hy (V 4)} (hz : Nice ζ) :
    AllJetAt coarse 1 (over s (modulate C F)) (x,ζ) := by
  let f : Hy (V 4 → ℝ) := fun y => factor C (s.pt y)
  have k : AllJetAt coarse 1 f x := h.factor_jet s hx
  have b : ‖(x,ζ)‖ ≲ 1 := by hprice [hx.size,hz.size]
  change AllJetAt coarse 1 (fun z => f z.1 * over s F z) (x,ζ)
  jprice [k,b,hf.jet s x ζ hx hz]

end Stop

end

/-! ### Stripe gains

Up to small errors the increment of a token is supported
on the stripe and is proportional (nonnegative coefficient)
to normal pairing.
-/

namespace Stop

variable (h : Stop a C p) {s : Hy Sense} {v : Hy (V 4)}

include h

lemma normal_bound (hc : Ev (Polar C.c C.R)) :
    ‖normal s p‖ ≲ 1 := by unfold normal; hprice [h.radial hc s]

omit [LocalGeoAPI] [Stripe] in
lemma steep : Ev (sharp C * C.R = C.Λ ^ (0.08:ℝ) ∧ 0 < sharp C) := by
  unfold sharp; aprice [h.high,h.radius]

omit [LocalGeoAPI] [Stripe] in
lemma core_stripe (hs : Ev (stripe C p s (-0.09))) :
    Ev (|sharp C * su s p| ≤ 1/2) := by
  unfold stripe at hs
  aprice [hs.right,h.steep,h.high,h.radius]

/-- A nonnegative coefficient. -/
def coeff [Moment] [Horizon] [Tempo] (C : Cabin) (s : Sense) (p : ESU) :=
  (cu s p)^2 * deriv step (sharp C * su s p) * sharp C

omit [LocalGeoAPI] in
lemma coeff_cost :
    Ev (0 ≤ coeff C s p) ∧ (coeff C s p ≲ sharp C) := by
  have d : Ev (0 ≤ deriv step (sharp C * su s p)) := .of_forall (step_slope _)
  unfold coeff
  aprice [d,h.steep,unit s p,step_slow (sharp C * su s p)]

omit h [Stage] [LocalGeoAPI] [Stripe] in
lemma coeff_zero (hs : ¬Ev (|sharp C * su s p| ≤ 1)) :
    Ev (coeff C s p = 0) :=
  (ev_not.mpr hs).mono fun n => by
    rw [coeff,step_flat (le_of_not_ge n),mul_zero,zero_mul]

omit [LocalGeoAPI] in
lemma coeff_height (hs : Ev (stripe C p s (-0.09))) :
    coeff C s p ≐ sharp C := by
  have q := h.core_stripe hs
  have w : (cu s p)^2 ≐ 1 := by aprice [q,h.steep,h.high,h.radius,unit s p]
  unfold coeff; aprice [w,step_fast q]

lemma incline_error (hc : Ev (Polar C.c C.R)) (hv : ‖v‖ ≲ 1) :
    incline C s p v - coeff C s p * (normal s p ⬝ᵥ v) ≲ 1 := by
  simp only [incline,coeff,sub_mul,sub_sub_cancel_left]
  hprice [hv,h.normal_bound (s := s) hc,unit s p,(step_jet (sharp C * su s p)).val]

omit h [Stage] [LocalGeoAPI] [Stripe] in
lemma dual (hc : Ev (Polar C.c C.R)) (s : Hy Sense) (v : Hy (V 4)) :
    Ev (brake C p v = C.Λ ^ (-0.06:ℝ) * (incline C s p v + incline C (-s) p v)) :=
  hc.mono fun q => by rw [brake,ite_eq_left q]; cases s <;> first | rfl | rw [add_comm]; rfl

omit h [Stage] [LocalGeoAPI] [Stripe] in
lemma off (hc : ¬ Ev (Polar C.c C.R)) (v : Hy (V 4)) : Ev (brake C p v = 0) :=
  (ev_not.mpr hc).mono fun q => by rw [brake,ite_eq_right q]

end Stop

namespace Stop

variable (h : Stop a C p)

include h

omit [LocalGeoAPI] [Stripe] in
lemma gap_size (b : Bool) (hs : Ev (side b p)) :
    Ev (‖gap a b p‖ ≤ C.Λ ^ (-0.10:ℝ)) :=
  (h.control.and (h.spot.and hs)).mono fun q => q.1.small p q.2.1 _ q.2.2

omit [LocalGeoAPI] [Stripe] in
lemma grad (b : Bool) (hs : Ev (side b p)) (i : Fin 4) :
    Ev (C.R * ‖Ederiv i (gap a b) p‖ ≤ C.Λ ^ (0.012:ℝ)) :=
  (h.control.and (h.spot.and hs)).mono fun q => q.1.grad p q.2.1 _ q.2.2 i

/-! ### Covering the stripe costs at the wall -/

omit h [Stage] [Span] [Pace] [Scene] [Request] [Design] [LocalGeoAPI] [Stripe] in
lemma wall_abs {p : ESU} (w : ESU.z p = 0) (s : Sense) :
    |Real.cos p.1| = |su s p| := by
  have e : axis p^2 + ESU.z p^2 = 1 := S3.sq_xyz_add_sq_z _
  rw [su,w,mul_zero,zero_sub,abs_neg]
  cases s <;> dsimp [Sense.val] <;> aprice [w,e]

variable [Sparse] [StageCost] [Timing] [GoodSpan]

lemma burn (w : Ev (ESU.z p = 0)) {s : Hy Sense} (hs : Ev (|sharp C * su s p| ≤ 1)) :
    Ev (C.Λ ^ (0.04:ℝ) ≤ C.R * deriv (bill C a) p.1) := by
  have c : Ev (|Real.cos p.1| = |su s p|) := w.mono fun q => wall_abs q _
  have v : Ev (Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2 = 1) :=
    .of_forall (Real.sin_sq_add_cos_sq _)
  have ct : Real.cos p.1 ≺ 1 := by aprice [c,hs,h.steep,h.high,h.radius]
  have k : Ev (Real.sin p.1 ^ 2 ≥ 1/2) := by aprice [ct,v]
  have n : Ev (|-sharp C/4 * Real.cos p.1| ≤ 1/2) := by aprice [hs,c]
  have d : Ev (0 ≤ deriv step (-sharp C/4 * Real.cos p.1)) := .of_forall (step_slope _)
  aprice [step_fast n,d,k,h.high,h.radius,h.steep,(h.boost p.1).right,
    h.ledger.mono fun q => (prompt_pos _ q.lo q.pos p.1).1]

lemma burn_incline (w : Ev (ESU.z p = 0)) (hc : Ev (Polar C.c C.R))
    (s : Hy Sense) {v : Hy (V 4)} (hv : ‖v‖ ≲ 1) :
    C.Λ ^ (-0.06:ℝ) * incline C s p v ≺ deriv (bill C a) p.1 := by
  have e := h.incline_error (s := s) hc hv
  by_cases hs : Ev (|sharp C * su s p| ≤ 1)
  · hprice [e,h.normal_bound (s := s) hc,hv,h.radius,h.burn w hs,h.high,h.steep,
      h.coeff_cost (s := s)]
  aprice [e,coeff_zero hs,h.radius,h.high,h.funded]

lemma wall_grad (w : Ev (ESU.z p = 0)) (b : Bool) (hs : Ev (side b p)) (i : Fin 4) :
    Ev (‖Ederiv i (gap a b) p‖ ≤ N ^ (-2*kap) * deriv (bill C a) p.1) := by
  rcases ev_or.mp (h.due b hs) with q|q
  · unfold slack at q
    aprice [q.mono fun z => z i,h.high,h.radius,h.funded]
  obtain ⟨s,k⟩ := ev_exists.mp q
  have e := h.burn w ((h.core_stripe k.left).mono fun r => r.trans (by norm_num))
  aprice [e,h.high,h.radius,h.grad b hs i]

lemma rail (w : Ev (ESU.z p = 0)) (F : Hy Weight) :
    Ev (Rail a F (ticket C a F) p) := by
  have side (b : Bool) : Ev (side b p) :=
    w.mono fun q => by simp [Escape.side,q]
  have fac : Ev (|factor C p - 1| ≤ N ^ (-10*kap)) := by aprice [h.small_factor p,h.high]
  have z : Ev (∀ b, ‖gap a b p‖ ≤ N ^ (-2*kap)) := by
    refine eventually_all.mpr fun b => ?_
    change Ev (‖gap a b p‖ ≤ N ^ (-2*kap))
    aprice [h.gap_size b (side b),h.high]
  have dz : Ev (∀ b i, ‖Ederiv i (gap a b) p‖ ≤ N ^ (-2*kap) * deriv (bill C a) p.1) :=
    eventually_all.mpr fun b => eventually_all.mpr (h.wall_grad w b (side b))
  have slope : Ev (∀ i, |Ederiv i (factor C) p| ≤ deriv (bill C a) p.1) := by
    refine eventually_all.mpr fun i => ?_
    change Ev (|Ederiv i (factor C) p| ≤ deriv (bill C a) p.1)
    let v : Hy (V 4) := Pi.single i 1
    have hv : ‖v‖ ≲ 1 := by unfold v; aprice []
    have e : Ev (Ederiv i (factor C) p = -brake C p v) := h.cm_deriv.right.mono fun q => q i
    by_cases hc : Ev (Polar C.c C.R)
    · aprice [e,h.burn_incline w hc .pos hv,h.burn_incline w hc (-Sense.pos) hv,
        dual (p := p) hc .pos v,h.funded,h.radius,h.high]
    aprice [off (p := p) hc v,e,h.funded,h.radius,h.high]
  filter_upwards [h.cm_deriv.left,fac,slope,z,dz] with i c f s x y using
    ⟨fun _ _ => rfl,c,f,s,x,y⟩

end Stop

end Edge

/-! ### Paying for metric derivatives

We give the transport comparison estimate. We first collect
some algebra for metric derivatives.
-/

namespace Edge
open Leak.Rays

def Q (x : Mat 4 4) := xᵀ * ESU.eta * x
def dq (x v : Mat 4 4) := vᵀ * ESU.eta * x + xᵀ * ESU.eta * v

lemma dq_symm (x v : Mat 4 4) : (dq x v)ᵀ = dq x v := by
  simp only [dq,transpose_add,transpose_mul,transpose_transpose,eta_reg.symm,
    Matrix.mul_assoc]
  rw [add_comm]

lemma dq_sub (x y v w : Mat 4 4) :
    dq x v - dq y w = dq x (v-w) + dq (x-y) w := by
  simp only [dq,transpose_sub,sub_mul,mul_sub]
  abel

lemma quadratic (A : Mat 4 4) (h : Aᵀ = A) (v w : V 4) :
    (v ⬝ᵥ A *ᵥ v) = ((v-w) ⬝ᵥ A *ᵥ (v-w)) + ((2:ℝ) • v - w) ⬝ᵥ A *ᵥ w := by
  have e : (w ⬝ᵥ A *ᵥ v) = (v ⬝ᵥ A *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose,h,dotProduct_comm]
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,e,sub_dotProduct,
    smul_dotProduct,smul_eq_mul]
  ring

lemma read_sub (G : Mat 4 4) (v : V 3) (A B : Mat 4 4) :
    readReal G .pos v (A-B) = readReal G .pos v A - readReal G .pos v B := by
  simp only [readReal,sub_mulVec,dotProduct_sub,sub_div]

lemma read_cost (G : Mat 4 4) (v : V 3) (A : Mat 4 4) :
    readReal G .pos v A =
      (rootRay G .pos v ⬝ᵥ A *ᵥ rootRay G .pos v) * (rootVec G .pos v 0) / 2 := by
  let w := rootVec G .pos v
  change (w ⬝ᵥ A *ᵥ w) / (2*w 0) = (((w 0)⁻¹ • w) ⬝ᵥ A *ᵥ ((w 0)⁻¹ • w)) * w 0 / 2
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  by_cases n : w 0 = 0
  · simp [n]
  field_simp

lemma cm_Q {f : ESU → Mat 4 4} {p : ESU} (hf : CmAt ESU 1 f p) :
    CmAt ESU 1 (Q ∘ f) p :=
  (hf.matrix_transpose.matrix_mul cmAt_const).matrix_mul hf

lemma deriv_q [LocalGeoAPI] {f : ESU → Mat 4 4} {p : ESU} (hf : CmAt ESU 1 f p) (i : Fin 4) :
    Ederiv i (Q ∘ f) p = dq (f p) (Ederiv i f p) := by
  obtain ⟨s,x,_,rfl⟩ := Patch.cover p
  have d := dx_single ((s.cmAt_pt (by simp)).mp hf) i
  have e := ((d.transpose.matrix_mul (.const _ _ ESU.eta)).matrix_mul d).eq
  rw [Matrix.mul_zero,add_zero] at e
  exact (dx_single ((s.cmAt_pt (by simp)).mp (cm_Q hf)) i).eq.symm.trans e

variable [Request] [Design] [Scene] [Pace] [Stage] [Span]
variable {a : Hy Legs} {C : Hy Cabin} {p : Hy ESU}

section
variable [LocalGeoAPI] [Sparse] [StageCost]

omit [Pace] [Span] in
lemma solder_size (b : Bool) (p : Hy ESU) (i : Fin 4) :
    ‖splitSolder b p‖ ≲ 1 ∧ ‖Ederiv i (splitSolder b) p‖ ≲ 1 := by
  obtain ⟨s,x,hx,rfl⟩ := cover @p
  have j := split_solder b s hx
  have e := sz ((cd1 j).mono fun q => (dx_single q i).eq)
  unfold dx at e
  hprice [e,j.val,j.fderiv.val,(Patch.jet_freq s .base hx).val]

lemma Stop.deriv (h : Stop a C p) (b : Bool) (hs : Ev (side b p)) (i : Fin 4) :
    Ev (Ederiv i (cloth a b) p - Ederiv i (splitMetric b) p =
      Ederiv i (hole a b) p) ∧
    Ev ((Ederiv i (hole a b) p)ᵀ = Ederiv i (hole a b) p) ∧
    ‖Ederiv i (hole a b) p‖ ≲ ‖Ederiv i (gap a b) p‖ + C.Λ ^ (-0.10:ℝ) := by
  have e : Ev (Ederiv i (cloth a b) p - Ederiv i (splitMetric b) p =
      Ederiv i (hole a b) p ∧
      Ederiv i (hole a b) p = dq (a b p) (Ederiv i (gap a b) p) +
        dq (gap a b p) (Ederiv i (splitSolder b) p)) := by
    filter_upwards [(h.low b).smooth,split_cm b] with _ x y
    have x' : CmAt ESU 1 (a b) p := x.cmAt.of_le (by simp)
    have y' : CmAt ESU 1 (splitSolder b) p := y.cmAt
    have v : Ederiv i (hole a b) p =
        Ederiv i (Q ∘ a b) p - Ederiv i (Q ∘ splitSolder b) p :=
      frD_sub _ (cm_Q x') (cm_Q y') _
    have u : Ederiv i (gap a b) p = _ := frD_sub _ x' y' _
    refine ⟨v.symm,?_⟩
    rw [v,deriv_q x',deriv_q y',dq_sub,u]
    rfl
  refine ⟨e.left,e.right.mono fun q => by rw [q,transpose_add,dq_symm,dq_symm],?_⟩
  unfold dq at e
  hprice [sz e.right,h.gap_size b hs,bounded_near (h.small b p hs),
    solder_size b p i,h.high]

lemma Stop.metric_diff (h : Stop a C p) (b : Bool) (hs : Ev (side b p)) :
    ‖cloth a b p - splitMetric b p‖ ≲ C.Λ ^ (-0.10:ℝ) := by
  have d : ‖cloth a b p - splitMetric b p‖ ≲ ‖gap a b p‖ :=
    (Deck.stable_metric (bounded_near (h.small b p hs))).diff
      (Deck.stable_metric (solder_size b p 0).1)
  aprice [d,h.gap_size b hs]

end

/-- At an actual characteristic. Also keep the matching background
frequency, and an allowance `A` combining stripe gain and time fee. -/
structure Visit (a : Hy Legs) (C : Hy Cabin) (p : Hy ESU) (b : Bool)
    (ζ ζ' : Hy (V 4)) (A : Hy ℝ) extends Stop a C p where
  side : Ev (onSide b p)
  key : Ev (Key (cloth a b p) ζ)
  twin : Ev (ζ' = rootCov (splitMetric b p) .pos (space ζ))
  pot : Ev (A = brake C p (speed (cloth a b) p ζ) +
    C.Λ ^ (-0.001:ℝ) * deriv (bill C a) p.1)

namespace Visit

variable {b : Bool} {ζ ζ' : Hy (V 4)} {A : Hy ℝ}
variable (h : Visit a C p b ζ ζ' A)
include h

local notation "G" => cloth a b
local notation "G'" => splitMetric b
local notation "ξ" => space ζ
local notation "V₁" => speed G p ζ
local notation "V₀" => speed G' p ζ'

lemma closed : Ev (Escape.side b p) := h.side.mono on_side
lemma shore : Shore (G p) ζ := h.toDeck.shore _ h.closed h.key

lemma sp : Ev (space ζ' = ξ) :=
  h.twin.mono fun q => by rw [q,space_rootCov]

lemma v_eq : Ev (V₀ = rootRay (G' p) .pos ξ) :=
  h.sp.mono fun q => by rw [speed,q]

variable [DispersionAPI]

lemma unit : ‖ξ‖ ≐ 1 := h.shore.spatial

lemma speed_cost : ‖V₁‖ ≲ 1 := (stable_ray h.shore.1 h.unit).bound

variable [LocalGeoAPI] [Sparse] [StageCost]

lemma freq_height : ζ 0 - ζ' 0 ≲ C.Λ ^ (-0.10:ℝ) := by
  have e : Ev (ζ 0 - ζ' 0 = -(hroot (G p) .pos ξ - hroot (G' p) .pos ξ)) := by
    filter_upwards [h.key,h.twin] with _ k q
    rw [q,rootCov,vecT_zero]; dsimp only [Sense.val]; linarith only [k.root]
  have d := (stable_root h.shore.1 h.unit).diff (stable_root (split_close b p) h.unit)
  simp only [Prod.mk_sub_mk, sub_self] at d
  hprice [e,d,h.metric_diff b h.closed]

lemma freq_diff : ‖ζ - ζ'‖ ≲ C.Λ ^ (-0.10:ℝ) := by
  have e : Ev (space (ζ - ζ') = 0) := h.sp.mono fun q => sub_eq_zero.mpr q.symm
  have d : (ζ - ζ') 0 ≲ C.Λ ^ (-0.10:ℝ) := h.freq_height
  hprice [sz e,d]

lemma back : Shore (G' p) ζ' := by
  refine ⟨split_close _ _,?_⟩
  have t : Ev (-2 ≤ ζ' 0 ∧ ζ' 0 ≤ -1/2) := by
    have v : Ev (ζ 0 = -1) := h.key.mono fun q => q.time
    have e : Ev (|ζ 0 - ζ' 0| < 1/2) := by aprice [h.freq_height,h.high]
    aprice [v,e]
  filter_upwards [t,h.sp,h.twin] with _ ht s q
  refine ⟨?_,ht⟩
  rw [s,q,rootCov,vecT_zero]; simp [Sense.val]

lemma ray_diff : ‖V₁ - V₀‖ ≲ C.Λ ^ (-0.10:ℝ) := by
  have e : Ev (V₁ - V₀ = rootRay (G p) .pos ξ - rootRay (G' p) .pos ξ) :=
    h.v_eq.mono fun q => by rw [q]; rfl
  have d := (stable_ray h.shore.1 h.unit).diff (stable_ray h.back.1 h.unit)
  simp only [Prod.mk_sub_mk, sub_self] at d
  hprice [sz e,d,h.metric_diff b h.closed]

variable [Stripe] [RayShape]
variable {s : Hy Sense}

local notation "θ" s:max => ‖dir ξ - nun s p‖

omit [Sparse] [StageCost] in
lemma incidence (hc : Ev (Polar C.c C.R)) :
    Ev ((θ s)^2 / 10 ≤ (normal s p ⬝ᵥ V₀) + |su s p|) := by
  have n : Ev (‖ξ‖ ≠ 0) := by aprice [h.unit]
  filter_upwards [RayShape.align,h.side,(h.axis_lower hc).left,n,h.v_eq]
    with _ g d pos n e
  rw [e,splitMetric_eq d]
  simpa only [Sense.val,one_smul] using! g.cross p pos s .pos ξ (norm_ne_zero_iff.mp n)

lemma impact (hc : Ev (Polar C.c C.R)) :
    Ev (Stop.coeff C s p * (θ s)^2/10 ≤ incline C s p V₁ + C.Λ ^ (0.002:ℝ)/C.R) := by
  have d := h.incline_error (s := s) hc h.speed_cost
  by_cases hn : Ev (|sharp C * su s p| ≤ 1)
  swap
  · aprice [d,Stop.coeff_zero hn,h.high,h.radius]
  have k : Ev ((normal s p ⬝ᵥ V₁) - (normal s p ⬝ᵥ V₀) =
      normal s p ⬝ᵥ (V₁-V₀)) := .of_forall (dotProduct_sub ..).symm
  have e : ((normal s p ⬝ᵥ V₁) - (normal s p ⬝ᵥ V₀)) ≲ C.Λ ^ (-0.10:ℝ) := by
    hprice [k,h.ray_diff,h.normal_bound (s := s) hc]
  let c : Hy ℝ := Stop.coeff C s p
  have cost : Ev (0 ≤ c) ∧ c ≲ sharp C := h.coeff_cost
  have err : c * (|su s p| - ((normal s p ⬝ᵥ V₁) - (normal s p ⬝ᵥ V₀))) ≲ 1/C.R := by
    aprice [cost,hn,h.steep,h.high,h.radius,e]
  have b : Ev (c * (|su s p| - ((normal s p ⬝ᵥ V₁) - (normal s p ⬝ᵥ V₀))) -
      (incline C s p V₁ - c * (normal s p ⬝ᵥ V₁)) ≤ C.Λ ^ (0.002:ℝ)/C.R) := by
    unfold c at *
    aprice [d,err,h.high,h.radius]
  unfold c at *
  filter_upwards [b,cost.1,h.incidence (s := s) hc] with _ b n i
  linarith only [b,mul_le_mul_of_nonneg_left i n]

lemma incline_low (s : Hy Sense) (hc : Ev (Polar C.c C.R)) :
    Ev (0 ≤ incline C s p V₁ + C.Λ ^ (0.002:ℝ)/C.R) := by
  aprice [h.impact (s := s) hc,(h.coeff_cost (s := s)).1]

lemma brake_low : Ev (-(C.Λ ^ (-0.05:ℝ)/C.R) ≤ brake C p V₁) := by
  by_cases hc : Ev (Polar C.c C.R)
  · aprice [Stop.dual (p := p) hc .pos V₁,h.incline_low .pos hc,
      h.incline_low (-Sense.pos) hc,h.high,h.radius]
  aprice [Stop.off (p := p) hc V₁,h.high,h.radius]

variable [Timing] [GoodSpan]

lemma positive : Ev (0 < A ∧ C.Λ ^ (-0.001:ℝ) * deriv (bill C a) p.1 / 2 ≤ A) := by
  have g : Ev (C.Λ ^ (-0.05:ℝ)/C.R < C.Λ ^ (-0.001:ℝ) * deriv (bill C a) p.1 / 2) := by
    aprice [h.high,h.radius,h.funded]
  aprice [g,h.pot,h.brake_low,h.high,h.radius]

lemma floor : Ev (C.Λ ^ (-0.0015:ℝ) ≤ C.R * A) := by
  aprice [h.positive,h.funded,h.high,h.radius]

/-- Central stripe payment. The allowance includes both a time cost
and the actual directional derivative (negated) of the modulation.
This second part is what can cover the space-dependent high rate
on the stripe, after accounting for the squared angular error.
Both stripes can be handled simultaneously. -/
lemma stripe_gain (hs : Ev (stripe C p s (-0.09))) :
    C.Λ ^ (0.02:ℝ) * (θ s)^2 ≲ C.R * A := by
  have hc := hs.mono fun q => q.1
  have t : incline C s p V₁ + C.Λ ^ (0.002:ℝ)/C.R ≲ C.Λ ^ (0.06:ℝ)*A := by
    aprice [h.pot,h.incline_low s hc,h.incline_low (-s) hc,Stop.dual (p := p) hc s V₁,
      h.floor,h.funded,h.high,h.radius]
  aprice [t,h.impact (s := s) hc,h.coeff_height hs,(h.coeff_cost (s := s)).1,
    h.steep,h.high,h.radius]

lemma payment : slack C (bill C a) p ≺[faint] C.R * A := by
  unfold slack; aprice [h.floor,h.positive,h.radius,h.high,h.funded]

lemma rare : C.Λ ^ (-0.03:ℝ) ≺[faint] C.R * A := by
  aprice [h.floor,h.high]

lemma rare' : C.Λ ^ (-0.10:ℝ) ≺[faint] A := by
  aprice [h.floor,h.high,h.radius]

/-! ### Metric derivative error

On the stripe, our packet estimate gives the small derivative
bound only with contraction at the stripe direction. By symmetry
we are left with an angle squared.
-/

local notation "D" i:max => Ederiv i (hole a b) p

omit [Timing] [GoodSpan] [RayShape] in
lemma gap_ray (hc : Ev (Polar C.c C.R)) :
    ‖ray b p s‖ ≲ 1 ∧
    ‖V₁ - ray b p s‖ ≲ θ s + C.Λ ^ (-0.10:ℝ) := by
  have pos : Ev (0 < rad ξ) := by hprice [h.unit]
  have r : Ev (rad (dir ξ) = 1) :=
    (show Ev (‖ξ‖ ≠ 0) by aprice [h.unit]).mono fun n => rad_dir (norm_ne_zero_iff.mp n)
  have v := stable_ray h.back.1 («ξ» := dir ξ) (by hprice [r])
  have w := stable_ray h.back.1 (h.radial hc s)
  refine ⟨w.bound,?_⟩
  have d := v.diff w
  simp only [Prod.mk_sub_mk, sub_self] at d
  have e : Ev (V₀ = rootRay (G' p) .pos (dir ξ)) := by
    filter_upwards [h.v_eq,pos] with _ v n
    rw [v,dir,rootRay_smul _ _ (inv_pos.mpr n)]
  have t : Ev (V₁ - ray b p s =
      V₁ - V₀ + (rootRay (G' p) .pos (dir ξ) - rootRay (G' p) .pos (nun s p))) :=
    e.mono fun q => by rw [← q,sub_add_sub_cancel]; rfl
  hprice [sz t,d,h.ray_diff,h.high]

lemma costQ (i : Fin 4) :
    V₁ ⬝ᵥ (D i *ᵥ V₁) ≺[faint] A := by
  have k := h.deriv b h.closed i
  rcases ev_or.mp (h.due b h.closed) with full|striped
  · have d : ‖D i‖ ≺[faint] A := by
      aprice [k.2.2,full.mono fun q => q i,h.payment,h.radius,h.rare']
    hprice [h.speed_cost,d]
  obtain ⟨s,z⟩ := ev_exists.mp striped
  have w := h.gap_ray (s := s) (z.left.mono fun q => q.1)
  have near : ‖D i *ᵥ ray b p s‖ ≺[faint] A := by
    aprice [z.right.mono fun q => q i,h.payment,h.radius,h.rare]
  have high : ‖D i‖ ≲ C.Λ ^ (0.012:ℝ) / C.R := by
    aprice [k.2.2,h.grad b h.closed i,h.high,h.radius]
  have angle : ‖D i‖ * ‖V₁ - ray b p s‖^2 ≺[faint] A := by
    aprice [high,w.2,h.stripe_gain z.left,h.floor,h.high,h.radius]
  have e := k.2.1.mono fun q => quadratic _ q V₁ (ray b p s)
  hprice [e,h.speed_cost,w.1,near,angle]

lemma cost_read (i : Fin 4) :
    readReal (G p) .pos ξ (Ederiv i G p) -
        readReal (G' p) .pos (space ζ') (Ederiv i G' p) ≺[faint] A := by
  let K : Hy (Mat 4 4) := Ederiv i G' p
  have k : ‖K‖ ≲ 1 := split_deriv b p i
  have d := (stable_read h.shore.1 h.unit k).diff (stable_read h.back.1 h.unit k)
  simp only [Prod.mk_sub_mk,sub_self] at d
  have e : Ev (readReal (G p) .pos ξ (Ederiv i G p) -
      readReal (G' p) .pos (space ζ') (Ederiv i G' p) =
      ((V₁ ⬝ᵥ D i *ᵥ V₁) * rootVec (G p) .pos ξ 0 / 2) +
      (readReal (G p) .pos ξ K - readReal (G' p) .pos ξ K)) := by
    filter_upwards [h.sp,(h.deriv b h.closed i).1] with _ s q
    rw [speed,s,← read_cost,← q,read_sub]
    dsimp only [K]; rw [sub_add_sub_cancel]
  hprice [d,e,h.costQ i,(stable_vec h.shore.1 h.unit).bound,
    h.metric_diff b h.closed,h.rare']

lemma cost_wake {t : Hy Patch} {x : Hy (V 4)}
    (hx : Roomy x) (hp : Ev (t.pt x = p)) :
    ‖wake G t x ζ - wake G' t x ζ'‖ ≺[faint] A := by
  have d := (stable_torsion h.shore.nice.size h.speed_cost).diff
    (stable_torsion h.back.nice.size (stable_ray h.back.1 h.back.spatial).bound)
  -- speed actual and back
  simp only [Prod.mk_sub_mk] at d
  change ‖torsion ζ V₁ - torsion ζ' V₀‖ ≲ ‖(ζ - ζ', V₁-V₀)‖ at d
  let v : Hy (V 4) := fun i =>
    readReal (G p) .pos ξ (Ederiv i G p) - readReal (G' p) .pos (space ζ') (Ederiv i G' p)
  obtain ⟨i,q⟩ := peak @v
  have vi : v i ≺[faint] A := h.cost_read i
  have e : Ev (wake G t x ζ - wake G' t x ζ' =
      ((t.freq x)ᵀ *ᵥ (V₁ - V₀), v + (torsion ζ V₁ - torsion ζ' V₀))) := by
    filter_upwards [hp] with _ ep
    simp only [wake,ep,force,dx,Prod.mk_sub_mk,mulVec_sub]
    rw [add_sub_add_comm]
    rfl
  hprice [sz e,h.freq_diff,h.ray_diff,h.rare',d,q,vi,(Patch.jet_freq t .base hx).val]

/-! ### Completing transport -/

variable {F : Hy Weight} (f : Base F)
include f

lemma compare :
    (F p ζ - F p ζ' ≲[faint] C.Λ ^ (-0.10:ℝ)) ∧
    (ride G F p ζ - ride G' F p ζ' ≺[faint] A) := by
  obtain ⟨t,x,hx,rfl⟩ := cover @p
  have j := f.jet t x ζ hx h.shore.nice
  have k (z : Hy (PS 4)) (hz : Ev (z ∈ segment ℝ (x,ζ) (x,ζ'))) :
      AllJetAt faint 1 (over t F) z := by
    have n := h.shore.nice.near («ξ» := z.2)
      (by aprice [segment_start (hz.mono snd_segment),h.freq_diff,h.high])
    exact f.jet t _ _ (hx.segment hx (hz.mono fst_segment)) n
  constructor
  · have d := mvt k
    simp only [over,Prod.mk_sub_mk,sub_self] at d
    hprice [d,h.freq_diff]
  · have e : Ev (ride G F (t.pt x) ζ - ride G' F (t.pt x) ζ' =
        fderiv ℝ (over t F) (x,ζ) (wake G t x ζ - wake G' t x ζ') +
        (fderiv ℝ (over t F) (x,ζ) - fderiv ℝ (over t F) (x,ζ')) (wake G' t x ζ')) := by
      filter_upwards [h.clean b h.shore,split_clean b (p := t.pt x) h.back.spatial,
        cd1 j,cd1 (f.jet t x ζ' hx h.back.nice)] with _ g g' j k
      rw [map_sub, _root_.sub_apply,sub_add_sub_cancel,
        (g.transport j).eq,(g'.transport k).eq]
    have d := mvt fun z hz => (k z hz).fderiv
    simp only [Prod.mk_sub_mk,sub_self] at d
    hprice [e,j.fderiv.val,h.cost_wake (t := t) hx (.of_forall rfl),
      d,h.freq_diff,h.rare',split_wake b (s := t) hx h.back]

lemma high_base :
    Ev (0 < F p ζ) ∧ F p ζ ≐[faint] 1 := by
  obtain ⟨t,x,hx,rfl⟩ := cover @p
  have v := (f.jet t x ζ hx h.shore.nice).val
  simp only [over] at v
  aprice [f.high _ _ _ h.side h.back.2,(h.compare f).1,h.high,v]

omit [Sparse] [StageCost] [RayShape] in
lemma modulation :
    Ev (ride G (modulate C F) p ζ =
      -brake C p V₁ * F p ζ + factor C p * ride G F p ζ) := by
  obtain ⟨t,x,hx,rfl⟩ := cover @p
  filter_upwards [h.zone,h.clean b h.shore,cd1 (f.jet t x ζ hx h.shore.nice),
    cd1 (h.jet t hx f h.shore.nice)] with _ z g j k using ride_eq C t z g j k

lemma march :
    Ev (factor C p * ride G F p ζ ≤ iota / 2 * sigma * F p ζ + A * F p ζ) := by
  have r : Ev (ride G' F p ζ' ≤ iota / 4 * sigma * F p ζ') := by
    filter_upwards [f.drift,h.side,cabin_hearth h.valid h.aboard,h.back.2]
      with _ d s t g using d _ _ _ s t g
  have k := h.compare f
  have q := h.high_base f
  have sf := h.small_factor p
  have e : Ev (0 < factor C p ∧ factor C p * F p ζ' ≤ 2 * F p ζ) := by
    have ef : Ev (|factor C p - 1| < 0.2) := by aprice [sf,h.high]
    have eqn : Ev (|F p ζ - F p ζ'| < 0.2 * F p ζ) := by aprice [q,k.1,h.high]
    aprice [eqn,ef]
  have w : Ev (factor C p * (ride G F p ζ - ride G' F p ζ') ≤ A * F p ζ) := by
    aprice [k.2,sf,h.high,q,h.positive]
  filter_upwards [r,e,w,sigma_rate.1] with _ r e w s
  linarith only [mul_le_mul_of_nonneg_left r e.1.le,w,
    mul_le_mul_of_nonneg_left e.2 (mul_nonneg (div_nonneg iota_pos.le
      (show (0:ℝ) ≤ 4 by norm_num)) s.le)]

lemma drift :
    Ev (ride G (modulate C F) p ζ ≤
      iota / 2 * sigma * F p ζ + N ^ (-kap) * deriv (bill C a) p.1) := by
  have e : Ev (C.Λ ^ (-0.001:ℝ) * deriv (bill C a) p.1 * F p ζ ≤
      N ^ (-kap) * deriv (bill C a) p.1) := by
    aprice [h.high,h.high_base f,h.funded,h.radius]
  filter_upwards [h.modulation f,h.march f,h.pot,e] with _ m q w e
  rw [w] at q
  rw [m]
  linarith only [q,e]

lemma price_tag :
    Ev (|modulate C F p ζ - F p ζ| ≤ N ^ (-10*kap)) := by
  have e : Ev (modulate C F p ζ - F p ζ = (factor C p - 1) * F p ζ) :=
    .of_forall (by intro; rw [sub_mul,one_mul]; rfl)
  aprice [e,h.high_base f,h.high,h.small_factor p]

end Visit

/-! ### Ticket conclusions -/

variable [Sparse] [Timing] [GoodSpan] [LocalGeoAPI] [StageCost]
variable [DispersionAPI] [RayShape] [Stripe]
variable {F : Hy Weight}

lemma Route.ready (h : Route a C) (f : Base F) :
    Ready a C F (ticket C a F) where
  charge := h.charge
  wall := ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun w =>
    Stop.rail ⟨h,hp⟩ w F
  hom := by
    filter_upwards [f.hom] with i hf
    intro p _ ζ hz t ht
    dsimp only [ticket,modulate]
    rw [hf _ _ hz _ ht,mul_left_comm]
  jet t _ _ hx hz hp := Stop.jet t hx ⟨h,hp⟩ f hz
  trip b p ζ hp hs hz := by
    have v : Visit a C p b ζ (rootCov (splitMetric b p) .pos (space ζ))
        (brake C p (speed (cloth a b) p ζ) + C.Λ ^ (-0.001:ℝ) * deriv (bill C a) p.1) :=
      ⟨⟨h,hp⟩,hs,hz,.of_forall rfl,.of_forall rfl⟩
    exact ⟨(v.high_base f).2.2,(v.high_base f).1.and ((v.price_tag f).and (v.drift f))⟩

end Edge

variable [Request] [Design]

def choose_ticket [Moment] [StagePt] [Horizon] [Tempo]
    (m : FL.Factory) (a : Legs) (F : Weight) (C : Cabin) (g : Gauge.MetricFn) : Ticket := by
  classical
  exact if C.Core then Pole.ticket m a C g F else Edge.ticket C a F

open Leak.Rays

/-- Internal ticket assignment, with all tile estimates. -/
public theorem tickets [Scene] [Pace] [Stage] [Span]
    [Sparse] [Timing] [GoodSpan] [LocalGeoAPI] [StageCost] [SymbolAlg]
    [DispersionAPI] [RayShape] [Stripe] [CabinAPI] [PhaseAPI]
    {a : Hy Legs} {F : Hy Weight} (base : Base F) (deck : Deck a) :
    ∃ T : Hy (Cabin → Gauge.MetricFn → Ticket),
      ∀ (C : Hy Cabin) (g : Hy Gauge.MetricFn),
        Load a C g → Ready a C F (T C g) := by
  obtain ⟨m,hm⟩ := PhaseAPI.build
  refine ⟨choose_ticket m a F,fun C g h => ?_⟩
  by_cases core : Ev C.Core
  · exact (Pole.ready base deck h core (maker := m) (fun l => hm _ _ l _)).congr
      (core.mono fun q => by simp [choose_ticket,q])
  have edge := ev_not.mpr core
  exact (Edge.Route.ready ⟨deck,h.valid,edge,h.edge edge⟩ base).congr
    (edge.mono fun q => by simp [choose_ticket,q])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour
