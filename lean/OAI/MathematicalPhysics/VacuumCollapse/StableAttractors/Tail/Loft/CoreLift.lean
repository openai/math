module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Veil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawFollow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Batten
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Bandstand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJEqOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight

/-!
# The regular metric, its slots, and the unknown to boost

Internal proofs for Clear/Stripe (and Arbor). Use the core extension as regular part of the
metric at the tip. Its tape there agrees with the original as far as initially
given (enough for the slot equation). Thus full time derivatives of all slots
are controlled by following this *regular* metric. Align it, subtract it and
the cusp to produce the remainder driven in by asymptotic data forces.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false

open Filter Topology

open scoped Dominance

open Wedge Cyl ER Set Aug Gauge
open Source (Config)
open scoped Accelerate

-- Keep [c.Ready] uniform through intermediate steps.

set_option linter.unusedSectionVars false

variable {c : Config} [c.Ready] {B : Loft c}

variable {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {R : ℋ ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {y : ℋ (X 4)} {t : ℋ ℝ}

private lemma fderiv_jeq {x : X 4} {q : ℕ∞} {f g : X 4 → E} (he : JEq x q f g) (hq : 1 ≤ q) :
    fderiv ℝ f x = fderiv ℝ g x := by
  apply ContinuousLinearMap.ext; intro v
  rw [fderiv_eq_sum, fderiv_eq_sum]
  simp_rw [fun i => (he.pd (m := 0) i (by simpa)).value]

namespace Good
variable (h : B.Good)
include h

lemma ice_sym (hy : Ev (y ∈ tube 1)) :
    ordinary.Sym ⊤ B.p.par.base.data (B.p.phi y) 1 1 := by
  apply h.settings
  evt [hy, h.charts] with hy g
  exact (g.phi_tube (by norm_num)).mpr hy

lemma ray_core (t : ℋ ℝ) : Ev (B.p.ray t ∈ B.core) := by
  evt [h.sound] with hs
  refine ⟨X.cons t focus, ?_, rfl⟩
  rw [← hs.center]
  exact hs.axis_mem hs.drumSet_core t

variable [CompleteSpace E] (f : ℋ (X 4 → E))

lemma agree : Ev (EqOn (B.ext f) f B.p.domain) :=
  h.repair_domain.1.mono fun g => g.eqOn _

lemma agree_core : Ev (EqOn (B.rep f) f B.core) :=
  h.repair_core.1.mono fun g => g.eqOn _

lemma ext_germ (hy : B.Open I y) : Ev (B.ext f =ᶠ[𝓝 (B.p.phi y)] f) := by
  evt [h.interior_iff, h.agree f, hy] with g e hy
  exact Eventually.mono (mem_interior_iff_mem_nhds.mp ((g _).mpr hy.2)) fun _ hx => e hx

lemma ray_jeq (ht : Ev (t ∈ I)) (hw : B.Warm I R w f)
    (hf : Ev (CAt c.W f (B.p.ray t))) :
    Ev (JEq (B.p.ray t) c.W (B.rep f) f) := by
  have g := (hw.rep (B.p.ray t) ht).uc c.W le_top
  evt [h.repair_core.1, h.ray_core t, g, hf, h.agree_core f] with hs hx hr hf e
  refine .of_eqOn hr hf ?_ e
  rw [hs.cones.lipDomain.closure_interior]
  exact subset_closure hx

end Good

/-! ## Slots following the regular metric -/

/-- The regular metric, in lab coordinates. -/
abbrev A (B : Loft c) : ℋ TenF := B.rep B.p.g
abbrev corePlay (B : Loft c) : ℋ (Play c) :=
  { B.p with path := (B.A, B.p.slots) }

namespace Good
variable (h : B.Good)
include h

lemma A_sym (z : ℋ (X 4)) : B.G.Sym ⊤ B.A z 1 1 :=
  h.warm.rep z (Ev.all trivial)

lemma A_ray (t : ℋ ℝ) : Ev (JEq (B.p.ray t) c.W B.A B.p.g) :=
  h.ray_jeq (I := univ) (t := t) _ (Ev.all trivial) h.warm (h.g_low (h.ray t)).uc.ev_nat

omit h in
lemma arity_le : ((c.arity + 1 : ℕ) : ℕ∞) ≤ c.W := by simpa using c.arity_one_W

-- `p.ray t` and `(p.slots t).pose.event t` are defeq.

lemma velocity_all : Ev (∀ t, HasDerivAt B.p.slots (B.corePlay.velocity t) t) := by
  apply Ev.forall_iff.mpr
  intro t
  evt [h.usable t, h.A_ray t, h.solved] with ok he g
  have e : B.corePlay.velocity t = B.p.velocity t :=
    DataJet.velocity_congr ok (he.left.lower c.arity_one_W) (he.tape arity_le)
  rw [e]; exact g.sol.slots t trivial

lemma germ (t : ℋ ℝ) : DataJet.Germ B.corePlay t where
  usable := by
    change Ev (Source.Usable _ B.p.par.base B.A B.p.rates _ (B.p.slots t))
    evt [h.usable t, h.A_ray t] with g e
    refine ⟨g.good, g.valid, ?_, e.left.lower c.arity_one_W, g.data⟩
    change Temporal (unpack (B.A (B.p.ray t)))
    rw [e.value]; exact g.temporal
  rates := ⟨_, cv_const.congr_ev (h.rates.mono fun e => e.symm), h.src⟩
  slots := h.slotLimit t
  value := by
    obtain ⟨g, q, hg⟩ := h.gLimit (h.ray t)
    exact ⟨g, q.congr_ev ((h.A_ray t).mono fun e => e.value.symm), hg⟩
  tape := ((h.g_low (h.ray t)).tape_unit_cost ((zero_add _).le.trans arity_le)).val.congr
    ((h.A_ray t).mono fun e => e.symm.tape arity_le)
  data := ((h.set_ray t).tape_unit_cost (l := ⊤) le_top).val
  eqn := h.velocity_all.mono fun g => Eventually.of_forall g

/-- All-time-derivative controlled slots. -/
lemma full_slots (t : ℋ ℝ) : B.G.Sym ⊤ B.p.slots t 1 1 :=
  (DataJet.follow (k := ⊤) (h.germ t) (Ev.all (le_refl _))
    ((h.A_sym _).tape_unit_cost le_top)
    ((h.set_ray _).tape_unit_cost le_top).of_ordinary).lower le_self_add

lemma chart : B.Spool ⊤ :=
  h.spool_via h.full_slots (fun _ => h.A_sym _) (fun t => (h.A_ray t).mono fun e => e.value)

end Good

/-! ## Components of the decomposition

Subtract in aligned coordinates:
actual metric minus regular part minus cusp = remainder `rem`.

Variation in a linear solution direction is `drem` (with lab variation
`a` for the regular part). Special case `dv`: use core extension again
for variation of regular part, as when sharpening a linear solution.
The more general version is for PBH.
Auxiliary system: no cusp, remainder `rv`.

We use the actual lab solutions themselves — so through the
deep estimate and its PDE-specific inputs there is no need
to pass back and forth between actual and repaired representatives.
Only at the end do we take limits up to the punctured boundary,
materialising estimates on the appropriate smooth representatives.
-/

section
variable (B : Loft c)

def M : ℋ TenF := B.A ∘ B.p.phi

/-- Aligned change for lab variation `a` of the regular metric.
Here `x` supplies the slot variation. -/
def turn (x : ℋ (Run c ℝ)) (a : ℋ TenF) : ℋ TenF := carry B.p x B.A a
abbrev dM (x : ℋ (Run c ℝ)) : ℋ TenF := B.turn x (B.rep x.g)

def rem : ℋ TenF := B.p.tail - B.M

def drem (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) (a : ℋ TenF) : ℋ TenF :=
  carry B.p x B.p.g x.g - dcusp B.p u x - B.turn x a
abbrev dv (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) : ℋ TenF :=
  B.drem u x (B.rep x.g)

variable [CompleteSpace E]

def regular (f : ℋ (X 4 → E)) : ℋ (X 4 → E) :=
  B.rep f ∘ B.p.phi
def rv (f : ℋ (X 4 → E)) : ℋ (X 4 → E) :=
  f ∘ B.p.phi - B.regular f
end

/-! ## Slots, linearized -/

variable {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)}

/-- The lab variation `a` of the regular part can replace the actual metric
variation at the ray: the corresponding aligned variations agree there, and
the slot variation satisfies the equation using the regular parts. -/
def Coherent (B : Loft c) (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) (a : ℋ TenF)
    (t : ℋ ℝ) : Prop :=
  Ev (∀ᶠ s in 𝓝 t,
    B.turn x a (X.cons s focus) = carry B.p x B.p.g x.g (X.cons s focus) ∧
    HasDerivAt x.slots (B.corePlay.linVelocity u (substitute x a) s) s)

lemma Good.mk_coherent (h : B.Good) {a : ℋ TenF}
    (hj : Ev (∀ᶠ s in 𝓝 t, JEq (B.p.ray s) (c.arity + 1) a x.g ∧
      HasDerivAt x.slots (B.p.linVelocity u x s) s)) :
    B.Coherent u x a t := by
  unfold Coherent
  have ax : Ev (∀ s, Source.Usable (c.arity + 1) B.p.par.base B.p.g B.p.rates s (B.p.slots s)
      ∧ JEq (B.p.ray s) c.W B.A B.p.g) :=
    Ev.forall_iff.mpr fun _ => (h.usable _).and (h.A_ray _)
  evt [hj, ax] with hj ax
  filter_upwards [hj] with s hs
  have d := hs.1
  obtain ⟨ok, e⟩ := ax s
  constructor
  · change a (B.p.ray s) + fderiv ℝ B.A (B.p.ray s) _ = _
    rw [d.value, fderiv_jeq e one_W]
    rfl
  have q : B.corePlay.linVelocity u (substitute x a) s = B.p.linVelocity u x s :=
    DataJet.linVelocity_congr ok (e.left.lower c.arity_one_W) (e.tape arity_le)
      d.right d.left (d.tape (by simp))
  rw [q]; exact hs.2

lemma Prices.cost (h : B.Prices I R w) : B.G.Dom (1 : ℋ ℝ) R := by dominance only [h.R]

lemma Prices.extra (h : B.Prices I R w) (z : ℋ ℝ) : B.G.Dom z (z * R ^ c.r) := by
  dominance only [h.R]

namespace Pilot
open scoped Source.Config
variable (h : B.Pilot I R w u x)
include h

lemma var_ray (ht : Ev (t ∈ I)) : Ev (JEq (B.p.ray t) c.W (B.rep x.g) x.g) :=
  h.ray_jeq _ ht h.relief (h.low_x ht).uc.ev_nat

lemma coherent (ht : Ev (t ∈ I)) : B.Coherent u x (B.rep x.g) t := by
  have e : Ev (∀ s ∈ I, JEq (B.p.ray s) c.W (B.rep x.g) x.g) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.var_ray
  apply h.mk_coherent
  evt [e, ht, h.prices.past, h.line.lin] with e ht hp g
  filter_upwards [hp.1.mem_nhds ht] with s hs
  exact ⟨(e _ hs).lower c.arity_one_W, g.slots _ hs⟩

/-- All-time-derivative controlled linear slots. Here and below we allow
an amplitude loss `R^r` on top of the input weight `w`; in
particular it pays for differentiating through slot arity. -/
lemma slots_var (ht : Ev (t ∈ I)) :
    B.G.Sym ⊤ x.slots t (fun _ => R) (w t * R ^ c.r) := by
  have hr := h.relief.rep (B.p.ray t) ht
  simp only [Play.ray_time] at hr
  have hR := h.prices.cost
  refine (DataJet.lin_follow (k := ⊤) (h.germ t) (v := substitute x (B.rep x.g)) (u := u)
    h.prices.R
    (((h.A_sym _).tape_unit_cost le_top).cost fun _ => hR)
    (((h.set_ray _).tape_unit_cost le_top).of_ordinary.cost fun _ => hR)
    (Ev.mono (h.coherent ht) fun g => g.mono fun _ => And.right)
    ((h.cue t ht).speed.trans (h.prices.extra _))
    ((h.line.slots t ht).val.trans (h.prices.extra _))
    ((h.var_ray ht).mono fun d => d.left.lower c.arity_one_W) ?_).lower le_self_add
  have ha : c.arity + 1 ≤ c.r := by budget c []
  exact (hr.tape_iso hR le_top).mono (by dominance only [hR, ha])

end Pilot

/-! ## Rough pricing -/

lemma Good.order_gt (h : B.Good) : Source.m B.b ≤ order c := by
  linarith only [h.m_range.2, order_lo (c := c)]

lemma Good.quiet_order (h : B.Good) : order c ≤ Source.m B.b + c.α * c.D / 20 := by
  unfold order; linarith only [h.m_range.1, (surplus (c := c)).1]

lemma Good.isotropic (g : B.Good) (hy : B.Closed I y) :
    B.G.Dom R (R / B.bad y) := by dominance only [g.bad_bd hy, g.bad_pos hy]

lemma Open.univ (hy : B.Open I y) : B.Open Set.univ y :=
  hy.mono fun g => ⟨trivial, g.2⟩

lemma Closed.univ (hy : B.Closed I y) : B.Closed Set.univ y :=
  hy.mono fun g => ⟨trivial, g.2⟩

lemma regular_sym [CompleteSpace E] {f : ℋ (X 4 → E)} (h : B.Good)
    (hw : B.Warm I R w f) (hr : B.G.Dom (1 : ℋ ℝ) R)
    (ht : Ev (y 0 ∈ I)) :
    B.G.Sym ⊤ (B.regular f) y (fun _ => R) (w (y 0)) := by
  apply h.chart.align hr
  exact hw.rep _ ht

namespace Good
open scoped EvRW
variable (h : B.Good)
include h

lemma to_lab {f : ℋ (X 4 → E)} {q : ℕ∞} {s : ℋ ℝ}
    (hf : B.G.Sym q (f ∘ B.p.phi) y (fun _ => R) s)
    (hr : B.G.Dom (1 : ℋ ℝ) R) :
    B.G.Sym q f (B.p.phi y) (fun _ => R) s := by
  have e : Ev (B.p.psi (B.p.phi y) = y) := h.charts.mono fun g => g.psi_phi y
  refine ((h.chart.lower le_top).unalign (y := B.p.phi y) hr
    (f := f ∘ B.p.phi) (by evrw [e]; exact hf)).congr ?_
  evt [h.charts] with g
  exact Eventually.of_forall fun z => congrArg f (g.phi_psi z).symm

lemma M_sym (y : ℋ (X 4)) : B.G.Sym ⊤ B.M y 1 1 :=
  regular_sym h h.warm .refl (Ev.all trivial)

lemma small_cusp (hy : B.Closed I y) : B.G.Dom (B.bad y ^ Source.m B.b) 1 := by
  dominance only [h.src.m_positive.le, h.bad_bd hy, h.bad_pos hy]

lemma rough (hy : B.Open univ y) :
    B.G.Sym ⊤ B.rem y (fun _ => 1 / B.bad y) 1 := by
  have hg := h.warm.crude _ hy
  have hy := h.open_closed hy
  have hi := h.isotropic (R := 1) hy
  exact ((h.chart.align (y := y) hi hg).sub
    (((h.chart.cusp_sym hy).mono (h.small_cusp hy)).cost (h.pulse_hi hy))).sub
    ((h.M_sym y).cost fun _ => hi)

lemma through_phi : Ev (Tendsto B.p.phi (𝓝 y) (𝓝 (B.p.phi y))) :=
  h.charts.mono fun g => g.homeo.continuous.continuousAt

lemma linG_germ (hy : B.Closed I y) (hx : UCAt 1 x.g (B.p.phi y)) :
    Ev (B.p.linG x =ᶠ[𝓝 y] carry B.p x B.p.g x.g) := by
  evt [h.through_phi (y := y), h.valid_hub, (h.g_low (h.domain hy)).uc.ev_one one_W,
    hx.ev_one le_rfl] with f hv g d
  filter_upwards [f.eventually (g.ev (by simp)), f.eventually (d.ev (by simp))]
    with z g d using linG_eq (hv _).2 (g.diff le_rfl) (d.diff le_rfl)

end Good

namespace Pilot
open scoped VDom
variable (h : B.Pilot I R w u x)
include h

lemma dM_sym (ht : Ev (y 0 ∈ I)) :
    B.G.Sym ⊤ (B.dM x) y (fun _ => R) (w (y 0) * R ^ c.r) := by
  refine h.chart.carry_sym h.prices.cost ?_ ?_ (h.slots_var ht)
  · intro i
    simpa using ((h.A_sym (B.p.phi y)).pd i (l := ⊤) le_top).cost (fun _ => h.prices.cost)
  · apply Sym.mono _ (h.prices.extra _)
    exact h.relief.rep _ ht

lemma cog_sym (ht : Ev (t ∈ I)) :
    B.G.Sym ⊤ (cog B.p x) t (fun _ => R) (w t * R ^ c.r) := by
  refine Sym.prodMk ?_ (h.slots_var ht)
  refine (axis_sym (h.dM_sym (y := X.cons t focus) ht)).congr ?_
  exact Ev.mono (h.coherent ht) fun g => g.mono fun _ hg => hg.1.symm

lemma cue_extra (ht : Ev (t ∈ I)) : B.Cue u (w t * R ^ c.r) :=
  (h.cue t ht).mono (h.prices.extra _)

variable (hs : Ev (u.speed = 0))
include hs

lemma dcusp_bound (hy : B.Closed I y) :
    B.G.Sym ⊤ (dcusp B.p u x) y (fun i => R * B.pulse y i)
    ((w (y 0) * R ^ c.r) * B.bad y ^ Source.m B.b) :=
  h.chart.dcusp_sym hy h.prices.cost (h.cue_extra hy.time_in)
    hs (h.cog_sym hy.time_in)

lemma rough_var (ho : B.Open I y) :
    B.G.Sym ⊤ (B.dv u x) y (fun _ => R / B.bad y) (w (y 0) * R ^ c.r) := by
  have hy := h.open_closed ho
  have ht := hy.time_in
  have hi := h.isotropic (R := R) hy
  have hl := h.prices.cost.trans hi
  have hi' : B.G.Dom (1 / B.bad y) (R / B.bad y) := by vdom [h.prices.cost]
  have shifts (i : Fin 4) : B.G.Sym ⊤ (pd i B.p.g) (B.p.phi y) (fun _ => R / B.bad y) 1 :=
    (h.primed.high _ ho.univ [i] (by simp)).cost fun _ => hi'
  have carry_est := h.chart.carry_sym (y := y) hl shifts
    ((h.relief.crude _ ho).mono (h.prices.extra _)) ((h.slots_var ht).cost fun _ => hi)
  exact (carry_est.sub (((h.dcusp_bound hs hy).mono (by vdom [h.small_cusp hy])).cost
    fun i => by vdom [h.pulse_hi hy i])).sub ((h.dM_sym (y := y) ht).cost fun _ => hi)

end Pilot

/-! ### Exact agreement below the lower graph -/

namespace Good
variable (h : B.Good)
include h

lemma under_germ (hl : B.Under y) :
    Ev (∀ᶠ z in 𝓝 y, B.D.v z < B.D.lo (B.D.θ z)) := by
  evt [h.sound, hl] with hs hl
  exact (isOpen_lt B.D.v_reg.continuous
    (hs.lo_reg.continuous.comp B.D.θ_reg.continuous)).mem_nhds hl

lemma below_core :
    Ev (∀ z ∈ B.D.wedge, B.D.v z ≤ B.D.lo (B.D.θ z) → z ∈ B.D.core) := by
  evt [h.sound] with hs
  intro z hz hl
  by_contra hn
  exact (hs.wedge_diff_core hz hn).2.not_ge hl

lemma deep_core (hy : B.Open I y) (hl : B.Under y) : Ev (B.p.phi y ∈ interior B.core) := by
  evt [hy, h.charts, h.under_germ hl, h.below_core] with hy g e d
  change g.homeo y ∈ interior (g.homeo '' _)
  rw [← g.homeo.image_interior]
  refine mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr ?_)
  filter_upwards [e, mem_interior_iff_mem_nhds.mp hy.2] with z l hz using d z hz l.le

section
variable [CompleteSpace E] (f : ℋ (X 4 → E))

lemma under_actual (hy : B.Open I y) (hl : B.Under y) :
    Ev (B.rep f =ᶠ[𝓝 (B.p.phi y)] f) := by
  evt [h.deep_core hy hl, h.agree_core f] with hz e
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] using e

lemma rv_under (hy : B.Open I y) (hl : B.Under y) : Ev (B.rv f =ᶠ[𝓝 y] 0) := by
  evt [h.through_phi (y := y), h.under_actual f hy hl] with g e
  filter_upwards [g.eventually e] with z hz using sub_eq_zero.mpr hz.symm
end

lemma rem_under (hy : B.Open I y) (hl : B.Under y) : Ev (B.rem =ᶠ[𝓝 y] 0) := by
  evt [h.rv_under B.p.g hy hl, h.lower_silent (h.open_closed hy) hl.below] with e d
  filter_upwards [e, d] with z e d
  change B.p.cusp z = 0 at d
  rw [rem, Play.tail, Pi.sub_apply, Pi.sub_apply, d, sub_zero]
  exact e

end Good

lemma Pilot.dv_under (h : B.Pilot I R w u x) (hs : Ev (u.speed = 0))
    (hy : B.Open I y) (hl : B.Under y) : Ev (B.dv u x =ᶠ[𝓝 y] 0) := by
  have hc := h.open_closed hy
  evt [h.through_phi (y := y), h.under_actual B.p.g hy hl, h.under_actual x.g hy hl,
    (h.cue _ hc.time_in).lower_dcusp (x := x) hc hl.below hs] with f g d e
  filter_upwards [e, f.eventually (g.fderiv (𝕜 := ℝ)), f.eventually d] with z e g d
  change dcusp B.p u x z = 0 at e
  unfold dv drem
  rw [Pi.sub_apply, Pi.sub_apply, e, sub_zero]
  exact sub_eq_zero.mpr (congrArg₂ (· + ·) d (congrArg (· (B.p.displace x z)) g)).symm

/-! ### High spatial contact

Past the available joint derivatives, but short of the full goal,
the high snap norm gives spatial derivatives for free.
Here we complete `Prep` packages in all three cases
(`prep`, `prepare`, `prep_aux`). -/

open DataJet (Slice slice_sym slice_congr)

lemma Good.snap_slice (h : B.Good) (hy : B.Open I y)
    {s : ℋ (ℝ → Source.Slots c)} {f : ℋ TenF} {a : ℋ ℝ}
    (hd : SnapBd B.G (workHi c) (B.p.slice (y 0)) (Snap.fromPair s f (y 0)).ofReal a) :
    Slice B.G (high c) f y 1 a := by
  replace hd : DataJet.Dated B.G (workHi c) B.p (y 0) (Snap.fromPair s f (y 0)) a := hd
  apply Sym.fst (hd.spatial _ (by norm_cast; unfold high workHi; omega))
  evt [hy, h.wedge] with hy e
  exact e.symm ▸ hy.2

lemma Good.prep (h : B.Good) : B.Prep univ 1 1 (high c) B.rem where
  under _ := h.rem_under
  rough _ hy := by simpa using h.rough hy
  slice y hy := by
    have g := h.snap_slice hy (s := B.p.slots) (f := B.p.tail) (a := 1) (h.snap _)
    have m := slice_sym (h.M_sym y)
    simpa using! g.sub (m.lower le_top)

lemma Pilot.prepare (h : B.Pilot I R w u x) (hs : Ev (u.speed = 0)) :
    B.Prep I R w (high c) (B.dv u x) where
  under _ := h.dv_under hs
  rough _ := h.rough_var hs
  slice y hy := by
    have hz := h.open_closed hy
    have e := h.linG_germ hz
      ((h.line.g _ (h.lab_mem hz)).uc.lower one_W)
    have d : Ev (B.dv u x =ᶠ[𝓝 y] (B.p.linTail u x - B.dM x)) := by
      evt [e, h.dcusp_formula hz] with e g
      exact (e.symm.sub g.symm).sub (EventuallyEq.refl _ _)
    refine slice_congr ?_ d
    have g := h.snap_slice hy (s := x.slots) (f := B.p.linTail u x)
      (h.line.snap _ hz.time_in)
    have m := slice_sym (h.dM_sym (y := y) hz.time_in)
    exact ((g.mono (h.prices.extra _)).cost fun _ => h.prices.cost).sub (m.lower le_top)

lemma Good.prep_aux (h : B.Good) {g : ℋ VecF} (hp : B.Prices univ R w)
    (hw : B.Warm univ R w g) (hg : B.Aux w g) :
    B.Prep univ R w (auxHigh c) (B.rv g) where
  under _ := h.rv_under g
  rough y hy := by
    have hz := h.open_closed hy
    have hi := h.isotropic (R := R) hz
    apply Sym.mono _ (hp.extra _)
    exact (h.chart.align (y := y) (hp.cost.trans hi) (hw.crude _ hy)).sub
      ((regular_sym (y := y) h hw hp.cost hz.time_in).cost fun _ => hi)
  slice y hy := by
    apply slice_sym
    apply Sym.mono _ (hp.extra _)
    have hz := h.open_closed hy
    refine Sym.sub ((h.chart.lower le_top).align (y := y) hp.cost ?_)
      ((regular_sym h hw hp.cost (y := y) hz.time_in).lower le_top)
    exact (hg _ (h.domain hz)).cost fun _ => hp.cost

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
