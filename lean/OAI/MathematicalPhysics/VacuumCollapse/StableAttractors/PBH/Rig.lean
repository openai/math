module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Reef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Veil
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PlayAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck.SecondKernelHistory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelMemory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight

/-!
# Restoring the cusp for the affine echo construction

Steering (in `Moor`) will act on regular jets, producing regular corrections.
Here we implement the induced cusp correction so that estimates for the wave
remainder can use the full order of the *tail*. As well as constructing
the fields, we verify the depth estimates for them and the identity of
the claimed tail with the actual derivative in the play formulation.
We also lift arbitrary affine defects, respecting regularity.

See `Rig.rig` for adjusting a regular correction and `Quay.pack`
for the outcome (`Vessel`, `Sewn`, `Taut`), and
`Cargo.obtain` for the initial lift (`Cargo`, `Taut`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped ContDiff
open Filter Topology

open Wedge Deckside Aug ER
open Set Source

variable {c : Config} {s : Station c} {D : Drum}

local notation "𝕡" => s.orbit
local notation "g₀" => s.orbit.g
local notation "Φ" => s.orbit.phi
local notation "Ψ" => s.orbit.psi
local notation "γ₀" => s.orbit.ray
local notation "tub" => Cyl.tube 1
local notation "m₀" => Source.m s.v
local notation "tail₀" => s.orbit.linTail 0

/-! ## Tail of a variation -/

namespace Rig
variable (s)

open Tail (Loft)
open Tail.Loft (Hub Leaf hub page peg cog)

/-- Input to chart displacement differential. -/
def posePart : Slots c →L[ℝ] Pose c × X 3 :=
  ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)).prod 0

def spatialL : X 3 →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ..)

/-- Chart displacement as a linear function of slot variation. -/
def skew (x : X 4) : Slots c →L[ℝ] X 4 :=
  spatialL.comp ((fderiv ℝ (Function.uncurry Pose.fwd) ((𝕡).pose (x 0), X.tail x)).comp posePart)

def bank (g : TenF) (x : X 4) : Slots c →L[ℝ] Ten ℝ :=
  (fderiv ℝ g (Φ x)).comp (skew s x)

/-- Variation in aligned coordinates: Eulerian variation + motion-of-chart term. -/
def roll (g : TenF) (u : Aug.Run c ℝ) (x : X 4) :=
  u.g (Φ x) + bank s g x (u.slots (x 0))

lemma roll_eq (u : Run c ℝ) (g) : roll s g u = Loft.carry 𝕡 u g u.g := rfl

lemma cog_eq (u : Run c ℝ) (t) :
    cog 𝕡 u t = (roll s g₀ u (X.cons t Cyl.focus), u.slots t) := rfl

def die (t : ℝ) : Hub c →L[ℝ] Leaf c →L[ℝ] Ten ℝ :=
  fderiv ℝ peg (hub 𝕡 t)

/-- Cusp variation, in aligned coordinates. -/
def cut (u : Aug.Run c ℝ) (x : X 4) :=
  die s (x 0) (cog 𝕡 u (x 0)) (page 𝕡 x)

/-- Explicit linear tail. Matches `linTail` in the tube under
regularity hypotheses (`eval`). Unconditionally additive, compatible
with multiplying a variation by a function of time. -/
def trail (u : Aug.Run c ℝ) (x : X 4) :=
  roll s g₀ u x - cut s u x

variable {s}

variable {x : X 4} {u v : Run c ℝ}

lemma tick : ContDiff ℝ ∞ (fun x : X 4 => x 0) := by fun_prop
lemma tickAt {k : ℕ∞} : CAt k (fun x : X 4 => x 0) x :=
  CAt.lower (k := ⊤) tick.contDiffAt le_top

/-! ### Identification

We use the Loft formulas with *zero* external variation (so the message
part `page` doesn't vary). For linearity we write the operations explicitly
with bundled differentials.
-/

lemma dpage_zero (s : Station c) (x : X 4) : Loft.dpage s.orbit 0 x = 0 := by
  simp [Loft.dpage, Loft.var1, Loft.leafPlot]

lemma cut_eq (u : Run c ℝ) : cut s u = Loft.dcusp 𝕡 0 u := by
  funext x
  rw [Loft.dcusp, dpage_zero, map_zero, add_zero]
  rfl

section
variable [c.Ready] (h : s.Deck D)
include h

lemma hub_valid (t) : Loft.Valid (hub 𝕡 t) :=
  ⟨h.good.temporal_inner (interior_subset (axis_interior h _)), h.good.frame_valid _⟩

lemma eval (hu : COn c.W u.g tub) (hx : Φ x ∈ tub) : tail₀ u x = trail s u x := by
  have f {y} (hy : y ∈ tub) := (lab_reg3 h.good y hy).diff (by decide)
  have g {y} (hy : y ∈ tub) := (hu _ hy).diff (le_trans (by decide) (sizeW c))
  have hr := interior_subset (axis_interior h (x 0))
  rw [trail, roll_eq, cut_eq]
  refine congrArg₂ (· - ·) ?_ (Loft.lin_factor _ _ _ (hub_valid h _) (f hr) (g hr) ?_)
  · exact Loft.linG_eq (h.good.frame_valid _) (f hx) (g hx)
  rw [dpage_zero]
  simp only [Loft.leafPlot, smul_zero, add_zero]
  exact hasDerivAt_const ..

end

/-! ### Linearity -/

def timed (a : ℝ → ℝ) (u : Run c ℝ) : Run c ℝ :=
  (fun x => a (x 0) • u.g x, fun t => a t • u.slots t)

section
variable (s) (u v : Run c ℝ)

lemma roll_add (g) (x) : roll s g (u+v) x = roll s g u x + roll s g v x := by
  unfold roll
  rw [show (u+v).slots (x 0) = _+_ by rfl, map_add]
  exact add_add_add_comm ..

lemma roll_timed (g) (a : ℝ → ℝ) (x) :
    roll s g (timed a u) x = a (x 0) • roll s g u x := by
  change a (Φ x 0) • u.g (Φ x) + bank s g x (a (x 0) • u.slots (x 0)) = _
  rw [Play.phi_time, map_smul, ← smul_add]
  rfl

lemma cog_add (t) : cog 𝕡 (u+v) t = cog 𝕡 u t + cog 𝕡 v t :=
  Prod.ext (roll_add s u v _ _) rfl

lemma cog_timed (a : ℝ → ℝ) (t) :
    cog 𝕡 (timed a u) t = a t • cog 𝕡 u t :=
  Prod.ext (roll_timed ..) rfl

lemma cut_add (x) : cut s (u+v) x = cut s u x + cut s v x := by
  unfold cut
  rw [cog_add, map_add]
  rfl

lemma cut_timed (a : ℝ → ℝ) (x) : cut s (timed a u) x = a (x 0) • cut s u x := by
  unfold cut
  rw [cog_timed, map_smul]
  rfl

lemma trail_add : trail s (u+v) = trail s u + trail s v := by
  funext x
  unfold trail
  rw [roll_add, cut_add, add_sub_add_comm]
  rfl

lemma trail_timed (a : ℝ → ℝ) (x) :
    trail s (timed a u) x = a (x 0) • trail s u x := by
  unfold trail
  rw [roll_timed, cut_timed, smul_sub]

lemma trail_zero : trail s 0 = 0 := by
  simpa using trail_add s 0 0

end

lemma trail_no_cut {u : Run c ℝ} {x : X 4}
    (hz : u.slots (x 0) = 0) (he : u.g (γ₀ (x 0)) = 0) :
    trail s u x = u.g (Φ x) := by
  have hm : cog 𝕡 u (x 0) = 0 := by
    rw [cog_eq]
    refine Prod.ext ?_ hz
    change u.g (γ₀ (x 0)) + _ = 0
    rw [he, X.cons_zero, hz, map_zero, add_zero]
  unfold trail roll cut
  rw [hm, hz, map_zero, map_zero, add_zero, zero_apply, sub_zero]

section
variable (s)

/-! ## Adjusting a regular correction -/

/-- The cusp-adjusted correction. The `bank`-difference compensates the
motion of laboratory coordinates; `cut` introduces the singular cusp
variation. -/
def adjustment (gs : TenF) (u : Run c ℝ) (x : X 4) :=
  roll s gs u x - bank s g₀ x (u.slots (x 0)) + cut s u x

def rig (gs : TenF) (u : Run c ℝ) : Run c ℝ :=
  (adjustment s gs u ∘ Ψ, u.slots)

lemma adj_add (gs) (u v : Run c ℝ) (x) :
    adjustment s gs (u+v) x = adjustment s gs u x + adjustment s gs v x := by
  unfold adjustment
  rw [roll_add, cut_add, show (u+v).slots (x 0) = _+_ by rfl, map_add,
    add_sub_add_comm, add_add_add_comm]

lemma adj_smul (gs) (r : ℝ) (u : Run c ℝ) (x) :
    adjustment s gs (r • u) x = r • adjustment s gs u x := by
  unfold adjustment
  rw [show (r • u).slots (x 0) = r • _ by rfl, map_smul,
    show r • u = timed (fun _ => r) u by rfl, roll_timed, cut_timed, smul_add, smul_sub]

end

variable {gs : TenF}
local notation "step" => (X.cons s.L 0 : X 4)

lemma page_apply (s : Station c) (x : X 4) (j : Node c) :
    page s.orbit x j =
      Source.cut (X.tail x) •
        message c s.v s.L (fun _ => s.profile) j.word (x 0) (X.tail x) := rfl

lemma page_per (s : Station c) : Cyl.Periodic (page s.orbit) s.L := by
  intro x
  funext j
  rw [page_apply, page_apply, Pi.add_apply, X.cons_zero, X.tail_add, X.tail_cons,
    add_zero, message_period]

section
variable (hs : s.Good)
include hs

lemma slot_shift : Function.Periodic (𝕡).slots s.L := hs.solves.periodic.slots
lemma g_per : Cyl.Periodic g₀ s.L := hs.solves.periodic.g

lemma skew_per : Cyl.Periodic (skew s) s.L := by
  intro x
  unfold skew Play.pose
  rw [Pi.add_apply, X.cons_zero, slot_shift hs, X.tail_add, X.tail_cons, add_zero]

lemma bank_per (hg : Cyl.Periodic gs s.L) : Cyl.Periodic (bank s gs) s.L := by
  intro x
  unfold bank
  rw [warp_phi hs, skew_per hs, ← fderiv_comp_add_right, hg.funext]

lemma die_per : Function.Periodic (die s) s.L := by
  intro t
  unfold die hub Play.G
  simp only [Function.comp_apply, X.cons_add_time t, warp_phi hs, g_per hs _, slot_shift hs _]

lemma roll_shift (hg : Cyl.Periodic gs s.L) (u : Run c ℝ) (x) :
    roll s gs u (x + step) = roll s gs (u.shift s.L) x := by
  unfold roll
  rw [warp_phi hs, bank_per hs hg]
  rfl

lemma cut_shift (u : Run c ℝ) (x) :
    cut s u (x + step) = cut s (u.shift s.L) x := by
  simp only [cut, cog_eq]
  rw [page_per, Pi.add_apply, X.cons_zero, X.cons_add_time, roll_shift hs (g_per hs), die_per hs]
  rfl

lemma adj_shift (hg : Cyl.Periodic gs s.L) (u : Run c ℝ) (x) :
    adjustment s gs u (x + step) = adjustment s gs (u.shift s.L) x := by
  unfold adjustment
  rw [roll_shift hs hg, bank_per hs (g_per hs), cut_shift hs]
  rfl

end

lemma rig_echo [c.Ready] (h : Quay s D gs)
    {v : Bool → Run c ℝ} {z : ℂ} {i}
    (he : (v i).shift s.L = spin z v i) :
    (rig s gs (v i)).shift s.L = spin z (fun i => rig s gs (v i)) i := by
  have hs := congrArg Prod.snd he
  refine Prod.ext (funext fun x => ?_) hs
  change adjustment s gs (v i) (Ψ (x + step)) = _
  rw [Deckside.warp_psi h.deck.good, adj_shift h.deck.good h.per, he, spin,
    adj_add, adj_smul, adj_smul]
  rfl

/-! ### Regularity -/

structure Fair (u : Run c ℝ) : Prop where
  slots : ContDiff ℝ ∞ u.slots
  metric : ContDiff ℝ ∞ u.g

section
variable [c.Ready]

lemma skew_ca (hd : s.Deck D) (x) : CAt ⊤ (skew s) x := by
  let f := fun y : X 4 => ((𝕡).pose (y 0), X.tail y)
  have hf : CAt ⊤ f x := (((hd.slots _ trivial).comp x tickAt).fst.fst).prodMk
    X.contDiff_tail.contDiffAt
  have hg : CAt ⊤ (Function.uncurry Pose.fwd) (f x) :=
    (hd.good.frame_valid _).smooth_fwd _
  exact contDiffAt_const.clm_comp
    (((hg.fderiv_right le_rfl).comp _ hf).clm_comp contDiffAt_const)

lemma bank_ca {k : ℕ∞} (hd : s.Deck D) {g : TenF} (hg : CAt (k+1) g (Φ x)) :
    CAt k (bank s g) x :=
  (aboard hd (hg.fderiv_right le_rfl)).clm_comp ((skew_ca hd x).lower le_top)

lemma page_ca (hs : s.Good) {k : ℕ∞} (hk : X.tail x = Cyl.focus → k ≤ c.W) :
    CAt k (page 𝕡) x := by
  refine CAt.of_nat fun n hn => ?_
  have ht : CAt n X.tail x := X.contDiff_tail.contDiffAt
  refine contDiffAt_pi.mpr fun j => ?_
  simp only [page_apply]
  refine (((Source.cut_reg _).lower le_top).comp _ ht).smul ?_
  refine message_reg hs.source hs.pos ?_ ?_ contDiffAt_const contDiffAt_const tickAt ht
  · intro he
    have hw : (n : ℝ) ≤ c.W := by exact_mod_cast hn.trans (hk he)
    linarith only [hw, hs.source.m_high, j.gain_nonneg hs.source]
  · exact Cue.mk_const _ hs.profile.tight (Eventually.of_forall fun _ => Subset.rfl)
      (fun _ => ((hs.profile.smooth _ trivial).lower le_top).comp _ contDiffAt_snd)

variable (h : Quay s D gs)
include h

lemma hub_smooth : ContDiff ℝ ∞ (hub 𝕡) := by
  have he : hub 𝕡 = fun t => (gs (γ₀ t), s.slots t) :=
    funext fun t => Prod.ext (h.profile t).value rfl
  rw [he]
  have hp : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.mpr fun _ => h.deck.phi _ trivial
  have hr : ContDiff ℝ ∞ γ₀ :=
    hp.comp (X.contDiff_cons.comp (contDiff_id.prodMk contDiff_const))
  exact (h.smooth.comp hr).prodMk
    (contDiff_iff_contDiffAt.mpr fun _ => h.deck.slots _ trivial)

lemma die_smooth : ContDiff ℝ ∞ (die s) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    ((Loft.peg_reg (hub_valid h.deck t)).fderiv_right le_rfl).comp _
      (hub_smooth h).contDiffAt

lemma bank_agree (t) :
    bank s g₀ (X.cons t Cyl.focus) = bank s gs (X.cons t Cyl.focus) := by
  have he : fderiv ℝ g₀ (γ₀ t) = fderiv ℝ gs (γ₀ t) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_eq_sum, fderiv_eq_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    exact (h.profile t).jets [i] (by simp)
  exact congrArg (fun f : X 4 →L[ℝ] Ten ℝ => f.comp (skew s (X.cons t Cyl.focus))) he

variable (hu : Fair u)
include hu

lemma roll_smooth : ContDiff ℝ ∞ (roll s gs u) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (aboard h.deck hu.metric.contDiffAt).add
      ((bank_ca h.deck h.smooth.contDiffAt).clm_apply (hu.slots.contDiffAt.comp _ tickAt))

lemma cog_smooth : ContDiff ℝ ∞ (cog 𝕡 u) := by
  have he : cog 𝕡 u = fun t => (roll s gs u (X.cons t Cyl.focus), u.slots t) := by
    funext t
    rw [cog_eq]
    unfold roll
    rw [bank_agree h]
  rw [he]
  exact ((roll_smooth h hu).comp
    (X.contDiff_cons.comp (contDiff_id.prodMk contDiff_const))).prodMk hu.slots

lemma post_smooth : ContDiff ℝ ∞ (fun x : X 4 => die s (x 0) (cog 𝕡 u (x 0))) :=
  ((die_smooth h).clm_apply (cog_smooth h hu)).comp tick

omit h hu [c.Ready] in
lemma miss_axis (hd : D.Sound) (hx : x ∈ D.punct) : X.tail x ≠ Cyl.focus := by
  rw [← hd.center]
  exact hx

lemma adj_ca {k : ℕ∞} (hk : X.tail x = Cyl.focus → k ≤ c.W)
    (hg : CAt (k+1) g₀ (Φ x)) : CAt k (adjustment s gs u) x := by
  have hc : CAt k (cut s u) x :=
    (CAt.lower (k := ⊤) (post_smooth h hu).contDiffAt le_top).clm_apply
      (page_ca h.deck.good hk)
  exact ((CAt.lower (k := ⊤) (roll_smooth h hu).contDiffAt le_top).sub
    ((bank_ca h.deck hg).clm_apply
      (CAt.lower (k := ⊤) (hu.slots.contDiffAt.comp _ tickAt) le_top))).add hc

end

section
open scoped EvRW
variable (hd : s.Deck D)
include hd

lemma page_low (hx : x ∈ bay D) : page 𝕡 x = 0 := by
  have hs := (Tail.silent_lo hd.sound.center hd.sound.weights
    (bay_punct hx) (le_of_lt hx)).self_of_nhds
  funext j
  rw [page_apply, ← hd.nest.rates, (hs c (fun _ => s.profile)
    (fun _ => hd.fits) s.L).1, smul_zero]
  rfl

lemma cut_under (u : Run c ℝ) : Under D (cut s u) 0 := by
  intro t
  filter_upwards [show bay D ∈ inlet D t from self_mem_nhdsWithin] with x hx
  rw [cut, page_low hd hx, map_zero]
  rfl

variable [c.Ready]

/-- Apply the message estimate of the wedge upgrade at our station.
On these strip tests `bad` is just ρ and `pulse` exactly the strip cost. -/
lemma page_deep : Deep D m₀ (page 𝕡) := by
  let B : Loft c := ⟨ordinary, s, D, s.deckPlay D⟩
  have hb : B.Good := ⟨hd.nominal, hd.good⟩
  intro t x hx hw
  have hc : B.Closed univ x :=
    (Flare.band hd.sound hx hw).inside.mono (fun e => ⟨trivial, e⟩)
  have he : Ev (B.bad x = D.ρ x) := hw.mono fun e => Loft.depthBand e.1
  have hp : Ev (B.pulse x = D.cost x) := by
    evt [he] with e
    unfold Loft.pulse
    rw [e]
    unfold Drum.cost pulseCost
    simp only [one_mul, hd.nest.rates]
    rfl
  have hu := hb.page_sym hc
  evrw [he, hp] at hu
  exact hu

end

/-! ### Preserving regular representatives -/

section
variable [c.Ready] (hd : s.Deck D) (hu : ContDiff ℝ ∞ u.slots)
variable {g : TenF} {b : ℝ} (hb : 1 < b)
include hd hu hb

lemma bank_facing (hg : Facing D b (g ∘ Φ) (gs ∘ Φ)) :
    Facing D (b-1)
      (fun x => bank s g x (u.slots (x 0)))
      (fun x => bank s gs x (u.slots (x 0))) := by
  let a := fun x => skew s x (u.slots (x 0))
  have ha : Fine D a := fun _ => Eventually.of_forall fun x =>
    (skew_ca hd x).clm_apply (hu.contDiffAt.comp _ tickAt)
  let F := fun z : X 4 × Four (Ten ℝ) => ∑ i : Fin 4, Axes.coord i z.1 • z.2 i
  have hf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hh := ((ha.facing _).prodMk (hg.lab_grad hd)).post
    (by linarith only [hb]) (fun _ => Eventually.of_forall fun _ => hf.contDiffAt)
  have he (g : TenF) : (fun x => bank s g x (u.slots (x 0))) =
      F ∘ fun x => (a x, grad4 g (Φ x)) :=
    funext fun _ => fderiv_eq_sum ..
  rw [he, he]
  exact hh

lemma carry_facing {f fs : TenF} {a : ℝ} (ha : a ≤ b-1)
    (hg : Facing D b (g ∘ Φ) (gs ∘ Φ))
    (hf : Facing D a (f ∘ Φ) (fs ∘ Φ)) :
    Facing D a (Loft.carry 𝕡 u g f) (Loft.carry 𝕡 u gs fs) :=
  hf.add ((bank_facing hd hu hb hg).lower ha)

end

section
variable [c.Ready] (h : Quay s D gs) (hu : Fair u)
include h hu

lemma cut_depth : Depth D m₀ (cut s u) := by
  apply (cut_under h.deck u).depth .zero
  intro t x hx hw
  have hp := (CvJet.fixed (k := ⊤) (post_smooth h hu).contDiffAt hx).sym
  simpa only [one_mul] using! (hp.cost (Flare.band h.deck.sound hx hw).charge_lo).eval
    (page_deep h.deck t x hx hw)

lemma adj_facing : Facing D (m₀-2) (adjustment s gs u) (u.g ∘ Φ) := by
  have hf : Fine D (roll s gs u) := .of_cd (roll_smooth h hu)
  have hr := (hf.facing _).sub
    (bank_facing h.deck hu.slots (by linarith only [h.roomy]) h.bank)
  have hc : Facing D (m₀-1) (cut s u) 0 :=
    ⟨⟨.of_cd contDiff_const, cut_under h.deck _⟩,
      by simpa using (cut_depth h hu).lower (show m₀-1 ≤ m₀ by linarith only)⟩
  have he : u.g ∘ Φ = (roll s gs u) - (fun x => bank s gs x (u.slots (x 0))) + 0 := by
    rw [add_zero]
    exact funext fun _ => (add_sub_cancel_right ..).symm
  rw [he]
  exact (hr.add hc).lower (by linarith only)

omit hu [c.Ready] in
lemma rig_align (u : Run c ℝ) : (rig s gs u).g ∘ Φ = adjustment s gs u :=
  trip_round h.deck (adjustment s gs u)

lemma rig_facing : Facing D (m₀-2) ((rig s gs u).g ∘ Φ) (u.g ∘ Φ) := by
  rw [rig_align h]
  exact adj_facing h hu

lemma rig_reg : COn c.W (rig s gs u).g tub := by
  intro x hx
  have ha : Φ (Ψ x) ∈ tub := by rw [h.deck.good.solves.charts.phi_psi]; exact hx
  have hg := lab_reg h.deck.good _ ha
  exact (adj_ca h hu (fun _ => le_rfl) hg).comp _
    ((h.deck.psi _ trivial).lower le_top)

lemma rig_clear : Polite D ((rig s gs u).g ∘ Φ) := by
  rw [rig_align h]
  intro x hx
  exact adj_ca h hu (fun he => False.elim (miss_axis h.deck.sound hx.2 he))
    (clear_g h.deck hx)

lemma rig_trace (t) : (rig s gs u).g (γ₀ t) = u.g (γ₀ t) :=
  ((rig_facing h hu).toBerth.lab_jet h.deck
    (rig_reg h hu _ (interior_subset (axis_interior h.deck t)))).value

/-- As required by the definition of adjustment: prescribed tail exactly. -/
lemma trail_rig : trail s (rig s gs u) = roll s gs u := by
  have hm (t) : cog 𝕡 (rig s gs u) t = cog 𝕡 u t :=
    Prod.ext (congrArg (· + bank s g₀ (X.cons t Cyl.focus) (u.slots t)) (rig_trace h hu t)) rfl
  funext x
  have hc : cut s (rig s gs u) x = cut s u x := by unfold cut; rw [hm]
  have he : (rig s gs u).g (Φ x) = adjustment s gs u x := congrFun (rig_align h u) x
  unfold trail
  rw [hc]
  unfold roll
  rw [he]
  unfold adjustment
  rw [show (rig s gs u).slots = u.slots by rfl, add_right_comm, sub_add_cancel,
    add_sub_cancel_right]
  rfl

end

end Rig

/-! ## Single-field algebra

Before steering, both accuracy clauses are linear, as is the
slice regularity clause. The seam clause is kept separate as we
obtain it differently for the two summands. We use `Rig.trail`
instead of the possibly ill-behaved `linTail` outside the tube.
-/

open Rig
open Tail (order)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {f g : X 4 → A} {a : X 4 → ℝ} {b : ℝ}

lemma Polite.add (hf : Polite D f) (hg : Polite D g) : Polite D (f+g) :=
  fun _ hx => (hf _ hx).add (hg _ hx)

lemma Polite.smul (hf : Polite D f) (ha : ContDiff ℝ ∞ a) : Polite D (a • f) :=
  fun _ hx => ha.contDiffAt.smul (hf _ hx)

lemma Polite.zero : Polite D (0 : X 4 → A) :=
  fun _ _ => contDiffAt_const

def seamOrder (c : Config) := work c + 1

section
variable (s)

/-- Regularity including the nominal ray, needed for an actual work state.
Imposed at just the initial seam. -/
def Sewn (u : Run c ℝ) : Prop :=
  COn (seamOrder c) (trail s u) {x | x 0 = 0}

/-- A variation matched to a specified regular representative. -/
structure Vessel (D : Drum) (u : Run c ℝ) (k : TenF) : Prop where
  slots : ContDiff ℝ ∞ u.slots
  reg : COn c.W u.g tub
  clear : Polite D (u.g ∘ Φ)
  metric : Facing D (m₀-2) (u.g ∘ Φ) (k ∘ Φ)

/-- Extra tail matching (to high order) in the initial stages of the construction. -/
def Taut (D : Drum) (u : Run c ℝ) : Prop :=
  ∃ f, Facing D (order c) (trail s u) f

/-- An affine-echo lift with specified regular part. -/
structure Cargo (D : Drum) (z : ℂ) (b : Bool → s.U) (v : Bool → Run c ℝ)
    (k : Bool → TenF) : Prop where
  vessel (i) : Vessel s D (v i) (k i)
  sewn (i) : Sewn s (v i)
  turn (i) : (𝕡).Same univ ((v i).shift s.L)
    (spin z v i + (𝕡).continued (b i))

end

section

variable {u w : Run c ℝ} {k l : TenF}

lemma Sewn.add (p : Sewn s u) (q : Sewn s w) : Sewn s (u+w) := by
  unfold Sewn
  rw [trail_add]
  exact fun _ hx => (p _ hx).add (q _ hx)

lemma Vessel.add (p : Vessel s D u k) (q : Vessel s D w l) :
    Vessel s D (u+w) (k+l) where
  slots := p.slots.add q.slots
  reg _ hx := (p.reg _ hx).add (q.reg _ hx)
  clear := p.clear.add q.clear
  metric := p.metric.add q.metric

lemma Taut.add (p : Taut s D u) (q : Taut s D w) : Taut s D (u+w) := by
  obtain ⟨_, hp⟩ := p
  obtain ⟨_, hq⟩ := q
  unfold Taut
  rw [trail_add]
  exact ⟨_, hp.add hq⟩

end

variable {z : ℂ} {k : Bool → TenF} {v : Bool → Run c ℝ}
variable {b : Bool → s.U}

lemma Cargo.append {y k'}
    (p : Cargo s D z b v k) (q : ∀ i, Vessel s D (y i) (k' i) ∧ Sewn s (y i))
    (he : ∀ i, (y i).shift s.L = spin z y i) :
    Cargo s D z b (v+y) (k+k') where
  vessel i := (p.vessel i).add (q i).1
  sewn i := (p.sewn i).add (q i).2
  turn i := by
    rw [(spin_linear z).map_add, Pi.add_apply, Pi.add_apply, add_right_comm, ← he]
    exact (p.turn i).add (.refl ((y i).shift s.L))

lemma Cargo.pan (p : Cargo s D z b v k) : Pan s D z b v where
  slots i := (p.vessel i).slots
  reg i := (p.vessel i).reg
  clear i := (p.vessel i).clear
  turn := p.turn

section
variable [c.Ready]

/-- Adjusted correction has all the regularity needed prior to strip correction. -/
lemma Quay.pack {gs} (h : Quay s D gs) {u} (hu : Fair u) :
    Vessel s D (rig s gs u) u.g ∧ Sewn s (rig s gs u) ∧ Taut s D (rig s gs u) := by
  refine ⟨⟨hu.slots, rig_reg h hu, rig_clear h hu, rig_facing h hu⟩, ?_, ?_⟩
  · unfold Sewn
    rw [trail_rig h hu]
    exact fun _ _ => CAt.lower (k := ⊤) (roll_smooth h hu).contDiffAt le_top
  · unfold Taut
    rw [trail_rig h hu]
    exact ⟨_, (Fine.of_cd (roll_smooth h hu)).facing _⟩

lemma trail_germ {u : Run c ℝ} {x : X 4} (hd : s.Deck D) (hu : COn c.W u.g tub)
    (hx : Φ x ∈ interior tub) :
    tail₀ u =ᶠ[𝓝 x] trail s u :=
  ((hd.phi _ trivial).continuousAt.eventually
    (isOpen_interior.eventually_mem hx)).mono fun _ hy => Rig.eval hd hu (interior_subset hy)

lemma trail_axis {u : Run c ℝ} (hd : s.Deck D) (hu : COn c.W u.g tub) (t) :
    tail₀ u =ᶠ[𝓝 (D.axis t)] trail s u :=
  trail_germ hd hu (by rw [ray_eq hd]; exact axis_interior hd t)

end

/-! ## Regular representatives -/

section
open Tail

private theorem anchor_repair {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {δ b rate : ℝ} (hd : D.Sturdy δ) {f : X 4 → A}
    (hf : ∀ T : ℝ, WSmooth ordinary D (Iio T) (fun t => Real.exp (-rate*t)) b f) :
    Polite D f ∧ Facing D b f (regPart D f) := by
  have env (I : Set ℝ) : Envelope ordinary rate I (fun t => Real.exp (-rate*t)) := by
    have h := Station.frostWeight.envelope (G := ordinary) (I := I) (le_refl rate) 0
    unfold Station.frostWeight at h
    simpa only [sub_zero] using h
  have hs := hd.toSound
  have ht := Tidy.const ordinary hd
  have hk : ContDiff ℝ ∞ (regPart D f) := contDiff_iff_contDiffAt.mpr fun x => by
    obtain ⟨T, hx⟩ := exists_gt (x 0)
    exact ((hf T).sym_regPart ht (.all (Past.Iio T)) (env _) x (.all hx)).uc.cAt
  refine ⟨?_, Berth.face ⟨.of_cd hk, ?_⟩ ?_⟩
  · intro x hx
    obtain ⟨T, ht⟩ := exists_gt (x 0)
    exact ((hf T).ucAt (.all hs) (x := x) (.all ⟨ht, hx⟩)).cAt
  · intro t
    filter_upwards [inlet_lower hs self_mem_nhdsWithin] with x hx
    exact (regPart_eqOn hd f hx).symm
  · intro t x hx hw
    obtain ⟨T, hT⟩ := exists_gt (D.axis t 0)
    have hc := (hf T).canonical ht (.all (Past.Iio T)) (env _)
    have hi := hx.post (continuous_apply 0).continuousAt
    apply (hc.pure.band x ((hi.ev (gt_mem_nhds hT)).and hw)).mono
    have ha : ordinary.Dom (Real.exp (-rate*x 0)) 1 :=
      (hi.post (f := fun t => Real.exp (-rate*t)) (by fun_prop)).dom
    simpa only [one_mul] using ha.mul_right (D.ρ x ^ b)

variable [c.Ready]

lemma Quay.face (h : s.Deck D) {f} (hb : Berth D (g₀ ∘ Φ) f) :
    Facing D m₀ (g₀ ∘ Φ) f := by
  obtain ⟨_, hd⟩ := h.nest.sturdy
  have hc : WSmooth ordinary D univ (fun t => Real.exp (-0*t)) m₀ (g₀ ∘ Φ) := by
    simp only [neg_zero, zero_mul, Real.exp_zero]
    exact h.smooth.smooth
  exact (anchor_repair hd (fun _ => hc.mono (.all (fun _ => trivial)))).2.retarget h.sound hb

end

namespace Cargo

local notation "ride" => s.orbit.continued

private theorem continued [c.Ready] (h : s.Deck D) (a : s.U) :
    ∃ k, Vessel s D (ride a) k ∧ Taut s D (ride a) := by
  obtain ⟨_, hd⟩ := h.nest.sturdy
  have hr := continued_reg h.good a
  obtain ⟨hl, hm⟩ := anchor_repair hd (fun T => (h.continued_clear a T).lab)
  obtain ⟨_, hb⟩ := anchor_repair hd (fun T => (h.continued_clear a T).tail)
  refine ⟨Tail.regPart D (((𝕡).continued a).g ∘ Φ) ∘ Ψ, ⟨?_, hr, hl, ?_⟩, _,
    hb.germ (fun t => (trail_axis h hr t).symm) (fun _ => .rfl)⟩
  · refine contDiff_iff_contDiffAt.mpr fun t => ?_
    obtain ⟨T, ht⟩ := exists_gt t
    exact ((h.continued_clear a T).slots t (.all ht)).uc.cAt
  · exact (hm.lower (by linarith only)).germ (fun _ => .rfl) fun t =>
      Eventually.of_forall fun x => congrArg _ (h.good.solves.charts.psi_phi x)

/-! ### Lifting an arbitrary affine defect -/

private def Holds (s : Station c) (D : Drum) (u : Run c ℝ) :=
  ∃ k, Vessel s D u k ∧ Sewn s u ∧ Taut s D u

private lemma add {u v} : Holds s D u → Holds s D v → Holds s D (u+v) :=
  fun ⟨_, p, q, r⟩ ⟨_, p', q', r'⟩ => ⟨_, p.add p', q.add q', r.add r'⟩

private lemma zero : Holds s D 0 := by
  refine ⟨0, ⟨contDiff_const, fun _ _ => contDiffAt_const, Polite.zero, Facing.zero⟩,
    ?_, 0, ?_⟩
  · unfold Sewn; rw [trail_zero]; exact fun _ _ => contDiffAt_const
  · rw [trail_zero]; exact .zero

private lemma timed_mul {u k} (p : Vessel s D u k) (q : Taut s D u)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hz : a =ᶠ[𝓝 0] 0) :
    Holds s D (timed a u) := by
  let b := fun y : X 4 => a (y 0)
  have hb : ContDiff ℝ ∞ b := ha.comp tick
  have e (f : TenF) : (fun y => a (y 0) • f y) ∘ Φ = b • (f ∘ Φ) := by
    funext x
    simp [b]
  have eg : (timed a u).g ∘ Φ = _ := e u.g
  have et : trail s (timed a u) = b • trail s u := funext (trail_timed s u a)
  obtain ⟨_, ht⟩ := q
  refine ⟨fun y => a (y 0) • k y,
    { slots := ha.smul p.slots
      reg := fun _ hx => (CAt.lower (k := ⊤) hb.contDiffAt le_top).smul (p.reg _ hx)
      clear := by rw [eg]; exact p.clear.smul hb
      metric := by rw [eg, e]; exact p.metric.smul (.of_cd hb) }, ?_, ?_⟩
  · intro x hx
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    rw [← show x 0 = 0 from hx] at hz
    filter_upwards [tick.continuous.continuousAt.eventually hz] with y hy
    rw [trail_timed, hy]
    exact zero_smul _ _
  · unfold Taut
    rw [et]
    exact ⟨_, ht.smul (.of_cd hb)⟩

private def lens (c : Config) (x : X 4) : Run c ℝ →ₗ[ℝ] Ten ℝ × Slots c where
  toFun w := (w.g x, w.slots (x 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma lens_shift (u : Run c ℝ) (x : X 4) (L) :
    lens c x (u.shift L) = lens c (x + X.cons L 0) u := rfl

variable [c.Ready]

variable (hs : s.Good)

private lemma lens_eq {u w : Run c ℝ} (hs : s.Good) (he : (𝕡).Same univ u w)
    {x} (hx : x ∈ tub) : lens c x u = lens c x w :=
  Prod.ext (he.g (by rw [hs.lab_univ]; exact hx)) (he.slots trivial)

private def board (hs : s.Good) {x} (hx : x ∈ tub) : s.U →ₗ[ℝ] Ten ℝ × Slots c where
  toFun a := lens c x (ride a)
  map_add' a b := lens_eq hs (hs.host.dynamics.continued_add a b) hx
  map_smul' r a := lens_eq hs (hs.host.dynamics.continued_smul r a) hx

private lemma board_apply {x} (hx : x ∈ tub) (a : s.U) :
    board hs hx a = lens c x (ride a) := rfl

private lemma axes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ℝ → E} (ha : ContDiff ℝ ∞ a) (hz : a =ᶠ[𝓝 0] 0) :
    ∃ n, ∃ e : Fin n → E, ∃ r : Fin n → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (r j)) ∧
      (∀ j, r j =ᶠ[𝓝 0] 0) ∧ ∀ t, ∑ j, r j t • e j = a t := by
  let e := Module.finBasis ℝ E
  refine ⟨_, e, fun j t => e.coord j (a t), ?_, ?_, fun t => e.sum_repr _⟩
  · exact fun j => (e.coord j).toContinuousLinearMap.contDiff.comp ha
  · exact fun _ => hz.mono fun _ hx => by simp [hx]

private lemma ramp (hd : s.Deck D) {a : ℝ → s.U} (ha : ContDiff ℝ ∞ a) (hz : a =ᶠ[𝓝 0] 0) :
    ∃ u, Holds s D u ∧
      ∀ x ∈ tub, lens c x u = lens c x (ride (a (x 0))) := by
  have hs := hd.good
  let : FiniteDimensional ℝ s.U := hs.host.dynamics.finite
  obtain ⟨n, e, r, hr, hrz, he⟩ := axes ha hz
  let z j := timed (r j) (ride (e j))
  refine ⟨∑ j, z j, ?_, ?_⟩
  · refine Finset.sum_induction _ (Holds s D) (fun _ _ => add) zero fun j _ => ?_
    obtain ⟨_, p, q⟩ := continued hd (e j)
    exact timed_mul p q (hr j) (hrz j)
  · intro x hx
    rw [map_sum, ← board_apply hs hx, ← he, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, board_apply]; rfl

include hs

private lemma from_lens {u w : Run c ℝ}
    (he : ∀ x ∈ tub, lens c x u = lens c x w) :
    (𝕡).Same univ u w where
  g x hx := by
    rw [hs.lab_univ] at hx
    have h := congrArg Prod.fst (he x hx); exact h
  slots t _ := by
    have hx : X.cons t 0 ∈ tub := by simp [Cyl.tube, Cyl.rad]
    have h := congrArg Prod.snd (he _ hx); exact h

private lemma boat (a : s.U) {x} (hx : x ∈ tub) :
    lens c (x + X.cons s.L 0) (ride a) = board hs hx ((𝕡).act a) := by
  have ht := hs.host.dynamics.continued_echo a 1
  rw [Int.cast_one, one_mul, zpow_one] at ht
  rw [board_apply, ← lens_shift]
  exact lens_eq hs ht hx

omit hs in
theorem obtain (hd : s.Deck D) (hz : 1 ≤ ‖z‖) (b) :
    ∃ v k, Cargo s D z b v k ∧ ∀ i, Taut s D (v i) := by
  have hs := hd.good
  let : FiniteDimensional ℝ s.U := hs.host.dynamics.finite
  obtain ⟨a, ha, ha0, hr⟩ := tariff hs.pos hz (𝕡).act b
  have hu i := ramp hd (contDiff_pi.mp ha i)
    (ha0.mono fun _ he => congrFun he i)
  choose v hc hl using hu
  choose k hp hq hr' using hc
  refine ⟨v, k, ⟨hp, hq, fun i => from_lens hs fun x hx => ?_⟩, hr'⟩
  rw [lens_shift]
  rw [hl _ _ (tub_shift hx _), boat hs _ hx, Pi.add_apply, X.cons_zero, hr]
  simp only [map_add, map_spin, hl _ _ hx, board_apply]

end Cargo

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
