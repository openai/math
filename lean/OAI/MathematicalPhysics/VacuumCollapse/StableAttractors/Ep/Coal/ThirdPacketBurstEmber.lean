module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstCoalData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstRound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Put
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstBlaze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# Lighting estimates for one pulse

EClip.4, EBirth.3. Implementation file for estimates
(`Burning`; also shared tools).

* Background. Complex linear operator (on Eulerian jets with
  smooth input dependence), lab coordinates.
* Fire and flash formulas. The pulse is played through the plot
  (derivatives at zero). `Fuel` bundles the hypotheses; `OpenPulse`
  is a weaker version.
* Qualitative (`OpenPulse`): restrict to times in season, then lit
  locations (`LitUp`, off of which fire and flash vanish as germs).
  Get regularity even though we don't assume it of the stage away
  from lighting regions.
* Quantitative (`Fuel`): comoving caps at depth; in particular
  `L fire − flash` is tiny there. Here we use the *moving*
  chart so that plot derivatives can be charged at the roof rate
  (rather than paying additional longitudinal derivative costs).
* See `Pitch` for preservation of profiles, `Coal` for assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance EvRW Price Tactic.Generic

open Packet ER Packet.Pour Stitch Wedge Function Filter Topology Set
open scoped Accelerate FastAdditive FastComplex

/-! ## Eulerian operator on complex lights -/

/-- Matrix on second-order jets (linearization of the acceleration,
at input `j`). -/
def baton (j : Inp ℝ) : Inp ℂ →L[ℂ] Ten ℂ :=
  chord (LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ (j.linF_linear j.u j.r)))

/-- Jet (with zero auxiliary variation). -/
@[expose] def sheet (f : CLight) (x : X 4) : Inp ℂ :=
  Inp.mk (f x) (grad4 f x) (hes4 f x) 0

/-- Eulerian wave operator at background geometry. -/
@[expose] def accent (fr : Frozen) (g : TenF) (f : CLight) : CLight :=
  duet (fr.linF g) f

section
variable {fr : Frozen} {g : TenF} {x : X 4} {f h : CLight}

theorem baton_sm {j : Inp ℝ} (hj : j.Good) : CAt ⊤ baton j := by
  refine (show CAt ⊤ (fderiv ℝ Inp.localF) j from
    (Inp.localF_cAt hj).fderiv_right (by simp)).clm chord |>.congr ?_
  filter_upwards [Inp.good_eventually hj] with m hm
  exact congrArg chord (ContinuousLinearMap.ext fun δ => (Inp.fderiv_localF hm δ).symm)

/-- Write the operator by matrix application.
This lets us apply profile calculus over ℂ. -/
theorem accent_eq (hf : CAt 2 f x) :
    accent fr g f x = baton (fr.input g x) (sheet f x) := by
  have aux (p : ℂ →L[ℝ] ℝ) :
      p ∘ sheet f x = (0 : Frozen).input (fun y => p ∘ f y) x := by
    let L : Ten ℂ →L[ℝ] Ten ℝ := .pi fun i => p.comp (.proj i)
    rw [Frozen.input, Frozen.data_zero]
    funext i
    cases i with
    | g => rfl
    | p k i => exact congrFun (pds_clm L [k] (hf.lower (by simp))).symm i
    | q k l i => exact congrFun (pds_clm L [k, l] hf).symm i
    | data => exact map_zero p
  let j := fr.input g x
  apply Pour.split
  · rw [baton, re_chord]
    exact congrArg (j.linF j.u j.r) (aux Complex.reCLM).symm
  · rw [baton, im_chord]
    exact congrArg (j.linF j.u j.r) (aux Complex.imCLM).symm

theorem accent_congr (e : f =ᶠ[𝓝 x] h) :
    accent fr g f x = accent fr g h x := by
  apply Pour.split
  · exact Frozen.linF_congr_at .rfl rfl (e.fun_comp reCLM)
  · exact Frozen.linF_congr_at .rfl rfl (e.fun_comp imCLM)

private theorem sheet_add (hf : CAt 2 f x) (hh : CAt 2 h x) :
    sheet (f + h) x = sheet f x + sheet h x := by
  funext i
  cases i with
  | g => rfl
  | p k i => exact congrFun (pds_add [k] (hf.lower (by simp)) (hh.lower (by simp))) i
  | q k l i => exact congrFun (pds_add [k, l] hf hh) i
  | data => exact (add_zero (0 : ℂ)).symm

private theorem sheet_smul (hf : CAt 2 f x) (a : ℝ) :
    sheet (a • f) x = a • sheet f x := by
  let L := a • ContinuousLinearMap.id ℝ (Ten ℂ)
  funext i
  cases i with
  | g => rfl
  | p k i => exact congrFun (pds_clm L [k] (hf.lower (by simp))) i
  | q k l i => exact congrFun (pds_clm L [k, l] hf) i
  | data => exact (smul_zero a).symm

theorem accent_add (hf : CAt 2 f x) (hh : CAt 2 h x) :
    accent fr g (f + h) x = accent fr g f x + accent fr g h x := by
  rw [accent_eq (f := f + h) (hf.add hh), accent_eq hf, accent_eq hh, sheet_add hf hh, map_add]

theorem accent_smul (hf : CAt 2 f x) (a : ℝ) :
    accent fr g (a • f) x = a • accent fr g f x := by
  rw [accent_eq (f := a • f) (hf.const_smul a), accent_eq hf, sheet_smul hf,
    ContinuousLinearMap.map_smul_of_tower]

theorem accent_zero : accent fr g 0 x = 0 := by
  simpa using (accent_smul (fr := fr) (g := g) (f := 0) (x := x) (CAt.const _) 0)

end

/-! ### Operator under a plot -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem slice_right {n} {f : E → F → G} {x : E} {y : F}
    (hf : CAt n (uncurry f) (x, y)) :
    CAt n (f x) y :=
  hf.comp y (f := fun z => (x, z)) (contDiffAt_const.prodMk contDiffAt_id)

variable {z : ℋ (E × F)} {f : ℋ (E → F → G)}
  {ι κ : Type} [Axes E ι] [Axes F κ]

theorem germ_right (hf : UCAt ⊤ (uncurry f) z) (j : κ) :
    Ev (uncurry (fun x => pd j (f x)) =ᶠ[𝓝 z] pd (.inr j) (uncurry f)) := by
  evt [hf.ev_one le_top] with h
  filter_upwards [h.ev_nat] with y hy
  exact (pd_inr j hy.diff1).symm

include ι in
theorem uc_right (hf : UCAt ⊤ (uncurry f) z) (j : κ) :
    UCAt ⊤ (uncurry fun x => pd j (f x)) z :=
  (hf.pd (Sum.inr j) le_top).congr (germ_right hf j)

end

@[expose] def applyReal (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    (E →L[ℂ] F) →L[ℝ] E →L[ℝ] F :=
  ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ

section
variable {z : ℋ (X 2 × X 4)} {f : ℋ (X 2 → CLight)}

theorem uc_sheet (hf : UCAt ⊤ (uncurry f) z) :
    UCAt ⊤ (uncurry fun q => sheet (f q)) z := by
  apply UCAt.pi
  intro j
  cases j with
  | g i => exact hf.clm (.proj i)
  | p k i => exact (uc_right hf k).clm (.proj i)
  | q k l i => exact (uc_right (uc_right hf l) k).clm (.proj i)
  | data => exact UCAt.const 0

variable [Epoch] {S : ℋ (X 2 → Stage)}

theorem germ_L (hf : UCAt ⊤ (uncurry f) z) :
    Ev ((uncurry fun q => (S q).L (f q)) =ᶠ[𝓝 z]
      fun v => baton ((S v.1).input v.2) (sheet (f v.1) v.2)) := by
  evt [hf 2 le_top] with h
  filter_upwards [h.ev_nat] with y hy
  exact accent_eq (slice_right hy)

theorem uc_L (hf : UCAt ⊤ (uncurry f) z)
    (hB : UCAt ⊤ (fun v => baton ((S v.1).input v.2)) z) :
    UCAt ⊤ (uncurry fun q => (S q).L (f q)) z :=
  (hB.bilinear (uc_sheet hf) (applyReal _ _)).congr (germ_L hf)

end

/-- Alternate order for composition (elaboration convenience). -/
theorem uc_then {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : ℋ E} {f : ℋ (E → F)} {g : ℋ (F → G)}
    (hf : UCAt ⊤ f x) (hg : UCAt ⊤ g (f x)) :
    UCAt ⊤ (g ∘ f) x :=
  hg.comp hf

section
variable [Epoch]

theorem baton_sym {S : ℋ (X 2 → Stage)} {R : ℋ ℝ} {pc : ℋ (X 2)} {y : ℋ (X 4)}
    (h : WarmSpot S 0 R pc y) :
    K.g.Sym ⊤ (fun z : X 2 × X 4 => baton ((S z.1).input z.2))
      (0, (S 0).chart y) (Sum.elim pc (fun _ => R)) 1 :=
  h.input.smooth (fun _ hj => baton_sm (Inp.good_of_temporal hj)) h.safe.liftFromOrdinary

/-! ## Background; lab coordinates -/

/-- Bundle the ambient results we need, here and through the CP response.
We index by Ladder to keep that direct instance in scope for price automation. -/
class Loom [Ladder] : Prop extends IsChorale where
  roster : Roster
  lanes : Lanes
  shelf : Shelf
  kiln : Kiln
  blaze : Blaze
  rates_good : Source.Good cfg rates
  rates_κ : rates.κ = κ
  secure : Ev (∀ t, hearth.conductor.mu t = 0) ∧
    ∃ n : ℋ (X 4 → Norms), ∀ s t : ℋ ℝ, Ev (s ≤ t) →
      Source.Conductor.Secure ordinary hearth.conductor n s t

end

theorem loom : Usually (∀ [Ladder], Loom) := by
  generic e =>
    intro
    have : IsChorale := demand% isChorale
    exact ⟨demand% roster,
      demand% lanes, demand% shelf, demand% kiln, demand% blaze,
      demand% rates_good, demand% rates_κ, demand% hearth_secure⟩

variable [Epoch]
variable {γ R : ℋ ℝ} {i : ℋ BID} {s : ℋ Coal} {a : ℋ ℝ}

@[expose] section

/-- The lab at plot zero: comoving to Eulerian. -/
def front [Cur] (i : BID) := hearth.lab (birth i).center

/-- And back. -/
def rear [Cur] (i : BID) := hearth.labInv (birth i).center

end

section
variable [Ladder] [Loom]

omit [Loom] in
theorem ri_ok : Ev (RI ∈ Icc RI RSolver) := by
  have le : σI ≤ σSolver := by price only
  evt []
  exact ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le H.one_lt.le le⟩

theorem hearth_light (t : ℋ ℝ) :
    Lit (fun _ : X 2 => hearth) 0 t RI 1 :=
  Loom.kiln.hearth_lit _ _ _ _ ri_ok

theorem hearth_world : Ev (∀ t, hearth.Aligned t) :=
  Ev.forall_iff.mpr fun t => (hearth_light t).aligned.mono fun al => al.self_of_nhds

theorem front_rear : Ev (∀ i x, front i (rear i x) = x) :=
  hearth_world.mono fun ha _ _ => lab_back (ha _) _

theorem rear_front : Ev (∀ i x, rear i (front i x) = x) :=
  hearth_world.mono fun ha _ _ => back_lab (ha _) _

theorem front_uc (i : ℋ BID) (y : ℋ (X 4)) : UCAt ⊤ (front i) y := by
  intro n _
  exact ((lab_uc (x := y) (Loom.kiln.hot (hearth_light _)) (birth i).center) n le_top).mono
    fun h => slice_right (f := fun _ : X 2 => front i) (x := 0) h

theorem rear_uc (i : ℋ BID) (y : ℋ (X 4)) : UCAt ⊤ (rear i) y := by
  intro n _
  exact ((inv_uc (x := y) (Loom.kiln.hot (hearth_light _)) (birth i).center) n le_top).mono
    fun h => slice_right (f := fun _ : X 2 => rear i) (x := 0) h

theorem uc_of_front {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : ℋ BID} {f : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (h : UCAt ⊤ (f ∘ front i) x) : UCAt ⊤ f (front i x) := by
  refine (uc_then (rear_uc i _) (g := f ∘ front i) ?_).congr ?_
  · evrw [rear_front.mono fun h => h i x]
    exact h
  · evt [front_rear] with e
    exact Eventually.of_forall fun _ => by simp [e]

section
variable {b : ℋ Birth} {x : ℋ (X 4)}

open Cyl (focus)

/-- Aligned spatial box: well inside Wick, deep rides land here.
Used also for matching nominal jets in Step. -/
@[expose] def Bay (x : ℋ (X 4)) :=
  K.Bd (-0.02 * α * p) (X.tail x - focus)

omit [Loom] in
theorem Bay.wick (hx : Bay x) : Wick (X.tail x) := by
  unfold Wick
  dominance only [show K.Bd _ _ from hx]

omit [Loom] in
theorem Bay.space (hx : Bay x) : ordinary.Dom (X.tail x) 1 := by
  have h : ordinary.Dom (X.tail x - focus) 1 := by dominance only [show K.Bd _ _ from hx]
  exact (h.add (.const focus)).congr (Ev.all (sub_add_cancel _ _))

omit [Ladder] [Loom] in
theorem axis_bay {t : ℋ ℝ} : Bay (X.cons t focus) := by
  simp only [Bay, X.tail_cons, sub_self]
  dominance only

omit [Ladder] [Loom] in
theorem d_pos (b : ℋ Birth) (t : ℋ ℝ) : Ev (0 < b.d t) :=
  Ev.all (b.d_pos t)

theorem com_bay (hx : K.Bd 0 (X.tail x)) (hd : K.Bd (-0.1 * p) (b.d (x 0))) :
    Bay (b.com x) := by
  apply Scale.bd_iff_dom.mpr
  refine Gauge.Dom.pi fun j => ?_
  have ht : K.g.Dom (X.tail x) 1 := by dominance only [hx]
  have hz : K.g.Dom (x j.succ) 1 := ht.clm (.proj j)
  have h := (sym_com rates b.center Cyl.focus j hz).val
  apply h.trans
  change K.g.Dom (b.d (x 0) ^ wt rates j) _
  have lo : α / 2 ≤ wt rates j := (Loom.rates_good.wt_range j).1
  dominance only [hd, d_pos b (x 0), lo]

end

end

/-! ## The pulse -/

@[expose] section

/-- Season plus flight: across fire season we build up deep-field burst,
on flight we also need comparisons for the flame (even before the ramp). -/
def tours [Cur] (b : Birth) := b.season ∪ b.flight

/-- Charge plot derivatives: use weight at slot time if higher
(to carry message estimates back). -/
def roof (γ : ℋ ℝ) (i : ℋ BID) (t : ℋ ℝ) : ℋ ℝ :=
  charge γ (max (birth i).slot t)

/-- Qualitative criterion, including when not anchored for message or extra.
Also used to play a fixed reply for flash variation in `Strike`. -/
structure OpenPulse (γ R : ℋ ℝ) (i : ℋ BID) (s : ℋ Coal) (a : ℋ ℝ) : Prop where
  born : Born i
  anchor : Ev (s.stage 0 = hearth)
  lit {t : ℋ ℝ} : Ev (t ∈ tours (birth i)) →
    Lit s.stage 0 t R (fun _ => roof γ i t)
  msg (t : ℋ ℝ) : Affixed (birth i).parcel s.msg 0 (fun _ => roof γ i t) a
  body : Ev (∀ q x, s.extra q x ≠ 0 → x ∈ cpBody (birth i))
  extra (x : ℋ (X 4)) : UCAt ⊤ (uncurry s.extra) (0, x)

/-- Inputs for the quantitative estimates. -/
structure Fuel (γ R : ℋ ℝ) (i : ℋ BID) (s : ℋ Coal) : Prop extends Ready γ R i s where
  born : Born i
  weight : Weight γ

variable [Cur]

/-- Beam piece of the fire (before ramp). -/
def flame (s : Coal) (i : BID) (q : X 2) : CLight :=
  (s.stage q).beam (birth i).center (s.msg q)

/-- Eulerian extra piece of the fire. -/
def smoke (s : Coal) (i : BID) (q : X 2) : CLight :=
  s.extra q ∘ (s.stage q).labInv (birth i).center

end

section
variable [Cur] (i : BID) (s : Coal)

theorem fire_eq (q : X 2) (x : X 4) :
    s.fire i q x = (birth i).ramp (x 0) • s.flame i q x + s.smoke i q x := rfl

theorem flash_eq (q : X 2) (x : X 4) :
    s.flash i q x =
      (s.stage q).L (s.fire i q) x - (birth i).ramp (x 0) • (s.stage q).L (s.flame i q) x :=
  rfl

end

section
omit [Epoch]

/-- Unit transition from t = s to t = s+1. -/
def stepRamp (s t : ℝ) := Real.smoothTransition (t - s)

theorem stepRamp_zero {s t : ℝ} (h : t ≤ s) : stepRamp s t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem stepRamp_one {s t : ℝ} (h : s + 1 ≤ t) : stepRamp s t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stepRamp_sym (s t : ℋ ℝ) : K.g.Sym ⊤ (stepRamp s) t 1 1 := by
  have h : K.g.Drift ⊤ (fun y : ℝ => y) t 1 1 :=
    Gauge.Drift.coord_self (x := t) () (by change K.g.Dom _ (1 * (1 : ℝ)); dominance only)
  exact (h.sub (.const s)).smoothTransition

end

section
variable [Cur] {i : BID} {s : Coal} {b : Birth} {x : X 4}

private theorem ramp_eq (b : Birth) : b.ramp = stepRamp b.slot := by
  funext t
  unfold Birth.ramp slotRamp stepRamp Birth.slot
  rw [sub_add_eq_sub_sub]

theorem ramp_zero {t : ℝ} (ht : t ≤ b.slot) : b.ramp t = 0 :=
  ramp_eq b ▸ stepRamp_zero ht

theorem ramp_one {t : ℝ} (ht : b.slot + 1 ≤ t) : b.ramp t = 1 :=
  ramp_eq b ▸ stepRamp_one ht

theorem ramp_sm (b : Birth) (t : ℝ) : CAt ⊤ b.ramp t := by
  rw [ramp_eq b]
  exact Real.smoothTransition.contDiff.contDiffAt.comp t (contDiffAt_id.sub contDiffAt_const)

theorem ramp_flat {t : ℝ} (ht : t ∉ Icc b.slot (b.slot + 1)) :
    (b.ramp =ᶠ[𝓝 t] fun _ => 0) ∨ (b.ramp =ᶠ[𝓝 t] fun _ => 1) := by
  rcases not_and_or.mp ht with h | h
  · exact .inl ((gt_mem_nhds (lt_of_not_ge h)).mono fun _ h => ramp_zero h.le)
  · exact .inr ((lt_mem_nhds (lt_of_not_ge h)).mono fun _ h => ramp_one h.le)

@[expose] def ramped (b : Birth) (u : CLight) : CLight :=
  fun y => b.ramp (y 0) • u y

/-- Ramp commutator. -/
@[expose] def cutback (S : Packet.Stage) (b : Birth) (u : CLight) : CLight :=
  S.L (ramped b u) - ramped b (S.L u)

theorem cutback_off (S : Packet.Stage) (u : CLight) (ht : x 0 ∉ Icc b.slot (b.slot + 1)) :
    cutback S b u x = 0 := by
  change accent _ _ _ x - b.ramp (x 0) • accent _ _ _ x = 0
  have cont : ContinuousAt (fun y => y 0) x := (continuous_apply 0).continuousAt
  rcases ramp_flat ht with h | h
  · have e : ramped b u =ᶠ[𝓝 x] 0 :=
      (cont.eventually h).mono fun y hy => by simp [ramped, hy]
    rw [accent_congr e, accent_zero, h.self_of_nhds, zero_smul, sub_self]
  · have e : ramped b u =ᶠ[𝓝 x] u :=
      (cont.eventually h).mono fun y hy => by simp [ramped, hy]
    rw [accent_congr e, h.self_of_nhds, one_smul, sub_self]

theorem flash_dry (S : Packet.Stage) (b : Birth) (μ : CMsg)
    {u : CLight} (hu : u =ᶠ[𝓝 x] 0) :
    S.flash b μ u x = cutback S b (S.beam b.center μ) x := by
  have e : S.fire b μ u =ᶠ[𝓝 x] ramped b (S.beam b.center μ) := hu.mono fun y h => by
    rw [Packet.Stage.fire, h, Pi.zero_apply, add_zero]; rfl
  exact congrArg₂ (· - ·) (accent_congr e) rfl

theorem flash_both {S : Packet.Stage} {μ : CMsg} {u : CLight}
    (hf : CAt 2 (ramped b (S.beam b.center μ)) x) (hu : CAt 2 u x) :
    S.flash b μ u x = cutback S b (S.beam b.center μ) x + S.L u x :=
  (congrArg₂ (· - ·) (accent_add hf hu) rfl).trans (add_sub_right_comm ..)

/-- No regularity needed for this exact localization. -/
theorem flash_dead (hx : x 0 ∉ Icc (birth i).slot ((birth i).slot + 1))
    {q : X 2} (hg : s.smoke i q =ᶠ[𝓝 x] 0) :
    s.flash i q x = 0 :=
  (flash_dry _ _ _ hg).trans (cutback_off _ _ hx)

/-- Away from slot only the smoke contributes to the flash. -/
theorem flash_lone (hx : x 0 ∉ Icc (birth i).slot ((birth i).slot + 1))
    {q : X 2} (hf : CAt 2 (s.flame i q) x) (hg : CAt 2 (s.smoke i q) x) :
    s.flash i q x = (s.stage q).L (s.smoke i q) x := by
  have hr : CAt 2 (fun y => (birth i).ramp (y 0)) x :=
    ((ramp_sm _ _).lower le_top).comp x (by fun_prop)
  exact (flash_both (hr.smul hf) hg).trans (by rw [cutback_off _ _ hx, zero_add])

end

theorem ramp_slow (b : ℋ Birth) (t : ℋ ℝ) :
    K.g.Sym ⊤ b.ramp t 1 1 := by
  evrw [Ev.all (ramp_eq b)]
  exact stepRamp_sym ..

theorem ramp_sym (b : ℋ Birth) {x : ℋ (X 2 × X 4)}
    {c : ℋ (Fin 2 ⊕ Fin 4 → ℝ)} (h : K.g.Dom (1 : ℋ ℝ) (c (.inr 0))) :
    K.g.Sym ⊤ (fun z => b.ramp (z.2 0)) x c 1 :=
  (ramp_slow b _).comp (f := fun z : X 2 × X 4 => z.2 0) (x := x)
    (Gauge.Drift.coord_self (x := x) (c := c) (.inr 0) (by simpa)).fits_one

private theorem ramp_mul_uc (b : ℋ Birth) {x : ℋ (X 4)} {f : ℋ (X 2 → CLight)}
    (hf : UCAt ⊤ (uncurry f) (0, x)) :
    UCAt ⊤ (fun z : X 2 × X 4 => b.ramp (z.2 0) • f z.1 z.2) (0, x) := by
  have hr : UCAt ⊤ (fun z : X 2 × X 4 => b.ramp (z.2 0)) (0, x) :=
    UCAt.of_ev (Ev.all ((ramp_sm _ _).chain (CAt.clm contDiffAt_snd (.proj 0 : X 4 →L[ℝ] ℝ))))
  exact hr.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

/-! ## Qualitative estimates: support, regularity -/

/-- Times allowed for CP. -/
@[expose] def chunk [Cur] (b : Birth) : Set ℝ := Icc (b.slot - 1) b.freeze

theorem chunk_span [Cur] (b : Birth) : chunk b ⊆ b.span :=
  Icc_subset_Icc (by linarith) (by linarith)

/-- Times allowed for fire. -/
private def stretch [Cur] (b : Birth) := b.season ∩ Ici (b.slot - 1)

theorem long [Ladder] [Loom] (hi : Born i) : Ev ((birth i).slot + 100 ≤ (birth i).freeze) := by
  evt [(Loom.roster.timed hi).time] with t
  linarith only [t.1, t.2.1]

theorem chunk_season [Ladder] [Loom] (hi : Born i) :
    Ev (chunk (birth i) ⊆ (birth i).season) :=
  (Loom.roster.timed hi).time.mono fun t => (chunk_span _).trans t.2.2

/-- Germ locality through the plot. -/
private theorem germ_dead [Cur] {i : BID} {s : Coal} {z : X 2 × X 4}
    (hf : uncurry (s.flame i) =ᶠ[𝓝 z] 0)
    (hg : uncurry (s.smoke i) =ᶠ[𝓝 z] 0) :
    uncurry (s.fire i) =ᶠ[𝓝 z] 0 ∧ uncurry (s.flash i) =ᶠ[𝓝 z] 0 := by
  have hfire : uncurry (s.fire i) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hf, hg] with v hf hg
    simp only [uncurry, Pi.zero_apply] at hf hg ⊢
    rw [fire_eq, hf, hg, smul_zero, zero_add]
  refine ⟨hfire, ?_⟩
  filter_upwards [hf.eventually_nhds, hfire.eventually_nhds] with v hf hf'
  have aux {f : X 2 → CLight} (hf : uncurry f =ᶠ[𝓝 v] 0) :
      (s.stage v.1).L (f v.1) v.2 = 0 := by
    refine (accent_congr ?_).trans accent_zero
    have ht : Tendsto (fun y => (v.1, y)) (𝓝 v.2) (𝓝 v) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    exact ht.eventually hf
  simp only [uncurry, flash_eq, aux hf, aux hf', smul_zero, sub_zero, Pi.zero_apply]

namespace OpenPulse
variable (h : OpenPulse γ R i s a)
include h

private theorem smoke_chunk :
    Ev (∀ q x, s.smoke i q x ≠ 0 → x 0 ∈ chunk (birth i)) := by
  evt [h.body] with hb
  exact fun q x hx => (hb q _ hx).2

variable [Ladder] [Loom]

private theorem flash_chunk :
    Ev (∀ q x, s.flash i q x ≠ 0 → x 0 ∈ chunk (birth i)) := by
  evt [long h.born, h.smoke_chunk] with hr hb
  intro q x h
  by_contra hx
  refine h (flash_dead (fun bad => hx ⟨?_, by linarith only [bad.2, hr]⟩) ?_)
  · linarith only [bad.1]
  · filter_upwards [(continuous_apply 0).continuousAt.eventually
      (isClosed_Icc.isOpen_compl.mem_nhds hx)] with y hy
    exact not_ne_iff.mp fun he => hy (hb q y he)

private theorem late :
    Ev (∀ q x, (birth i).freeze < x 0 → s.fire i q x = s.flame i q x) := by
  evt [long h.born, h.smoke_chunk] with hr hb
  intro q x hx
  rw [fire_eq, ramp_one (by linarith only [hr, hx]), one_smul]
  rw [show s.smoke i q x = 0 from not_ne_iff.mp fun he => hx.not_ge (hb q x he).2, add_zero]

private theorem season :
    Ev (∀ q x, s.fire i q x ≠ 0 → x 0 ∈ stretch (birth i)) := by
  have hp : 0 < rates.κ := by rw [Loom.rates_κ]; price only
  evt [chunk_season h.born, h.born, h.smoke_chunk, Loom.lanes.endTime,
    Loom.blaze.loc (h.msg 0)] with hr hi hb endt loc
  intro q x hx
  rw [fire_eq] at hx
  by_cases he : s.smoke i q x = 0
  · rw [he, add_zero] at hx
    have lo : (birth i).slot ≤ x 0 :=
      le_of_not_gt fun bad => hx (by rw [ramp_zero bad.le, zero_smul])
    have hb' : s.flame i q x ≠ 0 := fun bad => hx (by rw [bad, smul_zero])
    have up := endt i hi _ (loc _ _ _ _ hb')
    refine ⟨⟨by linarith only [lo], up.trans ?_⟩, sub_one_lt _ |>.le.trans lo⟩
    unfold Birth.atDepth
    price only [hp, Real.log_pos K.one_lt]
  · exact ⟨hr (hb q x he), (hb q x he).1⟩

variable {x : ℋ (X 4)}

private theorem flash_dead_time (hx : Ev (x 0 ∉ chunk (birth i))) :
    Ev (uncurry (s.flash i) =ᶠ[𝓝 (0, x)] 0) := by
  evt [hx, h.flash_chunk] with hx supp
  filter_upwards [((continuous_apply 0).comp continuous_snd).continuousAt.eventually
    (isClosed_Icc.isOpen_compl.mem_nhds hx)] with v hv
  exact not_ne_iff.mp fun he => hv (supp _ _ he)

private theorem fire_dead_time (hx : Ev (x 0 ∉ stretch (birth i))) :
    Ev (uncurry (s.fire i) =ᶠ[𝓝 (0, x)] 0) := by
  evt [hx, h.season] with hx supp
  filter_upwards [((continuous_apply 0).comp continuous_snd).continuousAt.eventually
    ((isClosed_Icc.inter isClosed_Ici).isOpen_compl.mem_nhds hx)] with v hv
  exact not_ne_iff.mp fun he => hv (supp _ _ he)

private theorem off (hx : Ev (¬ LitUp i x)) :
    Ev (uncurry (s.fire i) =ᶠ[𝓝 (0, x)] 0 ∧ uncurry (s.flash i) =ᶠ[𝓝 (0, x)] 0) := by
  by_cases ht : Ev (x 0 ∈ stretch (birth i))
  case neg =>
    replace ht := Ev.not_iff.mpr ht
    refine (h.fire_dead_time ht).and (h.flash_dead_time ?_)
    evt [ht, chunk_season h.born] with ht hr
    exact fun hx => ht ⟨hr hx, hx.1⟩
  have lit := h.lit (t := x 0) (by evt [ht]; exact Or.inl ht.1)
  -- Can't be on the beam's aisle; hence can't be on smoke support:
  -- smoke needs the cage at chunk times, thus cold depth where the cage implies the aisle.
  have away : Ev (¬ Aisle (birth i).parcel (birth i).center ((s.stage 0).back x)) := by
    evt [ht, hx, h.anchor] with ht hx ha
    rw [ha]
    exact fun bad => hx ⟨ht.1, ht.2, bad⟩
  have he : Ev ((s.stage 0).labInv (birth i).center x ∉ cpBody (birth i)) := by
    apply Ev.not_iff.mpr
    intro bad
    apply (Ev.not_iff.mp away)
    apply Loom.lanes.cold h.born
    · evt [bad]; exact bad.1
    · change ¬ K.Lo 0 ((birth i).d (x 0))
      have hs := (Loom.roster.timed h.born).span (t := x 0)
        (by evt [bad]; exact chunk_span _ bad.2)
      dominance only [hs.2]
  evt [Loom.blaze.off (h.msg _) lit away, he, h.body,
    (inv_uc (Loom.kiln.hot lit) (birth i).center).continuous] with hb he supp con
  refine germ_dead hb ?_
  filter_upwards [con.eventually ((isClosed_cpBody _).isOpen_compl.mem_nhds he)] with y hy
  exact not_ne_iff.mp fun ne => hy (supp y.1 _ ne)

theorem flame_uc (hx : Ev (x 0 ∈ tours (birth i))) :
    UCAt ⊤ (uncurry (s.flame i)) (0, x) :=
  Loom.blaze.uc (Loom.roster.proper h.born).shape (h.msg _) (h.lit hx) _

private theorem smoke_uc (hx : Ev (x 0 ∈ tours (birth i))) :
    UCAt ⊤ (uncurry (s.smoke i)) (0, x) := by
  let g : ℋ (X 2 × X 4 → X 2 × X 4) :=
    fun z => (z.1, (s.stage z.1).labInv (birth i).center z.2)
  refine uc_then (x := (0, x)) (f := g) (g := uncurry s.extra) ?_ (h.extra _)
  exact (UCAt.of_ev (Ev.all contDiffAt_fst)).prod (inv_uc (Loom.kiln.hot (h.lit hx)) _)

theorem fire_uc (x : ℋ (X 4)) : UCAt ⊤ (uncurry (s.fire i)) (0, x) := by
  by_cases hx : Ev (x 0 ∈ stretch (birth i))
  · have ht : Ev (x 0 ∈ tours (birth i)) := by evt [hx]; exact Or.inl hx.1
    exact (ramp_mul_uc _ (h.flame_uc ht)).add (h.smoke_uc ht)
  · exact (UCAt.const 0).congr (h.fire_dead_time (Ev.not_iff.mpr hx))

/-- We only need the stage operator smooth on-axis or nearby;
when the germ matters we are guaranteed that proximity. -/
theorem flash_uc (x : ℋ (X 4)) : UCAt ⊤ (uncurry (s.flash i)) (0, x) := by
  by_cases hx : Ev (x 0 ∈ chunk (birth i))
  case neg => exact (UCAt.const 0).congr (h.flash_dead_time (Ev.not_iff.mpr hx))
  by_cases hl : Ev (LitUp i x)
  case neg => exact (UCAt.const 0).congr ((h.off (Ev.not_iff.mpr hl)).mono And.right)
  have ht : Ev (x 0 ∈ tours (birth i)) := by evt [hl]; exact Or.inl hl.1
  let y : ℋ (X 4) := chartInv x
  have hw : Wick (X.tail y) := by
    have lane := Loom.lanes.lane (y := y) h.born (by evt [hl]; exact hl.2.2.2)
    have sh := (Loom.roster.timed h.born).span (t := x 0)
      (by evt [hx]; exact chunk_span _ hx)
    have w := com_bay lane.space (b := birth i)
      (show K.Bd (-0.1 * p) ((birth i).d (x 0)) by dominance only [sh.2])
    simpa only [Birth.com, Birth.uncom, com_uncom] using w.wick
  have lit := h.lit ht
  have e : Ev ((s.stage 0).chart y = x) := by
    evt [h.anchor, hearth_world] with ha al
    rw [ha]
    exact Source.chart_unchart (al _).1
  have uc := (baton_sym ((Loom.kiln.hot lit).spot (x := y) (Ev.all rfl) hw)).uc
  evrw [e] at uc
  have fire := uc_L (S := s.stage) (h.fire_uc x) uc
  have flame := uc_L (S := s.stage) (h.flame_uc ht) uc
  exact (fire.add (ramp_mul_uc (birth i) flame).neg :)

end OpenPulse

/-! ## Costs and the quantitative criterion -/

section
variable {t u : ℋ ℝ}

theorem charge_le (hg : Weight γ) {C : ℝ} (htu : Ev (t ≤ u + C)) :
    K.g.Dom (charge γ t) (charge γ u) :=
  (hg.exp_le htu).mul_left _

theorem roof_leg (hg : Weight γ) :
    K.g.Dom (charge γ t) (roof γ i t) ∧ K.g.Dom (charge γ (birth i).slot) (roof γ i t) := by
  constructor <;> apply charge_le hg (C := 0) <;> evt [] <;> simp

theorem roof_down (hg : Weight γ) (ht : Ev (t ∈ (birth i).season)) :
    K.g.Dom (roof γ i t) (charge γ t) :=
  charge_le hg (C := 10) (by
    evt [ht]
    exact max_le (by linarith only [ht.1]) (by linarith only))

end

omit [Epoch] in
theorem q_sym (x : ℋ (X 4)) (c : ℋ (X 4)) {P : ℋ ℝ} (hp : Ev (0 < P)) (j : Fin 2) :
    K.g.Sym ⊤ (fun z : X 2 × X 4 => z.1 j) (0, x) (Sum.elim (fun _ => P) c) P⁻¹ :=
  (Gauge.Drift.coord_self (c := Sum.elim (fun _ => P) c) (.inl j)
    (by simp only [Sum.elim_inl]; dominance only [hp])).sym Gauge.Dom.zero

theorem charge_pos (γ t : ℋ ℝ) : Ev (0 < charge γ t) := Ev.all
  (mul_pos (Real.rpow_pos_of_pos H.pos _) (Real.exp_pos _))

theorem roof_pos (γ : ℋ ℝ) (i : ℋ BID) (t : ℋ ℝ) : Ev (0 < roof γ i t) :=
  charge_pos ..

theorem put_const {P : ℋ Parcel} {M : ℋ CMsg} (hf : Put P M a) {pc : ℋ (X 2)} :
    Affixed P (fun _ => M) 0 pc a :=
  ⟨hf, 0, by evt []; simp, fun _ => .nil⟩

private theorem lit_roof (hg : Weight γ) {S : ℋ (X 2 → Stage)} {t : ℋ ℝ}
    (h : Lit S 0 t R (fun _ => charge γ t)) :
    Lit S 0 t R (fun _ => roof γ i t) := by
  let aux (ι : Type) (j : Fin 2 ⊕ ι) :
      K.g.Dom (Sum.elim (fun _ => charge γ t) (fun _ => R) j)
        (Sum.elim (fun _ => roof γ i t) (fun _ => R) j) :=
    match j with
    | .inl _ => (roof_leg hg).1
    | .inr _ => .refl
  exact ⟨h.rate, h.anchor, h.aligned, h.slots.cost (aux _), h.amp.cost (aux _),
    fun hx => (h.g hx).cost (aux _), fun hx => (h.fr hx).cost (aux _)⟩

variable [Ladder] [Loom]

theorem nominal (hr : Ev (R ∈ Icc RI RSolver)) : Basket 0 R still :=
  fun _ hi => ⟨Ev.all ⟨rfl, rfl⟩, fun _ => Loom.kiln.hearth_lit _ _ _ _ hr,
    put_const (Loom.shelf.put hi), 0, by evt []; simp [still], fun _ => CPAt.zero⟩

namespace Fuel
variable (h : Fuel γ R i s)
include h

/-- Include damping and charge plot derivatives by the current time weight.
Also gives the regularity for OpenPulse. -/
private theorem extra_sym (x : ℋ (X 4)) :
    K.g.Sym ⊤ (uncurry s.extra) (0, x) (Sum.elim (fun _ => charge γ (x 0))
      (X.cons fastT fun _ => (birth i).parcel.tone))
      ((birth i).d (x 0) ^ Source.m rates * Real.exp ((birth i).slot - x 0)) := by
  obtain ⟨f, e, hf⟩ := h.extra
  have e' : Ev (uncurry s.extra = fun z => ∑ j, z.1 j • f j z.2) := by
    evt [e]; funext z; simp [uncurry, e]
  evrw [e']
  refine Gauge.Sym.sum (f := fun j (z : X 2 × X 4) => z.1 j • f j z.2) _ fun j _ => ?_
  refine ((q_sym _ _ (charge_pos γ (x 0)) j).smul
    (((hf j).sym h.born x).comp (x := (0, x)) (f := Prod.snd) Gauge.Fits.snd_proj)).mono ?_
  unfold charge Birth.damp
  dominance only

theorem pulse : OpenPulse γ R i s freight := by
  refine ⟨h.born, h.anchor.mono And.left, fun ht => lit_roof h.weight (h.lit ht), ?_, ?_,
    fun x => (h.extra_sym x).uc⟩
  · intro t
    obtain ⟨h0, f, e, hf⟩ := h.msg
    exact ⟨h0, f, e, fun j => (hf j).widen ((roof_leg h.weight).2.mul_right _)⟩
  · obtain ⟨f, e, hf⟩ := h.extra
    evt [e, eventually_all.mpr fun j => (hf j).supp] with e supp
    intro q x hx
    by_contra bad
    have hz (j) : f j x = 0 := not_ne_iff.mp fun ne => bad (supp j x ne)
    exact hx (by simp [e, hz])

end Fuel

/-! ## Deep estimates -/

@[expose] section

/-- Where we play and are at suitably cold depth. Also the regime for the
pitch calculus in this pulse's spatial box. -/
structure Hour (γ R : ℋ ℝ) (i : ℋ BID) (s : ℋ Coal) (t : ℋ ℝ) : Prop
    extends Fuel γ R i s where
  tour : Ev (t ∈ tours (birth i))
  hi : K.Bd (-0.1 * p) ((birth i).d t)
  lo : K.Lo (-1.1 * p) ((birth i).d t)

/-- Hypotheses at a comoving point. -/
structure About (γ R : ℋ ℝ) (i : ℋ BID) (s : ℋ Coal) (x : ℋ (X 4)) : Prop
    extends Hour γ R i s (x 0) where
  space : K.Bd 0 (X.tail x)

/-- Evaluate in moving comoving coordinates at the pulse. -/
def ride [Cur] (s : Coal) (i : BID) (f : X 2 → CLight) :=
  uncurry fun q => f q ∘ (s.stage q).lab (birth i).center

/-- Cost for right derivatives, spatial. -/
def spokes : ℋ ℝ := H.val ^ 6

end

open Gauge

section
omit [Loom]

theorem spokes_fast : K.g.Dom spokes fastT := by
  unfold spokes fastT
  dominance only

theorem meter (hr : Ev (R ∈ Icc RI RSolver)) :
    K.g.Dom (1 : ℋ ℝ) R ∧ K.g.Dom R spokes := by
  have hlo : Ev (RI ≤ R) := by evt [hr]; exact hr.1
  have hhi : Ev (R ≤ RSolver) := by evt [hr]; exact hr.2
  unfold spokes
  unfold RI at hlo
  unfold RSolver at hhi
  constructor <;> dominance only [hlo, hhi]

theorem cost_spokes (hr : Ev (R ∈ Icc RI RSolver)) (P : ℋ Parcel) :
    K.g.Dom (P.cost R) spokes := by
  have hs : K.g.Dom P.speed spokes := by
    have : Ev (‖P.speed‖ ≤ spokes) := by
      evt []
      unfold spokes Parcel.speed
      split <;> price only [H.one_lt]
    dominance only [this]
  exact (meter hr).2.max hs

theorem tone_spokes {P : ℋ Parcel} (hp : Shape P) : K.g.Dom P.tone spokes := by
  unfold spokes
  dominance only [hp.tone_hi]

theorem cheap_post (P : ℋ Parcel) : K.g.Dom (P.tax * freight) purse := by
  have : Ev (‖P.tax‖ ≤ H.val ^ Epoch.big 44_500_000) := by
    evt []
    unfold Parcel.tax
    split
    · exact (Real.norm_of_nonneg (Real.rpow_nonneg H.pos.le _)).le
    · rw [norm_one]
      exact Real.one_le_rpow H.one_lt.le (by price only)
  unfold freight purse
  dominance only [this]

theorem purse_lo : K.g.Dom (1 : ℋ ℝ) purse := by
  unfold purse
  dominance only

omit [Ladder] in
private theorem pay {P P' T T' U : ℋ ℝ} (e : K.g.Dom P P') (t : K.g.Dom T T') (u : K.g.Dom U spokes)
    (j : Fin 2 ⊕ Fin 4) :
    K.g.Dom (Sum.elim (fun _ => P) (X.cons T fun _ => U) j)
      (Sum.elim (fun _ => P') (X.cons T' fun _ => spokes) j) := by
  cases j with
  | inl => exact e
  | inr j =>
    induction j using Fin.cases with
    | zero => exact t
    | succ _ => simpa only [Sum.elim_inr, X.cons_succ]

end

namespace Hour
variable {t : ℋ ℝ} (h : Hour γ R i s t)
include h

theorem light : Lit s.stage 0 t R (fun _ => roof γ i t) := h.toFuel.pulse.lit h.tour

theorem hot : Hot s.stage 0 t R (fun _ => roof γ i t) := Loom.kiln.hot h.light

theorem rate : Ev (R ∈ Icc RI RSolver) := h.light.rate

theorem shape : Shape (birth i).parcel := (Loom.roster.proper h.born).shape

omit [Ladder] [Loom] in
theorem cold : ¬ K.Lo 0 ((birth i).d t) := by
  have hp : 0 < p := Epoch.tiny_pos _
  dominance only [h.hi, hp]

theorem room : K.g.Dom R fastT := (meter h.rate).2.trans spokes_fast

end Hour

namespace About
variable {x : ℋ (X 4)} (h : About γ R i s x)
include h

theorem bay : Bay ((birth i).com x) :=
  com_bay h.space h.hi

theorem spot : WarmSpot s.stage 0 R (fun _ => roof γ i (x 0)) ((birth i).com x) :=
  h.hot.spot (x := (birth i).com x) (Ev.all rfl) h.bay.wick

theorem braised : Braised s.stage 0 R (fun _ => roof γ i (x 0)) (birth i).center x :=
  Loom.kiln.braised h.light h.space h.cold

theorem blazing : Blazing s.stage 0 R (fun _ => roof γ i (x 0)) (birth i).parcel
    s.msg freight (birth i).center x :=
  Loom.blaze.blazing h.shape (h.toFuel.pulse.msg _) h.light
    (show K.Bd 0 ((birth i).d (x 0)) by dominance only [h.hi]) h.space

/-- Beam quiet on the deep ride (unramped; even at flight times
meeting our depth bounds). -/
theorem quiet :
    K.g.Sym ⊤ (s.ride i (fun q => (s.stage q).L (s.flame i q))) (0, x)
      (Sum.elim (fun _ => roof γ i (x 0)) (fun _ => spokes))
      ((birth i).d (x 0) ^ Source.m rates * K.val ^ (-5000 * theta)) := by
  refine ((h.blazing.quiet h.cold).cost ?_).mono ?_
  · rintro (j | j)
    · exact .refl
    · exact cost_spokes h.rate _
  · have hp := cheap_post (birth i).parcel
    unfold purse at hp
    change K.g.Dom ((birth i).d (x 0) ^ (Source.m rates + α * srcDepth / 20) *
      (birth i).parcel.tax * H.val ^ (1e-9 : ℝ) * freight) _
    let σ := α * srcDepth / 20
    have hpow : K.Bd (-0.1 * p * σ) ((birth i).d (x 0) ^ σ) := by
      dominance! only [h.hi, d_pos (birth i) (x 0), show 0 < σ by unfold σ; price only]
    dominance! only [hp, hpow, d_pos (birth i) (x 0)]

omit h [Ladder] [Loom] in
private theorem with_ramp {f : ℋ (X 2 → CLight)} {A : ℋ ℝ} (hr : K.g.Dom (1 : ℋ ℝ) R)
    (hf : cap γ R i s f x A) :
    cap γ R i s (fun q y => (birth i).ramp (y 0) • f q y) x A := by
  let c := (Sum.elim (fun _ => charge γ (x 0)) (X.cons R fun _ => spokes) :
    ℋ (Fin 2 ⊕ Fin 4 → ℝ))
  exact ((ramp_sym (x := (0, x)) (c := c) (birth i) hr).smul hf).mono (by dominance only)

private theorem smoke_ride :
    Ev (s.ride i (s.smoke i) =ᶠ[𝓝 (0, x)] uncurry s.extra) :=
  (h.light.round (x := x) (birth i).center).mono fun hz =>
    hz.mono fun z e => congrArg (s.extra z.1) e.1

variable (ht : Ev (x 0 ∈ (birth i).season))
include ht

private theorem smoke_cap :
    cap γ fastT i s (s.smoke i) x ((birth i).d (x 0) ^ Source.m rates * purse) := by
  refine (((h.toFuel.extra_sym x).cost (pay .refl .refl (tone_spokes h.shape))).mono ?_).congr
    h.smoke_ride
  refine Dom.mul_left (Dom.trans ?_ purse_lo) _
  rw [← Real.exp_zero]
  exact exp_dom_offset (C := 10) (by evt [ht]; linarith only [ht.1])

private theorem deep : Deep γ R i s x := by
  have pc := roof_down h.weight ht
  have r := (meter h.rate).1
  have flame :
      cap γ R i s (s.flame i) x ((birth i).d (x 0) ^ Source.m rates * purse) := by
    refine (h.blazing.size.cost (pay pc .refl (cost_spokes h.rate _))).mono ?_
    unfold Birth.d
    dominance only [cheap_post (birth i).parcel]
  have beam := with_ramp r flame
  refine ⟨(Sym.cost beam (pay .refl h.room .refl)).add (h.smoke_cap ht), ?_, ?_⟩
  · intro he
    refine Sym.congr beam ?_
    evt [he]
    refine Eventually.of_forall fun z => ?_
    simp [uncurry, fire_eq, smoke, he]
  · have eq : Ev ((fun q => (s.stage q).L (s.fire i q) - s.flash i q) =
        (fun q y => (birth i).ramp (y 0) • (s.stage q).L (s.flame i q) y)) := by
      evt []
      funext q y
      rw [Pi.sub_apply, flash_eq, sub_sub_cancel]
    evrw [eq]
    refine with_ramp (r.trans h.room) (h.quiet.cost ?_)
    rintro (j | j)
    · exact pc
    · induction j using Fin.cases with
      | zero => exact spokes_fast
      | succ _ => simp only [Sum.elim_inr, X.cons_succ]; exact .refl

end About

/-- Per-pulse burning result (`SupplyKit.burn`). -/
theorem Fuel.burn (h : Fuel γ R i s) : Burning γ R i s := by
  have op := h.pulse
  refine ⟨?_, op.flash_chunk, op.fire_uc, op.flash_uc,
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr op.off, op.late, ?_⟩
  · evt [op.season] with hs
    intro q x hx
    exact (hs q x hx).1
  · intro x ht hx hd
    have lo := ((Loom.roster.timed h.born).season ht).1
    exact About.deep ⟨⟨h, by evt [ht]; exact Or.inl ht,
      by dominance only [hd], by dominance only [lo]⟩, hx⟩ ht

/-! ## Tools for variation -/

@[expose] section

def slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : List (Fin 2)) (f : X 2 → X 4 → E) (x : X 4) :=
  pds v (fun q => f q x) 0

/-- Flash variation (at zero and in fixed Eulerian coordinates),
with argument in nominal comoving coordinates. -/
def sample [Cur] (s : Coal) (i : BID) (v : List (Fin 2)) : CLight :=
  slice v (s.flash i) ∘ front i

end

section
omit [Epoch] [Ladder] [Loom]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem on_line {f : X 2 → E} (hf : DifferentiableAt ℝ f 0) (j : Fin 2) :
    HasDerivAt (fun z => f (Pi.single j z)) (pd j f 0) 0 := by
  let e := ContinuousLinearMap.single ℝ (fun _ => ℝ) j
  exact ((map_zero e).symm ▸ hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f 0) (e 0)).comp_hasDerivAt
    0 e.hasFDerivAt.hasDerivAt

theorem line_diff {f g l : X 2 → E} {j : Fin 2}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (hl : DifferentiableAt ℝ l 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℝ), f (Pi.single j z) - g (Pi.single j z) = z • l (Pi.single j z)) :
    pd j f 0 - pd j g 0 = l 0 := by
  have h : HasDerivAt (fun z => z • l (Pi.single j z)) (l 0) 0 := by
    simpa only [zero_smul, one_smul, Pi.single_zero, zero_add] using!
      (hasDerivAt_id' (0 : ℝ)).smul (on_line hl j)
  exact ((on_line hf j).sub (on_line hg j)).unique (h.congr_of_eventuallyEq he)

end

namespace Fuel
variable (h : Fuel γ R i s)
include h

omit [Ladder] [Loom] in
theorem dry : Fuel γ R i s.cool :=
  ⟨⟨h.anchor, h.lit, h.msg, 0, by evt []; simp [cool], fun _ => CPAt.zero⟩, h.born, h.weight⟩

theorem body (v : List (Fin 2)) :
    Ev (∀ x, s.sample i v x ≠ 0 → x ∈ cpBody (birth i)) := by
  evt [h.pulse.flash_chunk, h.burn.off, rear_front] with ht off inv
  intro x ne
  have hit : LitUp i (front i x) := by
    by_contra bad
    apply ne
    have germ : (fun q => s.flash i q (front i x)) =ᶠ[𝓝 0] (fun _ => 0) :=
      (continuousAt_id.prodMk continuousAt_const).eventually (off _ bad).2
    rw [sample, comp_apply, slice, pds_congr v germ, pds_zero]
  constructor
  · rw [← inv i x]
    exact hit.2.2.2
  · by_contra bad
    apply ne
    have e : (fun q => s.flash i q (front i x)) = (fun _ => 0) :=
      funext fun q => not_ne_iff.mp fun g => bad (ht q (front i x) g)
    rw [sample, comp_apply, slice, e, pds_zero]

end Fuel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal
