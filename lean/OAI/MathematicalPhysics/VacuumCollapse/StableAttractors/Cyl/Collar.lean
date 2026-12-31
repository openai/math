module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowSettingsCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Low
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJEqOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO

-- end internal

/-!
# Continuing out to a second cylinder (V E3; Stow)

Reference: a coherent pair, with stable reduced exterior.

Main result: `weave`, shared by background attachment and later smoothing
of a cap.

Given a nearby interior metric, the **buffer** is its image in exterior
coordinates. Given compatible cap settings (the buffer solves their
equation on the overlap), produce the new exterior. This wraps
`E5.periodic_low`: give it the buffer as input, then complete overlap
agreement from a collar, and establish pair coherence.

Also: the easier variant `stitch`, for perturbations where only geometry,
not exterior equation, must be preserved.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Collar

set_option autoImplicit false
open scoped EO
open Set ER

variable {a L : ℝ} {p : Settings} {H : Horizon} {u v : TenF} {k j : ℕ∞}

@[expose] public section

abbrev buffer := pullTen (cross .outer)

def sides (u v : TenF) : Side → TenF := fun s => match s with
  | .inner => u
  | .outer => v

abbrev pair (g : Side → TenF) : Pair := fun s => tensor (g s)

/-- Inputs. Buffer equation can be checked once temporality is known. -/
structure Launch (k : ℕ∞) (a L : ℝ) (p : Settings) (H : Horizon) (u : TenF) : Prop where
  cap : p.Cap a L H
  settings : p.RegBase ⊤ (tube 1)
  per : Periodic u L
  reg : COn k u (tube 1)
  solves :
    (∀ x ∈ tube 1, Temporal (tensor u x)) →
    (∀ x ∈ over, Temporal (tensor (buffer u) x)) →
    ∀ x ∈ over, p.base.F (buffer u) x = 0

/-- Extension out to the whole exterior. -/
structure Finish (k : ℕ∞) (a L : ℝ) (p : Settings) (u v : TenF) : Prop where
  good : Good k (pair (sides u v))
  per : Periodic v L
  reg : COn k v (tube 1)
  solves : ∀ x ∈ tube 1, (p.repeated a L).F v x = 0
  collar : ∃ r < 1, ∀ x, r ≤ rad x → v x = buffer u x

theorem per_tensor (hp : Periodic u L) : Periodic (tensor u) L :=
  fun x => congrArg unpack (hp x)

theorem buffer_reg (h : COn k u (tube 1)) : COn k (buffer u) over := /-impl-/
  fun _ hx => cAt_pullTen (cross_cAt (over_rad hx).1) (h _ (cross_over hx).2)

theorem buffer_eq {g : Side → TenF} (h : Good j (pair g))
    (e : EqOn (g .inner) u (tube 1)) :
    EqOn (buffer u) (g .outer) over := /-impl-/ by
  intro x hx
  apply unpack_injective
  change tensor (buffer u) x = _
  rw [buffer, tensor_pullTen]
  unfold tensor
  rw [← e (cross_over hx).2]
  exact (h.agree_side .outer hx).symm

end

-- begin internal

/-! ## The deterministic gluing step -/

def TemporalTube (u : TenF) :=
  ∀ x ∈ tube 1, Temporal (tensor u x)

structure Inside (u : TenF) : Prop where
  time : TemporalTube u
  sw : ∀ x ∈ tube 1, 0.45 ≤ rad x → SwitchTime (tensor u) .inner x

lemma Inside.good (hi : Inside u) (ht : TemporalTube v)
    (hu : COn k u (tube 1)) (reg : COn k v (tube 1)) (agree : EqOn (buffer u) v over) :
    Good k (pair (sides u v)) := by
  refine ⟨?_, ?_, hi.sw⟩
  · intro s x hx
    cases s with
    | inner => exact tensor_temporalAt (hu x hx) (hi.time x hx)
    | outer => exact tensor_temporalAt (reg x hx) (ht x hx)
  · intro x hx
    have mem := cross_over (s := .inner) hx
    change tensor u x = pullMetric (cross .inner) (tensor v) x
    rw [pullMetric, show tensor v _ = tensor (buffer u) _ from congrArg unpack (agree mem).symm,
      buffer, tensor_pullTen]
    exact (cross_pull (s := .inner) (over_rad hx) (tensor u)).symm

namespace Launch

variable (h : Launch k a L p H u) (hi : Inside u)
include h hi

lemma pull {x : X 4} (hx : x ∈ over) :
    Temporal (tensor (buffer u) x) ∧ SwitchTime (tensor (buffer u)) .outer x := by
  have mem := cross_over (s := .outer) hx
  have sw := hi.sw _ mem.2 (le_trans (by norm_num) mem.1)
  rw [buffer, funext (tensor_pullTen _ _)]
  obtain ⟨t, sw⟩ := SwitchTime.pull (s := .outer) sw (over_rad hx)
    (tensor_temporalAt (h.reg _ mem.2) (hi.time _ mem.2))
  exact ⟨t.temporal, sw⟩

lemma sol : ∀ x ∈ over, p.base.F (buffer u) x = 0 :=
  h.solves hi.time fun _ hx => (h.pull hi hx).1

lemma finish (hj : 2 ≤ j) (hk : j ≤ k) (bound : ∀ x, H x < 0.5)
    (ht : TemporalTube v)
    (per : Periodic v L)
    (reg : COn j v (tube 1))
    (solves : ∀ x ∈ tube 1, (p.repeated a L).F v x = 0)
    {r : ℝ} (hr : r < 1) (collar : ∀ x, r ≤ rad x → v x = buffer u x) :
    Finish j a L p u v := by
  -- Exterior and buffer agree on a collar: propagate to full overlap.
  have hs := h.settings.mono over_subset
  have agree := h.cap.agree_over bound hs le_top
    (buffer_reg (h.reg.lower (hj.trans hk))) (fun _ hx => (h.pull hi hx).1)
    (fun _ hx => reg.lower hj _ hx.2) (fun _ hx => ht _ hx.2) (fun _ hx => (h.pull hi hx).2)
    (fun _ hx => (h.cap.F_over bound (hs.ell.lower (by simp)) _ hx).trans (h.sol hi _ hx))
    (fun _ hx => solves _ hx.2)
    ⟨r, hr, fun _ _ hx => (collar _ hx.le).symm⟩
  exact ⟨hi.good ht (h.reg.lower hk) reg agree, per, reg, solves, r, hr, collar⟩

end Launch

/-! ## Tube openness -/

variable {w : ℋ TenF}

lemma ev_temporal (hl : 0 < L) (ht : TemporalTube u)
    (hp : Ev (Periodic w L)) (hc : Wave.JetsCv k (tube 1) w u) :
    Ev (TemporalTube w) := by
  unfold TemporalTube
  refine ev_tube hl ?_ ?_
  · evt [hp]
    exact fun x => congrArg Temporal (per_tensor hp x)
  intro x hx y hy cv
  have e := (hc.tubeCv.tensorCv x y cv hx).val.eventually (ht y hy).eventually
  exact Ev.mono e fun hm => hm (tensor_symm _ _)

lemma ev_inside (hl : 0 < L) (hi : Inside u)
    (hp : Ev (Periodic w L)) (hc : Wave.JetsCv k (tube 1) w u) :
    Ev (Inside w) := by
  suffices Ev (∀ x ∈ tube 1, 0.45 ≤ rad x → SwitchTime (tensor w) .inner x) by
    evt [ev_temporal hl hi.time hp hc, this] with ht sw
    exact ⟨ht, sw⟩
  refine ev_tube hl ?_ ?_
  · evt [hp]
    intro x
    beta_reduce
    unfold SwitchTime
    rw [periodic_rad_add (L := L), per_tensor hp, jac_echo (cross_tick .inner L)]
  intro x hx y hy cv
  rw [Ev.imp_iff]
  intro hr
  have hry := ge_of_tendsto (cv.post continuous_rad.continuousAt) hr
  have jc := ((continuous_apply 0).continuousAt).comp
    (jac_reg (k := k) (cross_cAt (s := .inner) (lt_of_lt_of_le (by norm_num) hry))).continuousAt
  exact ((hc.tubeCv.tensorCv x y cv hx).val.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (cv.post jc))).eventually (hi.sw y hy hry).eventually

lemma inside_ref {g : Side → TenF} (hg : Good j (pair g)) (e : EqOn (g .inner) u (tube 1)) :
    Inside u := by
  have he : EqOn (pair g .inner) (tensor u) (tube 1) := fun _ hx => congrArg unpack (e hx)
  refine ⟨fun x hx => he hx ▸ (hg.good _ x hx).temporal, fun x hx hr => ?_⟩
  unfold SwitchTime
  rw [← he hx]
  exact hg.both x hx hr

/-! ## The solver input -/

lemma buffer_per (hp : Periodic u L) : Periodic (buffer u) L :=
  congrFun (by
    change shift L (buffer u) = buffer u
    rw [buffer, shift_pullTen (cross_tick _ _), (show shift (-L) u = u from funext hp.neg)])

lemma buffer_jet {x : ℋ (X 4)} {y} (cv : Cv x y) (pos : 0 < rad y)
    (hc : Cv (cross .outer x) (cross .outer y) →
      CvJet k w (cross .outer x) u (cross .outer y)) :
    CvJet k (buffer w) x (buffer u) y := by
  have cx := CvJet.fixed (k := k) (cross_cAt (s := .outer) pos) cv
  have cj := CvJet.fixed (k := k) (jac_reg (cross_cAt (s := .outer) pos)) cv
  have h := ((((hc cx.val).comp cx).clm unpackCLM).prodMk cj).smooth
    (Mat.smooth_pull.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  exact h.clm packCLM

lemma buffer_cv {g : Side → TenF} (hg : Good j (pair g)) (reg : COn k (g .outer) (tube 1))
    (e : EqOn (g .inner) u (tube 1)) (hc : Wave.JetsCv k (tube 1) w u) :
    Wave.JetsCv k over (buffer w) (g .outer) := by
  intro x hx y hy cv
  refine CvJet.eqOn_limit ?_ (reg y hy.2) (over_thick hy) (buffer_eq hg e)
  exact buffer_jet cv (over_rad hy).1 (hc _ (hx.mono fun hz => (cross_over hz).2)
    _ (cross_over hy).2)

-- end internal

/-- Exterior continuation.

`u₀` is the high-order comparison field for the interior; only its
values on the tube need match the reference. `a` is exterior block
start time. The reference `Good` order can be low. -/
public theorem weave {m : ℕ} (hm : 300 ≤ m)
    {g : Side → TenF} (hg : Good j (pair g))
    {p₀ : Settings} (h : E5.Cycle (m+30 : ℕ) .supp 1 a L p₀ (g .outer))
    (hs : (p₀.eBlock (g .outer)).Stable m .supp (ball 1) a (a+L))
    (hd : E5.Decay 1 a L p₀ (g .outer) m)
    (hd' : E5.Decay 1 a L p₀ (g .outer) (m-25))
    {u₀ : TenF} (e : EqOn (g .inner) u₀ (tube 1))
    {p : ℋ Settings} {u : ℋ TenF}
    (hc : SettingsCv (m+30 : ℕ) (tube 1) p p₀)
    (hu : Wave.JetsCv (m+30 : ℕ) (tube 1) u u₀)
    (bound : ∀ x, H x < 0.5)
    (launch : Ev (Launch (m+30 : ℕ) a L p H u)) :
    ∃ v : ℋ TenF, Wave.JetsCv (m-10 : ℕ) (tube 1) v (g .outer) ∧
      Ev (Finish (m-10 : ℕ) a L p u v) := /-impl-/ by
  have per := launch.mono fun l => l.per
  have inside := ev_inside h.period (inside_ref hg e) per hu
  obtain ⟨r, hr, v, cv, hv⟩ := E5.periodic_low m hm h hs hd hd'
    (r := 0.5) (by constructor <;> norm_num)
    (launch.mono fun l => l.cap.periodic)
    (hc.mono le_rfl (fun _ hx => hx.2))
    (per.mono fun per => buffer_per per)
    ((buffer_cv hg h.field e hu).sub_low le_rfl (fun _ hx => hx.2))
    ((launch.and inside).mono fun h _ hx => h.1.sol h.2 _ hx.2)
  refine ⟨v, cv, ?_⟩
  have ht := ev_temporal h.period h.temporal (hv.mono fun h => h.1) cv
  evt [launch, inside, hv, ht]
  exact launch.finish inside (by enat_omega) (by enat_omega) bound ht hv.1 hv.2.1 hv.2.2.1 hr.2
    hv.2.2.2

/-! ## Simple continuation without equation -/

-- begin internal

lemma ev_reg {k : ℕ} (hl : 0 < L) (hp : Ev (Periodic w L))
    (hc : Wave.JetsCv k (tube 1) w u) : Ev (COn k w (tube 1)) := by
  refine ev_tube hl ?_ ?_
  · evt [hp]
    intro x
    conv_lhs => rw [← shift_cAt_iff]
    rw [show shift L w = w from funext hp]
  exact fun x hx y hy cv => (hc x hx y hy cv).uc k le_rfl

-- end internal

/-- Extend a perturbation meeting the interior assumptions below.
This version doesn't try to solve an equation on the exterior.
The perturbed interiors converge even beyond the tube; take the old
exterior plus the corresponding change in buffer, tapered off. -/
public theorem stitch {k : ℕ} {g : Side → TenF} (hg : Good k (pair g)) (hl : 0 < L)
    (pg : Periodic (g .outer) L)
    {u : TenF} {w : ℋ TenF} (pu : Periodic u L) (pw : Ev (Periodic w L))
    (e : EqOn (g .inner) u (tube 1))
    (hw : Wave.JetsCv k univ w u) :
    ∃ v : ℋ TenF, Wave.JetsCv k (tube 1) v (g .outer) ∧
      Ev (Good k (pair (sides w v)) ∧ Periodic v L) := /-impl-/ by
  obtain ⟨χ, smooth, supp, one, -⟩ := cutoff_closed isClosed_Ici isOpen_Ioi
    (Ici_subset_Ioi.mpr (show (0 : ℝ) < 0.5 by norm_num))
  let v : ℋ TenF := fun x => g .outer x + χ (rad x) • (buffer w x - buffer u x)
  have cv : Wave.JetsCv k (tube 1) v (g .outer) := by
    intro x _ y hy cv
    have ref := CvJet.fixed (cAt_tensor_iff.mp (hg.good .outer y hy).smooth) cv
    by_cases h : rad y ∈ tsupport χ
    · have pos : 0 < rad y := supp h
      have ht : CAt k (fun z => χ (rad z)) y :=
        (smooth.contDiffAt.comp y (rad_cAt pos)).of_le (WithTop.coe_le_coe.mpr le_top)
      have b := buffer_jet cv pos (hw _ (.all trivial) _ trivial)
      simpa only [sub_self, smul_zero, add_zero] using
        ref.add ((CvJet.fixed ht cv).smul (b.sub (CvJet.fixed b.reg cv)))
    · refine ref.congr ?_ .rfl
      have zero := continuous_rad.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h)
      exact (cv.ev zero.eventually_nhds).mono fun hz => hz.mono fun z hz => by
        simp [v, show χ (rad z) = 0 from hz]
  have pv : Ev (Periodic v L) := by
    evt [pw]
    intro x
    simp only [v, pg x, periodic_rad_add (L := L) x, buffer_per pw x, buffer_per pu x]
  refine ⟨v, cv, ?_⟩
  have cw := hw.sub_low le_rfl (subset_univ (tube 1))
  have hi := ev_inside hl (inside_ref hg e) pw cw
  have ht := ev_temporal hl (fun x hx => (hg.good .outer x hx).temporal) pv cv
  evt [hi, ht, ev_reg hl pw cw, ev_reg hl pv cv, pv] with i t ri rv pv
  refine ⟨i.good t ri rv ?_, pv⟩
  intro x hx
  simp only [v, (one _ hx.1).self_of_nhds, one_smul, buffer_eq hg e hx, add_sub_cancel]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Collar
