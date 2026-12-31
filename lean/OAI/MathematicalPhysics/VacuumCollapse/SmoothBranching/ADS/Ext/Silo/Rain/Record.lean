module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# End-of-lane records

Real tests to be issued at a step, contributing to `Stage.Script.note`.
Then we read the tests along runs, deducing metric results for each lane:

* The main one first, specifically including comparison with the
  stationary result and hence full solution of the lower overlap problem;
* Both main and disk, with power tests for the optical application.

See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Ultra Stage Ell Room.Station Harbor
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section Credit

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Warden.Home]
  [Respond] [Backdrop] [DawnStock] [Shed]

def roof (p : Input) : Cloth ℝ :=
  letI := p.world; Shed.g

/-- Convergence and optical tests issued at a step.
Metrics read from the input state (venue instead at zero)
and output state. -/
structure Record (p : Input) (old new : Bus) : Prop where
  period : periodic p.venue (2 * Real.pi)
  note : Note p.mark p.hall (page p old) (page p.next new)
  energy : energy p.mark p.hall (page p old)
  match_main : p.lane = .main → Match p.mark p.hall (page p old) (p.baseMist old) (roof p)

def credit : NoteTest := fun p _ old _ new => Record p old new

stage_note credit

end Credit

/-! ## Reading records -/

section Lanes

variable [Request] [Design] [Forecast] [Block] [Play]

structure Course [UIdx] (l : Lane) (h : Hall ℝ) (v : Cloth ℝ) (f : ℕ → Cloth ℝ) (g : Cloth ℝ) :
    Prop where
  run : Run l h v f
  path_eq : g = endState f
  period : periodic v (2 * Real.pi)
  energy : ∀ i, energy (year l i) h (f i)

namespace Course

variable [Forecast.Ready] [UIdx] {l : Lane} {h : Hall ℝ} {v : Cloth ℝ} {f : ℕ → Cloth ℝ}
  {g : Cloth ℝ} (c : Course l h v f g)
include c

theorem state : State h v g := c.path_eq ▸ c.run.state

theorem power (guard : Guard h) : Power h g := by
  rw [c.path_eq]
  exact c.run.power (by positivity) c.period guard c.energy

end Course

variable [Aperture] [Vista] [Warden.Home] [Script]

def diskHall [DiskEnv] (j : DiskID) : Hy (Hall ℝ) :=
  (Play.disk j 0).hall

/-- Putting both runs together. -/
class Still [MainEnv] [MainLog] [DiskEnv] [DiskLog] [River] [Lakes] : Prop where
  main : Ev (Course .main mainHall dawnVenue path River.g)
  disk (j : DiskID) : Ev (Course (.disk j) (diskHall j) (Vista.venue (.disk j))
    (pathDisk j) (Lakes.g j))

variable [Respond] [Backdrop] [DawnStock] [Shed] [credit.Read]

private theorem track [UIdx] {l : Lane} {env : Bus} {log : Log}
    (good : ∀ i : ℤ, 0 ≤ i → log.Entry (Play.input l env i)) (i : ℕ) :
    Record (Play.input l env i) (log.state i) (log.state (i+1)) :=
  credit.Read.get _ _ _ _ _ (good i (Int.natCast_nonneg i)).note

private theorem course [UIdx] {l : Lane} {env : Bus} {log : Log}
    (good : ∀ i : ℤ, 0 ≤ i → log.Entry (Play.input l env i))
    (h : Space (Play.input l env 0).hall (Vista.venue l)) :
    Course l (Play.input l env 0).hall (Vista.venue l)
      (trace l env log) (endState (trace l env log)) where
  run := {
    space := h
    lane := rfl
    scale := rfl
    start := by rw [trace, page, ite_eq_left (by rfl)]; rfl
    note i := by
      unfold trace
      rw [Nat.cast_add, Nat.cast_one]
      exact (track good i).note }
  path_eq := rfl
  period := (track good 0).period
  energy i := (track good i).energy

variable [MainEnv] [MainLog]

attribute [local instance] makeRiver makeLakes

theorem both [DiskEnv] [DiskLog] (h : Ev (Space mainHall dawnVenue))
    (hd : ∀ j, Ev (Space (diskHall j) (Vista.venue (.disk j)))) :
    Still where
  main := by
    filter_upwards [MainLog.sound, h] with _ good h
    exact course good h
  disk j := by
    filter_upwards [DiskLog.sound j, hd j] with _ good h
    exact course good h

theorem mainFlow [Forecast.Ready] [Wink] (h : Ev (Space mainHall dawnVenue))
    (src : Ev (∀ x ∈ rawShell 0.36,
      Seed.Chamber.Vacuum (-3 * m ^ 2) (finalMetric Wink.S) x ↔ Wink.S x = 0)) :
    Flow where
  state := by
    filter_upwards [MainLog.sound, h] with _ good h
    exact (course good h).state
  stitch := by
    filter_upwards [MainLog.sound, h, Wink.afterRun] with _ good h wink
    apply (course good h).run.stitch (b := fun i => logBase i)
    · exact fun i => (track good i).match_main rfl
    · intro x hx
      refine wink.base _ (show |Ax.srad x - 3| ≤ 0.36 from abs_le.mpr ?_)
      have lo : 2.7398 < Ax.srad x := hx.1
      have hi : Ax.srad x < 3.2602 := hx.2
      constructor <;> linarith only [lo, hi]
  source := src

end Lanes

/-! ## Source and equation -/

open EE.Spot

private theorem bare_law [Respond] {h a Λ : ℝ} {S : FieldM} {H : FieldV}
    (ok : RawOK h) (safe : Safe h a Λ S H)
    (div : divDen (cr h a Λ S H) S = 0)
    (x : V 4) (hx : x ∈ rawShell 0.36) :
    let g := cr h a Λ S H
    IsMetricAt g x ∧ (Coord.ricci g x = Λ • g x ↔ S x = 0) := by
  intro g
  have hd : Y 0.01 h 0 (divDen g S) := by
    rw [div]
    exact ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩
  have hood : ∀ᶠ y in 𝓝 x, y ∈ belt := by
    change |Ax.srad x - 3| ≤ 0.36 at hx
    exact Ax.continuous_srad.continuousAt.eventually
      (Icc_mem_nhds (by linarith only [(abs_le.mp hx).1]) (by linarith only [(abs_le.mp hx).2]))
  have hg := (ok.sol safe).metric x hood.self_of_nhds
  let w := DeT.w g (Kerr.bl a) - H
  have he : w =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hood] with y hy
    have b := (ok.gauge safe hd).bound y hy
    rw [mul_zero] at b
    exact norm_le_zero_iff.mp b
  have dv : dv w x = 0 :=
    (dv_congr (Cal.niceV.const _) he.symm).symm.trans (dv_const ..)
  have hs : DeT.symD g w x = 0 := by
    ext
    simp [DeT.symD, nablaCov, EE.nablaCov, he.eq_of_nhds, dv]
  have gauge : DeT.gaugeDen (vol g) g w x = 0 := by
    rw [DeT.gaugeDen, hs, EE.rev_zero, EE.raise_zero, smul_zero]
  have sol := (ok.sol safe).solves hood.self_of_nhds
  rw [DeT.redDen, gauge, sub_zero] at sol
  refine ⟨hg, ?_⟩
  rw [← sol, ← ricci_real hg.nice hg.det_ne]
  exact ((hg.isMetric.density_zero_iff Λ (isUnit_iff_ne_zero.mpr hg.vol_ne) _ _).trans
    (hg.isMetric.einstein_zero_iff (by decide) Λ _ _)).symm

/-! ## Safety by comparison with venue -/

open Ax Set

theorem kerr_safety [Kerr.BLTheory] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Icc (0 : ℝ) 0.9, ∀ x, srad x ∈ Icc 2.5 4 →
      ∀ b : Mat 4 4, b.IsSymm → ‖b - Kerr.bl a x‖ ≤ δ → Sliced b := by
  let k := {x : V 3 | rad x ∈ Icc 2.5 4}
  have hc : IsCompact k := (isCompact_rad_le 4).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) (fun _ hx => hx.2)
  let s := Icc (0 : ℝ) 0.9 ×ˢ (tx 0 '' k)
  have htx : Continuous (tx 0 : V 3 → V 4) := by
    apply continuous_pi
    intro i
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact continuous_apply _
  have hs : IsCompact s := isCompact_Icc.prod (hc.image htx)
  have belt (z) (hz : z ∈ s) : |z.1| < 1 ∧ Kerr.rplus z.1 < srad z.2 := by
    rcases z with ⟨a,x⟩
    obtain ⟨ha,y,hy,rfl⟩ := hz
    constructor
    · rw [abs_of_nonneg ha.1]
      exact ha.2.trans_lt (by norm_num)
    · change Kerr.rplus a < rad (sp (tx 0 y))
      rw [sp_tx]
      exact (Kerr.rplus_le _).trans_lt ((show (2:ℝ) < 2.5 by norm_num).trans_le hy.1)
  have him : IsCompact (Function.uncurry Kerr.bl '' s) :=
    hs.image_of_continuousOn fun z hz =>
      (Kerr.contDiffAt_bl (belt z hz).1 (belt z hz).2).continuousAt.continuousWithinAt
  obtain ⟨δ,hδ,h⟩ := him.exists_cthickening_subset_open isOpen_sliced (by
    rintro _ ⟨z,hz,rfl⟩
    exact fun _ => Kerr.sliced_bl (belt z hz).1 (belt z hz).2)
  refine ⟨δ,hδ,fun a ha x hx b hb hclose => ?_⟩
  have he : Kerr.bl a (tx 0 (sp x)) = Kerr.bl a x := by
    simpa only [shiftT, add_neg_cancel] using (Kerr.toric_bl a x).time (-(x 0))
  rw [← dist_eq_norm] at hclose
  exact h (Metric.mem_cthickening_of_dist_le _ _ _ _
    ⟨(a, tx 0 (sp x)), ⟨ha, _, hx, rfl⟩, he⟩ hclose) hb

variable [Request] [Design] [Block]

theorem tiny {c : ℝ} (hc : 0 < c) : Ev (d ≤ c) := by
  filter_upwards [little_one_iff.mpr d_small hc] with _ h
  rwa [abs_of_pos d_pos, abs_one, mul_one] at h

/-- A real matrix neighborhood within which we retain slicing. -/
def Stable [UIdx] (v : Cloth ℝ) : Prop :=
  ∀ x ∈ rawShell 0.36, ∀ b : Mat 4 4, b.IsSymm → ‖b - v x‖ ≤ d → Sliced b

theorem stable [Kerr.BLTheory] (v : Hy (Cloth ℝ))
    (close : Ev (∀ x ∈ rawShell 0.36, ‖v x - Kerr.bl holeSpin x‖ ≤ d)) :
    Ev (Stable v) := by
  obtain ⟨δ,hδ,h⟩ := kerr_safety
  filter_upwards [close, tiny (half_pos hδ)] with _ close hsmall
  intro x hx b hb hclose
  refine h _ ⟨holeSpin_pos.le, ?_⟩ x ?_ b hb ?_
  · rw [holeSpin, div_le_iff₀ zero_lt_two]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) photonWidth_lt_one.le).trans
      (Real.sqrt_le_iff.mpr (by norm_num))
  · obtain ⟨lo, hi⟩ := abs_le.mp (show |srad x - 3| ≤ 0.36 from hx)
    constructor <;> linarith only [lo, hi]
  · rw [← sub_add_sub_cancel b (v x)]
    exact (norm_add_le _ _).trans
      ((add_le_add hclose (close x hx)).trans (by linarith only [hsmall]))

theorem bound [UIdx] {k : ℕ} (hk : 0 < k) : d ^ k ≤ d :=
  (pow_le_pow_of_le_one d_pos.le d_lt_one.le hk).trans_eq (pow_one _)

theorem Stable.shell [UIdx] {v} (h : Stable v) (l : Lane) (x : V 4) (hx : x ∈ shell)
    (b : Mat 4 4) (hb : b.IsSymm) (hclose : ‖b - v x‖ ≤ d ^ aim l) :
    Sliced b := by
  have lo : 2.7398 < srad x := hx.1
  have hi : srad x < 3.2602 := hx.2
  have hp : 0 < aim l := by cases l <;> exact s_pos (by decide)
  apply h _ _ _ hb (hclose.trans (bound hp))
  change |srad x - 3| ≤ 0.36
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

variable [Respond] [Ell.RawTheory]

theorem raw_ok : Ev (RawOK h) := by
  obtain ⟨c,hc,hraw⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp RawTheory.eventually_ok
  filter_upwards [tiny hc] with _ hsmall
  exact hraw ⟨h_pos,h_lt_d.le.trans hsmall⟩

variable [Forecast] [Backdrop] [Vista] [Script] [Play] [MainEnv] [MainLog] [DawnStock]
  [Aperture] [Wink]

theorem source_law (hs : Ev (Stable dawnVenue)) :
    Ev (∀ x ∈ rawShell 0.36,
      Seed.Chamber.Vacuum (-3 * m ^ 2) (finalMetric Wink.S) x ↔ Wink.S x = 0) := by
  filter_upwards [raw_ok, hs, Wink.afterRun] with _ ok safe ha x hx
  obtain ⟨hg, iff⟩ := bare_law ok ha.safe ha.div x hx
  refine ⟨fun hv => iff.mp hv.ricci, fun he => ⟨hg.real.contDiffAt, ?_, iff.mpr he⟩⟩
  apply Sliced.toLorentz
  apply safe _ hx _ hg.isSymm
  have ht := (ha.drift 0 (Nat.zero_le _) x hx).trans (bound (s_pos (by decide)))
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
    Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at ht
  exact ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
