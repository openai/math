module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowSettingsCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeCompiler

-- internal

/-!
# Convergence of frozen data and channels

Assuming convergence of block settings and metrics at fixed channels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

-- begin internal

noncomputable section

namespace Ports

open Wave Wave.Recipe Filter Topology
open scoped Accelerate FastAdditive

variable {D : Set (X 4)} {k : ℕ∞} {n : ℕ}
  {s : ℋ Settings} {g : ℋ TenF}
  {s₀ : Settings} {g₀ : TenF} {x₀ : X 4}

/-! ## Sample formulas

At fixed channels, the frozen data and the sensor/actuator pairs can be recovered by
smooth computations on the local samples and readings (even when base settings vary).
-/

abbrev Sample := (X 4 × Data ℝ) × Jet1
abbrev Pack (n : ℕ) := Sample × Reads n

def sample (s : Settings) (g : TenF) (x : X 4) : Sample :=
  ((x, s.base.data x), jet g (pd 0 g) x)

def input (n) (s : Settings) (g : TenF) (x : X 4) : Pack n :=
  (sample s g x, (s.recipe n).read g)

def pullData (s : Settings) (p : Pack n) : Data ℝ :=
  merge p.1.1.2 (gain s p.1.1.1 p.2)

def pullSensor (s : Settings) (j : Fin n) (p : Sample) : Jet1 :=
  row (fderiv ℝ (fun b => scan s n p.1.1 p.1.2 b j) p.2)

def pullAct (s : Settings) (j : Fin n) (p : Pack n) : Ten ℝ :=
  column (fderiv ℝ (fun r => qsym.low (pullData s (p.1, r), p.1.2)) p.2) j

theorem scanSample (p : Sample) {d} (hc : s₀.Channels (k+1) D d)
    (ht : Temporal (unpack (p.2 none))) (j : Fin n) :
    CAt k (fun q => scan s₀ n q.1.1 q.1.2 q.2 j) p :=
  have t := refl_cAt k p
  CAt.pi_iff.mp (scan_cAt n hc t.fst.fst t.fst.snd t.snd ht) j

theorem pullData_cAt (p : Pack n) {d} (hc : s₀.Channels (k+1) D d) :
    CAt k (pullData s₀) p :=
  have t := refl_cAt k p
  merge_cAt t.fst.fst.snd
    (CAt.thenPost (t.fst.fst.fst.prodMk t.snd) (gain_cAt hc _ _))

theorem pullSensor_cAt (p : Sample) {d} (hc : s₀.Channels (k+1+1) D d)
    (ht : Temporal (unpack (p.2 none))) (j : Fin n) : CAt k (pullSensor s₀ j) p :=
  row_cAt ((scanSample p hc ht j).fderiv_snd le_rfl)

theorem pullAct_cAt (p : Pack n) {d} (hc : s₀.Channels (k+1+1) D d)
    (ht : Temporal (unpack (p.1.2 none))) (j) : CAt k (pullAct s₀ j) p := by
  have a := CAt.thenPost ((pullData_cAt p hc).prodMk (refl_cAt (k+1) p).fst.snd)
    (((qsym_reg ht _).low _ rfl).lower le_top)
  exact column_cAt (a.fderiv_snd le_rfl) j

section

variable {T : Settings} {u : TenF}

theorem pull_sensor (he : SameChannels T s₀) (j : Fin n) (u : TenF) (y) :
    ((T.recipe n).lf u j).sensor y = pullSensor s₀ j (sample T u y) := by
  simp only [lf, sensor, scan_eq he, pullSensor, sample]

theorem pull_act (h : BlockOK (k+1) D T u) (he : SameChannels T s₀)
    (j : Fin n) (hx : x₀ ∈ D) :
    ((T.recipe n).lf u j).act =ᶠ[𝓝 x₀] (fun y => pullAct s₀ j (input n T u y)) := by
  obtain ⟨_, _, hc⟩ := h.channels
  filter_upwards [data_merge_eventually hc h.base hx n] with y hy
  simp only [lf, low, hy, gain_eq he, pullAct, pullData, input, sample]

end

/-! ## Convergence by composition

First prove convergence of the samples and thus the readings, then apply the sample
formulas. Use a fixed number of reading slots even when the actual count is only
*eventually* fixed.
-/

theorem cv_base (hs : SettingsCv (k+1) D s s₀) :
    JetsCv k D s.base.data s₀.base.data := by
  intro x hx x₀ hx₀ hxv
  have ell := hs.ell x hx x₀ hx₀ hxv
  refine Frozen.data_cvJet ?_ ?_ ((hs.f x hx x₀ hx₀ hxv).lower le_self_add)
  · refine CvJet.pi ?_
    rintro (_ | _ | _ | _)
    · exact ell.pd _ le_rfl
    · exact ((hs.conn x hx x₀ hx₀ hxv).apply _).apply _
    · exact (hs.T x hx x₀ hx₀ hxv).apply _
    · exact (hs.b x hx x₀ hx₀ hxv).apply _
  · have he := ell.lower (le_self_add.trans le_self_add : k ≤ k+1+1)
    let v (a : ℝ) := Real.exp (2 * a)
    have hv : CAt k v (s₀.ell x₀) :=
      (contDiffAt_const.mul contDiffAt_id).exp
    exact (CvJet.const hs.Lambda).mul (he.smooth hv)

theorem cv_sample (hs : SettingsCv (k+1) D s s₀) (hg : JetsCv (k+1) D g g₀) :
    JetsCv k D (sample s g) (sample s₀ g₀) :=
  fun y hy z hz c =>
    ((CvJet.id c).prodMk (cv_base hs y hy z hz c)).prodMk (cv_jet (hg y hy z hz c))

theorem cv_read (h₀ : BlockOK (k+1) D s₀ g₀)
    (hs : SettingsCv (k+1) D s s₀) (hg : JetsCv (k+1) D g g₀) (n : ℕ) :
    Cv ((s.recipe n).read g) ((s₀.recipe n).read g₀) := by
  obtain ⟨_, _, hc⟩ := h₀.channels
  refine tendsto_pi_nhds.mpr fun j => ?_
  have hj := portGood hc j
  have sub := hj.sub.trans interior_subset
  refine cv_integral_of_cvJet (k := k) hj.compact ?_ ?_
    (fun _ hy => sensor_zero (fun hm => hy (supp_sub _ _ hm)) _)
  · intro y hy a ha hv
    have hy' : Ev (y ∈ D) := hy.mono fun h => sub h
    have z := cv_sample hs hg y hy' a (sub ha) hv
    refine (z.smooth (scanSample _ hc (h₀.temporal a (sub ha)) j)).congr ?_ .rfl
    evt [hs.same] with he
    refine Eventually.of_forall fun y => ?_
    simp only [sensor, scan_eq he, Function.comp_apply, sample]
  · evt [hs.same] with he
    intro y hy
    refine sensor_zero (fun hm => hy ?_) _
    rw [← port_eq he]
    exact supp_sub _ _ hm

theorem cv_input (h₀ : BlockOK (k+1) D s₀ g₀)
    (hs : SettingsCv (k+1) D s s₀) (hg : JetsCv (k+1) D g g₀) (n) :
    JetsCv k D (input n s g) (input n s₀ g₀) := by
  intro y hy z hz c
  exact (cv_sample hs hg y hy z hz c).prodMk (CvJet.const (cv_read h₀ hs hg n))

private theorem cv_map {A B : Type} {R : (ℋ B) → B → Prop} (f : ℋ (A → B)) (f₀ : A → B)
    (h : ∀ a : A, R (f a) (f₀ a)) (l : List A) :
    CvList R (l.map f) (l.map f₀) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact CvList.cons (h a) ih

theorem cv_lf (h₀ : BlockOK (k+1+1) D s₀ g₀)
    (hs : SettingsCv (k+1) D s s₀) (hg : JetsCv (k+1) D g g₀)
    (h : Ev (BlockOK (k+1+1) D s g)) (j : Fin n) :
    JetsCv k D ((s.recipe n).lf g j).sensor ((s₀.recipe n).lf g₀ j).sensor ∧
    JetsCv k D ((s.recipe n).lf g j).act ((s₀.recipe n).lf g₀ j).act := by
  obtain ⟨_, _, hc⟩ := h₀.channels
  have he : SameChannels s₀ s₀ := ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · intro y hy z hz c
    refine ((cv_sample hs hg y hy z hz c).smooth
      (pullSensor_cAt _ hc (h₀.temporal z hz) j)).congr ?_
        (Eventually.of_forall (pull_sensor he j g₀))
    evt [hs.same] with hm
    exact Eventually.of_forall (pull_sensor hm j g)
  · intro y hy z hz c
    refine ((cv_input (lower h₀ le_self_add) hs hg n y hy z hz c).smooth
      (pullAct_cAt _ hc (h₀.temporal z hz) j)).congr ?_ (pull_act h₀ he j hz)
    evt [h, hs.same, hy] with hh hm hy
    exact pull_act hh hm j hy

end Ports
end

-- end internal

public section
noncomputable section

open Wave

variable {k l : ℕ∞} {D : Set (X 4)} {s₀ : Settings} {g₀ : TenF}
    {s : ℋ Settings} {g : ℋ TenF}

open Ports

theorem SettingsCv.lower (h : SettingsCv k D s s₀) (hl : l ≤ k) : SettingsCv l D s s₀ := /-impl-/
  ⟨h.same, h.Lambda,
    fun y a z b c => (h.ell y a z b c).lower (by gcongr),
    fun y a z b c => (h.conn y a z b c).lower hl,
    fun y a z b c => (h.T y a z b c).lower hl,
    fun y a z b c => (h.b y a z b c).lower hl,
    fun y a z b c => (h.f y a z b c).lower hl⟩

/-- Convergence of frozen data, one order down from settings and metric convergence. -/
theorem BlockOK.cv_frozen (h₀ : BlockOK (k+1) D s₀ g₀)
    (hs : SettingsCv (k+1) D s s₀) (hg : JetsCv (k+1) D g g₀)
    (h : Ev (BlockOK (k+1) D s g)) :
    JetsCv k D (s.law.freeze g).data (s₀.law.freeze g₀).data := /-impl-/ by
  obtain ⟨_, _, hc⟩ := h₀.channels
  intro y hy z hz c
  refine ((cv_input h₀ hs hg s₀.portCount y hy z hz c).smooth (pullData_cAt _ hc)).congr
    ?_ (freeze_data ⟨rfl, rfl, rfl, rfl⟩ h₀ hz)
  evt [h, hs.same, hy] with hh hm hy
  exact freeze_data hm hh hy

/-- Convergence of the compiled sensor-actuator pairs. -/
theorem BlockOK.cv_channels (h₀ : BlockOK (k+1+1) D s₀ g₀)
    (hs : SettingsCv (k+1) D s s₀) (hg : JetsCv (k+1) D g g₀)
    (h : Ev (BlockOK (k+1+1) D s g)) :
    CvList (fun (f : ℋ (LF IdS)) (f₀ : LF IdS) =>
      JetsCv k D f.sensor f₀.sensor ∧ JetsCv k D f.act f₀.act)
      (s.eBlock g).channels (s₀.eBlock g₀).channels := /-impl-/ by
  refine CvList.congr (cv_map ((s.recipe s₀.portCount).lf g)
    ((s₀.recipe s₀.portCount).lf g₀) (cv_lf h₀ hs hg h) Finset.univ.toList) ?_
  evt [hs.same] with hm
  rw [← portCount_eq hm]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
