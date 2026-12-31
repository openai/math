module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Tone
public import OAI.NumberTheory.Langlands.Cyc.Family.Regular
public import OAI.NumberTheory.Langlands.Digit.Moves
public import OAI.NumberTheory.Langlands.Digit.ShellAPI

import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.Study.StudyWittModule
import OAI.NumberTheory.Langlands.Digit.MovesGenerators
import OAI.NumberTheory.Langlands.Fr.Bridge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Sustain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Cable
import OAI.NumberTheory.Langlands.Study.StudyWittOps

/-! # Analytic digit motion of triangular packets -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open Cyc Digit Fr LatticeModifications.Period EN Lab ArithmeticIntersections.Meters Matrix BLine

variable {p : Nat.Primes} {m : ℕ}

local notation "A" => AinfC p
local notation "R" => FrameC p

namespace Tone

open LatticeModifications

open Classical

private def panel (r : Tone p m) (u : ℝ) : K p → Matrix Ix Ix A :=
  if u ∈ r.β.seg then fun z => !![1,0; coeff r.n z, modulus r.I z] else fun _ => 1

variable (r : Tone p m)

private lemma panel_eq {z : K p} (h : Good z) (u : ℝ) :
    (r.frame z u).val = (r.panel u z).map (algebraMap A R) := by
  unfold panel frame Band.packet Band.paint
  split
  · rw [tri_val ok_one (ok_modulus _ h.disk), mul_one]
  · exact (map_one (RingHom.mapMatrix (algebraMap A R))).symm

variable {S : Study (K p)} {U : Set (BLine (K p))} {f : K p → K p}

private lemma panel_reg (hf : Family S U f) (u : ℝ) (i j : Ix) :
    S.WRegOn U (fun z => r.panel u (f z) i j) := by
  unfold panel
  split
  · fin_cases i <;> fin_cases j
    · exact Study.wRegOn_const 1
    · exact Study.wRegOn_const 0
    · exact (hf.step _).reg_E
    · change S.WRegOn U (fun z => modulus _ _)
      unfold modulus
      exact Study.wRegOn_prod (fun k _ => (hf.step k).reg_geom)
  · exact Study.wRegOn_const _

theorem moves [Fr.API p] [ShellAPI] (hu : IsOpen U)
    (hf : Family S U f) (hg : ∀ z, pt z ∈ U → Good (f z))
    (b : GL Ix ℚ_[p.val]) [PPower p (Period.Rel 1 b)]
    {T : ℝ} (ht : 0 ≤ T)
    (hb : ∀ z, pt z ∈ U → Bounds 1 b (r.frame (f z)) T) :
    MovesOn S U (fun z => path 1 b (r.frame (f z)) T) where
  presented := by
    have st : StepOn r.panel (slit p) :=
      (StepOn.mem_Ioc ..).piecewise (.const _) (.const _)
    refine ⟨_, _, .columns _ (st.map fun c z j => present 1 b ((c (f z)).col j)) ?_ ht ?_⟩
    · intro u _ j
      apply Study.MRegOn.map
      exact Study.mRegOn_pi (fun i => (r.panel_reg hf u i j).mRegOn)
    intro z hz u _
    rw [path, raw_lift _ _ (by positivity) (r.panel u (f z)),
      range_mulVecLin, sup_comm, Submodule.map_span, ← Set.range_comp]
    · rfl
    · intro i j
      rw [map_one, inv_one, one_mul, panel_eq r (hg z hz), Matrix.map_apply, sub_self]
      exact zero_mem _
  harm := by
    apply (harmOn_const (T*r.speed)).congr
    intro x hx
    filter_upwards [(tendsto_pt_cn x).eventually (hu.mem_nhds hx)] with z hz
    exact ((path_ray (hb z hz)).cost ⟨ht,le_rfl⟩ |>.trans
      (congrArg (T * ·) (r.rate_eq (hg z hz)))).symm


variable {G : Geo finiteKit} {w : ℝ} {M : PhysicalModel p G}

/-- On bounded annuli, realize through analytic digit motion
even after arbitrary rotation, at a fixed positive duration. -/
theorem audition [Fr.API p] [ShellAPI] [Observation]
    (k : Player M w) (hu : IsOpen U) (hsub : U ⊆ S.region)
    (reg : S.RegOn U id) {c : ℝ} (hc : 0 < c)
    (h : ∀ z, pt z ∈ U → Good z ∧ c ≤ v z)
    (a : ℤ_[p.val]ˣ) {T : ℝ} (ht : 0 < T) :
    ∃ (D : ALab finiteKit) (_ : PPower p D)
      (u : K p → DShell p D) (tap : leaf p m → D),
      MovesOn S U u ∧ ∀ z, pt z ∈ U →
        Pulse.Heard D tap T (M.read D (u z)) (r.Z M (Cyc.pow a z) T) := by
  let s := T / c
  have hs : 0 < s := div_pos ht hc
  have le z (hz : pt z ∈ U) : T ≤ s * v z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h z hz).2 hs.le)
    rw [div_mul_cancel₀ _ hc.ne']
  obtain ⟨n,pow⟩ := r.rotate k hs a
  let g : K p → K p := fun z => (1+z)^n - 1
  have hg z (hz : pt z ∈ U) : Good (g z) := (pow z (h z hz).1).1
  have hf : Family S U g := .of_open hsub hu
    ((((Study.regOn_const 1).add reg).pow n).sub (Study.regOn_const _))
    (fun z hz => (hg z hz).disk)
  obtain ⟨l,hl⟩ := clear_uniform p r.I hs
  let b := mesh p l
  let P := pick M m
  have bound z (hz : pt z ∈ U) : Bounds 1 b (r.frame (g z)) T := by
    have e : v (g z) = v z := (pow z (h z hz).1).2.1
    exact (hl l le_rfl (hg z hz) (e.symm ▸ le z hz)).packet _ _ (hg z hz).disk
  have : PPower p (Period.Rel 1 b) := meshPPower p l
  refine ⟨P.D b, meshPPower p l, _, P.view b, r.moves hu hf hg b ht.le bound, fun z hz => ?_⟩
  rw [← (pow z (h z hz).1).2.2 _ ht.le (le z hz)]
  exact (laws k m).heard (r.receives k (hg z hz)) ht.le (bound z hz) le_rfl

end Tone
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
