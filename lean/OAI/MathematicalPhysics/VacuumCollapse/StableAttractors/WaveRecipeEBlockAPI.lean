module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowSettingsCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
import Mathlib.Analysis.Calculus.Deriv.Add -- internal
import Mathlib.Analysis.Calculus.Deriv.Mul -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.BlockOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeCompiler -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveRecipeEBlockCv

-- internal

/-!
# Metric linearization as an E2 block

See EBlock for definitions, Compiler for the compilation proof. Under BlockOK assumptions,
the compiled `Settings.eBlock` has:

* regularity, channel support and delay (`e_valid`);
* residual exactly the original law's `linF` (`e_resid`), computing
  the line derivative (`linF_deriv`);
* continuity under convergence of settings and metric (`e_cv`);
* good seams, in the periodic case.

Public API at end of file. Here we focus on identifying linearizations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal

noncomputable section
open Extensions
open scoped Accelerate FastAdditive

section
namespace Wave.Recipe
open Set _root_.Function _root_.Filter Topology

variable {ι χ : Type} [Fintype ι] [Fintype χ] {R : Recipe ι χ}
    {k : ℕ∞} {x : X 4} {K : Set (X 4 × (ι → ℝ))}
    {g : X 4 → ι → ℝ} {D : Set (X 4)}

/-! ## Linearization of a recipe along lines

The readings pick up the linearized sensors. Following that increment through the
acceleration gives the linear feedback term; the rest is variation with the readings
frozen, yielding the linearized local wave part.
-/

variable {f : X 4 → ι → ℝ}

theorem pdsLine (w) (hg : CAt k g x) (hf : CAt k f x) (hw : w.length ≤ k) (t : ℝ) :
    pds w (g + t • f) x = pds w g x + t • pds w f x := by
  let m := t • ContinuousLinearMap.id ℝ (ι → ℝ)
  have eq := pds_add w (hg.lower hw) ((hf.lower hw).clm m)
  rw [pds_clm m w (hf.lower hw)] at eq
  exact eq

theorem jetLine (hg : CAt 2 g x) (hf : CAt 2 f x) (t : ℝ) :
    jet (g + t • f) (pd 0 (g + t • f)) x = jet g (pd 0 g) x + t • jet f (pd 0 f) x := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    simp only [Pi.add_apply, Pi.smul_apply, jet_some]
    exact pdsLine [i] hg hf one_le_two t

theorem slotsLine (hg : CAt 2 g x) (hf : CAt 2 f x) (t : ℝ) :
    slots (g + t • f) (pd 0 (g + t • f)) x = slots g (pd 0 g) x + t • slots f (pd 0 f) x := by
  funext s
  rcases s with ⟨a | ⟨i, j⟩, b⟩
  · exact congrFun (congrFun (jetLine hg hf t) a) b
  · cases j using Fin.cases with
    | zero => exact congrFun (pdsLine [i.succ, 0] hg hf le_rfl t) b
    | succ j => exact congrFun (pdsLine [i.succ, j.succ] hg hf le_rfl t) b

open MeasureTheory in
theorem integral_line {S : Set (X 4)} {a : ℝ → X 4 → ℝ} {b : X 4 → ℝ}
    (hc : IsCompact S) (hs : ∀ t y, y ∉ S → a t y = 0 ∧ b y = 0)
    (ha : ∀ y ∈ S, CAt 1 (uncurry a) (0, y) ∧ HasDerivAt (fun t => a t y) (b y) 0) :
    HasDerivAt (fun t => ∫ y, a t y) (∫ y, b y) 0 := by
  have hd (y) : HasDerivAt (fun t => a t y) (b y) 0 := by
    by_cases h : y ∈ S
    · exact (ha y h).2
    · simp only [fun t => (hs t y h).1, (hs 0 y h).2]
      exact hasDerivAt_const ..
  have z : IntJet 1 volume a 0 := intJet_compact_support hc (fun y h => (ha y h).1)
    (Eventually.of_forall fun t y h => by_contra fun hy => h (hs t y hy).1)
  have eq := z.pds [()] le_rfl
  simp only [pds_cons, pds_nil, pd_real, fun y => (hd y).deriv] at eq
  rw [← eq]
  exact z.1.diff1.hasDerivAt

theorem affineJoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X 4 → E} (hg : CAt k g x) (hf : CAt k f x) :
    CAt k (fun z => (g + z.1 • f) z.2) ((0 : ℝ), x) :=
  have t := refl_cAt k ((0 : ℝ), x)
  (CAt.thenPost t.snd hg).add (t.fst.smul (CAt.thenPost t.snd hf))

theorem jetLine_cAt (hg : CAt 2 g x) (hf : CAt 2 f x) :
    CAt 1 (fun z => jet (g + z.1 • f) (pd 0 (g + z.1 • f)) z.2) ((0 : ℝ), x) := by
  refine (affineJoint (jet_cAt hg) (jet_cAt hf)).congr ?_
  exact ((continuousAt_snd (p := ((0 : ℝ), x))).eventually (hg.ev_nat.and hf.ev_nat)).mono
    fun z hz => jetLine hz.1 hz.2 _

theorem Reg.read_line (hr : R.Reg 1 K) (hs : R.Placed D)
    (hg : COn 2 g D) (hf : COn 2 f D) (hk : ∀ x ∈ D, (x, g x) ∈ K) :
    HasDerivAt (fun t : ℝ => R.read (g + t • f)) (fun j => (R.lf g j).read f (pd 0 f)) 0 := by
  refine hasDerivAt_pi.mpr fun j => ?_
  refine integral_line (hs.compact j) ?_ ?_
  · intro t x hx
    refine ⟨sensor_zero hx _, ?_⟩
    simp [lf_sensor_zero g hx]
  intro x hx
  have h := interior_subset (hs.sub j hx)
  constructor
  · refine CAt.pi_iff.mp (CAt.thenPost
      ((refl_cAt 1 ((0 : ℝ), x)).snd.prodMk (jetLine_cAt (hg x h) (hf x h)))
      (hr.sensor _ ?_)) j
    simp only [zero_smul, add_zero]
    exact hk x h
  · have ht := CAt.pi_iff.mp (hr.sensor (x, jet g (pd 0 g) x) (hk x h)) j
    simp only [jetLine (hg x h) (hf x h), lf, row_dot]
    exact ht.right.diff1.along_line _

/-- Cost of varying the second argument from its initial value. -/
private theorem varDeriv {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : E × F → G} {x : ℝ → E} {y : ℝ → F} {p dx : E} {q dy : F}
    (hm : DifferentiableAt ℝ m (p, q))
    (hx : HasDerivAt x dx 0) (hy : HasDerivAt y dy 0) (xp : x 0 = p) (yq : y 0 = q) :
    HasDerivAt (fun t => m (x t, y t) - m (x t, q))
      (fderiv ℝ (fun z => m (p, z)) q dy) 0 := by
  subst p q
  have h := (hm.along_path (hx.prodMk hy) rfl).sub
    (hm.along_path (hx.prodMk (hasDerivAt_const 0 (y 0))) rfl)
  rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero] at h
  rw [fderiv_right hm]
  exact h

theorem force (R : Recipe ι χ) (g : X 4 → ι → ℝ) (u v) :
    (R.block g).force u v x =
    fderiv ℝ (fun r => R.low ((x, jet g (pd 0 g) x), r)) (R.read g)
      (fun j => (R.lf g j).read u v) :=
  force_columns _ _ _ rfl (fun _ => rfl) u v

/-- Linearization through the recipe. -/
theorem Reg.resid_line (hr : R.Reg 1 K) (hs : R.Placed D)
    (hg : COn 2 g D) (hf : COn 2 f D) (hk : ∀ x ∈ D, (x, g x) ∈ K) (hx : x ∈ D) :
    HasDerivAt (fun t : ℝ => R.resid (g + t • f) x) ((R.block g).resid f x) 0 := by
  let Q := R.freeze (R.read g)
  have hkx : Q.Reg 1 x (Slot.lower (slots g (pd 0 g) x) none) :=
    hr.freeze (hk x hx) _
  -- variation with fixed readings
  have ha := hkx.rhs_right.diff1.along_line (slots f (pd 0 f) x)
  simp only [← slotsLine (hg x hx) (hf x hx), QSym.rhs_slots, hkx.fderiv_rhs,
    Coeff.rhs_slots] at ha
  -- variation in readings
  have hb := varDeriv (hr.low ((x, jet g (pd 0 g) x), R.read g) (hk x hx)).diff1
    ((hasDerivAt_const _ x).prodMk
      (hasDerivAt_affine (jet g (pd 0 g) x) (jet f (pd 0 f) x) 0))
    (hr.read_line hs hg hf hk) (by simp) (by simp)
  simp only [← force, ← jetLine (hg x hx) (hf x hx)] at hb
  -- assemble
  have hc := hasDerivAt_affine (pds [0, 0] g x) (pds [0, 0] f x) 0
  refine (hc.sub (ha.add hb)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply, Pi.add_apply, resid, pdsLine [0, 0] (hg x hx) (hf x hx) le_rfl,
    acc, QSym.acc, QSym.vel, Q, Recipe.freeze]
  rw [add_assoc, add_sub_cancel]

end Wave.Recipe
end

/-!
## Variation of the Einstein law

The formal first variation of the Law is a derivative along lines. First vary
the inputs up to pre, then through constraint, through constraint feedback, and
finally get lawDeriv. Thus linearization agrees with that of the compiled recipe.
-/

namespace ER.Ports

open Wave Wave.Recipe _root_.Filter Topology

variable {D : Set (X 4)} {x : X 4} {s : Settings} {g f : TenF}

theorem inputDeriv (hg : CAt 2 g x) (hf : CAt 2 f x)
    {w : ℝ → Frozen} {v : Frozen}
    (ha : HasDerivAt (fun t => (w t).a x) (v.a x) 0)
    (hd : HasDerivAt (fun t => grad4 (w t).a x) (grad4 v.a x) 0)
    (hl : HasDerivAt (fun t => (w t).lam x) (v.lam x) 0)
    (hm : HasDerivAt (fun t => (w t).f x) (v.f x) 0) :
    HasDerivAt (fun t => (w t).input (g + t • f) x) (v.input f x) 0 := by
  have t (m) (h : List.length m ≤ (2 : ℕ∞)) :
      HasDerivAt (fun t : ℝ => pds m (g + t • f) x) (pds m f x) 0 := by
    simp only [pdsLine m hg hf h]
    exact hasDerivAt_affine _ _ _
  refine hasDerivAt_pi.mpr fun i => ?_
  cases i with
  | g _ => exact hasDerivAt_pi.mp (hasDerivAt_affine (g x) (f x) 0) _
  | p m _ => exact hasDerivAt_pi.mp (t [m] one_le_two) _
  | q m n _ => exact hasDerivAt_pi.mp (t [m, n] le_rfl) _
  | data i =>
    cases i with
    | a _ => exact hasDerivAt_pi.mp ha _
    | da _ _ => exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd _) _
    | lam => exact hl
    | f _ => exact hasDerivAt_pi.mp hm _

section

variable (h : BlockOK 2 D s g) (hf : COn 2 f D)
include h hf

theorem affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : List (Channel IdS E)} {d} (hc : ChannelsOn 2 (interior D) d l) (t : ℝ) :
    response l (g + t • f) = response l g + t • response l f := by
  rw [hc.add (h.field.continuousOn.mono interior_subset)
    ((hf.continuousOn.const_smul t).mono interior_subset), response_smul]

theorem a_line (t : ℝ) :
    (s.law.pre (g + t • f)).a = (s.law.pre g).a + t • s.law.ia f := by
  obtain ⟨_, _, hc⟩ := h.channels
  simp only [Law.pre, Settings.law, affine h hf hc.auxCh_on, ← add_assoc]

theorem auxDeriv (x : X 4) :
    HasDerivAt (fun t : ℝ => (s.law.pre (g + t • f)).a x)
      ((s.law.varPre g f).a x) 0 := by
  simp only [a_line h hf]
  exact hasDerivAt_affine _ _ _

theorem stressDeriv (x : X 4) :
    HasDerivAt (fun t : ℝ => (s.law.pre (g + t • f)).f x)
      ((s.law.varPre g f).f x) 0 := by
  obtain ⟨_, _, hc⟩ := h.channels
  simp only [Law.pre, Settings.law, affine h hf hc.cap_on, ← add_assoc]
  exact hasDerivAt_affine _ _ _

theorem lambdaDeriv (x : X 4) :
    HasDerivAt (fun t : ℝ => (s.law.pre (g + t • f)).lam x)
      ((s.law.varPre g f).lam x) 0 := by
  obtain ⟨_, _, hc⟩ := h.channels
  let a := response s.scale g x
  let b := response s.scale f x
  let m := s.base.lam x
  simp only [Law.varPre, Law.pre, Settings.law, affine h hf hc.scale_on]
  have t := ((hasDerivAt_affine a b 0).const_mul 2).exp.const_mul m
  rw [zero_smul, add_zero, ← mul_assoc] at t
  rw [show 2 * (m * Real.exp (2 * a)) * b = (m * Real.exp (2 * a)) * (2 * b) by
    rw [mul_comm 2, mul_assoc]]
  exact t

omit hf in
theorem ia_c (v : TenF) : CAt 2 (s.law.ia v) x := by
  obtain ⟨_, _, hc⟩ := h.channels
  exact (hc.auxCh_on.cd v).contDiffAt

omit hf in
theorem pre_a (hx : x ∈ D) : CAt 2 (s.law.pre g).a x :=
  (base_a h.base hx).add (ia_c h g)

theorem gradDeriv (hx : x ∈ D) :
    HasDerivAt (fun t : ℝ => grad4 (s.law.pre (g + t • f)).a x)
      (grad4 (s.law.varPre g f).a x) 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have e (t : ℝ) :=
    pdsLine [i] (pre_a h hx) (ia_c h f) one_le_two t
  simp only [pds_cons, pds_nil] at e
  simp only [a_line h hf, grad4, e]
  exact hasDerivAt_affine _ _ _

theorem cDeriv (hx : x ∈ D) :
    HasDerivAt (fun t : ℝ => s.law.C (g + t • f) x) (s.law.linC g f x) 0 := by
  have ip := inputDeriv (h.field x hx) (hf x hx)
    (auxDeriv h hf x) (gradDeriv h hf hx) (lambdaDeriv h hf x) (stressDeriv h hf x)
  let j := (s.law.pre g).input g x
  have ht : Mat.det (unpack j.g) ≠ 0 := (h.temporal x hx).lorentz.det
  have t := ((Inp.localC_cAt ht).diff le_top).along_path ip (by simp [j])
  rw [Inp.fderiv_localC ht] at t
  exact t

theorem C_line (hx : x ∈ D) :
    CAt 1 (fun z => s.law.C (g + z.1 • f) z.2) ((0 : ℝ), x) := by
  have a : CAt 1 (fun z => (s.law.pre (g + z.1 • f)).a z.2) ((0 : ℝ), x) := by
    simp only [a_line h hf]
    exact (affineJoint (pre_a h hx) (ia_c h f)).lower one_le_two
  have u := rawC_cAt (jetLine_cAt (h.field x hx) (hf x hx))
    (mk_cAt a (CAt.const 0) (CAt.const 0) (CAt.const 0))
    (by rw [zero_smul, add_zero]; exact h.temporal x hx)
  simp only [jet_some] at u
  exact u

theorem readDeriv {c} (hm : c ∈ s.constraint) :
    HasDerivAt (fun t : ℝ => c.read (s.law.C (g + t • f)))
      (c.read (s.law.linC g f)) 0 := by
  obtain ⟨_, _, hc⟩ := h.channels
  have hg := hc.constraint _ hm
  simp only [Channel.read_def]
  refine integral_line hg.sensorCompact
    (fun _ _ hn => ⟨c.test_of_notMem _ hn, c.test_of_notMem _ hn⟩) ?_
  intro y hy
  have h' := interior_subset (hg.sensorSupp hy)
  constructor
  · have v := C_line h hf h'
    have b := CAt.thenPost (refl_cAt 1 ((0 : ℝ), y)).snd
      (CAt.lower hg.sensorCD.contDiffAt one_le_two)
    unfold Function.uncurry Channel.test
    exact ContDiffAt.sum fun i _ => (CAt.pi_iff.mp b i).mul (CAt.pi_iff.mp v i)
  · have u := cDeriv h hf h'
    unfold Channel.test
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp u i).const_mul _

theorem icDeriv (x : X 4) :
    HasDerivAt (fun t : ℝ => s.law.ic (s.law.C (g + t • f)) x)
      (s.law.ic (s.law.linC g f) x) 0 := by
  have e : s.law.ic = response s.constraint := rfl
  simp only [e, response_sum, Finset.sum_apply, Pi.smul_apply]
  exact HasDerivAt.fun_sum fun j _ => (readDeriv h hf (List.get_mem _ j)).smul_const _

theorem lawDeriv (hx : x ∈ D) :
    HasDerivAt (fun t : ℝ => s.law.F (g + t • f) x) (s.law.linF g f x) 0 := by
  have ip := inputDeriv (w := fun t => s.law.freeze (g + t • f)) (v := s.law.varFreeze g f)
    (h.field x hx) (hf x hx) (auxDeriv h hf x) (gradDeriv h hf hx) (lambdaDeriv h hf x)
    ((stressDeriv h hf x).sub (icDeriv h hf x))
  let j := (s.law.freeze g).input g x
  have ht : j.Good := Inp.good_of_temporal (h.temporal x hx)
  have t := ((Inp.localF_cAt ht).diff le_top).along_path ip (by simp [j])
  rw [Inp.fderiv_localF ht] at t
  exact t

/-! ## Matching the two variations

Correctness of compilation also along the line, for small variations (compact supports).
-/

theorem field_line (hx : x ∈ D) (t : ℝ) : CAt 2 (g + t • f) x :=
  (h.field x hx).add (contDiffAt_const.smul (hf x hx))

theorem temporal_line {K} (hc : IsCompact K) (hs : K ⊆ D) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K, Temporal (unpack ((g + t • f) y)) := by
  refine hc.eventually_forall_of_forall_eventually fun y hym => ?_
  have hy := hs hym
  have t := affineJoint (h.field y hy) (hf y hy)
  exact t.continuousAt.eventually (temporal_eventually (by simpa using h.temporal y hy))

theorem ready_line : ∀ᶠ t in 𝓝 (0 : ℝ), Ready s (g + t • f) := by
  obtain ⟨_, _, hc⟩ := h.channels
  unfold Ready
  refine (eventually_all_finite s.constraint.finite_toSet).mpr fun c hm => ?_
  have hg := hc.constraint _ hm
  have sub := hg.sensorSupp.trans interior_subset
  exact (temporal_line h hf hg.sensorCompact sub).mono fun t ht y hy =>
    ⟨(base_a h.base (sub hy)).lower zero_le,
     (field_line h hf (sub hy) t).lower one_le_two, ht y hy⟩

theorem block_resid :
    Set.EqOn ((s.eBlock g).resid f) (s.law.linF g f) D := by
  obtain ⟨_, _, hc⟩ := h.channels
  intro x hx
  let R := s.recipe s.portCount
  have e : (s.eBlock g).eqn x = (R.block g).eqn x :=
    (eqn_eq hc (ready h one_le_two) (h.field x hx) (h.temporal x hx)).symm
  calc
    _ = (R.block g).resid f x := by
      unfold LinearBlock.resid LinearBlock.acc LinearBlock.vel
      rw [Pi.sub_apply, e]
      rfl
    _ = _ := by
      have hr : R.Reg 1 (region D) := reg h.base hc _
      have d := hr.resid_line (placed hc _) h.field hf (fun y hy => ⟨hy, h.temporal y hy⟩) hx
      refine d.unique ((lawDeriv h hf hx).congr_of_eventuallyEq ?_)
      filter_upwards [ready_line h hf,
        temporal_line h hf isCompact_singleton (Set.singleton_subset_iff.mpr hx)]
        with t ht hv
      exact resid_eq hc ht (field_line h hf hx t) (hv x (Set.mem_singleton _))

end

end ER.Ports
end

-- end internal

/-! ## Block API -/

public section
noncomputable section

namespace ER
open Set Wave

theorem Settings.eBlock_prin (s : Settings) (g : TenF) :
    (s.eBlock g).eqn.prin = fun x => wp (g x) :=
  rfl

namespace BlockOK

variable {k l : ℕ∞} {D : Set (X 4)} {s : Settings} {g : TenF}

theorem of_le (h : BlockOK k D s g) (hl : l ≤ k) :
    BlockOK l D s g := /-impl-/
  Ports.lower h hl

/-- Coefficient and channel validity (two orders below settings and field). -/
theorem e_valid (h : BlockOK k D s g) (hl : l + 2 ≤ k) :
    (s.eBlock g).Valid l D := /-impl-/
  Ports.valid (h.of_le (by rw [add_assoc]; exact hl))

/-- If no scale channels, actuators are internal. (`hk` not actually needed.) -/
theorem e_internal (h : BlockOK k D s g) (hk : 2 ≤ k) (hs : s.scale = []) :
    (s.eBlock g).Internal D := /-impl-/ by
  obtain ⟨_, _, hc⟩ := (h.of_le hk).channels
  exact Ports.block_internal hc hs g

/-- Identification of residuals after linearization. -/
theorem e_resid (h : BlockOK k D s g) (hk : 2 ≤ k) {f : TenF} (hf : COn 2 f D) :
    EqOn ((s.eBlock g).resid f) (s.law.linF g f) D := /-impl-/
  Ports.block_resid (h.of_le hk) hf

theorem linF_deriv (h : BlockOK k D s g) (hk : 2 ≤ k) {f : TenF} (hf : COn 2 f D)
    {x : X 4} (hx : x ∈ D) :
    HasDerivAt (fun t : ℝ => s.law.F (g + t • f) x) (s.law.linF g f x) 0 := /-impl-/
  Ports.lawDeriv (h.of_le hk) hf hx

set_option linter.unusedVariables false in
/-- Continuity of the compilation. (`hc` retained for compatibility but not needed.) -/
theorem e_cv (h : BlockOK k D s g) (hl : l + 2 ≤ k) (hc : IsCompact D)
    {s' : ℋ Settings} {g' : ℋ TenF} (h' : Ev (BlockOK k D s' g'))
    (hs : SettingsCv k D s' s) (hg : JetsCv k D g' g) :
    BlockCv l D (s'.eBlock g') (s.eBlock g) := /-impl-/ by
  clear hc
  have he : l+1+1 ≤ k := by rw [add_assoc]; exact hl
  have he' := le_self_add.trans he
  have h₁ : JetsCv (l+1) D g' g := fun y a z b c => (hg y a z b c).lower he'
  constructor
  · intro y a z b c
    have data := (h.of_le he').cv_frozen (hs.lower he') h₁ (h'.mono fun v => v.of_le he')
    exact Frozen.eWave_cvJet ((hg y a z b c).lower hl) (h.temporal z b) (data y a z b c)
  · exact (h.of_le he).cv_channels (hs.lower he') h₁ (h'.mono fun v => v.of_le he)

variable {B : Set (X 3)} {t L : ℝ}

/-- Periodic extension of the local coefficients. -/
theorem e_periodic (h : BlockOK k (cyl B t (t + L)) s g) (hl : l + 2 ≤ k)
    (hL : 0 < L) (hs : s.Periodic L) (hs' : s.ScaleEnds t (t + L))
    (hg : Function.Periodic g (X.cons L 0)) :
    let a := ((s.repeated t L).freeze g).eWave g
    COn l a {x | x.tail ∈ B} ∧ Function.Periodic a (X.cons L 0) ∧
    EqOn (s.eBlock g).eqn a (cyl B t (t + L)) := /-impl-/
  (h.input_periodic hL hs hs' hg Inp.eCoeff (h.e_valid hl).eqnCD).1

/-- Matching jets for local coefficients and actuators. -/
theorem e_seam (h : BlockOK k (cyl B t (t + L)) s g) (hl : l + 2 ≤ k)
    (hL : 0 < L) (hs : s.Periodic L) (hs' : s.ScaleEnds t (t + L))
    (hg : Function.Periodic g (X.cons L 0)) :
    (s.eBlock g).Seam l B t (t + L) := /-impl-/ by
  refine ⟨(h.input_periodic hL hs hs' hg Inp.eCoeff (h.e_valid hl).eqnCD).2,
    fun f hf w _ x _ => ?_⟩
  obtain ⟨_, _, hc⟩ := h.channels
  have z (y : X 4) (hy : y 0 = t ∨ y 0 = t + L) : pds w f.act y = 0 := by
    rw [pds_congr w (Ports.act_ends hc time_interior hs.Lambda hs' hy g f hf)]
    exact pds_zero w
  exact (z _ (.inl rfl)).trans (z _ (.inr rfl)).symm

end BlockOK
end ER

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
