module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Drum.Drum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompactAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralDualBound -- internal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

-- internal

/-!
# Seams: high inverse, rough surjectivity and packet density

As in V G1–2, for the period seam formulation (`Drum`). We work
directly in the complex category and use real-compatible corrections
and sections. The inputs are all on the free evolution; see `Echo`.

* `split`: DOD reduces the propagator term to PU; the correction
  term is compact, smoothing, and even norm continuous in a varying
  background, by its operator-valued integral formula. Thus decay
  gives high-level Fredholm via the period principle.
* `high_inverse`: choose a correction to kill cokernel and kernel
  simultaneously at high level. Varying the free adjoint
  (`pull_der`, `invis`) prevents cokernel elements from annihilating
  the propagated velocities. Thus they detect some return from a
  smooth forcing. Add a rank-one correction measuring the kernel
  and playing this forcing into the cokernel (`retune`).
* `higher`, `high_uniform`: stability of this inverse.
* `split_jump` as in G1: for a dual fixed by P, the dual seam
  operator is free adjoint seam jump plus smoothing. Duality arguments
  for the rough level:
  - `density` in the seam kernel from adjoint regularity `FluxReg`
    (hard analytic input). Test a packet-annihilator through
    high-level inversion.
  - `no_null`, `rough` for rough surjectivity from adjoint defect
    control `NoDefect`.
  In both, density of the high level, with its invertible seam
  operator, is key.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Drum

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Wave Torus Filter Set ContinuousLinearMap
open scoped Topology Matrix.Norms.Elementwise ContDiff

-- begin internal

open ContinuousLinearMap renaming
  map_add → clm_add, map_sub → clm_sub, map_zero → clm_zero, map_smul → clm_smul

-- end internal

open Wave.FIR -- internal

variable {ι : Type} [Fintype ι]
  {D : Drum} {a : LinearEq ι} {b : ℋ (LinearEq ι)} {N : State ι → ℝ → State ι}
  {s r t : ℝ}

local notation "H" => Y ι
local notation "E" => HScale.Space H
local notation "P" => Drum.P D ι
local notation "Dual" s:arg => (E s →L[ℂ] ℂ)

/-! ## Free propagation -/

/-- Tail of the free return map: propagate from time `t` to `D.L`. -/
@[expose] public def tailU (D : Drum) (a : LinearEq ι) (s t : ℝ) : E s →L[ℂ] E s :=
  (H).asCLM s H s (a.U D.mode D.L t)

/-- Family of valid coefficients converging to a valid base point. -/
public structure Conv (D : Drum) (b : ℋ (LinearEq ι)) (a : LinearEq ι) : Prop where
  valid : D.Valid a
  ev : Ev (D.Valid b)
  jets : JetsCv 100 univ b a

public theorem Valid.P_val (hd : D.c.Valid D.d) (x : E s) :
    (P s x).val = D.proj x.val := /-impl-/
  ((Boundary.isProj ι .out hd).bounded s).choose_spec.asCLM_val x

namespace Valid
variable (ha : D.Valid a)
include ha

public theorem valid (s : ℝ) : a.Valid D.mode (Icc 0 D.L) s := /-impl-/ by
  have h : a.Valid .raw (Icc 0 D.L) 1 :=
    LinearEq.valid_of_COn (k := 100) ordConnected_Icc isCompact_Icc (Icc_nontrivial ha.pos)
      (by decide) (fun x _ => ha.smooth x trivial) (fun t _ => ha.per t) (fun x _ => ha.good x)
      (by norm_num) (by norm_num)
  exact h.para _ _ _

public theorem left : 0 ∈ Icc 0 D.L := left_mem_Icc.mpr ha.pos.le
public theorem right : D.L ∈ Icc 0 D.L := right_mem_Icc.mpr ha.pos.le

public theorem tail (ht : t ∈ Icc 0 D.L) (x : E s) :
    (D.tailU a s t x).val = a.U D.mode D.L t x.val := /-impl-/
  ((ha.valid s).op_U.choose_spec _ ha.right _ ht).asCLM_val x

public theorem U_val (x : E s) : (D.U a s x).val = a.U D.mode D.L 0 x.val :=
  ha.tail ha.left x

-- begin internal

theorem p (x : E s) : (P s x).val = D.proj x.val := P_val ha.cover x

theorem proj : (H).IsProj D.proj := Boundary.isProj ι .out ha.cover

theorem pp (x : E s) : P s (P s x) = P s x := by
  apply HScale.Space.ext
  rw [ha.p, ha.p]
  exact ha.proj.fixed x.2.reg

theorem pi_eq (hrs : r ≤ s) (x : E s) :
    P r ((H).incl hrs x) = (H).incl hrs (P s x) := by
  apply HScale.Space.ext
  rw [ha.p]
  exact (ha.p x).symm

theorem local_tail (ht : t ∈ Icc 0 D.L) {x y : E s} (he : x.val.EqIn y.val D.d) :
    P s (D.tailU a s t x) = P s (D.tailU a s t y) := by
  apply HScale.Space.ext
  rw [ha.p, ha.p]
  apply (Boundary.out_eq_iff ha.cover
    (D.tailU a s t x).2.reg (D.tailU a s t y).2.reg).mpr
  rw [ha.tail ht, ha.tail ht]
  exact ((ha.valid s).U_out ha.outflow (fun _ _ => ha.sampling) (fun _ _ => ⟨_, ha.cover⟩)
    ht ha.right ht.2 x.2 y.2 he :)

theorem pu {x y : E s} (he : D.proj x.val = D.proj y.val) :
    P s (D.U a s x) = P s (D.U a s y) :=
  ha.local_tail ha.left ((Boundary.out_eq_iff ha.cover x.2.reg y.2.reg).mp he)

theorem fixed : D.Conv a a := ⟨ha, Ev.all ha, .fixed ha.smooth⟩

-- end internal

end Valid

-- begin internal

theorem Conv.free (h : D.Conv b a) (s : ℝ) : FreeJets D.mode s 0 D.L b a :=
  ⟨h.valid.pos, by rintro ⟨⟩, h.ev.mono fun ha => ha.valid s, h.valid.valid _,
   h.jets.subset (subset_univ _), by rintro ⟨⟩⟩

-- end internal

public theorem Conv.tail (h : D.Conv b a) (s : ℝ) {u : ℋ ℝ} (hu : Ev (u ∈ Icc 0 D.L)) (hc : Cv u t) :
    StrongStarAt (fun i => D.tailU (@b i) s (@u i)) curU (D.tailU a s t) := /-impl-/
  ((h.free s).cv (Ev.all h.valid.right) cv_const hu hc).ss

/-! ## The correction is compact -/

-- begin internal

namespace Correction
variable (hN : D.Correction N)

def kick (hr : 1 ≤ r) (s t : ℝ) : E r →L[ℂ] E s :=
  - (hN.smooth r s hr).choose t

theorem kick_val (hr : 1 ≤ r) (s t : ℝ) (x : E r) :
    (hN.kick hr s t x).val = -N x.val t :=
  congrArg Neg.neg ((hN.smooth r s hr).choose_spec.2 t x)

theorem kick_cont (hr : 1 ≤ r) (s : ℝ) :
    Continuous (hN.kick hr s) :=
  (hN.smooth r s hr).choose_spec.1.continuous.neg

/-- A consistent family of CLMs into a proper scale, at all levels,
is compact at each level. -/
theorem compact_family (T : ∀ s, E r →L[ℂ] E s)
    (h : ∀ s t x, (T s x).val = (T t x).val) (s : ℝ) :
    IsCompactOperator (T s) := by
  have he : T s = (H).incl (lt_add_one s).le ∘L T (s + 1) :=
    ContinuousLinearMap.ext fun x => HScale.Space.ext (h s (s + 1) x)
  rw [he]
  exact ((Y.proper ι).compact_incl (lt_add_one s)).comp_clm _

theorem compact (hr : 1 ≤ r) (s t : ℝ) : IsCompactOperator (hN.kick hr s t) :=
  compact_family (fun s => hN.kick hr s t)
    (fun s u x => (hN.kick_val hr s t x).trans (hN.kick_val hr u t x).symm) s

def K (a : LinearEq ι) (hr : 1 ≤ r) (s t : ℝ) : E r →L[ℂ] E s :=
  D.tailU a s t ∘L hN.kick hr s t

def kickEnd (a : LinearEq ι) (hr : 1 ≤ r) (s : ℝ) : E r →L[ℂ] E s :=
  ∫ t in (0 : ℝ)..D.L, hN.K a hr s t
end Correction

-- end internal

variable (ha : D.Valid a) (hc : D.Conv b a) (hN : D.Correction N)
open MeasureTheory -- internal
-- begin internal

include hc in
theorem Conv.K (hr : 1 ≤ r) (s : ℝ) {t : ℝ} {u : ℋ ℝ}
    (hu : Ev (u ∈ Icc 0 D.L)) (ht : Cv u t) :
    Cv (hN.K b hr s u) (hN.K a hr s t) :=
  (hc.tail s hu ht).tendsto_comp_compact
    (((hN.kick_cont hr s).tendsto t).comp ht) (hN.compact hr s t)

include ha in
theorem Valid.cont_K (hr : 1 ≤ r) (s : ℝ) :
    ContinuousOn (hN.K a hr s) (uIcc 0 D.L) := by
  rw [uIcc_of_le ha.pos.le]
  exact cv_cont (f := hN.K a hr s) fun _ _ => ha.fixed.K hN hr s

include hc in
theorem Conv.kickEnd (hr : 1 ≤ r) (s : ℝ) :
    Cv (hN.kickEnd b hr s) (hN.kickEnd a hr s) :=
  cv_integral (f := hN.K b hr s) (t := 0) (u := D.L)
    (hc.ev.mono fun ha => (ha.cont_K hN hr s).intervalIntegrable)
    ((hc.valid.cont_K hN hr s).intervalIntegrable)
    (fun _ _ => hc.K hN hr s) (Ev.all hc.valid.right) cv_const

-- end internal

namespace Valid
include ha

-- begin internal

theorem kickEnd_apply (hr : 1 ≤ r) (s : ℝ) (x : E r) :
    hN.kickEnd a hr s x = ∫ t in (0 : ℝ)..D.L, hN.K a hr s t x :=
  intervalIntegral_apply (ha.cont_K hN hr s).intervalIntegrable x

theorem kickEnd_val (hr : 1 ≤ r) (s : ℝ) (x : E r) :
    (hN.kickEnd a hr s x).val =
      (H).intv 0 D.L (fun t => a.U D.mode D.L t (-N x.val t)) := by
  have hn := (ha.cont_K hN hr s).clm_apply (continuousOn_const (c := x))
  rw [ha.kickEnd_apply, HScale.val_intervalIntegral hn.intervalIntegrable]
  apply HScale.intv_congr
  rw [uIcc_of_le ha.pos.le]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Correction.K, comp_apply, ha.tail ht, hN.kick_val]

theorem kickEnd_compact (hr : 1 ≤ r) (s : ℝ) : IsCompactOperator (hN.kickEnd a hr s) :=
  Correction.compact_family (hN.kickEnd a hr)
    (fun s t x => (ha.kickEnd_val hN hr s x).trans (ha.kickEnd_val hN hr t x).symm) s

-- end internal

/-! ## The seam operator -/

-- begin internal

theorem run (hs : 1 ≤ s) (x : E s) :
    (D.U a s x + hN.kickEnd a hs s x).val = a.run D.mode 0 x.val (-N x.val) D.L := by
  rw [HScale.Space.val_add, ha.U_val, ha.kickEnd_val]
  rfl

omit ha in
theorem bundle {f : State ι → State ι} {C : E s →L[ℂ] E s}
    (h : ∀ x, (C x).val = f x.val) : (H).asCLM s H s f = C :=
  ContinuousLinearMap.ext fun x =>
    HScale.Space.ext (((HScale.op_of_clm C le_rfl h).asCLM_val x).trans (h x).symm)

theorem formula (hs : 1 ≤ s) :
    D.A a N s = 1 - P s * (D.U a s + hN.kickEnd a hs s) * P s := by
  apply bundle
  intro x
  change (x - P s (D.U a s (P s x) + hN.kickEnd a hs s (P s x))).val = _
  rw [HScale.Space.val_sub, ha.p, ha.run, ha.p]

-- end internal

variable (hs : 1 ≤ s)
include hN hs

-- begin internal

theorem app (x : E s) : D.A a N s x = x - P s (D.U a s (P s x) + hN.kickEnd a hs s (P s x)) := by
  rw [ha.formula hN hs]
  rfl

-- end internal

public theorem A_val (x : E s) :
    (D.A a N s x).val =
      x.val - D.proj (a.run D.mode 0 (D.proj x.val) (-N (D.proj x.val)) D.L) := /-impl-/ by
  rw [ha.app hN hs, HScale.Space.val_sub, ha.p, ha.run, ha.p]

public theorem conj_A (x : E s) :
    ((H).reality s).conj (D.A a N s x) = D.A a N s (((H).reality s).conj x) := /-impl-/ by
  have hy : (H).Has s (D.proj x.val) := ha.p x ▸ (P s x).2
  have hf : (H).ContOn s (-N (D.proj x.val)) (Icc 0 D.L) := by
    have he : -N (D.proj x.val) = fun t => (hN.kick hs s t ⟨_, hy⟩).val :=
      funext fun _ => (hN.kick_val hs s _ ⟨_, hy⟩).symm
    rw [he]
    exact HScale.contOn_val_iff.mpr ((hN.kick_cont hs s).clm_apply continuous_const).continuousOn
  have hz := (ha.valid s).cont_run ha.left hy (hf.intble isCompact_Icc)
  apply HScale.Space.ext
  rw [ha.A_val hN hs, HScale.reality_conj, HScale.reality_conj, ha.A_val hN hs, HScale.bar_sub,
    ha.proj.real (hz.has ha.right).reg,
    (ha.valid s).bar_run ha.left ha.right hy (hf.intble isCompact_Icc),
    ← ha.proj.real x.2.reg]
  congr 3
  ext t : 1
  rw [Pi.neg_apply, Pi.neg_apply, HScale.bar_neg, hN.bar _ (hy.lower hs)]

-- begin internal

theorem outside (x : E s) :
    D.A a N s (x - P s x) = x - P s x := by
  rw [ha.app hN hs, clm_sub (P s), ha.pp,
    sub_self, clm_zero, clm_zero, add_zero, clm_zero, sub_zero]

theorem ker (x : E s) (hx : D.A a N s x = 0) : P s x = x := by
  rw [ha.app hN hs, sub_eq_zero] at hx
  rw [hx, ha.pp]

omit hs in
theorem incl (hr : 1 ≤ r) (hrs : r ≤ s) (x : E s) :
    D.A a N r ((H).incl hrs x) = (H).incl hrs (D.A a N s x) := by
  apply HScale.Space.ext
  rw [ha.A_val hN hr]
  exact (ha.A_val hN (hr.trans hrs) x).symm

theorem split :
    1 - D.A a N s = P s * D.U a s + P s * hN.kickEnd a hs s * P s := by
  apply ContinuousLinearMap.ext
  intro x
  change x - D.A a N s x =
    P s (D.U a s x) + P s (hN.kickEnd a hs s (P s x))
  rw [ha.app hN hs, sub_sub_cancel, clm_add, ha.pu (y := x)]
  rw [ha.p, ha.proj.fixed x.2.reg]

-- end internal

end Valid

-- begin internal

include hc in
theorem Conv.ssU (s : ℝ) :
    StrongStarAt (fun i => D.U (@b i) s) curU (D.U a s) :=
  hc.tail s (Ev.all hc.valid.left) cv_const

-- end internal

include hc hN in
/-- Strong-* convergence of seam operators at every relevant level
(including rough, where we won't have quasi-compactness). -/
public theorem Conv.strongStar (hs : 1 ≤ s) :
    StrongStarAt (fun i => D.A (@b i) N s) curU (D.A a N s) := /-impl-/ by
  rw [hc.valid.formula hN hs]
  have h := (hc.ssU s).add (.of_tendsto (hc.kickEnd hN hs s))
  have hp : StrongStarAt (fun _ : Cur => P s) curU (P s) := .const _
  exact ss_congr ((StrongStarAt.const 1).sub ((hp.comp h).comp hp))
    (hc.ev.mono fun ha => (ha.formula hN hs).symm)

/-! ## High level: decay gives Fredholm and stability -/

section High
variable [DecidableEq ι]

-- begin internal

include ha in
omit [DecidableEq ι] in
theorem Valid.ready (S : Set ℝ) : HF.Ready a S :=
  ⟨univ, isOpen_univ, subset_univ _, ha.smooth.lower (by decide), fun t _ => ha.per t,
   fun x _ => ha.good x⟩

include ha in
theorem Valid.loop (hd : D.Decay a s) :
    Loop .out D.d D.c ⟨a, []⟩ a s 0 D.L where
  agree _ _ := rfl
  lt := ha.pos
  cover := ha.cover
  out := ha.outflow
  ready := ha.ready _
  periodic := by rw [sub_zero]; exact ha.period
  decay := by simp only [sub_zero, zero_add]; exact hd

include hc in
theorem Conv.push (s : ℝ) : Push .out D.d D.c a s 0 D.L (P s * D.U b s) := by
  intro x y hy he
  refine ⟨_, (hc.free s).hf (hc.valid.ready _) (fun _ _ => rfl) hy, ?_⟩
  evt [hc.ev, he, hy.has] with ha he hy'
  refine ⟨?_, by rintro ⟨⟩⟩
  let z : E s := ⟨y, hy'⟩
  change (P s (D.U b s x)).val = D.proj (b.U D.mode D.L 0 z.val)
  rw [ha.pu (y := z) he.1, ha.p, ha.U_val]

include hc hN in
theorem Conv.quasi (hs : 1 ≤ s) (hd : D.Decay a s) :
    QuasiCompactAt (fun i => 1 - D.A (@b i) N s) curU (1 - D.A a N s) 1 := by
  have hu := (hc.valid.loop hd).quasi (hc.push s)
    ((StrongStarAt.const _).comp (hc.ssU s))
  have hk := hc.kickEnd hN hs s
  have ht : Cv (P s * hN.kickEnd b hs s * P s) (P s * hN.kickEnd a hs s * P s) :=
    (tendsto_const_nhds.mul hk).mul tendsto_const_nhds
  have hm := hc.valid.kickEnd_compact hN hs s
  rw [hc.valid.split hN hs]
  apply quasi_congr (hu.add_compact ht ((hm.clm_comp _).comp_clm _))
  exact hc.ev.mono fun ha => (ha.split hN hs).symm

include ha hN in
theorem Valid.fredholm (hs : 1 ≤ s) (hd : D.Decay a s) :
    Fredholm (D.A a N s) 0 := by
  simpa only [one_smul, sub_sub_cancel] using
    (ha.fixed.quasi hN hs hd).base.fredholm (z := 1) (by simp)

-- end internal

include ha hN in
/-- Invertibility upgrades to higher regularity, given ray decay up there. -/
public theorem Valid.higher (hd : D.Decay a s) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hi : Function.Bijective (D.A a N r)) : Function.Bijective (D.A a N s) := /-impl-/ by
  have inj : Function.Injective (D.A a N s) := by
    intro x y h
    apply (H).incl_injective hrs
    apply hi.1
    rw [ha.incl hN hr, ha.incl hN hr, h]
  exact ⟨inj, (ha.fredholm hN (hr.trans hrs) hd).injective_iff_surjective.mp inj⟩

end High

include ha hN in
/-- Persistence of the high-level inverse under small perturbations. -/
public theorem Valid.high_uniform (hs : 1 ≤ s) (hb : Ev (D.Valid b)) (hc : JetsCv 100 univ b a)
    [DecidableEq ι] (hd : D.Decay a s) (hi : Function.Bijective (D.A a N s)) :
    ∃ C : ℝ, 0 < C ∧ Ev (Function.Bijective (D.A b N s) ∧ ∀ x, ‖x‖ ≤ C * ‖D.A b N s x‖) := /-impl-/ by
  have hm (Z : E s →L[ℂ] E s) : 1 ∈ resolventSet ℂ (1 - Z) ↔ IsUnit Z := by
    simp [resolventSet]
  obtain ⟨C, hC⟩ := (Conv.quasi ⟨ha, hb, hc⟩ hN hs hd).resolvent_bound isCompact_singleton
    (singleton_subset_iff.mpr ((hm _).mpr (isUnit_iff_bijective.mpr hi))) (by simp)
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), hC.mono ?_⟩
  intro i h
  let Z := D.A (@b i) N s
  have hu : IsUnit Z := (hm _).mp (h.1 rfl)
  refine ⟨isUnit_iff_bijective.mp hu, fun x => ?_⟩
  have hb : ‖Ring.inverse Z‖ ≤ C := by simpa [resolvent] using h.2 _ rfl
  have he : Ring.inverse Z (Z x) = x :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) x
  nth_rw 1 [← he]
  exact ((Ring.inverse Z).le_opNorm (Z x)).trans
    (mul_le_mul_of_nonneg_right (hb.trans (le_max_left ..)) (norm_nonneg _))

/-! ## Density by adjoint regularity -/

namespace Valid
include ha hN

-- begin internal

theorem pa (hs : 1 ≤ s) (x : E s) :
    P s (D.A a N s x) = D.A a N s (P s x) := by
  rw [ha.app hN hs, ha.app hN hs, clm_sub, ha.pp, ha.pp]

theorem split_jump (hs : 1 ≤ s) {w : Dual s} (hw : w ∘L P s = w) :
    w - w ∘L D.U a s = w ∘L D.A a N s + w ∘L hN.kickEnd a hs s ∘L P s := by
  rw [sub_eq_iff_eq_add, add_assoc, add_comm (w ∘L hN.kickEnd a hs s ∘L P s), ← sub_eq_iff_eq_add']
  -- w - wA = wU + wK
  calc
    _ = w ∘L (1 - D.A a N s) := by rw [comp_sub]; rfl
    _ = _ := by
      rw [ha.split hN hs]
      simp only [mul_def, comp_add, ← comp_assoc, hw]

-- end internal

/-- Suppose the high operator is invertible. Given packet data `K`
at the rough level, approximated by high data returning with seam jump `P J`
(up to vanishing errors), and adjoint regularity `FluxReg` against these flux tests `J`,
every rough kernel element can be approximated by linear combinations of the packets. -/
public theorem density (hr : 1 ≤ r) (hrs : r ≤ s) (hi : Function.Bijective (D.A a N s))
    {α : Type*} (J : α → ℕ → E s)
    (h : D.FluxReg a hrs J) (K : α → E r) (hK : ∀ p, P r (K p) = K p)
    (approx : ∀ p, ∃ x : ℕ → E s,
      Tendsto (fun n => (H).incl hrs (x n)) atTop (𝓝 (K p)) ∧
      Tendsto (fun n => D.A a N s (x n) - P s (J p n)) atTop (𝓝 0)) :
    (D.A a N r).ker ≤ (Submodule.span ℂ (range K)).topologicalClosure := /-impl-/ by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro y hy
  rw [Submodule.mem_orthogonal]
  intro z hz
  let f := innerSL ℂ z ∘L P r
  have hf (p) : f (K p) = 0 := by
    change inner ℂ z (P r (K p)) = 0
    rw [hK]
    exact (Submodule.mem_orthogonal' _ _).mp hz _ (Submodule.subset_span (mem_range_self p))
  have hs := hr.trans hrs
  -- Using high invertibility, factor the annihilator f through A.
  let w := f ∘L (H).incl hrs ∘L Ring.inverse (D.A a N s)
  have hw (x) : w (D.A a N s x) = f ((H).incl hrs x) := by
    have he : Ring.inverse (D.A a N s) (D.A a N s x) = x :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (isUnit_iff_bijective.mpr hi)) x
    simp only [w, comp_apply, he]
  have hp (x) : w (P s x) = w x := by
    obtain ⟨x, rfl⟩ := hi.2 x
    rw [ha.pa hN hs, hw, hw, ← ha.pi_eq]
    simp only [f, comp_apply, ha.pp]
  have hp' : w ∘L P s = w := ContinuousLinearMap.ext hp
  -- The lifted functional w passes the flux test by packet approximation.
  have hJ (p) : Tendsto (fun n => w (J p n)) atTop (𝓝 0) := by
    obtain ⟨x, hx, he⟩ := approx p
    have ht := ((f.continuous.tendsto _).comp hx).sub ((w.continuous.tendsto _).comp he)
    simpa only [Function.comp_apply, clm_sub, hw, hp, sub_sub_cancel, hf,
      clm_zero, sub_zero] using ht
  -- Its free adjoint jump extends to the rough level by smoothing.
  have hl : w - w ∘L D.U a s =
      (f + w ∘L hN.kickEnd a hr s ∘L P r) ∘L (H).incl hrs := by
    rw [ha.split_jump hN hs hp']
    apply ContinuousLinearMap.ext
    intro x
    have he : hN.kickEnd a hs s (P s x) =
        hN.kickEnd a hr s ((H).incl hrs (P s x)) :=
      HScale.Space.ext ((ha.kickEnd_val hN hs s (P s x)).trans
        (ha.kickEnd_val hN hr s ((H).incl hrs (P s x))).symm)
    simp only [comp_apply, add_apply, ha.pi_eq, he, hw]
  -- Thus w itself extends; by density f factors through A even on rough data.
  obtain ⟨v, hv⟩ := h w hp' ⟨_, hl⟩ hJ
  rw [hv] at hw
  have hf' : ⇑f = ⇑(v ∘L D.A a N r) := by
    apply (dense_incl hrs).equalizer f.continuous (map_continuous _)
    funext x
    rw [Function.comp_apply, Function.comp_apply, comp_apply v, ha.incl hN hr]
    exact (hw x).symm
  rw [← ha.ker hN hr y hy]
  change f y = 0
  rw [hf', comp_apply, show D.A a N r y = 0 from hy, clm_zero]

end Valid

local notation:max "J" s:arg => Reality.conj (HScale.reality H s)
open scoped ComplexConjugate ComplexInnerProductSpace -- internal

/-! ## Rough level: dual lower bound via no defect -/

-- begin internal

open Spectral
namespace Conv
variable (hr : 1 ≤ r) (hrs : r ≤ s) (hi : Function.Bijective (D.A a N s)) (hd : D.NoDefect b r)
include hc hN hr hrs hi hd

/-- No defect, upgraded from the free to the corrected seam. -/
theorem no_null {w : ℋ (Dual r)} (hw : Ev (‖w‖ = 1)) (hp : Ev (w ∘L P r = w))
    (he : Cv (w ∘L D.A b N r) 0) : False := by
  have hb : Bound (@w) curU := ⟨1, hw.mono fun h => h.le⟩
  -- Weak-null by density of high data and high invertibility, transferring by
  -- convergence of seam operators.
  have hf (x) : Cv (w x) 0 := by
    suffices Tendsto (fun i => @w i x) curU (𝓝 ((0 : Dual r) x)) from this
    refine hb.dense ((dense_incl hrs).mono ?_) x
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hi.2 x
    let z := (H).incl hrs y
    rw [← hc.valid.incl hN hr]
    change Cv (w (D.A a N r z)) 0
    have ht : Cv (w (D.A b N r z)) 0 := (StrongStarAt.of_tendsto he).strong z
    have hz := hb.clm_zero (tendsto_sub_nhds_zero_iff.mpr ((hc.strongStar hN hr).strong z))
    simpa only [clm_sub, sub_sub_cancel, sub_self] using ht.sub hz
  -- Thus composing with the compact correction tends to zero, so
  -- by the jump formula we have a free defect.
  have hk : Cv (w ∘L hN.kickEnd b hr r ∘L P r) 0 := by
    have ht := Tendsto.mul (hc.kickEnd hN hr r) (tendsto_const_nhds (x := P r))
    simpa only [mul_def, zero_comp] using hb.tendsto_comp_compact (b := 0) hf ht
      ((hc.valid.kickEnd_compact hN hr r).comp_clm (P r))
  apply hd w hw hp hf
  have hj := he.add hk
  rw [add_zero] at hj
  exact hj.congr' ((hc.ev.and hp).mono fun h => (h.1.split_jump hN hr h.2).symm)

theorem positive :
    ∃ ε : ℝ, 0 < ε ∧ Ev (∀ w : Dual r, ‖w‖ = 1 → w ∘L P r = w → ε ≤ ‖w ∘L D.A b N r‖) := by
  suffices h : ∀ᶠ ε in 𝓝 (0 : ℝ),
      Ev (∀ w : Dual r, ‖w‖ = 1 → w ∘L P r = w → ε ≤ ‖w ∘L D.A b N r‖) from
    (Eventually.and (eventually_mem_nhdsWithin (s := Ioi _))
      (h.filter_mono nhdsWithin_le_nhds)).exists
  apply Spillover.standard
  intro ε hε
  refine Ev.forall_iff.mpr fun w => Ev.imp_iff.mpr fun hw => Ev.imp_iff.mpr fun hp => ?_
  by_contra hh
  exact hc.no_null hN hr hrs hi hd hw hp (tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Ev.all (norm_nonneg _))
      ((Ev.not_iff.mpr hh).mono fun h => (not_le.mp h).le) hε))

end Conv

theorem norm_conj (x : E s) : ‖J s x‖ = ‖x‖ := (H).norm_bar s x.val

-- end internal

include ha hN in
/-- Stable existence of a real right inverse with a uniform bound at the rough
level, given high invertibility and adjoint defect control. -/
public theorem Valid.rough (hb : Ev (D.Valid b)) (hc : JetsCv 100 univ b a)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hi : Function.Bijective (D.A a N s)) (h : D.NoDefect b r) :
    ∃ C : ℝ, 0 < C ∧ Ev (∃ B : E r →L[ℂ] E r,
      ‖B‖ ≤ C ∧ Function.RightInverse B (D.A b N r) ∧
      Function.Commute (J r) B) := /-impl-/ by
  obtain ⟨ε, hε, he⟩ := Conv.positive ⟨ha, hb, hc⟩ hN hr hrs hi h
  let C := max (‖1 - P r‖ + ε⁻¹ * ‖P r‖) 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  evt [hb, he] with ha hw
  refine Reality.section_bound _ norm_conj _ (ha.conj_A hN hr) hC (fun w => ?_)
  exact (dual_bound_of_projection _ _ ha.pp (ha.pa hN hr) (ha.outside hN hr) hε hw w).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))

/-! ## Adjoint variation -/

/-- Backpropagation of a continuous linear functional from the terminal slice
(i.e. transpose of `tailU`). -/
@[expose] public def pull (D : Drum) (a : LinearEq ι) (w : Dual s) (t : ℝ) : Dual s :=
  w ∘L D.tailU a s t

namespace Valid
include ha

public theorem pull_end (w : Dual s) : D.pull a w D.L = w := /-impl-/
  ContinuousLinearMap.ext fun x => congrArg w (HScale.Space.ext ((ha.tail ha.right x).trans
    ((ha.valid s).U_self ha.right x.2)))

public theorem cont_pull (w : Dual s) : ContinuousOn (D.pull a w) (Icc 0 D.L) := /-impl-/
  cv_cont (f := D.pull a w) fun _ _ h ht => (ha.fixed.tail s h ht).dual w

/-- For a functional on the projected space: backpropagation
still tests only on the domain, by forward DOD. -/
public theorem pull_zero {w : Dual s} (hw : w ∘L P s = w) (ht : t ∈ Icc 0 D.L)
    (x : E s) (hx : x.val.EqIn 0 D.d) : D.pull a w t x = 0 := /-impl-/ by
  change w (D.tailU a s t x) = 0
  rw [← hw, comp_apply, ha.local_tail ht (y := 0) hx, clm_zero, clm_zero, clm_zero]

public theorem pull_extend {w : Dual s} {w' : Dual r} (hr : r ≤ s) (hw : w = w' ∘L (H).incl hr)
    (ht : t ∈ Icc 0 D.L) : D.pull a w t = D.pull a w' t ∘L (H).incl hr := /-impl-/ by
  subst w
  exact ContinuousLinearMap.ext fun x => congrArg w' (HScale.Space.ext
    ((ha.tail ht x).trans (ha.tail ht ((H).incl hr x)).symm))

-- begin internal

omit ha in
/-- The backpropagated functional will pair constantly against
waves. Read off a derivative rule at any time by testing on an
actual wave through given data (no need for adjoint-generator
domain issues). -/
theorem dual_der {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {I : Set ℝ} {f : ℝ → V →L[ℂ] ℂ} {u : ℝ → V} {v : V}
    (hf : ContinuousWithinAt f I t) (hu : HasDerivWithinAt u v I t)
    (he : ∀ p ∈ I, f p (u p) = f t (u t)) :
    HasDerivWithinAt (fun p => f p (u t)) (- f t v) I t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hu ⊢
  have c : Continuous (fun x : (V →L[ℂ] ℂ) × V => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (((c.tendsto _).comp
    ((hf.mono sdiff_subset).tendsto.prodMk_nhds hu)).neg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hs (c : ℝ) x : f p (c • x) = c • f p x := ((f p).restrictScalars ℝ).map_smul _ _
  change -f p (slope u t p) = slope ..
  rw [slope_def_module, slope_def_module, hs, clm_sub, he p hp.1, ← smul_neg, neg_sub]

-- end internal

/-- The adjoint evolution law tested on fixed regular data. -/
public theorem pull_der (w : Dual s) (ht : t ∈ Icc 0 D.L) (x : E s)
    (hx : (H).Has (s + 1) x.val) :
    ∃ g : E s, g.val = a.gen D.mode t x.val ∧
      HasDerivWithinAt (fun p => D.pull a w p x) (-D.pull a w t g) (Icc 0 D.L) t := /-impl-/ by
  let u p := a.U D.mode p t x.val
  let v p := (H).pack s (u p)
  have hu : u t = x.val := (ha.valid s).U_self ht x.2
  have hv p (hp : p ∈ Icc 0 D.L) : (v p).val = u p :=
    ((ha.valid s).cont_U ht x.2 |>.has hp).pack_val
  have ht' : v t = x := HScale.Space.ext ((hv t ht).trans hu)
  have he p (hp : p ∈ Icc 0 D.L) : (D.tailU a s p (v p)).val = u D.L := by
    rw [ha.tail hp, hv p hp]
    exact (ha.valid s).U_U ha.right hp ht x.2
  have prim := (ha.valid s).solves_U ht x.2
  change (H).Prim u (fun p => a.gen D.mode p (u p) + 0) _ at prim
  simp only [add_zero] at prim
  have hc := (ha.valid _).cont_gen ((ha.valid _).cont_U ht hx)
  rw [add_sub_cancel_right] at hc
  have hd := prim.deriv hc ordConnected_Icc ht (hu.symm ▸ x.2)
  have d := dual_der (u := v) (ha.cont_pull w t ht) hd fun p hp =>
    congrArg w (HScale.Space.ext ((he p hp).trans (he t ht).symm))
  rw [ht'] at d
  exact ⟨_, ((hc.has ht).pack_val).trans (congrArg _ hu), d⟩

end Valid

/-! ## Choosing a correction at the high level -/

-- begin internal

namespace Valid
include ha

/-- Differentiating the adjoint pairing at the right endpoint. -/
theorem invis {w : Dual s} (x : E s) (hx : (H).Has (s + 1) x.val)
    (hw : ∀ t ∈ Ioo 0 D.L, w (D.tailU a s t x) = 0) :
    w x = 0 ∧ ∃ g : E s, g.val = a.gen D.mode D.L x.val ∧ w g = 0 := by
  have he : EqOn (fun t => D.pull a w t x) (fun _ => 0) (Icc 0 D.L) :=
    EqOn.of_subset_closure (fun t ht => hw t ht)
      ((ha.cont_pull w).clm_apply continuousOn_const) continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo ha.pos.ne).ge
  obtain ⟨g, hg, hd⟩ := ha.pull_der w ha.right x hx
  have hz := (uniqueDiffOn_Icc ha.pos _ ha.right).eq_deriv _ hd
    ((hasDerivWithinAt_const _ _ _).congr (fun _ ht => he ht) (he ha.right))
  rw [← ha.pull_end w]
  exact ⟨he ha.right, g, hg, neg_eq_zero.mp hz⟩

/-- A nonzero terminal functional detects *some* forcing: it detects
some real smooth velocity propagated forward from a single interior time.
Otherwise, by variation at the endpoint, for every real smooth velocity
`v` it annihilates both `v` and `gen v`. These generate all real smooth
data: subtract `gen` of (0, displacement) to leave a velocity. Contradiction
by density. -/
theorem detect {w : Dual s} (hw : w ≠ 0) : ∃ x : E s,
    (H).Fast x.val ∧ (H).bar x.val = x.val ∧ x.val.1 = 0 ∧
    ∃ t ∈ Ioo 0 D.L, w (D.tailU a s t x) ≠ 0 := by
  by_contra! hn
  have hfast (x : E s) (hx : (H).Fast x.val) (hr : (H).bar x.val = x.val) : w x = 0 := by
    let y : State ι := (0, x.val.1)
    have hy : (H).Fast y := fun q => Y.has_iff.mpr
      ⟨fun _ => HScale.has_zero .., (hx _).y1⟩
    have hb : (H).bar y = y := by
      refine Prod.ext ?_ (congrArg Prod.fst hr)
      change ((H).bar 0).1 = (0 : State ι).1
      exact congrArg Prod.fst (H).bar_zero
    let v : E s := ⟨y, hy s⟩
    obtain ⟨z, hv, hz⟩ := (ha.invis v (hy _) (hn v hy hb rfl)).2
    change z.val = a.gen D.mode D.L y at hv
    have hg : (H).Fast (a.gen D.mode D.L y) := by
      intro q
      simpa using ((ha.valid (q + 1)).op_gen.choose_spec _ ha.right).has (hy _)
    have hf : (H).Fast (x - z).val := by
      rw [HScale.Space.val_sub, hv]
      exact fun q => (hx q).sub (hg q)
    have hm : (H).bar (x - z).val = (x - z).val := by
      rw [HScale.Space.val_sub, hv, HScale.bar_sub, LinearEq.bar_gen, hr, hb]
    have h0 : (x - z).val.1 = 0 := by
      rw [HScale.Space.val_sub, hv]
      exact sub_self x.val.1
    simpa only [clm_sub, hz, sub_zero] using (ha.invis _ (hf _) (hn _ hf hm h0)).1
  refine hw (ContinuousLinearMap.ext (((H).reality s).test_real w (fun x hx => ?_)))
  change x ∈ w.ker
  apply w.isClosed_ker.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨y, h, hf, hr⟩ := fast_approx x hε
  exact ⟨y, hfast y hf (hr hx), by rwa [dist_comm, dist_eq_norm]⟩

end Valid

theorem pulse {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L))
    (ht : t ∈ Ioo 0 L) (hp : 0 < f t) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Periodic g L ∧
      0 < ∫ x in (0 : ℝ)..L, g x * f x := by
  -- Localize in a periodic way via a cosine peaking only at t in [0,L].
  let k := 2 * Real.pi / L
  have hk : 0 < k := by unfold k; positivity
  have he : L * k = 2 * Real.pi := by unfold k; field_simp
  let p (x : ℝ) := Real.cos ((x - t) * k)
  have ps : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have hcpt : IsCompact {x | x ∈ Icc 0 L ∧ f x ≤ 0} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hf continuousOn_const)
      fun _ hx => hx.1
  have peak : 1 ∉ p '' {x | x ∈ Icc 0 L ∧ f x ≤ 0} := by
    rintro ⟨x, ⟨⟨hx, hx'⟩, hn⟩, h⟩
    have h₁ : -(2 * Real.pi) < (x - t) * k := by
      rw [← he, ← neg_mul, mul_lt_mul_iff_left₀ hk]
      linarith only [hx, ht.2]
    have h₂ : (x - t) * k < 2 * Real.pi := by
      rw [← he, mul_lt_mul_iff_left₀ hk]
      linarith only [hx', ht.1]
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt h₁ h₂).mp h
    obtain rfl := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hk.ne')
    exact hp.not_ge hn
  obtain ⟨c, hc, h⟩ := exists_Ioc_subset_of_mem_nhds
    ((hcpt.image ps.continuous).isClosed.isOpen_compl.mem_nhds peak) (exists_lt _)
  let g x := expNegInvGlue (p x - c)
  have hg : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp (ps.sub contDiff_const)
  refine ⟨g, hg, ?_, intervalIntegral.integral_pos hL (hg.continuous.continuousOn.mul hf) ?_ ?_⟩
  · intro x
    simp only [g, p, add_sub_right_comm x L, add_mul, he, Real.cos_add_two_pi]
  · intro x hx
    obtain hxc | hxc := le_or_gt (p x) c
    · have hx0 : g x = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hxc)
      rw [hx0, zero_mul]
    · have hf : 0 < f x := not_le.mp fun hn =>
        h ⟨hxc, Real.cos_le_one _⟩ ⟨x, ⟨Ioc_subset_Icc_self hx, hn⟩, rfl⟩
      exact mul_nonneg (expNegInvGlue.nonneg _) hf.le
  · refine ⟨t, Ioo_subset_Icc_self ht, mul_pos ?_ hp⟩
    exact expNegInvGlue.pos_of_pos (by simpa [p] using sub_pos.mpr hc)

/-- Add a rank-one burst of smooth velocity forcing, with amplitude
measured on the seam. The sign convention below adds the burst to A. -/
theorem Correction.burst (hN : D.Correction N) {y : State ι} (hy : (H).Fast y)
    (hbar : (H).bar y = y) (hy0 : y.1 = 0)
    {l : Dual 1} (hl : ∀ x, l (J 1 x) = conj (l x))
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g D.L) :
    D.Correction (fun x t => N x t + l ((H).pack 1 x) • g t • y) where
  accel x t := by simp [hy0, hN.accel]
  period x t := by beta_reduce; rw [hp, hN.period x t]
  bar x hx t := by
    have e : (H).pack 1 ((H).bar x) = J 1 ((H).pack 1 x) := by
      apply HScale.Space.ext
      rw [hx.bar.pack_val, HScale.reality_conj, hx.pack_val]
    rw [hN.bar _ hx, HScale.bar_add, HScale.bar_smul, HScale.bar_smul_real, e, hl, hbar]
  smooth r s hr := by
    obtain ⟨B, hB, hv⟩ := hN.smooth r s hr
    let R := (l ∘L (H).incl hr).smulRight (⟨y, hy s⟩ : E s)
    refine ⟨_, hB.add (hg.smul (contDiff_const (c := R))), ?_⟩
    intro t x
    have e : (H).pack 1 x.val = (H).incl hr x := HScale.pack_of_val ((H).incl hr x)
    change (B t x).val + g t • l ((H).incl hr x) • y = _
    rw [hv, e, smul_comm]

namespace Valid
include ha hN

/-- Perturb the seam so that the return of the forcing detects w. -/
theorem retune (hs : 1 ≤ s)
    {l : Dual 1} (hl : ∀ x, l (J 1 x) = starRingEnd ℂ (l x))
    {w : Dual s} (hw : w ≠ 0) (hp : ∀ x, w (P s x) = w x) :
    ∃ N', D.Correction N' ∧ ∃ v : E s, w v ≠ 0 ∧
      ∀ x, D.A a N' s x = D.A a N s x + l ((H).incl hs (P s x)) • v := by
  -- Find an instantaneous velocity kick, then weight by a
  -- smooth time pulse to still have detectable return z.
  obtain ⟨y, hy, hbar, hy0, t, ht, hne⟩ := ha.detect hw
  let T (q) := D.tailU a s q y
  have hT : ContinuousOn T (Icc 0 D.L) :=
    cv_cont (f := T) fun _ _ h ht => (ha.fixed.tail s h ht).strong y
  let r := (w (T t))⁻¹
  let f := Complex.reCLM ∘L ((r • w).restrictScalars ℝ)
  have hf : 0 < f (T t) := by
    change 0 < ((w (T t))⁻¹ * w (T t)).re
    rw [inv_mul_cancel₀ hne, Complex.one_re]
    exact zero_lt_one
  obtain ⟨g, hg, hper, hpos⟩ :=
    pulse ha.pos (f.continuous.comp_continuousOn hT) ht hf
  let v (q) := g q • T q
  have hv : ContinuousOn v (uIcc 0 D.L) := by
    rw [uIcc_of_le ha.pos.le]
    exact hg.continuous.continuousOn.smul hT
  let z := ∫ q in (0 : ℝ)..D.L, v q
  let N' := fun x q => N x q + l ((H).pack 1 x) • g q • y.val
  have hn : D.Correction N' := hN.burst hy hbar hy0 hl hg hper
  refine ⟨N', hn, P s z, ?_, ?_⟩
  · rw [hp]
    have hz : 0 < f z := by
      rw [← f.intervalIntegral_comp_comm hv.intervalIntegrable]
      simpa only [v, clm_smul, smul_eq_mul] using! hpos
    change 0 < (r * w z).re at hz
    intro he
    rw [he, mul_zero, Complex.zero_re] at hz
    exact lt_irrefl _ hz
  intro x
  -- Compute the change in corrected return via the integral.
  have kd (x : E s) (q) :
      hn.kick hs s q x = hN.kick hs s q x - l ((H).incl hs x) • g q • y := by
    apply HScale.Space.ext
    rw [hn.kick_val, HScale.Space.val_sub, hN.kick_val]
    unfold N'
    rw [show (H).pack 1 x.val = _ from HScale.pack_of_val ((H).incl hs x), neg_add, sub_eq_add_neg]
    rfl
  have hd (x : E s) :
      hn.kickEnd a hs s x = hN.kickEnd a hs s x - l ((H).incl hs x) • z := by
    have hv' : ContinuousOn (fun q => l ((H).incl hs x) • v q) (uIcc 0 D.L) :=
      hv.const_smul (l ((H).incl hs x))
    rw [ha.kickEnd_apply, ha.kickEnd_apply, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_sub
        ((ha.cont_K hN hs s).clm_apply continuousOn_const).intervalIntegrable
        hv'.intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro q _
    simp only [Correction.K, comp_apply, kd, clm_sub, clm_smul, map_smul_of_tower, v, T]
  rw [ha.app hn hs, ha.app hN hs, hd, ← add_sub_assoc, clm_sub, clm_smul,
    sub_sub_eq_add_sub]
  abel

end Valid

theorem Correction.bottom (D : Drum) : D.Correction (fun (_ : State ι) _ => 0) where
  accel _ _ := rfl
  bar _ _ _ := (H).bar_zero.symm
  period _ _ := rfl
  smooth _ _ _ := ⟨fun _ => 0, contDiff_const, fun _ _ => rfl⟩

-- end internal

include ha in
/-- At a chosen high level with decay, make the seam invertible
by a smoothing real correction. Modify a nullity-minimizer by
a single burst: measure nontrivially on the kernel (by a functional
already bounded at level one), and play a forcing with return
outside the range (via `retune`, testing with a cokernel element).
The new kernel is contained in the old one, and is strictly smaller
because that measurement vanishes on it. -/
public theorem Valid.high_inverse (hs : 1 ≤ s) [DecidableEq ι] (hd : D.Decay a s) :
    ∃ N, D.Correction N ∧ Function.Bijective (D.A a N s) := /-impl-/ by
  obtain ⟨N, hN, hmin⟩ := (measure (fun N => Module.finrank ℂ (D.A a N s).ker)).wf.has_min
    {N | D.Correction N} ⟨_, Correction.bottom D⟩
  change D.Correction N at hN
  let A := D.A a N s
  have hf : Fredholm A 0 := ha.fredholm hN hs hd
  suffices h : Function.Injective A from
    ⟨N, hN, h, hf.injective_iff_surjective.mp h⟩
  by_contra hi
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show A.ker ≠ ⊥ from mt LinearMap.ker_eq_bot.mp hi)
  have : CompleteSpace A.range := hf.closed.completeSpace_coe
  have hr : A.rangeᗮ ≠ ⊥ := by
    rw [Ne, Submodule.orthogonal_eq_bot_iff, LinearMap.range_eq_top]
    exact mt hf.injective_iff_surjective.mpr hi
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  let w := innerSL ℂ z
  have hw : w ≠ 0 :=
    norm_pos_iff.mp (by rw [show ‖w‖ = ‖z‖ from innerSL_apply_norm ..]; exact norm_pos_iff.mpr hz0)
  have annih (y) : w (A y) = 0 := (Submodule.mem_orthogonal' _ _).mp hz _ ⟨y, rfl⟩
  have hp (y) : w (P s y) = w y := by
    rw [eq_comm, ← sub_eq_zero, ← clm_sub, ← ha.outside hN hs]
    exact annih _
  obtain ⟨l, hlx, hl⟩ := Reality.detect _ norm_conj ((H).incl hs x)
    ((H).incl_injective hs |>.ne hx0 |>.trans_eq (clm_zero _))
  obtain ⟨N', hn, v, hv, he⟩ := ha.retune hN hs hl hw hp
  have ker {y} (hy : D.A a N' s y = 0) :
      A y = 0 ∧ l ((H).incl hs (P s y)) = 0 := by
    rw [he] at hy
    have hz := congrArg w hy
    rw [clm_add, clm_smul, annih, clm_zero, zero_add] at hz
    have h0 := (smul_eq_zero.mp hz).resolve_right hv
    rw [h0, zero_smul, add_zero] at hy
    exact ⟨hy, h0⟩
  have := hf.finite_ker
  apply hmin N' hn
  suffices hlt : (D.A a N' s).ker < A.ker from Submodule.finrank_lt_finrank_of_lt hlt
  refine ⟨fun _ h => (ker h).1, fun h => hlx ?_⟩
  have h0 := (ker (h hx)).2
  rwa [ha.ker hN hs x hx] at h0

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Drum
