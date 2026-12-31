module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAuxBlock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowSettingsCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveRecipeEBlockCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.BlockOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetsCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport

-- internal

/-!
# X, C feedback compilation (V E1)

Here:

* Generic compiler: sensor depends on spacetime jet and original
  sensor; actuator likewise (but can use a derivative of the original
  actuator). Validity + convergence together; also seam for channels,
  and residual given identification of readings.
* `Frozen`: readings, supports.
* `BlockOK`: conclusions for both systems (`x_*` and `c_*`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

noncomputable section
open scoped PolyRel.Tactic
set_option autoImplicit false
open scoped Accelerate FastAdditive

-- begin internal

/-! ## Compiler -/

section
namespace AuxCompile
open Set Wave

/-- Pointwise maps constructing the block's local coefficients and
acting on each feedback channel (indexed by ι for sensor input, E for
actuator output). Block unknowns take values in X 4. -/
structure Compiler (ι E : Type) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  eqn : Inp ℝ → Coeff (Fin 4)
  sense : Inp ℝ × (ι → ℝ) → Option (Fin 4) → X 4
  act : Inp ℝ × E × Four E → X 4
  wp_eq j : (eqn j).p = wp j.g
  regular {j} (ht : Temporal (unpack j.g)) :
    CAt ⊤ eqn j ∧ (∀ p, CAt ⊤ sense (j, p)) ∧ (∀ q, CAt ⊤ act (j, q))
  silent j : sense (j, 0) = 0
  linear j : IsLinearMap ℝ (fun a => act (j, a))

namespace Compiler

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Compiler ι E)

abbrev DataF := X 4 → Inp ℝ

def lf (j : DataF) (c : Channel ι E) : LF (Fin 4) where
  sensor x := A.sense (j x, c.sensor x)
  act x := A.act (j x, c.act x, grad4 c.act x)

def block (j : DataF) (L : List (Channel ι E)) : LinearBlock (Fin 4) where
  eqn := A.eqn ∘ j
  channels := L.map (A.lf j)

variable {j : DataF} {c : Channel ι E}

lemma sensor_ts : tsupport (A.lf j c).sensor ⊆ tsupport c.sensor :=
  closure_mono (fun x hx h => hx (show A.sense (_, c.sensor x) = _ by rw [h, A.silent]))

lemma act_ts : tsupport (A.lf j c).act ⊆ tsupport c.act := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra h
  have hp : grad4 c.act x = 0 := funext fun i => pds_eq_zero_of_notMem_tsupport [i] h
  apply hx
  change A.act (_, c.act x, _) = _
  rw [hp, image_eq_zero_of_notMem_tsupport h]
  exact (A.linear _).map_zero

variable {k l : ℕ∞} {d : ℝ} {D : Set (X 4)} {L : List (Channel ι E)}

lemma interior_ts (h : ∀ c ∈ L, Channel.Good c k (interior D) d) :
    ∀ f ∈ (A.block j L).channels, tsupport f.act ⊆ interior D := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
  exact A.act_ts.trans (h c hc).actSupp

lemma inside (h : ∀ c ∈ L, Channel.Good c k (interior D) d) :
    (A.block j L).Internal D :=
  fun f hf => (closure_mono inter_subset_left).trans (A.interior_ts h f hf)

lemma seam {B t u} (h : ∀ c ∈ L, Channel.Good c k (interior (cyl B t u)) d)
    (he : JetsSeam l B t u (A.block j L).eqn) :
    (A.block j L).Seam l B t u := by
  refine ⟨he, fun f hf w _ x _ => ?_⟩
  have hz (r : ℝ) (hr : r ∉ Ioo t u) : pds w f.act (X.cons r x) = 0 :=
    pds_eq_zero_of_notMem_tsupport w fun hx =>
      hr (BlockOK.time_interior _ (A.interior_ts h f hf hx))
  rw [hz _ (by simp), hz _ (by simp)]

lemma lf_valid (hc : c.Good k (interior D) d) (hd : 0 < d)
    (hs : COn l (A.lf j c).sensor D) (ha : COn l (A.lf j c).act D) :
    (A.lf j c).Valid l D := by
  have hsupp := A.sensor_ts (j := j) (c := c)
  refine ⟨?_, hc.sensorCompact.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans hc.sensorSupp, ha, ?_⟩
  · exact contDiff_of_tsupport fun x hx => hs x (interior_subset (hc.sensorSupp (hsupp hx)))
  · intro x hx y _ hy
    exact (lt_add_of_pos_right _ hd).trans_le (hc.delay x (hsupp hx) y
      (A.act_ts (subset_closure hy)))

/-- With coefficient inputs converging and channel list fixed, obtain
convergence *and* validity for the compiled block in the limit. -/
lemma cv (h : ∀ c ∈ L, Channel.Good c k (interior D) d)
    (hd : 0 < d) (hl : l+1 ≤ k) (ht : ∀ x ∈ D, Temporal (unpack (j x).g))
    {L' : ℋ (List (Channel ι E))} {j' : ℋ DataF}
    (hL : Ev (L' = L)) (hj : JetsCv l D j' j) :
    BlockCv l D (A.block j' L') (A.block j L) ∧ (A.block j L).Valid l D := by
  have he : JetsCv l D (A.block j' L').eqn (A.block j L).eqn :=
    fun x hx y hy xy => (hj x hx y hy xy).smooth ((A.regular (ht y hy)).1.lower le_top)
  let R (c' : ℋ (Channel ι E)) c :=
    JetsCv l D (A.lf j' c').sensor (A.lf j c).sensor ∧
    JetsCv l D (A.lf j' c').act (A.lf j c).act
  have hc (c) (hc : c ∈ L) : R c c := by
    have hl' := le_self_add.trans hl
    constructor
    · intro x hx y hy xy
      have hv := (CvJet.fixed (h _ hc).sensorCD.contDiffAt xy).lower hl'
      exact ((hj x hx y hy xy).prodMk hv).smooth
        (((A.regular (ht y hy)).2.1 _).lower le_top)
    · intro x hx y hy xy
      have hv := CvJet.fixed (h _ hc).actCD.contDiffAt xy
      have hp : CvJet l (grad4 c.act) x (grad4 c.act) y := .pi fun i => hv.pd i hl
      exact ((hj x hx y hy xy).prodMk ((hv.lower hl').prodMk hp)).smooth
        (((A.regular (ht y hy)).2.2 _).lower le_top)
  refine ⟨⟨he, ?_⟩, he.smooth, ?_, ?_⟩
  · have hc' : CvList R L' L := (CvList.const _ hc).congr (hL.mono Eq.symm)
    exact hc'.map_mem (A.lf j') (A.lf j) (fun _ _ h _ _ => h)
  · intro x hx
    change (A.eqn _).p.Good
    rw [A.wp_eq]
    exact wp_good (ht x hx)
  · intro f hf
    obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hf
    exact A.lf_valid (h c hm) hd (hc c hm).1.smooth (hc c hm).2.smooth

def input (s : Settings) (g : TenF) := (s.law.freeze g).input g

variable {s : Settings} {g : TenF}

lemma compile (h : BlockOK k D s g) (hl : l + 2 ≤ k)
    {s' : ℋ Settings} {g' : ℋ TenF} (h' : Ev (BlockOK k D s' g'))
    (hs : SettingsCv k D s' s) (hg : JetsCv k D g' g)
    (hd : 0 < d) (hc : ∀ c ∈ L, Channel.Good c k (interior D) d)
    {L' : ℋ (List (Channel ι E))} (hL : Ev (L' = L)) :
    BlockCv l D (A.block (input s' g') L') (A.block (input s g) L) ∧
    (A.block (input s g) L).Valid l D := by
  have h2 : l+1+1 ≤ k := by rw [add_assoc]; exact hl
  have h1 := le_self_add.trans h2
  refine A.cv (j := input s g) (j' := input s' g') hc hd h1 h.temporal hL ?_
  have hf := (h.of_le h1).cv_frozen (hs.lower h1) (hg.lower h1) (h'.mono fun a => a.of_le h1)
  intro x hx y hy xy
  exact Frozen.input_cvJet ((hg x hx y hy xy).lower hl) (hf x hx y hy xy)

lemma valid (h : BlockOK k D s g) (hl : l + 2 ≤ k) (hd : 0 < d)
    (hc : ∀ c ∈ L, Channel.Good c k (interior D) d) :
    (A.block (input s g) L).Valid l D :=
  (A.compile h hl (Ev.const_iff.mpr h) (.fixed h.base)
    (.fixed h.field) hd hc (Ev.const_iff.mpr rfl)).2

/-- If the reading on v corresponds to an original reading on u,
the block residual agrees with the one using the original channels,
applying A.act once to their combined response. -/
lemma resid (hc : ∀ c ∈ L, Channel.Good c k (interior D) d) (hk : 1 ≤ k)
    (v : VecF) (u : X 4 → ι → ℝ)
    (hr : ∀ c, (A.lf j c).read v (pd 0 v) = c.read u) (x : X 4) :
    (A.block j L).resid v x =
      pd 0 (pd 0 v) x - (A.eqn (j x)).acc v x -
      A.act (j x, response L u x, grad4 (response L u) x) := by
  have he : (response L u x, grad4 (response L u) x) =
      ∑ i, (L.get i).read u • ((L.get i).act x, grad4 (L.get i).act x) := by
    rw [response_sum]
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp [Finset.sum_apply, Prod.fst_sum]
    · simp only [Prod.snd_sum, Finset.sum_apply]
      refine pd_channel_sum _ _ _ _ (fun i => ?_)
      exact CAt.diff (hc _ (L.get_mem i)).actCD.contDiffAt hk
  change _ - (_ + (A.block j L).force v (pd 0 v) x) = _
  rw [← sub_sub, he]
  let T := IsLinearMap.mk' _ (A.linear (j x))
  change _ = _ - T _
  congr 1
  rw [map_sum]
  unfold LinearBlock.force block
  conv_lhs => rw [← List.ofFn_get L]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  funext z
  rw [LF.force, hr, smul_eq_mul, mul_comm]
  rfl

end Compiler

/-! Compilation maps reproducing `Settings.{x,c}Block` definitionally. -/

def Xmap : Compiler IdS (X 4) where
  eqn := Inp.xCoeff
  sense p k i :=
    let v : Option (Fin 4) → X 4 := Pi.single k (Pi.single i 1)
    dotProduct p.2 (Raw.J p.1.g p.1.p p.1.z (v none) (fun l => v (some l)))
  act p := (-p.1.r) • Raw.mv p.1.u p.2.1
  wp_eq _ := rfl
  regular {j} ht := by
    refine ⟨Inp.xCoeff_cAt ht, fun p => ?_, fun q => ?_⟩
    · dsimp only; polysmooth
    · have hj := Inp.good_of_temporal (j := j) ht
      have hu := (Inp.smooth_u hj.1).comp (j, q) contDiffAt_fst
      have hr := (Inp.smooth_r hj).comp (j, q) contDiffAt_fst
      polysmooth
  silent _ := by funext k i; exact zero_dotProduct _
  linear _ := by dsimp only; polylinear

def Cmap : Compiler (Fin 4) (Ten ℝ) where
  eqn := Inp.cCoeff
  sense p := Pi.single none p.2
  act p :=
    let j := p.1
    (2 * j.r) • Raw.div j.u (Raw.gamma j.u (Raw.physD j.g j.p j.z)) p.2.1 p.2.2
  wp_eq _ := rfl
  regular {j} ht := by
    refine ⟨Inp.cCoeff_cAt ht, fun p => ?_, fun q => ?_⟩
    · rw [← ContinuousLinearMap.single_apply ℝ (fun _ => X 4) none]
      unfold CAt; fun_prop
    · have hj := Inp.good_of_temporal (j := j) ht
      have hu := (Inp.smooth_u hj.1).comp (j, q) contDiffAt_fst
      have hr := (Inp.smooth_r hj).comp (j, q) contDiffAt_fst
      polysmooth
  silent _ := by simp
  linear _ := by dsimp only; polylinear

end AuxCompile
end

-- end internal

public section

open Set Wave
open AuxCompile -- internal

/-! ## Sensor / actuator identities -/

namespace Frozen

variable (s : Frozen) (g : TenF) (a : TenF) (b : VecF)

theorem xSensor_jet (x : X 4) (j : Option (Fin 4) → X 4) :
    ∑ k, dotProduct (s.xSensor g a x k) (j k) = dotProduct (a x) (s.JJet g x j) := /-impl-/ by
  let L := fun v => dotProduct (a x) (s.JJet g x v)
  have hl : IsLinearMap ℝ L := by unfold L JJet; polylinear
  let T := IsLinearMap.mk' _ hl
  have hj : j = ∑ k, ∑ i, j k i • Pi.single k (Pi.single i 1) := by
    ext k i
    simp [Pi.single_apply, ite_apply, -Fintype.sum_option]
  change _ = T j
  conv_rhs => rw [hj]
  simp_rw [map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem xSensor_ts : tsupport (s.xSensor g a) ⊆ tsupport a := /-impl-/
  Xmap.sensor_ts (j := s.input g) (c := ⟨a, 0⟩)

theorem xAct_ts : tsupport (xAct g b) ⊆ tsupport b := /-impl-/
  Xmap.act_ts (j := (0 : Frozen).input g) (c := ⟨0, b⟩)

theorem cSensor_ts : tsupport (cSensor b) ⊆ tsupport b := /-impl-/
  Cmap.sensor_ts (j := 0) (c := ⟨b, 0⟩)

theorem cAct_ts : tsupport (s.cAct g a) ⊆ tsupport a := /-impl-/
  Cmap.act_ts (j := s.input g) (c := ⟨0, a⟩)

theorem xLF_read (c : Channel IdS (X 4)) (v : VecF) :
    (s.xLF g c).read v (pd 0 v) = c.read (s.J g v) := /-impl-/ by
  unfold LF.read Channel.read
  congr 1
  funext x
  refine (s.xSensor_jet _ _ _ _).trans ?_
  suffices s.JJet g x (jet v (pd 0 v) x) = s.J g v x from congrArg _ this
  unfold JJet J
  congr 1
  funext k
  cases k using Fin.cases <;> rfl

theorem cLF_read (c : Channel (Fin 4) (Ten ℝ)) (v : VecF) :
    (s.cLF g c).read v (pd 0 v) = c.read v := /-impl-/ by
  unfold LF.read Channel.read
  congr 1
  funext x
  simp [cLF, cSensor, Fintype.sum_option, jet]

end Frozen

/-! ## Compiled blocks -/

theorem Settings.xBlock_prin (s : Settings) (g : TenF) :
    (s.xBlock g).eqn.prin = fun x => wp (g x) :=
  rfl

theorem Settings.cBlock_prin (s : Settings) (g : TenF) :
    (s.cBlock g).eqn.prin = fun x => wp (g x) :=
  rfl

namespace BlockOK

variable {k l : ℕ∞} {D : Set (X 4)} {s : Settings} {g : TenF}

theorem x_valid (h : BlockOK k D s g) (hl : l + 2 ≤ k) :
    (s.xBlock g).Valid l D := /-impl-/ by
  obtain ⟨_, hd, hc⟩ := h.channels
  exact Xmap.valid h hl hd hc.gauge

theorem c_valid (h : BlockOK k D s g) (hl : l + 2 ≤ k) :
    (s.cBlock g).Valid l D := /-impl-/ by
  obtain ⟨_, hd, hc⟩ := h.channels
  exact Cmap.valid h hl hd hc.constraint

-- `hk` kept for uniformity, not necessary.

theorem x_internal (h : BlockOK k D s g) (hk : 2 ≤ k) :
    (s.xBlock g).Internal D := /-impl-/ by
  obtain ⟨_, _, hc⟩ := (h.of_le hk).channels
  exact Xmap.inside (j := (s.law.freeze g).input g) hc.gauge

theorem c_internal (h : BlockOK k D s g) (hk : 2 ≤ k) :
    (s.cBlock g).Internal D := /-impl-/ by
  obtain ⟨_, _, hc⟩ := (h.of_le hk).channels
  exact Cmap.inside (j := (s.law.freeze g).input g) hc.constraint

/-! ### Residual identification on fields -/

theorem x_resid (h : BlockOK k D s g) (hk : 2 ≤ k) {f : VecF} (hf : COn 2 f D) :
    EqOn ((s.xBlock g).resid f) (s.law.xF g f) D := /-impl-/ by
  intro x hx
  obtain ⟨_, _, hc⟩ := h.channels
  refine (Xmap.resid (j := (s.law.freeze g).input g)
    hc.gauge ((by decide : (1 : ℕ∞) ≤ 2).trans hk) f (s.law.J g f)
    (fun c => Frozen.xLF_read (s.law.freeze g) g c f) x).trans ?_
  have hb : Raw.b (s.law.ia (s.law.J g f) x) = response s.gauge (s.law.J g f) x :=
    congrArg Raw.b (hc.auxCh_formula (s.law.J g f) x)
  rw [Law.xF, ← sub_neg_eq_add, ← neg_smul]
  exact congrArg₂ (· - ·) ((s.law.freeze g).xF_eq_acc (h.temporal x hx) (hf x hx)).symm
    (congrArg (fun v => (-normalizer (g x)) • Raw.mv (invTen (g x)) v) hb.symm)

theorem c_resid (h : BlockOK k D s g) (hk : 2 ≤ k) {f : VecF} (hf : COn 2 f D) :
    EqOn ((s.cBlock g).resid f) (s.law.cF g f) D := /-impl-/ by
  intro x hx
  obtain ⟨_, _, hc⟩ := h.channels
  refine (Cmap.resid (j := (s.law.freeze g).input g)
    hc.constraint ((by decide : (1 : ℕ∞) ≤ 2).trans hk) f f
    (fun c => Frozen.cLF_read (s.law.freeze g) g c f) x).trans ?_
  rw [Law.cF]
  exact congrArg₂ (· - ·) ((s.law.freeze g).cF_eq_acc (h.temporal x hx) (hf x hx)).symm rfl

/-! ### Convergence -/

section

-- Compactness retained for compatibility.

set_option linter.unusedVariables false

theorem x_cv (h : BlockOK k D s g) (hl : l + 2 ≤ k) (hc : IsCompact D)
    {s' : ℋ Settings} {g' : ℋ TenF} (h' : Ev (BlockOK k D s' g'))
    (hs : SettingsCv k D s' s) (hg : JetsCv k D g' g) :
    BlockCv l D (s'.xBlock g') (s.xBlock g) := /-impl-/ by
  clear hc
  obtain ⟨_, hd, hc⟩ := h.channels
  exact (Xmap.compile h hl h' hs hg hd hc.gauge
    (hs.same.mono fun a => a.gauge)).1

theorem c_cv (h : BlockOK k D s g) (hl : l + 2 ≤ k) (hc : IsCompact D)
    {s' : ℋ Settings} {g' : ℋ TenF} (h' : Ev (BlockOK k D s' g'))
    (hs : SettingsCv k D s' s) (hg : JetsCv k D g' g) :
    BlockCv l D (s'.cBlock g') (s.cBlock g) := /-impl-/ by
  clear hc
  obtain ⟨_, hd, hc⟩ := h.channels
  exact (Cmap.compile h hl h' hs hg hd hc.constraint
    (hs.same.mono fun a => a.constraint)).1

end

/-! ### Periodic case: extension of coefficients, seam conditions -/

variable {B : Set (X 3)} {t L : ℝ}
    (h : BlockOK k (cyl B t (t + L)) s g) (hl : l + 2 ≤ k)
    (hL : 0 < L) (hs : s.Periodic L) (hs' : s.ScaleEnds t (t + L))
    (hg : Function.Periodic g (X.cons L 0))
include h hl hL hs hs' hg

theorem x_periodic :
    let a := ((s.repeated t L).freeze g).xWave g
    COn l a {x | x.tail ∈ B} ∧ Function.Periodic a (X.cons L 0) ∧
    EqOn (s.xBlock g).eqn a (cyl B t (t + L)) := /-impl-/
  (h.input_periodic hL hs hs' hg Inp.xCoeff (h.x_valid hl).eqnCD).1

theorem c_periodic :
    let a := ((s.repeated t L).freeze g).cWave g
    COn l a {x | x.tail ∈ B} ∧ Function.Periodic a (X.cons L 0) ∧
    EqOn (s.cBlock g).eqn a (cyl B t (t + L)) := /-impl-/
  (h.input_periodic hL hs hs' hg Inp.cCoeff (h.c_valid hl).eqnCD).1

theorem x_seam :
    (s.xBlock g).Seam l B t (t + L) := /-impl-/ by
  obtain ⟨_, _, hc⟩ := h.channels
  exact Xmap.seam (j := (s.law.freeze g).input g) hc.gauge
    (h.input_periodic hL hs hs' hg Inp.xCoeff (h.x_valid hl).eqnCD).2

theorem c_seam :
    (s.cBlock g).Seam l B t (t + L) := /-impl-/ by
  obtain ⟨_, _, hc⟩ := h.channels
  exact Cmap.seam (j := (s.law.freeze g).input g) hc.constraint
    (h.input_periodic hL hs hs' hg Inp.cCoeff (h.c_valid hl).eqnCD).2

end BlockOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
