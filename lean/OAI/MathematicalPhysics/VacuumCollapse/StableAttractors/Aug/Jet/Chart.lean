module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Tangency
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PlayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRawCusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Probe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# The local observation map

Part of the implementation of BasicReal, Seam, TangencyAPI. Here we
differentiate the alignment and snapshot operations (including the full
cusp field). Explicit models LG, LC, LT are our local formulas for
linG, linCusp and linTail. They give both

* ambient germ expressions, so we can algebraically combine
  snapshots even at singletons; and
* derivatives along smooth plots through representatives of the
  same play on regions of unique differentiation.

In LC the cusp enters only through a finite-order smooth function
with profiles as parameters (the operation is linear in admissible
profiles). Importantly, LC vanishes to high order at the focus. See
Match and Variation for applications to seam jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open StableAttractors.Extensions
open scoped Source.Config

open Set _root_.Filter Topology
open Cyl
open Source (Config Slots Pose Valid)

variable {c : Config} {p q : Play c} {u v : Feed ℝ} {x y : Run c ℝ}
  {I : Set ℝ} {k : ℕ} {z : X 4} {t : ℝ}

/-! ## Common bounds and local domains -/

lemma level [c.Ready] {u : Feed ℝ} (h : u.Good c) : (mid c : ℝ) < Source.m u.rates := by
  have hn : (mid c : ℝ) + 10 ≤ c.r := by exact_mod_cast (c.wave_sizes).2.2.1
  linarith only [hn, (abs_lt.mp h.near).1, h.rates.m_bounds.1]

lemma slab_in (p : Play c) {w : X 3} (hw : w ∈ p.slice t) (ht : t ∈ I) :
    X.cons t w ∈ p.slab I := ⟨hw, by simpa⟩

lemma lab_in (p : Play c) (hz : z ∈ p.slab I) : p.phi z ∈ p.lab I :=
  mem_image_of_mem _ hz

/-- Common local assumptions. No settings, periodicity or equations required. -/
structure Base (p : Play c) (I : Set ℝ) (k : ℕ) : Prop where
  stage : p.Valid
  feed : p.feed.Good c
  ok : p.Ok I
  reg : p.Reg I k p.path
  lo : c.W ≤ k
  hi : k ≤ mid c

variable [c.Ready]

lemma sol_base (hv : p.Valid) (hg : p.feed.Good c) (hp : p.Sol I) : Base p I c.W :=
  ⟨hv, hg, hp.ok, hp.reg, le_rfl, c.W_mid⟩

lemma solves_base (hv : p.Valid) (hg : p.feed.Good c) (hp : p.Solves) (I) : Base p I (mid c) :=
  ⟨hv, hg, hp.sol.ok.mono (subset_univ _), hp.reg.mono (subset_univ _), c.W_mid, le_rfl⟩

lemma host_base (hp : p.Host) (I) : Base p I (mid c) :=
  solves_base hp.stage hp.feed hp.solves I

namespace Base
variable (b : Base p I k)
include b

lemma one : 1 ≤ (k : ℕ∞) := by budget c [b.lo]

omit [c.Ready] in
lemma focus_mem (ht : t ∈ I) : X.cons t focus ∈ p.slab I :=
  slab_in p (b.stage.ray t) ht

omit [c.Ready] in
lemma ray_mem (ht : t ∈ I) : p.ray t ∈ p.lab I :=
  lab_in p (b.focus_mem ht)

omit [c.Ready] in
lemma preg (hz : z 0 ∈ I) : CAt k p.phi z :=
  Source.chart_reg (b.reg.slots _ hz).fst.fst (b.ok.pose _ hz)

omit [c.Ready] in
lemma greg (hz : z ∈ p.slab I) : CAt k p.G z :=
  (b.reg.g _ (lab_in p hz)).chain (b.preg hz.2)

lemma lab_unique (hd : UniqueDiffOn ℝ (p.slab I)) : UniqueDiffOn ℝ (p.lab I) := by
  refine hd.image (fun z hz => ((b.preg hz.2).diff b.one).hasFDerivAt.hasFDerivWithinAt) ?_
  intro z hz
  have hj : 0 < (jac p.phi z).det :=
    Source.chart_det (((b.reg.slots _ hz.2).lower b.one).fst.fst) (b.ok.pose _ hz.2)
  rw [← funext (jac_mv p.phi z)]
  exact (Mat.mv_surjective hj.ne').denseRange

end Base

/-! ## Alignment. Formulas local on ambient germs -/

section
omit [c.Ready]

-- CAt.chain with argument order for inference; unlike thenPost also uses expected type.

lemma chain {j} {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : E} {f : E → F} (hf : CAt j f s) {g : F → G} (hg : CAt j g (f s)) :
    CAt j (fun a => g (f a)) s := hg.chain hf

lemma time_reg {j} {z : X 4} : CAt j (fun y => y 0) z :=
  CAt.pi_iff.mp contDiffAt_id 0

lemma focus_reg {j} {t} : CAt j (fun a => X.cons a focus) t :=
  contDiffAt_id.xcons contDiffAt_const

-- More specific type class paths than HasDerivAt.prodMk for speed.

lemma dprod {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F} {x : E} {y : F}
    (h : HasDerivAt f x 0) (h' : HasDerivAt g y 0) :
    HasDerivAt (fun r => (f r, g r)) (x, y) 0 := h.prodMk h'

/-- Spatial frame change as a function of pose and point. -/
def P (a : Pose c × X 4) : X 4 := X.cons (a.2 0) (a.1.fwd (X.tail a.2))

def poseL (c : Config) : Slots c →L[ℝ] Pose c :=
  (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)

lemma P_reg {s : Pose c} (hs : s.Valid) (z) : CAt ⊤ P (s, z) := by
  refine (time_reg.comp _ contDiffAt_snd).xcons ?_
  exact chain (s := (s, z)) (contDiffAt_fst.prodMk contDiffAt_snd.xtail)
    (hs.smooth_fwd (X.tail z))

def LP (p : Play c) (x : Run c ℝ) (z : X 4) : X 4 :=
  fderiv ℝ P (p.pose (z 0), z) ((x.slots (z 0)).1.1, 0)

def LG (p : Play c) (x : Run c ℝ) (z : X 4) :=
  x.g (p.phi z) + fderiv ℝ p.g (p.phi z) (LP p x z)

def test (p : Play c) (u) (x) (r : ℝ) :=
  p.withVars (p.feed + r • u) (p.path + r • x)

lemma test_zero (p : Play c) (u x) : test p u x 0 = p := by
  simp [test, Play.withVars]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smul_deriv {f : ℝ → E} (hf : ContinuousAt f 0) :
    HasDerivAt (fun r => r • f r) (f 0) (0 : ℝ) := by
  refine hasDerivAt_iff_tendsto_slope.mpr (hf.continuousWithinAt.tendsto.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
  simp [slope, hr]

lemma line_phi (hs : (p.pose (z 0)).Valid) (u x) :
    HasDerivAt (fun r => (test p u x r).phi z) (LP p x z) 0 :=
  ((P_reg hs z).diff le_top).along_path
    (dprod (hasDerivAt_affine (p.pose (z 0)) (x.slots (z 0)).1.1 0) (hasDerivAt_const _ z)) (by simp)

lemma line_G (hs : (p.pose (z 0)).Valid) (hg : DifferentiableAt ℝ p.g (p.phi z))
    (hx : ContinuousAt x.g (p.phi z)) (u) :
    HasDerivAt (fun r => (test p u x r).G z) (LG p x z) 0 := by
  have hp := line_phi hs u x
  have h : ContinuousAt (fun r => x.g ((test p u x r).phi z)) 0 :=
    ContinuousAt.comp (by rw [test_zero]; exact hx) hp.continuousAt
  have hd := smul_deriv h
  rw [test_zero] at hd
  rw [LG, add_comm]
  exact (hg.along_path hp (by rw [test_zero])).add hd

lemma LG_add (p : Play c) (x y z) : LG p (x+y) z = LG p x z + LG p y z := by
  simp only [LG, LP, Run.g, Run.slots, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  have H (v w : Pose c) : (v+w, (0 : X 4)) = (v, 0)+(w, 0) := by simp
  rw [H, map_add, map_add]
  exact add_add_add_comm _ _ _ _

lemma LG_smul (p : Play c) (r : ℝ) (x z) : LG p (r • x) z = r • LG p x z := by
  simp only [LG, LP, Run.g, Run.slots, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
  have H (v : Pose c) : (r • v, (0 : X 4)) = r • (v, 0) := by simp
  rw [H, map_smul, map_smul, smul_add]

lemma LG_congr (he : p.Same I x y) (hz : z ∈ p.slab I) : LG p x z = LG p y z := by
  rw [LG, LG, LP, LP, he.slots hz.2, he.g (lab_in p hz)]

end

namespace Base
variable (b : Base p I k) {j : ℕ} (hx : p.Reg I j x)
include b hx

lemma line_G_germ (hz : z ∈ p.slab I) (u) :
    ∀ᶠ w in 𝓝 z, HasDerivAt (fun r => (test p u x r).G w) (LG p x w) 0 := by
  have hp := (b.preg hz.2).continuousAt
  have hs := (chain (s := z) time_reg (b.reg.slots _ hz.2)).fst.fst.continuousAt
  filter_upwards [hs.eventually (b.ok.pose _ hz.2).eventually,
    hp.eventually (b.reg.g _ (lab_in p hz)).ev_nat,
    hp.eventually (hx.g _ (lab_in p hz)).ev_nat] with w hv hg hw
  exact line_G hv (hg.diff b.one) hw.continuousAt u

lemma LG_eq (hz : z ∈ p.slab I) : p.linG x =ᶠ[𝓝 z] LG p x :=
  (b.line_G_germ hx hz 0).mono fun _ h => h.deriv

omit [c.Ready] in
lemma LP_reg (hj : j ≤ k) (hz : z 0 ∈ I) : CAt j (LP p x) z := by
  have h1 := (chain (s := z) time_reg ((b.reg.slots _ hz).lower (by exact_mod_cast hj :
    (j : ℕ∞) ≤ k))).fst.fst.prodMk contDiffAt_id
  exact (chain h1 ((P_reg (b.ok.pose _ hz) z).fderiv_c le_top)).clm_apply
    ((chain (s := z) time_reg (hx.slots _ hz)).fst.fst.prodMk contDiffAt_const)

omit [c.Ready] in
lemma LG_reg (hj : j+1 ≤ k) (hz : z ∈ p.slab I) : CAt j (LG p x) z := by
  have hj' := Nat.le_of_succ_le hj
  have hp := (b.preg hz.2).lower (by exact_mod_cast hj' : (j : ℕ∞) ≤ k)
  exact (chain hp (hx.g _ (lab_in p hz))).add
    ((chain hp ((b.reg.g _ (lab_in p hz)).fderiv_c (by exact_mod_cast hj))).clm_apply
    (b.LP_reg hx hj' hz.2))

lemma linG_reg (hj : j+1 ≤ k) (hz : z ∈ p.slab I) : CAt j (p.linG x) z :=
  (b.LG_reg hx hj hz).congr (b.LG_eq hx hz)

end Base

/-! ## The cusp field as a finite-order smooth model -/

open JointModel

def LA (p : Play c) (u : Feed ℝ) (x : Run c ℝ) (z : X 4) : Args c :=
  ((LG p x (X.cons (z 0) focus), x.slots (z 0), u.rates), 0)

def LC (p : Play c) (u : Feed ℝ) (x) (z) :=
  fderiv ℝ (C p.L p.profile) (A p z) (LA p u x z) + C p.L u.profile (A p z)

section
omit [c.Ready]

lemma C_add {a : Args c} {L} (hl : 0 < L) (hv : Source.Good c a.1.2.2)
    {f g} (hf : Valid f) (hg : Valid g) :
    C L (f+g) a = C L f a + C L g a :=
  Source.cusp_add hv hl (hf.playlist.lower le_top) (hg.playlist.lower le_top)

lemma C_smul {a : Args c} {L} (hl : 0 < L) (hv : Source.Good c a.1.2.2)
    {f} (hf : Valid f) (r : ℝ) :
    C L (r • f) a = r • C L f a :=
  Source.cusp_smul hv hl (hf.playlist.lower le_top) r

lemma C_zero (a : Args c) (L) : C L 0 a = 0 :=
  Source.cusp_zero

lemma LC_add (hs : p.Valid) (hf : p.feed.Good c) (hu : Valid u.profile) (hv : Valid v.profile)
    (x y z) : LC p (u+v) (x+y) z = LC p u x z + LC p v y z := by
  have ha : LA p (u+v) (x+y) z = LA p u x z + LA p v y z := by
    unfold LA; rw [LG_add]; exact Prod.ext rfl (zero_add _).symm
  unfold LC
  rw [ha, map_add, show (u+v).profile = u.profile+v.profile from rfl,
    C_add hs.pos (a := A p z) hf.rates hu hv, add_add_add_comm]

lemma LC_smul (hs : p.Valid) (hf : p.feed.Good c) (hu : Valid u.profile)
    (r : ℝ) (x z) : LC p (r • u) (r • x) z = r • LC p u x z := by
  have ha : LA p (r • u) (r • x) z = r • LA p u x z := by
    unfold LA; rw [LG_smul]; exact Prod.ext rfl (smul_zero _).symm
  unfold LC
  rw [ha, map_smul, show (r • u).profile = r • u.profile from rfl,
    C_smul hs.pos (a := A p z) hf.rates hu, smul_add]

end

namespace Base
variable (b : Base p I k)
include b

lemma C_reg {f} (hf : Valid f) (hz : z 0 ∈ I) : CAt (mid c) (C p.L f) (A p z) :=
  Source.cusp_reg (g := fun a : Args c => a.1.1) (s := fun a => a.1.2.1)
    (v := fun a => a.1.2.2) (φ := fun _ _ => f) (L := fun _ => p.L)
    (t := fun a => a.2 0) (x := fun a => X.tail a.2) (p := A p z)
    (b.ok.temporal _ (b.ray_mem hz)) (b.ok.pose _ hz) b.feed.rates b.stage.pos
    (fun _ => level b.feed)
    contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd contDiffAt_const
    ((hf.playlist.lower le_top).cue _) (chain contDiffAt_snd time_reg)
    contDiffAt_snd.xtail

lemma C_flat {f} (hf : Valid f) (hz : z 0 ∈ I) (he : X.tail z = focus) :
    JEq (A p z) (mid c) (C p.L f) 0 := by
  refine ⟨b.C_reg hf hz, CAt.const _, fun w hw => ?_⟩
  change _ = pds w (fun _ => 0) _
  rw [pds_zero]
  exact Source.cusp_flat (g := fun a : Args c => a.1.1) (s := fun a => a.1.2.1)
    (v := fun a => a.1.2.2) (φ := fun _ _ => f) (L := fun _ => p.L)
    (t := fun a => a.2 0) (x := fun a => X.tail a.2) (p := A p z)
    (b.ok.temporal _ (b.ray_mem hz)) (b.ok.pose _ hz) b.feed.rates b.stage.pos
    (fun _ => level b.feed)
    contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd contDiffAt_const
    ((hf.playlist.lower le_top).cue _) (chain contDiffAt_snd time_reg)
    contDiffAt_snd.xtail
    (by change X.tail (X.tail z - focus) = _; simp [he]) w (by exact_mod_cast hw)

omit [c.Ready] in
lemma A_reg (hz : z 0 ∈ I) : CAt k (A p) z :=
  ((chain (chain (s := z) time_reg focus_reg) (b.greg (b.focus_mem hz))).prodMk
    ((chain (s := z) time_reg (b.reg.slots _ hz)).prodMk contDiffAt_const)).prodMk contDiffAt_id

lemma cusp_reg (hz : z 0 ∈ I) : CAt k p.cusp z :=
  chain (b.A_reg hz) ((b.C_reg b.feed.profile hz).lower (by exact_mod_cast b.hi))

lemma tail_reg (hz : z ∈ p.slab I) : CAt k p.tail z :=
  (b.greg hz).sub (b.cusp_reg hz.2)

lemma cusp_flat (hz : z 0 ∈ I) (he : X.tail z = focus) : JEq z k p.cusp 0 :=
  JEq.pre (p := A p) ((b.C_flat b.feed.profile hz he).lower (by exact_mod_cast b.hi)) (b.A_reg hz)

omit [c.Ready] in
lemma LA_reg {j} (hx : p.Reg I j x) (hj : j+1 ≤ k) (hz : z 0 ∈ I) (u) :
    CAt j (LA p u x) z :=
  ((chain (chain (s := z) time_reg focus_reg) (b.LG_reg hx hj (b.focus_mem hz))).prodMk
    ((chain (s := z) time_reg (hx.slots _ hz)).prodMk contDiffAt_const)).prodMk contDiffAt_const

omit [c.Ready] in
lemma cusp_split (hu : Valid u.profile) {q : ℝ → Play c}
    (hs : ∀ᶠ r in 𝓝 0, (q r).toStage = p.toStage)
    (he : ∀ᶠ r in 𝓝 0, (q r).feed = p.feed + r • u) :
    ∀ᶠ r in 𝓝 0, ∀ z, (q r).cusp z =
      C p.L p.profile (A (q r) z) + r • C p.L u.profile (A (q r) z) := by
  have hc := (hasDerivAt_affine p.rates u.rates 0).continuousAt
  rw [ContinuousAt, zero_smul, add_zero] at hc
  filter_upwards [hs, he, hc.eventually ((Source.isOpen_good c).mem_nhds b.feed.rates)]
    with r h1 h2 hg z
  have hv : Source.Good c (A (q r) z).1.2.2 := by
    change Source.Good c (q r).feed.rates
    rw [h2]; exact hg
  have hf : (q r).profile = p.profile + r • u.profile := congrArg Feed.profile h2
  change C (q r).L (q r).profile (A (q r) z) = _
  rw [h1, hf, C_add b.stage.pos hv b.feed.profile (hu.smul r), C_smul b.stage.pos hv hu]

omit [c.Ready] in
lemma cusp_deriv (hu : Valid u.profile) {q : ℝ → Play c}
    (hs : ∀ᶠ r in 𝓝 0, (q r).toStage = p.toStage)
    (he : ∀ᶠ r in 𝓝 0, (q r).feed = p.feed + r • u)
    (hd : DifferentiableAt ℝ (C p.L p.profile) (A p z))
    (hc : ContinuousAt (C p.L u.profile) (A p z))
    (ha : A (q 0) z = A p z)
    (hg : HasDerivAt (fun r => (q r).G (X.cons (z 0) focus))
      (LG p x (X.cons (z 0) focus)) 0)
    (hz : HasDerivAt (fun r => (q r).slots (z 0)) (x.slots (z 0)) 0) :
    HasDerivAt (fun r => (q r).cusp z) (LC p u x z) 0 := by
  have hv : HasDerivAt (fun r => (q r).rates) u.rates 0 :=
    (hasDerivAt_affine p.rates u.rates 0).congr_of_eventuallyEq
      (he.mono fun _ eq => congrArg Feed.rates eq)
  have ht : HasDerivAt (fun r => A (q r) z) (LA p u x z) 0 :=
    dprod (dprod hg (dprod hz hv)) (hasDerivAt_const _ z)
  have hc' : ContinuousAt (fun r => C p.L u.profile (A (q r) z)) 0 :=
    ContinuousAt.comp (g := C p.L u.profile) (by rwa [ha]) ht.continuousAt
  have hd' := smul_deriv hc'
  rw [ha] at hd'
  exact ((hd.along_path ht ha).add hd').congr_of_eventuallyEq
    ((b.cusp_split hu hs he).mono fun _ h => h z)

variable (hu : Valid u.profile) {j : ℕ} (hx : p.Reg I j x)
include hu hx

lemma LC_eq (hz : z 0 ∈ I) : p.linCusp u x =ᶠ[𝓝 z] LC p u x := by
  have ha := (b.A_reg hz).continuousAt
  have hf := (chain (s := z) (j := 0) time_reg focus_reg).continuousAt
  filter_upwards [ha.eventually (b.C_reg b.feed.profile hz).ev_nat,
    ha.eventually (b.C_reg hu hz).ev_nat,
    hf.eventually (b.line_G_germ hx (b.focus_mem hz) u)] with w hd hc hg
  exact (b.cusp_deriv hu (q := test p u x) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) (hd.diff (b.one.trans (Nat.cast_le.mpr b.hi)))
    hc.continuousAt (by rw [test_zero]) hg (hasDerivAt_affine (p.slots _) _ 0)).deriv

lemma LC_reg (hz : z 0 ∈ I) (hj : j+1 ≤ k) : CAt j (LC p u x) z := by
  have hm := hj.trans b.hi
  have ha := (b.A_reg hz).lower (Nat.cast_le.mpr (Nat.le_of_succ_le hj))
  exact ((chain ha ((b.C_reg b.feed.profile hz).fderiv_c (by exact_mod_cast hm))).clm_apply
    (b.LA_reg hx hj hz u)).add (chain ha
      ((b.C_reg hu hz).lower (Nat.cast_le.mpr (Nat.le_of_succ_le hm))))

lemma linCusp_reg (hj : j+1 ≤ k) (hz : z 0 ∈ I) : CAt j (p.linCusp u x) z :=
  (b.LC_reg hu hx hz hj).congr (b.LC_eq hu hx hz)

lemma linTail_reg (hj : j+1 ≤ k) (hz : z ∈ p.slab I) : CAt j (p.linTail u x) z :=
  (b.linG_reg hx hj hz).sub (b.linCusp_reg hu hx hj hz.2)

end Base

section
variable {E F G : Type} {ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a : E} {m n : ℕ∞}

lemma jet_add [Fintype ι] {f g f' g' : E → F} (h : JEq a n f g) (h' : JEq a n f' g') :
    JEq a n (fun s => f s + f' s) (fun s => g s + g' s) :=
  (h.prodMk h').post (p := fun y => y.1+y.2) (contDiffAt_fst.add contDiffAt_snd)

lemma jet_deriv [Fintype ι] [Axes F κ] [Fintype κ] {f g : F → G} {u v : E → F}
    (hu : CAt m u a) (hv : CAt m v a) (h : JEq (u a) n f g) (hm : m+1 ≤ n) :
    JEq a m (fun s => fderiv ℝ f (u s) (v s)) (fun s => fderiv ℝ g (u s) (v s)) := by
  have hd := JEq.pi fun i => (h.pd i hm).pre hu
  simp only [fderiv_eq_sum]
  exact ((JEq.refl hv).prodMk hd).post
    (p := fun y => ∑ i, Axes.coord i y.1 • y.2 i) (by unfold CAt; fun_prop)

omit [Axes E ι] in
lemma fderiv_unique {f g : E → F} {s : Set E} (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a) (hs : UniqueDiffOn ℝ s) (ha : a ∈ s)
    (he : f =ᶠ[𝓝[s] a] g) : fderiv ℝ f a = fderiv ℝ g a :=
  (hs a ha).eq hf.hasFDerivAt.hasFDerivWithinAt
    (hg.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin ha))

lemma jet_unique {f g : E → F} {s : Set E} (hs : UniqueDiffOn ℝ s) (ha : a ∈ s)
    (hf : CAt k f a) (hg : CAt k g a) (he : f =ᶠ[𝓝[s] a] g) :
    JEq a k f g := by
  refine ⟨hf, hg, fun w hw => ?_⟩
  induction w generalizing a with
  | nil => exact he.self_of_nhdsWithin ha
  | cons i w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] at hw
    rw [pds_cons, pds_cons, pd, pd]
    congr 1
    apply fderiv_unique (hf.pds w hw).diff1 (hg.pds w hw).diff1 hs ha
    filter_upwards [eventually_mem_nhdsWithin, hf.ev_nat.filter_mono nhdsWithin_le_nhds,
      hg.ev_nat.filter_mono nhdsWithin_le_nhds, eventually_eventually_nhdsWithin.mpr he]
      with y hy h1 h2 he
    exact ih hy h1 h2 he (le_trans le_add_self hw)
end

lemma Base.LC_flat (b : Base p I k) (hu : Valid u.profile) {j}
    (hx : p.Reg I j x) (hj : j+1 ≤ k) (hz : z 0 ∈ I) (he : X.tail z = focus) :
    JEq z j (LC p u x) 0 := by
  have ha := (b.A_reg hz).lower (Nat.cast_le.mpr (Nat.le_of_succ_le hj))
  have hm := hj.trans b.hi
  have hd := jet_add
    (jet_deriv ha (b.LA_reg hx hj hz u) (b.C_flat b.feed.profile hz he) (by exact_mod_cast hm))
    (((b.C_flat hu hz he).lower (Nat.cast_le.mpr (Nat.le_of_succ_le hm))).pre ha)
  simpa using! hd

/-! ## Snapshots -/

def LT (p : Play c) (u) (x) := LG p x - LC p u x

namespace Base
variable (b : Base p I k)
include b

lemma LT_eq (hu : Valid u.profile) {j} (hx : p.Reg I j x) (hz : z ∈ p.slab I) :
    p.linTail u x =ᶠ[𝓝 z] LT p u x :=
  (b.LG_eq hx hz).sub (b.LC_eq hu hx hz.2)

omit [c.Ready] in
lemma LT_add (hu : Valid u.profile) (hv : Valid v.profile) (x y) :
    LT p (u+v) (x+y) = LT p u x + LT p v y := by
  funext z
  simp only [LT, Pi.sub_apply, Pi.add_apply]
  rw [LG_add, LC_add b.stage b.feed hu hv]
  exact add_sub_add_comm _ _ _ _

omit [c.Ready] in
lemma LT_smul (hu : Valid u.profile) (r : ℝ) (x) :
    LT p (r • u) (r • x) = r • LT p u x := by
  funext z
  simp only [LT, Pi.sub_apply, Pi.smul_apply]
  rw [LG_smul, LC_smul b.stage b.feed hu, smul_sub]

lemma linTail_one (hu : Valid u.profile) (hx : p.Reg I c.W x) (hz : z ∈ p.slab I) :
    DifferentiableAt ℝ (p.linTail u x) z := by
  exact (b.linTail_reg hu (j := 1) (hx.lower (by budget c []))
    (by budget c [b.lo]) hz).diff (by simp)

end Base

/-! ### Same plays -/

/-- A representative (off-shell allowed) of the same play on I. -/
structure Copy (p : Play c) (I : Set ℝ) (q : Play c) : Prop where
  stage : q.toStage = p.toStage
  feed : q.feed = p.feed
  same : p.Same I p.path q.path
  reg : p.Reg I c.W q.path

namespace Copy
variable (h : Copy p I q)
include h

section
omit [c.Ready]

lemma slots (ht : t ∈ I) : q.slots t = p.slots t := (h.same.slots ht).symm

lemma phi (hz : z 0 ∈ I) : q.phi z = p.phi z :=
  congrArg (fun s : Slots c => P (s.pose, z)) (h.slots hz)

lemma lab : q.lab I = p.lab I := by
  unfold Play.lab
  rw [h.stage]
  exact image_congr (fun _ hz => h.phi hz.2)

lemma G (hz : z ∈ p.slab I) : q.G z = p.G z := by
  change q.g (q.phi z) = _
  rw [h.phi hz.2]
  exact (h.same.g (lab_in p hz)).symm

lemma args (b : Base p I k) (hz : z 0 ∈ I) : A q z = A p z := by
  unfold A
  rw [h.G (b.focus_mem hz), h.slots hz, show q.rates = p.rates from congrArg Feed.rates h.feed]

lemma base (b : Base p I k) : Base q I c.W := by
  refine ⟨h.stage.symm ▸ b.stage, h.feed.symm ▸ b.feed, ⟨?_, ?_⟩,
    ⟨h.reg.slots, by rw [h.lab]; exact h.reg.g⟩, le_rfl, b.lo.trans b.hi⟩
  · intro t ht
    unfold Play.pose; rw [h.slots ht]; exact b.ok.pose _ ht
  · rw [h.lab]; intro z hz
    change Temporal (ER.unpack (q.path.g z))
    rw [← h.same.g hz]
    exact b.ok.temporal _ hz

lemma tail (b : Base p I k) : EqOn q.tail p.tail (p.slab I) := by
  intro z hz
  change q.G z - C q.L q.feed.profile (A q z) = _
  rw [h.G hz, h.args b hz.2, h.stage, h.feed]
  rfl

end

lemma snap (b : Base p I k) (hd : UniqueDiffOn ℝ (p.slab I)) (ht : t ∈ I) :
    Snap.Agree (p.slice t) (p.snap t) (q.snap t) := by
  refine ⟨h.same.slots ht, fun w hw => ?_⟩
  have hz := slab_in p hw ht
  have b' := h.base b
  have hz' : X.cons t w ∈ q.slab I := by rw [h.stage]; exact hz
  exact Prod.ext (h.tail b hz).symm (DFunLike.congr_fun
    (fderiv_unique ((b.tail_reg hz).diff b.one) ((b'.tail_reg hz').diff b'.one) hd hz
      (eventually_mem_nhdsWithin.mono fun _ hm => (h.tail b hm).symm)) (axis (X 4) 0))

end Copy

/-! ## One-parameter tests -/

open _root_.Function (uncurry)
open ER.Probe

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type} {s : E} {f : ℝ → E → F}

lemma scalar_pd (i : Unit) (g : ℝ → F) : pd i g = deriv g := by
  funext a; unfold pd; rw [axis_real]; rfl

lemma variation_pd [Axes E ι] (hf : CAt 2 (uncurry f) (0, s)) (i : ι) :
    HasDerivAt (fun r => pd i (f r) s) (pd i (variation 1 f) s) 0 := by
  rw [← variation_comm hf]
  exact (hf.pd_snd i le_rfl).left.diff1.hasDerivAt

lemma variation_chain {y : ℝ → E} {d : E} (hf : DifferentiableAt ℝ (uncurry f) (0, s))
    (hy : HasDerivAt y d 0) (hs : y 0 = s) :
    HasDerivAt (fun r => f r (y r)) (variation 1 f s + fderiv ℝ (f 0) s d) 0 := by
  unfold variation
  rw [← fderiv_uncurry hf]
  exact hf.along_path (dprod (hasDerivAt_id' _) hy) (Prod.ext rfl hs)

end

/-- Local tests on a domain of unique differentiation. Isolate regularity
assumptions; later we add slot evolution at the point of interest. -/
structure Plot (p : Play c) (I : Set ℝ) (u : Feed ℝ) (f : ℝ → Play c) : Prop where
  base : Base p I c.W
  input : u.Reg (6*c.W)
  unique : UniqueDiffOn ℝ (p.slab I)
  stage : ∀ᶠ r in 𝓝 0, (f r).toStage = p.toStage
  feed : ∀ᶠ r in 𝓝 0, (f r).feed = p.feed + r • u
  same : p.Same I p.path (f 0).path
  slots (t : ℝ) : t ∈ I → CAt (6*c.W : ℕ) (uncurry fun r => (f r).slots) (0, t)
  field (y : X 4) : y ∈ p.lab I → CAt (6*c.W : ℕ) (uncurry fun r => (f r).g) (0, y)

lemma W_le (c : Config) : (c.W : ℕ∞) ≤ ((6*c.W : ℕ) : ℕ∞) := by
  exact_mod_cast show c.W ≤ 6*c.W by omega

namespace Plot
variable {f : ℝ → Play c} (h : Plot p I u f)
include h

omit [c.Ready] in
lemma copy : Copy p I (f 0) :=
  ⟨h.stage.self_of_nhds, by simpa using h.feed.self_of_nhds, h.same,
    fun _ ht => ((h.slots _ ht).lower (W_le c)).right,
    fun _ hz => ((h.field _ hz).lower (W_le c)).right⟩

lemma dot_reg : p.Reg I (5*c.W) (Play.dot f) := by
  have hm : ((5*c.W+1 : ℕ) : ℕ∞) ≤ ((6*c.W : ℕ) : ℕ∞) := by budget c []
  exact ⟨fun _ ht => variation_reg ((h.slots _ ht).lower hm) 1,
    fun _ hz => variation_reg ((h.field _ hz).lower hm) 1⟩

lemma small : p.Reg I c.W (Play.dot f) :=
  h.dot_reg.lower (by omega)

omit [c.Ready] in
lemma phi_reg (hz : z 0 ∈ I) :
    CAt c.W (uncurry fun r => (f r).phi) (0, z) := by
  have ht := chain (s := (0, z)) (contDiffAt_fst.prodMk (chain contDiffAt_snd time_reg))
    ((h.slots _ hz).lower (W_le c))
  refine chain (g := P) (ht.fst.fst.prodMk contDiffAt_snd) ?_
  exact (P_reg ((h.copy.base h.base).ok.pose _ hz) z).lower le_top

omit [c.Ready] in
lemma G_reg (hz : z ∈ p.slab I) :
    CAt c.W (uncurry fun r => (f r).G) (0, z) :=
  have hm : (f 0).phi z ∈ p.lab I := h.copy.phi hz.2 ▸ lab_in p hz
  chain (contDiffAt_fst.prodMk (h.phi_reg hz.2)) ((h.field _ hm).lower (W_le c))

lemma zd (ht : t ∈ I) :
    HasDerivAt (fun r => (f r).slots t) ((Play.dot f).slots t) 0 :=
  (((h.slots _ ht).lower (W_le c)).left.diff h.base.one).hasDerivAt

lemma phi_d (hz : z 0 ∈ I) :
    HasDerivAt (fun r => (f r).phi z) (LP p (Play.dot f) z) 0 :=
  ((P_reg (h.base.ok.pose _ hz) z).diff le_top).along_path
    (dprod (h.zd hz).fst_val.fst_val (hasDerivAt_const _ z))
    (Prod.ext (congrArg Slots.pose (h.copy.slots hz)) rfl)

lemma G_d (hz : z ∈ p.slab I) :
    HasDerivAt (fun r => (f r).G z) (LG p (Play.dot f) z) 0 := by
  have hv := lab_in p hz
  have hd := variation_chain ((h.field _ hv).diff (h.base.one.trans (W_le c)))
    (h.phi_d hz.2) (h.copy.phi hz.2)
  have he : fderiv ℝ (f 0).g (p.phi z) = fderiv ℝ p.g (p.phi z) :=
    fderiv_unique ((h.copy.reg.g _ hv).diff h.base.one) ((h.base.reg.g _ hv).diff h.base.one)
      (h.base.lab_unique h.unique) hv
        (eventually_mem_nhdsWithin.mono fun _ hm => (h.same.g hm).symm)
  rw [he] at hd
  exact hd

omit [c.Ready] in
lemma rates : (fun r => (f r).rates) =ᶠ[𝓝 0] fun r => p.rates + r • u.rates :=
  h.feed.mono fun _ he => congrArg Feed.rates he

omit [c.Ready] in
lemma A_reg (hz : z 0 ∈ I) : CAt c.W (uncurry fun r => A (f r)) (0, z) := by
  have hr : CAt c.W (fun r => (f r).rates) 0 :=
    CAt.congr (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)) h.rates
  have ht := chain (s := ((0 : ℝ), z)) (j := (c.W : ℕ∞)) contDiffAt_snd time_reg
  exact ((chain (contDiffAt_fst.prodMk (chain ht focus_reg)) (h.G_reg (h.base.focus_mem hz))).prodMk
    ((chain (contDiffAt_fst.prodMk ht) ((h.slots _ hz).lower (W_le c))).prodMk
      (chain (s := (0, z)) contDiffAt_fst hr))).prodMk contDiffAt_snd

lemma cusp_reg (hz : z 0 ∈ I) : CAt c.W (uncurry fun r => (f r).cusp) (0, z) := by
  have hu := h.input.profile
  have ha {g} (hg : Valid g) : CAt c.W (C p.L g) (A (f 0) z) := by
    rw [h.copy.args h.base hz]
    exact (h.base.C_reg hg hz).lower (Nat.cast_le.mpr h.base.hi)
  refine CAt.congr ((chain (h.A_reg hz) (ha h.base.feed.profile)).add
    (contDiffAt_fst.smul (chain (h.A_reg hz) (ha hu)))) ?_
  exact (continuousAt_fst.eventually (h.base.cusp_split hu h.stage h.feed)).mono fun w he => he w.2

lemma cusp_d (hz : z 0 ∈ I) : HasDerivAt (fun r => (f r).cusp z) (LC p u (Play.dot f) z) 0 :=
  h.base.cusp_deriv h.input.profile h.stage h.feed
    ((h.base.C_reg h.base.feed.profile hz).diff (h.base.one.trans (Nat.cast_le.mpr h.base.hi)))
    (h.base.C_reg h.input.profile hz).continuousAt (h.copy.args h.base hz)
    (h.G_d (h.base.focus_mem hz)) (h.zd hz)

lemma tail_d (hz : z ∈ p.slab I) :
    HasDerivAt (fun r => (f r).tail z) (p.linTail u (Play.dot f) z) 0 := by
  rw [(h.base.LT_eq h.input.profile h.small hz).self_of_nhds]
  exact (h.G_d hz).sub (h.cusp_d hz.2)

lemma snap (ht : t ∈ I) {w} (hw : w ∈ p.slice t) :
    HasDerivAt (fun r => ((f r).snap t).pair w) ((p.linSnap u (Play.dot f) t).pair w) 0 := by
  have hz := slab_in p hw ht
  have hf : CAt 2 (uncurry fun r => (f r).tail) (0, X.cons t w) :=
    CAt.lower ((h.G_reg hz).sub (h.cusp_reg hz.2)) c.two_W
  have hd := variation_pd hf 0
  unfold pd at hd
  have he := fderiv_unique (variation_reg (k := 1) hf 1).diff1
    (h.base.linTail_one h.input.profile h.small hz) h.unique hz
    (eventually_mem_nhdsWithin.mono fun _ hm => (h.tail_d hm).deriv)
  rw [he] at hd
  exact dprod (h.tail_d hz) hd

end Plot

omit [c.Ready] in
lemma cusp_test (b : Base p I k) (hs : p.Same I x y) (hz : z 0 ∈ I) (u) :
    LC p u x z = LC p u y z := by
  unfold LC LA; rw [LG_congr hs (b.focus_mem hz), hs.slots hz]

/-! ## Shifting observations -/

omit [c.Ready]

lemma echo {E : Type} {f : X 4 → E} {L : ℝ} (hf : Periodic f L) (m : ℤ) :
    Periodic f (m*L) := by
  have he : X.cons (m*L) (0 : X 3) = m • X.cons L 0 := by
    simpa only [smul_zero, Int.cast_smul_eq_zsmul] using X.cons_smul m L (0 : X 3)
  rw [Periodic, he]
  exact Function.Periodic.zsmul hf _

def tr (p : Play c) (τ : ℝ) :=
  p.withVars (p.feed.shift τ) (p.path.shift τ)

lemma tr_eq (h : p.Periodic) (m : ℤ) : tr p (m*p.L) = p := by
  have hf : p.feed.shift (m*p.L) = p.feed :=
    Prod.ext rfl (Prod.ext rfl (funext (echo h.force m)))
  have hg : p.path.shift (m*p.L) = p.path :=
    Prod.ext (funext (echo h.g m)) (funext (h.slots.int_mul m))
  rw [tr, hf, hg]
  rfl

lemma tr_phi (p : Play c) (τ z) :
    (tr p τ).phi z + X.cons τ 0 = p.phi (z + X.cons τ 0) := by
  unfold Play.phi Source.chart
  simp only [← X.cons_add, add_zero, Pi.add_apply, X.cons_zero, X.tail_add, X.tail_cons]
  rfl

lemma tr_G (p : Play c) (τ z) : (tr p τ).G z = p.G (z + X.cons τ 0) := by
  change p.g ((tr p τ).phi z + X.cons τ 0) = _
  rw [tr_phi]; rfl

lemma tr_cusp (p : Play c) (m : ℤ) (z) :
    (tr p (m*p.L)).cusp z = p.cusp (z + X.cons (m*p.L) 0) := by
  let τ := m*p.L
  let q := tr p τ
  let w := z + X.cons τ 0
  let cfn := Source.cusp (c := c) (v := p.rates) (L := p.L) (φ := fun _ => p.profile)
  change cfn (q.G (X.cons (z 0) focus)) (p.slots (z 0 + τ)) (z 0) (X.tail z) =
    cfn (p.G (X.cons (w 0) focus)) (p.slots (w 0)) (w 0) (X.tail w)
  rw [show w 0 = z 0 + τ by simp [w], show X.tail w = X.tail z by simp [w]]
  unfold q; rw [tr_G, ← X.cons_add, add_zero]
  have he (g s) : Function.Periodic (fun t => cfn g s t (X.tail z)) p.L :=
    fun _ => Source.cusp_period _
  exact ((he _ _).int_mul m (z 0)).symm

lemma tr_linG (p : Play c) (τ x z) :
    (tr p τ).linG (x.shift τ) z = p.linG x (z + X.cons τ 0) := by
  have hd : (fun r => (test (tr p τ) 0 (x.shift τ) r).G z) =
      (fun r => (test p 0 x r).G (z + X.cons τ 0)) :=
    funext fun r => tr_G (test p 0 x r) τ z
  exact congrArg (fun f => deriv f 0) hd

lemma tr_linCusp (p : Play c) (m : ℤ) (u x z) :
    (tr p (m*p.L)).linCusp (u.shift (m*p.L)) (x.shift (m*p.L)) z =
    p.linCusp u x (z + X.cons (m*p.L) 0) := by
  let τ := m*p.L
  have hd : (fun r => (test (tr p τ) (u.shift τ) (x.shift τ) r).cusp z) =
      (fun r => (test p u x r).cusp (z + X.cons τ 0)) :=
    funext fun r => tr_cusp (test p u x r) m z
  exact congrArg (fun f => deriv f 0) hd

lemma tr_pair (z : ℝ → Slots c) {r s : Tensor ℝ} {τ}
    (he : ∀ w, s w = r (w + X.cons τ 0)) (t) :
    Snap.fromPair (fun t => z (t+τ)) s t = Snap.fromPair z r (t+τ) := by
  rw [funext he]
  unfold Snap.fromPair pd
  simp only [fderiv_comp_add_right, ← X.cons_add, add_zero]

lemma tr_snap (p : Play c) (m : ℤ) (t) :
    (tr p (m*p.L)).snap t = p.snap (t + m*p.L) :=
  tr_pair p.slots (s := (tr p (m*p.L)).tail) (r := p.tail)
    (fun z => congrArg₂ (· - ·) (tr_G p _ z) (tr_cusp p m z)) t

lemma tr_linSnap (p : Play c) (m : ℤ) (u x t) :
    (tr p (m*p.L)).linSnap (u.shift (m*p.L)) (x.shift (m*p.L)) t =
    p.linSnap u x (t + m*p.L) :=
  tr_pair x.slots (s := (tr p (m*p.L)).linTail _ _) (r := p.linTail u x)
    (fun z => congrArg₂ (· - ·) (tr_linG p _ x z) (tr_linCusp p m u x z)) t

lemma tr_lab (hs : p.Valid) (m : ℤ) {J} (ht : ∀ t ∈ J, t + m*p.L ∈ I)
    (hz : z ∈ (tr p (m*p.L)).lab J) : z + X.cons (m*p.L) 0 ∈ p.lab I := by
  obtain ⟨w, ⟨hw, hj⟩, rfl⟩ := hz
  rw [tr_phi]
  refine lab_in p ⟨?_, by simpa using ht _ hj⟩
  exact (echo hs.periodic_D m w).symm.mp hw

lemma tr_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : Run c E}
    (hs : p.Valid) (m : ℤ) {J} (ht : ∀ t ∈ J, t + m*p.L ∈ I)
    (hr : p.Reg I k y) : (tr p (m*p.L)).Reg J k (y.shift (m*p.L)) :=
  ⟨fun t h => chain (s := t) (contDiffAt_id.add (CAt.const (m*p.L))) (hr.slots _ (ht _ h)),
    fun z h => chain (s := z) (contDiffAt_id.add (CAt.const (X.cons (m*p.L) 0)))
      (hr.g _ (tr_lab hs m ht h))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet
