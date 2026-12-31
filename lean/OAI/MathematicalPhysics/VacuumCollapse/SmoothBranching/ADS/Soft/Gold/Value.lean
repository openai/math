module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt.Track
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold.Dual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIMosaic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Packet.RaySpringListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsBands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Boost bounds for angular forcing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open RM Micro Years Ultra Action WGeo Null
open Matrix MeasureTheory
open scoped Real ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-!
## Testing in the joint box

For commuting with boosts, both slots of the packet are viewed as
functionals integrated on the same space. Here we give their
joint weights, support bounds and the listening formulas.
For the latter we only ask for continuity; the relevant regularity
will later be checked along the joint boost motion.
-/

section

open Packet Set Wave.WStable

open Filter Topology

/-! ### An auxiliary factor, integrating to one in view -/

def ticket (x : ℝ) : ℝ := deriv Real.smoothTransition x / area3.real univ

theorem ticket_smooth : ContDiff ℝ ∞ ticket :=
  (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2.div_const _

theorem ticket_off {x : ℝ} (hx : 1 < |x|) : ticket x = 0 := by
  have : ∃ c, Real.smoothTransition =ᶠ[𝓝 x] fun _ => c := by
    rcases lt_abs.mp hx with h|h
    · exact ⟨1, (eventually_gt_nhds h).mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le⟩
    · exact ⟨0, (eventually_lt_nhds (by linarith : x < 0)).mono fun _ hy =>
        Real.smoothTransition.zero_of_nonpos hy.le⟩
  obtain ⟨c, h⟩ := this
  rw [ticket, h.deriv_eq, deriv_const, zero_div]

theorem ticket_integral (s : ℝ) :
    (∫ x, ticket (x.1-s) ∂viewVol s) = 1 := by
  have hd x : HasDerivAt (fun t => Real.smoothTransition (t-s) / area3.real univ)
      (ticket (x-s)) x := by
    have h := (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id' x).sub_const s)).div_const (area3.real univ)
    simpa using! h
  rw [viewVol, integral_fun_fst (fun t => ticket (t-s)), times, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((ticket_smooth.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable ..)]
  have h : area3.real univ ≠ 0 := (ENNReal.toReal_pos
    (isOpen_univ.measure_pos area3 univ_nonempty).ne' (measure_ne_top _ _)).ne'
  rw [smul_eq_mul, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), zero_div, sub_zero, mul_one_div_cancel h]

/-! ### Support in the box -/

section
variable [Period]

theorem open_curtain {l : Tile} {x : ESU} (h : l.curtain x ≠ 0) :
    arc x.1 l.chart.t ≤ 2 := by
  by_contra! he
  have hz : meshCap (l.chart.focus x) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ 0)
    apply Real.smoothTransition.zero_of_nonpos
    change 2 - 32 * (fold (x.1-l.chart.t)/8)^2 ≤ 0
    rcases lt_abs.mp he with h|h <;> nlinarith only [h]
  exact h (by unfold Tile.curtain Patch.pushFn; split <;> simp [hz])

theorem unwrap {s t : ℝ} (a : 50 ≤ s) (b : s ≤ Period.len - 40)
    (ht : t ∈ Ioc 0 Period.len) (h : arc t s ≤ 12) : |t-s| ≤ 12 := by
  obtain ⟨z, hz⟩ := exists_fold (t-s)
  rw [arc, hz, zsmul_eq_mul, abs_le] at h
  rcases lt_trichotomy z 0 with h'|h'|h'
  · have : (z:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
    exfalso
    nlinarith [ht.2]
  · simpa [h', abs_le] using h
  · have : 1 ≤ (z:ℝ) := by exact_mod_cast h'
    exfalso
    nlinarith [ht.1]
end

/-- The day, density, scale and tile tested. -/
structure Pass where
  j : ℕ
  density : Dens
  k : ℝ
  tile : Tile

namespace Pass

variable (q : Pass)

def center := date q.j

def drum (a : BCyl) : ℝ := pulse q.j q.density a.1 a.2

def Interior [Period] := 50 ≤ q.center ∧ q.center ≤ Period.len - 40

theorem drum_support {a : BCyl} (h : q.drum a ≠ 0) : |a.1-q.center| ≤ 8 := by
  by_contra! he
  unfold center at he
  exact h (by rw [drum, pulse, support_w (by linarith [Real.pi_le_four]), zero_mul])

end Pass

variable [Request] [Design] [RawKit] [TieSym]

namespace Pass

section
variable [Moment] [Horizon] (q : Pass) (north : Bool)

def factor (a : BCyl) : ℝ :=
  q.drum a * q.tile.weight (ray north a) * smoothSign q.k (ray north a)

def noteJ (north : Bool) (a : BCyl) : Ix.a → ℂ :=
  jLow 1 (RayBG.clear.dir (ray north a) (angle north a.2))

def noteT (x : Joint) : Ix.State → ℂ :=
  RayBG.clear.reach q.tile q.k x.2 (ray north x.1) (angle north x.1.2)

def stringJ (x : Joint) : Ix.a → ℂ :=
  q.factor north x.1 • ticket (x.2.1-q.center) • noteJ north x.1

def stringT (x : Joint) : Ix.State → ℂ :=
  q.factor north x.1 • q.noteT north x

theorem support_factor {a} (h : q.factor north a ≠ 0) : |a.1-q.center| ≤ 8 := by
  apply q.drum_support
  intro he
  exact h (by rw [factor, he, zero_mul, zero_mul])

variable {q} (hi : q.Interior)
include hi

def Inset (q : Pass) (x : Joint) :=
  |x.1.1-q.center| ≤ 8 ∧ |x.2.1-q.center| ≤ 12

theorem supportJ (x : Joint) (h : q.stringJ north x ≠ 0) : q.Inset x := by
  refine ⟨q.support_factor north (fun he => h (by rw [stringJ, he, zero_smul])), ?_⟩
  by_contra he
  have hfar : 1 < |x.2.1 - q.center| := lt_trans (by norm_num) (not_le.mp he)
  exact h (by rw [stringJ, ticket_off hfar, zero_smul, smul_zero])

theorem supportT [BeamAPI] (x : Joint) (hx : x.2.1 ∈ Ioc 0 Period.len)
    (h : q.stringT north x ≠ 0) : q.Inset x := by
  have h1 : |x.1.1-q.center| ≤ 8 :=
    q.support_factor north (fun he => h (by rw [stringT, he, zero_smul]))
  refine ⟨h1, unwrap hi.1 hi.2 hx ?_⟩
  have h2 : q.tile.curtain x.2 * q.tile.curtain (ray north x.1) ≠ 0 := fun he =>
    h (by rw [stringT, noteT, RayBG.reach, BeamAPI.bridge_eq, he, zero_smul, smul_zero])
  have ha := open_curtain (left_ne_zero_of_mul h2)
  have hb : arc x.1.1 q.tile.chart.t ≤ 2 := open_curtain (right_ne_zero_of_mul h2)
  rw [arc_comm] at hb
  linarith [arc_triangle x.2.1 q.tile.chart.t x.1.1, arc_triangle x.2.1 x.1.1 q.center,
    arc_le x.1.1 q.center]

theorem times_early : times q.center ⊆ Ioo 0 Period.len := by
  intro t ht
  obtain ⟨a, b⟩ := ht
  constructor
  · linarith [hi.1]
  · linarith [hi.2]

theorem shy_of_inset {ι : Type} {A : Joint → ι → ℂ}
    (h : ∀ x, x.2.1 ∈ Ioc 0 Period.len → A x ≠ 0 → q.Inset x) (r) :
    Shy q.j (fun x => A x r) := by
  have hc : IsClosed {y | q.Inset y} := by
    simp only [Inset, ofPred_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
  rintro x ⟨hx, hr⟩
  have he : x ∉ {y | q.Inset y} := by
    rintro ⟨a, b⟩
    rw [center, abs_le] at a b
    simp only [rim, mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with (h|h)|(h|h) <;> linarith
  filter_upwards [hc.isOpen_compl.mem_nhds he, continuous_snd.fst.continuousAt
    (isOpen_Ioo.mem_nhds (times_early hi hx.2.1))] with y hy ht
  rw [show A y = 0 from by_contra fun g => hy (h _ (Ioo_subset_Ioc_self ht) g)]
  rfl

end

/-! ### Listening formulas -/

section
variable [Moment] [Horizon] {I : Type} [Fintype I]
variable (q : Pass) (north : Bool) (slot : Look)

/-- Unfold listening according to a fiber identity. -/
theorem listens {A : Joint → I → ℂ} (ha : Continuous A)
    {g : CField I} (hg : Continuous (toFn g)) (K : ESU → S2 → ℂ)
    (he : ∀ a : BCyl,
      q.drum a • K (ray north a) (angle north a.2) =
      ∫ x, A (a, x) ⬝ᵥ toFn g (see north slot (a, x)) ∂viewVol q.center) :
    launch (pulse q.j q.density) north K =
      ∑ i, Gold.listen north slot q.j (fun x => A x i) i g := by
  have cg := hg.comp (cd_see north slot (k := 0)).continuous
  let F (x : Joint) := A x ⬝ᵥ toFn g (see north slot x)
  have cf : Continuous F := ha.dotProduct cg
  have hf : Integrable F ((baseVol q.center).prod (viewVol q.center)) :=
    integrable_box _ cf
  have h1 : ∑ i, Gold.listen north slot q.j (fun x => A x i) i g =
      ∫ x, F x ∂(baseVol q.center).prod (viewVol q.center) := by
    unfold Gold.listen
    rw [← integral_finsetSum]
    · rfl
    · exact fun i _ => integrable_box _ (((continuous_apply i).comp ha).mul ((continuous_apply i).comp cg))
  rw [h1, integral_prod _ hf, baseVol, integral_prod_symm _ hf.integral_prod_left, launch]
  refine integral_congr_ae (.of_forall fun n => ?_)
  dsimp only [F]
  simp_rw [← he]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    have hz : q.drum (t, n) = 0 := by
      by_contra h
      obtain ⟨a, b⟩ := abs_le.mp (q.drum_support h)
      dsimp only at a b
      exact ht ⟨by linarith, by linarith⟩
    rw [hz, zero_smul]

theorem listensJ (ha : Continuous (q.stringJ north))
    {g : StateField} (hg : Continuous (toFn (projectConn (cut q.k g)))) :
    launch (pulse q.j q.density) north (fun y a => q.tile.weight y • testJ .clear g q.k y a) =
      ∑ i, Gold.listen north .source q.j (fun x => q.stringJ north x i) i
        (projectConn (cut q.k g)) := by
  apply q.listens north .source ha hg
  intro a
  simp only [stringJ, see, smul_dotProduct]
  rw [integral_smul, integral_smul_const, ticket_integral, one_smul, factor, testJ, mul_smul, mul_smul]
  rfl

theorem listensT [BeamAPI] (hi : q.Interior) (ha : Continuous (q.stringT north))
    {g : StateField} (hg : Continuous (toFn (cut q.k g))) :
    launch (pulse q.j q.density) north (fun y a => q.tile.weight y • testT .clear g q.tile q.k y a) =
      ∑ i, Gold.listen north .view q.j (fun x => q.stringT north x i) i (cut q.k g) := by
  apply q.listens north .view ha hg
  intro a
  simp only [see]
  calc
    _ = ∫ x, q.stringT north (a, x) ⬝ᵥ toFn (cut q.k g) x ∂cylVol := by
          simp only [stringT, smul_dotProduct]
          rw [integral_smul, factor, testT, mul_smul, mul_smul]
          rfl
    _ = _ := by
          rw [viewVol, cylVol, timeVol, ← Measure.restrict_univ (μ := area3),
            Measure.prod_restrict, Measure.prod_restrict]
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            (measurableSet_Ioc.prod MeasurableSet.univ)
            (prod_mono ((times_early hi).trans Ioo_subset_Ioc_self) Subset.rfl)
          rintro x ⟨⟨hx, -⟩, hx'⟩
          have : q.stringT north (a, x) = 0 := by
            by_contra h
            obtain ⟨b, c⟩ := abs_le.mp (supportT north hi _ hx h).2
            dsimp only at b c
            exact hx' ⟨⟨by linarith, by linarith⟩, trivial⟩
          rw [this, zero_dotProduct]

end

/-! ### Regularity to check -/

variable [Scene] [Pace] [Mosaic] [Span]

structure Active (q : Hy Pass) : Prop where
  one : Ev (1 ≤ q.k)
  interior : Ev q.Interior
  spray : Spray q.density
  mem : Ev (q.k ∈ scales ∧ q.tile ∈ tiles q.k)
  size : Ev (q.tile.R = 1)

variable {I : Type} [Fintype I]

/-- Joint vector density for a test. -/
structure Ringing (q : Hy Pass) (i : Fin 3) (north : Bool) (A : Hy (Joint → I → ℂ)) : Prop where
  support : Ev (∀ x : Joint, x.2.1 ∈ Ioc 0 Period.len → A x ≠ 0 → q.Inset x)
  cm (n : ℕ) : Ev (Cm Joint n A)
  path (x : Hy Joint) : Ev (x ∈ box q.center) →
    AllJetAt puff (q.k ^ (3:ℕ)) (fun v => A (motion i north v x)) 0

variable {q : Hy Pass} {i : Fin 3} {north : Bool} {A : Hy (Joint → I → ℂ)}

theorem Ringing.weight (h : Ringing q i north A) (ha : Active q) (r) :
    Weight i north puff (q.k ^ (3:ℕ)) q.j (fun x => A x r) where
  cm n := (h.cm n).mono fun c => c.apply r
  shy := (ha.interior.and h.support).mono fun g => shy_of_inset g.1 g.2 r
  path x hx := (h.path x hx).map (ContinuousLinearMap.proj r)

theorem Ringing.continuous (h : Ringing q i north A) : Ev (Continuous A) :=
  (h.cm 0).mono fun c => c.continuous

/-- The deformation estimate for joint weights. -/
def TuneUp (i : Fin 3) : Prop :=
  ∀ (q : Hy Pass) (north : Bool), Active q →
    Ringing q i north (q.stringJ north) ∧ Ringing q i north (q.stringT north)

end Pass

end

/-!
## Deforming the ray weight

We check joint smoothness at every standard order and, crucially,
all-order bounds along a boost trajectory. There the conormal frequency
is transported, so differentiations need not spend a power of the
frequency, and the transition surface of the smoothed sign is preserved.
-/

section
open scoped Ultra.JGrow

open Packet Wave.WStable Filter Set Topology

variable (i : Fin 3) (north : Bool)

theorem recenter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} (F : ℝ × ESU → E) (hf : Cm (line ×ᵐ ESU) ∞ F)
    (hs : ∀ (s : ℝ) (z : ℤ) y, F (s, ESU.shift (z*(2*π)) y) = F (s, y))
    (p : Hy ESU) :
    SmoothJetAt b 1 (fun s => F (s, p)) 0 := by
  choose z hz using fun t => (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0).exists
  have h : Ev (ESU.shift (z p.1 * (2*π)) p ∈ Icc (0:ℝ) (0+2*π) ×ˢ univ) := .of_forall <| by
    intro
    constructor
    · change p.1 + ↑(z p.1) * _ ∈ Icc _ _
      rw [← zsmul_eq_mul]
      exact Ico_subset_Icc_self (hz _)
    · trivial
  simpa only [hs] using compact_path (b := b) ESU.reg (isCompact_Icc.prod isCompact_univ) F hf h

theorem cd_boost_global {m : ℕ∞ω} :
    Cd (line ×ᵐ ESU) ESU m (Function.uncurry (boost i)) := fun x =>
  (cd_boost i ((cd_fst reg_line).cm x) (cd_snd ESU.reg x)).1

theorem twist : Salt.Twist (boost i) where
  zero := boost_zero i
  shift v n x := boost_shift ..
  smooth x := by
    have h : CdAt (line ×ᵐ flat 4) ESU ∞ Salt.retract (ESU.incl x) :=
      CdAt.prodMap _ reg_line.id.cdAt (sph.cdAt_toSph (sph.incl_ne_zero _))
    have g : CdAt (line ×ᵐ line ×ᵐ flat 4) (line ×ᵐ ESU) ∞
        (fun p => (p.1, Salt.retract p.2)) (0, ESU.incl x) :=
      CdAt.prodMap _ reg_line.id.cdAt h
    exact (cmAt_iff_contDiffAt (line ×ᵐ line ×ᵐ flat 4)).mp
      ((ESU.cm_incl.comp (cd_boost_global i)).cmAt.comp _ g)

theorem along_boost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {f : Hy (ESU → E)} (hf : Ev (Cm ESU ∞ f)) (p : Hy ESU)
    (h : ∀ is : List (Fin 4), ‖Ederivs is f p‖ ≲[b] 1) :
    AllJetAt b 1 (fun s => f (boost i s p)) 0 := by
  have hz (j : Fin 4) : AllJetAt b 1 (fun s => Z i (boost i s p) j) 0 :=
    (recenter (fun (s, x) => Z i (boost i s x) j)
      (((cm_Z i).apply j).comp (cd_boost_global i))
      (fun s z y => by dsimp only; rw [boost_shift]; simp [Z, Leak.Z, ESU.shift]; rfl) p).1
  suffices ∀ is : List (Fin 4), AllJetAt b 1 (fun s => Ederivs is f (boost i s p)) 0 from this []
  intro is k
  have hv : ∀ l : List (Fin 4), ‖Ederivs l f (boost i 0 p)‖ ≲[b] 1 := by simpa [boost_zero]
  induction k generalizing is with
  | zero =>
    refine JetAt.of_order_zero ?_ (hv _)
    filter_upwards [hf] with _ hf
    exact (cmAt_iff_contDiffAt line).mp <|
      ((((hf.Ederivs is).of_le bot_le).comp (cd_boost_global i)) (0, p)).slice_left reg_line
  | succ k ih =>
    have h' : JetAt b k 1 (fun s =>
        ∑ j, Z i (boost i s p) j • Ederivs (j::is) f (boost i s p)) 0 := by
      refine JetAt.sum fun j _ => ?_
      simpa only [one_mul] using (hz j k).smul (ih (j::is)) (.const _)
    apply JetAt.of_hasFDerivAt (h'.map (ContinuousLinearMap.smulRightL ℝ ℝ E 1)) (hv _)
    filter_upwards [hf] with _ hf
    exact .of_forall fun s => (boost_deriv i s p (((hf.Ederivs is).of_le (by simp)) _)).hasFDerivAt

def clamp (x : ℝ) := max (-2) (min x 2)

open Real.smoothTransition in
theorem profile_clamp {d : ℝ} (hd : 0 < d) (he : d ≤ 2) (x : ℝ) :
    profile (x/d) = profile (clamp x/d) := by
  have ha {y} (hy : 2 ≤ y) : profile (y/d) = 1 := by
    have : 1 ≤ y/d := (one_le_div hd).mpr (he.trans hy)
    rw [profile, one_of_one_le (by linarith), zero_of_nonpos (by linarith), sub_zero]
  have hb {y} (hy : y ≤ -2) : profile (y/d) = -1 := by
    have : y/d ≤ -1 := (div_le_iff₀ hd).mpr (by linarith)
    rw [profile, zero_of_nonpos (by linarith), one_of_one_le (by linarith), zero_sub]
  unfold clamp
  rcases le_total 2 x with h|h
  · rw [ha h, min_eq_right h, max_eq_right (by norm_num), ha le_rfl]
  rw [min_eq_left h]
  rcases le_total x (-2) with h|h
  · rw [hb h, max_eq_left h, hb le_rfl]
  · rw [max_eq_right h]

variable [Request] [Design] [Scene]

theorem sign_path {b : Budget} {k : Hy ℝ} (hk : Ev (1 ≤ k)) (p : Hy ESU) :
    AllJetAt b 1 (fun s => smoothSign k (boost i s p)) 0 := by
  have hf : Cm (line ×ᵐ ESU) ∞ (Function.uncurry (D i)) := fun x =>
    (cd_boost i ((cd_fst reg_line).cm x) (cd_snd ESU.reg x)).2
  let x : Hy ℝ := clamp (ESU.z p / hWall k)
  let F (y : ℝ × ℝ) := profile (y.1/y.2)
  have hx : Ev (x ∈ Icc (-2:ℝ) 2) := .of_forall ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩
  have hj : AllJetAt b 1 F (x, D i 0 p) := by
    refine .of_compact (isCompact_Icc.prod (isCompact_singleton (x := (1:ℝ)))) ?_
      (hx.mono fun h => ⟨h, D_zero ..⟩)
    intro y hy
    have h : y.2 ≠ 0 := (show y.2 = 1 from hy.2).trans_ne one_ne_zero
    unfold F profile; fun_prop
  have hd : AllJetAt b 1 (fun s => D i s p) 0 :=
    (recenter _ hf (fun s z y => D_shift ..) p).1
  have hx' := (AllJetAt.of_compact (b := b) isCompact_Icc (fun _ _ => contDiffAt_id) hx).val
  dsimp only [id] at hx'
  have hj' : AllJetAt b 1 (fun s => F (x, D i s p)) 0 := by jgrow [hj, hd, hx']
  apply hj'.congr
  filter_upwards [hk] with _ hk
  have hc : ContinuousAt (fun s => D i s p) 0 :=
    ((hf (0, p)).slice_left reg_line).continuousAt
  filter_upwards [hc.eventually (ge_mem_nhds (show D i 0 p < 2 by rw [D_zero]; norm_num))]
    with s hs
  have he := D_pos i s p
  rw [sign_profile hk, show ESU.z (boost i s p) = ESU.z p / D i s p from
    (eq_div_iff he.ne').mpr ((mul_comm ..).trans (boost_z ..)),
    div_right_comm, profile_clamp he hs]

variable [Pace] [Span] [Mosaic] [MosaicOK]

namespace Pass.Active
open scoped Ultra.Grow

variable {q : Hy Pass}

theorem shape (a : Active q) : Ev (q.tile.Shape q.k ∧ Cm ESU ∞ q.tile.bump) := by
  filter_upwards [MosaicOK.shape, a.one, a.mem] with _ s o m
  exact s q.k o _ m.2

theorem weight_path (a : Active q) (p : Hy ESU) :
    AllJetAt puff 1 (fun s => q.tile.weight (boost i s p)) 0 := by
  have hj : AllJetAt puff 1 (fun s => q.tile.bump (boost i s p)) 0 := by
    apply along_boost i a.shape.right
    intro l
    have h := MosaicOK.bump a.one a.mem.right l p
    simp only [Real.norm_eq_abs]
    have he : Ev (q.tile.R ^ l.length * Ederivs l q.tile.bump p = Ederivs l q.tile.bump p) :=
      a.size.mono fun he => by rw [he, one_pow, one_mul]
    ugrow [h, he]
  have hp := a.shape.mono fun h => h.1.factor_bounds tT
  have hf : q.tile.factor tT ≲[puff] 1 := .of_le hp.left hp.right
  simpa only [one_mul] using! hj.const_smul hf

theorem cm_density (a : Active q) (n : ℕ) : Ev (Cm S2 n q.density) := by
  refine ev_forall.mpr fun x => (a.spray.jets x n).cd.mono fun h => ?_
  simpa only [Function.comp_def, sph.toSph_incl] using (sph.cm_incl x).postcomp h

theorem density_path (a : Active q) (u : Hy S2) :
    AllJetAt puff 1 (fun s => q.density (steer i s u)) 0 := by
  have h : AllJetAt puff 1 (fun s => sph.incl (steer i s u)) 0 :=
    (compact_path S2.reg isCompact_univ _
      (sph.cm_incl.comp (fun x => (cd_steer i ((cd_fst reg_line).cm x) (cd_snd S2.reg x)).1))
      (show Ev (u ∈ univ) from .of_forall trivial)).1
  simpa only [Function.comp_def, sph.toSph_incl] using h.comp_left (a.spray.jets _)

def here (q' : Pass) (x : Joint) : Joint :=
  (BCyl.shift (-q'.center) x.1, ESU.shift (-q'.center) x.2)

theorem moving {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Joint → E} (h : Cm Joint ∞ F) {x : Hy Joint} (hx : Ev (x ∈ box q.center)) :
    AllJetAt puff 1 (fun s => F (here q (motion i north s x))) 0 := by
  apply (box_path (b := puff) _ (h.comp (motion_cd i north)) hx).1.congr
  refine .of_forall (.of_forall fun s => ?_)
  simp only [Function.comp_def, Function.uncurry, here, motion, center]
  rw [show -date q.j = (↑(-(q.j:ℤ)):ℝ)*(2*π) by unfold date; push_cast; ring, ride_shift, boost_shift]

theorem weight_time {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Hy Joint} (hx : Ev (x ∈ box q.center)) :
    AllJetAt puff 1 (fun s => f ((motion i north s x).1.1-q.center)) 0 ∧
      AllJetAt puff 1 (fun s => f ((motion i north s x).2.1-q.center)) 0 :=
  ⟨moving i north (isFrame.reg.fst.fst.cm.postcomp hf) hx,
   moving i north (isFrame.reg.snd.fst.cm.postcomp hf) hx⟩

theorem factor_path (a : Active q) {x : Hy Joint} (hx : Ev (x ∈ box q.center)) :
    AllJetAt puff 1 (fun s => q.factor north (motion i north s x).1) 0 := by
  simp only [factor, motion, ← boost_ray]
  have hd : AllJetAt puff 1 (fun s => q.drum (ride i s north x.1)) 0 := by
    simpa only [one_mul] using!
      (weight_time i north smooth_w hx).1.mul (a.density_path i x.1.2)
  let p : Hy ESU := ray north x.1
  simpa only [one_mul] using! (hd.mul (a.weight_path i p)).mul (sign_path i a.one p)

theorem cm_factor (a : Active q) (n : ℕ) :
    Ev (Cm Joint n (fun x => q.factor north x.1)) := by
  filter_upwards [a.cm_density n, a.shape, a.one] with _ hd hm ho
  have hl : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hw : Cm ESU n q.tile.weight := cm_const.mul (hm.2.of_le hl)
  have ht : Cd Joint BCyl n Prod.fst := isFrame.reg.fst
  have h : Cm Joint n (fun x => q.drum x.1) :=
    ((ht.fst.cm.sub cm_const).postcomp (smooth_w.of_le hl)).mul (hd.comp ht.snd)
  exact (h.mul (hw.comp (cd_see north .source))).mul
    (((smooth_sign ho).of_le hl).comp (cd_see north .source))

open WGeo.Ray
variable [RawKit] [KitSym] [TieSym] [TieSymOK]

theorem tiny : ‖(1 : Mat 4 4) - 1‖ ≺ 1 := by simp; ugrow []

def chord (north : Bool) (x : Joint) :=
  tuneRow 1 (sph.incl (angle north x.1.2))

theorem cm_chord : Cm Joint ∞ (chord north) := by
  have h : RootOpen (solderMetric 1) := by simpa [solderMetric] using eta_reg.base
  intro x
  exact (cmAt_const.prodMk (sph.cdAt_iff_cm_incl.mp
    (cd_angle north (isFrame.reg x).fst.snd))).postcomp (tuneRow_cd h (sph.incl_ne_zero _))

theorem chord_note {x : Joint} [Moment] : noteJ north x.1 = chord north x := by
  have h : TieFiber 1 := eventually_const.mp (TieSymOK.fiber tiny)
  rw [chord, tuneRow_eq h (sph.incl_ne_zero _), sph.rad_incl, one_smul]
  rfl

theorem ringsJ (a : Active q) : Ringing q i north (q.stringJ north) where
  support := a.interior.mono fun hi x _ => supportJ north hi x
  cm n := by
    filter_upwards [a.cm_factor north n] with _ hf
    have hc : Cm Joint n (fun x => noteJ north x.1) := by
      simp_rw [chord_note]
      exact (cm_chord north).of_le (WithTop.coe_le_coe.mpr le_top)
    exact hf.smul (((isFrame.reg.snd.fst.cm.sub cm_const).postcomp
      (ticket_smooth.of_le (WithTop.coe_le_coe.mpr le_top))).smul hc)
  path x hx := by
    have h : AllJetAt puff 1 (fun s => noteJ north (motion i north s x).1) 0 := by
      simp_rw [chord_note]
      exact moving i north (cm_chord north) hx
    exact ((a.factor_path i north hx).smul ((weight_time i north ticket_smooth hx).2.smul h)).mono
      (.of_le (.of_forall (by norm_num)) (a.one.mono fun g => by simpa using one_le_pow₀ (n := 3) g))

theorem aperture (a : Active q) : CapScales q.k (q.tile.aperture q.k) := by
  have hp := a.one.mono fun h => zero_lt_one.trans_le h
  unfold Tile.aperture
  have h : Ev (1 ≤ 1 + q.k * q.tile.R) :=
    (a.size.and hp).mono fun ⟨h, g⟩ => by rw [h]; linarith
  exact ⟨hp, h.mono fun g => Real.rpow_pos_of_pos (by linarith) _,
    h.mono fun g => Real.rpow_le_one_of_one_le_of_nonpos g (by norm_num),
    by ugrow [a.size, a.one, h]⟩

theorem noteT_eq (q : Pass) [UIdx] (x : Joint) :
    q.noteT north x =
      bridge q.tile q.k 1 x.2 (ray north x.1) (conormal north x.1.2) := by
  unfold noteT RayBG.reach RayBG.cov
  have hr : rad (angle north x.1.2).1 = 1 := sph.rad_incl _
  simp only [RayBG.metric, RayBG.clear, solderMetric, transpose_one, one_mul, mul_one,
    rootCov, hroot_eta, hr]
  rfl

theorem normal_ne (u : S2) : conormal north u ≠ 0 := by
  intro h
  simpa [conormal] using congrFun h 0

theorem normal_cm : Cm Joint ∞ (fun x => conormal north x.1.2) := by
  have h : ContDiff ℝ ∞ (vecT (-1) : V 3 → V 4) := by
    refine contDiff_pi.mpr fun j => ?_
    cases j using Fin.cases with
    | zero => exact contDiff_const
    | succ j => simp only [vecT_succ]; fun_prop
  exact fun x => (sph.cdAt_iff_cm_incl.mp
    (cd_angle north (isFrame.reg x).fst.snd)).postcomp h.contDiffAt

variable [Stage] [PhysicalBeamAPI] [BeamAPI]

theorem cm_noteT (a : Active q) : Ev (Cm Joint ∞ (q.noteT north)) := by
  filter_upwards [PhysicalBeamAPI.bridge_smooth _ a.aperture tiny] with _ h x
  have hu := ESU.cm_incl.comp (cd_see north .source (k := ∞))
  have hv := ESU.cm_incl.comp (cd_see north .view (k := ∞))
  have hc := ((hv.prodMk (hu.prodMk (cm_const.prodMk (normal_cm north)))) x).postcomp
    (h _ _ _ (normal_ne north _))
  apply hc.congr_of_eventuallyEq
  filter_upwards with y
  simp only [liftBridge, Function.comp_def]
  have eq (z : S3) : sph.toSph z.1 = z := sph.toSph_incl z
  simp only [see, ESU.incl, noteT_eq, eq]

theorem invP (u : Hy S2) : CapJet puff 1 (fun s => (P i s u)⁻¹) :=
  compact_path S2.reg isCompact_univ (fun z => (P i z.1 z.2)⁻¹)
    (fun x => (cd_steer i ((cd_fst reg_line).cm x) (cd_snd S2.reg x)).2.inv
      (P_pos ..).ne') (.of_forall trivial)

theorem axis (u : Hy BCyl) (r : Hy ℝ) (L B : Hy (ℝ → Mat 4 4))
    (h : Ev (∀ᶠ s in 𝓝 0, B s * L s * (B 0)⁻¹ * (df i s (ray north u))ᵀ = 1)) :
    TracksAxis puff r L B (fun s => conormal north (ride i s north u).2) := by
  refine ⟨.of_forall (normal_ne north _), _, .of_forall (by intro; rw [P_zero, inv_one]),
    invP i u.2, JAt.zero.congr ?_⟩
  filter_upwards [h] with _ h
  filter_upwards [h] with s hs
  rw [ride_zero, transport i s north u, mulVec_smul, mulVec_mulVec, hs,
    one_mulVec, inv_smul_smul₀ (P_pos ..).ne']
  exact sub_self _

variable [LocalGeoAPI]

theorem noteT_path (a : Active q) (x : Hy Joint) :
    AllJetAt puff (q.k ^ (3:ℕ)) (fun s => q.noteT north (motion i north s x)) 0 := by
  let y : Hy ESU := ray north x.1
  have h := PhysicalBeamAPI.bridge_jet _ a.aperture
    ((twist i).beam puff x.2) ((twist i).beam puff y) (e := fun _ => 1)
    tiny (JAt.const (.const _)) («π» := fun s => conormal north (ride i s north x.1).2)
  simp only [boost_zero] at h
  simp only [noteT_eq, motion, ← boost_ray]
  have g := h ?_ 0
  · simpa only [pow_zero, div_one] using g.1
  · intro hd
    obtain ⟨L, hL, he⟩ := (twist i).transport puff
      (a.aperture.k_pos.mono fun g => g.le) hd.left hd.right
    exact ⟨L, hL, axis i north x.1 _ _ _ he⟩

theorem ringsT (a : Active q) : Ringing q i north (q.stringT north) where
  support := a.interior.mono fun hi => supportT north hi
  cm n := ((a.cm_factor north n).and (a.cm_noteT north)).mono fun h =>
    h.1.smul (h.2.of_le (WithTop.coe_le_coe.mpr le_top))
  path x hx := by
    simpa only [one_mul] using! (a.factor_path i north hx).smul (a.noteT_path i north x)

theorem tuneUp : TuneUp i :=
  fun _ north a => ⟨a.ringsJ i north, a.ringsT i north⟩

end Pass.Active

end

/-!
## Boost estimate for packet forces

Use duality, commuting through the response operators and then
using the joint-motion argument in integral testing.
For a high standard number of boosts we get a fixed polynomial
cost at the relevant frequency. Thus a single boost retains
a small negative power. We put the reflections back on only at
that point.
-/

section
open scoped RM.Wprice

open Packet
open scoped Bay

variable [BaseAPI] [RoughAPI]

/-! ### Powers in duality -/

section
variable [HPeriod] {b : Budget} {I : Type} [Fintype I] [Swap I]

theorem test_bound {x : Hy (CField I)} {R : Hy ℝ} (hx : Full x)
    (h : ∀ y : Hy (CField I), Full y → OBall b 1 y 1 → ‖cbra y x‖ ≲[b] R) :
    OBall b 1 x R := by
  let y : Hy (CField I) := (wnorm 1 x)⁻¹ • cbar x
  have gy : Full (cbar x) := fun s => (hx s).mono fun f => f.cbar (.full _)
  have e : Ev (Ball 1 y 1 ∧ ‖cbra y x‖ = wnorm 1 x) := by
    filter_upwards [full_ball hx] with _ g
    dsimp only [y]
    have hp := wnorm_nonneg 1 x
    refine ⟨((g.self.cbar .one).rsmul _).mono ?_, ?_⟩
    · rw [abs_inv, abs_of_nonneg hp]
      exact inv_mul_le_one
    · rw [cbra_rsmul_left, cbra_cbar_left, g.pair_self, ← Complex.ofReal_mul, sq,
        ← mul_assoc, mul_comm (wnorm 1 x)⁻¹, mul_inv_mul_cancel, Complex.norm_real, Real.norm_of_nonneg hp]
  refine RBall.iff.mpr ⟨full_ball hx, ?_⟩
  have z := h y (gy.rsmul _) (RBall.of_ball (e.mono fun t => t.1))
  price [z, e.mono fun t => t.2]

theorem spin_bra [SeamAPI] {i : Fin 3} (hz : Coeff b 1 (Z i))
    {x y : Hy (CField I)} (hx : Full x) (hy : Full y) (n : ℕ) :
    Ev (‖cbra y (spin i n x)‖ = ‖cbra (spin i n y) x‖) := by
  induction n generalizing y with
  | zero => exact .of_forall rfl
  | succ n ih =>
    have g : Ev (MMaps (full 1) 1 (momOp (I := I) (Z i))) :=
      hz.smooth_momOp.shift.omb_one.maps
    filter_upwards [g, full_spin hz hx n 1, full_ball hy, ih (full_mom hz hy)] with _ g hx hy e
    rw [spin_succ, g.cbraLaw' hx (by rw [inv_one]; exact hy.cbar .one),
      dag_momOp, cbarMat_momOp, MatOp.neg_ap, cbra_neg_left, norm_neg, e]
    rfl
end

variable [Request] [Design] [Scene]

theorem Z_coeff [Leak.ZAPI] (i : Fin 3) : Coeff puff 1 (Z i) :=
  Leak.ZAPI.coeff _

section
variable [Pace] [Mosaic] [Span] [TieSym] [RawKit] [Vac]

namespace Pass

def hear {I : Type} [Fintype I] [UIdx] (q : Pass) (north : Bool) (slot : Look)
    (A : Joint → I → ℂ) (x : CField I) : ℂ :=
  ∑ r, listen north slot q.j (fun t => A t r) r x

theorem Ringing.hear_bound [Leak.ZAPI] {I : Type} [Fintype I]
    {q : Hy Pass} {north : Bool} {A : Hy (Joint → I → ℂ)} {i : Fin 3}
    (h : Ringing q i north A) (ha : Active q) (slot : Look)
    {X : Hy (COp WaveIx I)} (hx : Smooth puff (q.k ^ (5 : ℕ)) (-3) X)
    {y : Hy Wave} (hy : Full y) (hc : OBall puff 1 y 1) (n : ℕ) :
    ‖q.hear north slot A (X (spin i n y))‖ ≲[puff] q.k ^ (8 : ℝ) := by
  unfold hear
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, norm_zero]; price []
  | @insert r s hr ih =>
    simp only [Finset.sum_insert hr]
    wprice [(h.weight ha r).boost_test slot (Z_coeff i) hx hy hc r n, ha.one, ih]

def ampJ [UIdx] (q : Pass) : COp WaveIx Ix.a := projectConn ⊚ (cut q.k ⊚ freeU)
def ampT [UIdx] (q : Pass) : COp WaveIx Ix.State := cut q.k ⊚ (opEmpty ⊚ freeU)

variable [VacCost] [ExtractionCost] [BandsAPI] {q : Hy Pass}

theorem Active.costJ (h : Active q) : Smooth puff (q.k ^ (5 : ℕ)) (-3) q.ampJ := by
  have hc := ((BandsAPI.cut h.one).focus.zoom (-4)).smooth
  have hz := ExtractionCost.conn_smooth.mul (hc.mul VacCost.u_smooth)
  exact (hz.mono_budget (Budget.base_le _)).adjust (by price [h.one]) (by norm_num)

theorem Active.costT (h : Active q) : Smooth puff (q.k ^ (5 : ℕ)) (-3) q.ampT := by
  have hc := ((BandsAPI.cut h.one).focus.zoom (-4)).smooth
  have hz := hc.mul (VacCost.k_smooth.mul VacCost.u_smooth)
  exact (hz.mono_budget (Budget.base_le _)).adjust (by price [h.one]) (by norm_num)

def label (q : Pass) (north : Bool) : Label := ⟨q.k, q.tile, north⟩

variable [StationAPI] [RawBasic] [RawStation] [VacStation] [VacBasic] [BeamAPI]
variable {north : Bool} {i : Fin 3} {l : Hy Label} {p : Hy Raw}

/-- Unfold both channels against a single test. -/
theorem Active.mix (h : Active q)
    (hj : Ringing q i north (q.stringJ north))
    (ht : Ringing q i north (q.stringT north))
    (hl : Ev (l = q.label north))
    (hp : Packet.Piece (pulse q.j q.density) l p)
    {x : Hy Wave} (hx : Full x) :
    Ev (cbra x p.clear =
      q.hear north .source (q.stringJ north) (q.ampJ x) +
      q.hear north .view (q.stringT north) (q.ampT x)) := by
  have U := VacCost.u_smooth.ready
  have K := VacCost.k_smooth.ready
  have C := (BandsAPI.cut h.one).smooth.ready
  have P := ExtractionCost.conn_smooth.ready
  filter_upwards [
    hp.finite, hp.j, hp.t, h.interior, hl,
    hx 0.5, full_ball (U.ap hx), full_ball (K.ap (U.ap hx)),
    C.mul_ap U hx, P.mul_ap (C.mul U) hx, K.mul_ap U hx, C.mul_ap (K.mul U) hx,
    full_cm (P.ap (C.ap (U.ap hx))), full_cm (C.ap (K.ap (U.ap hx))),
    hj.continuous, ht.continuous] with _ hf ej et hi hl hx hu hk ecu ej' eku et' hc hd cj ct
  rw [hf.clear hx, ej _ hu, et _ hk, hl, ampJ, ampT, ej', et', ecu, eku]
  exact congrArg₂ _ (listensJ _ _ cj hc.continuous) (listensT _ _ hi ct hd.continuous)

variable [Leak.ZAPI] [SeamAPI]

theorem Active.spin_cost (h : Active q)
    (hl : Ev (l = q.label north))
    (hp : Packet.Piece (pulse q.j q.density) l p)
    (ht : TuneUp i) (n : ℕ) :
    OBall puff 1 (spin i n p.clear) (q.k ^ (8 : ℝ)) := by
  have hz := Z_coeff i
  refine test_bound (full_spin hz hp.full _) fun y hy hc => ?_
  obtain ⟨hj, ht⟩ := ht q north h
  have a := hj.hear_bound h .source h.costJ hy hc n
  have b := ht.hear_bound h .view h.costT hy hc n
  have he := h.mix hj ht hl hp (full_spin hz hy n)
  have hs := spin_bra hz hp.full hy n
  wprice [hs, he.mono (fun e => congrArg norm e), a, b]

end Pass
end

/-! ### Restoring the mirror -/

variable [MirrorOK] [Leak.ZAPI] [SeamAPI] (i : Fin 3)

attribute [local instance_reducible] Lane.dom Lane.wt

def curtainMat [UIdx] : COp WaveIx WaveIx :=
  matrixOp fun p => viaWave p.2

theorem curtain_smooth : Smooth puff 1 0 curtainMat :=
  ((MirrorOK.wave.coef .wall).mono_budget (Budget.base_le _)).smooth_matrixOp

theorem mirror_spin {x : Hy Wave} (hx : Full x) :
    Ev (momOp (Z i) (mirrorOp x) = mirrorOp (momOp (Z i) x)) := by
  have hv : vfMirror (Z i) = Z i := by
    funext p
    rw [vfMirror, Z, Leak.ZAPI.mirror, mulVec_mulVec, ESU.mirrorRot_transpose_mul, one_mulVec]
  have m := ready_mirrorOp (I := WaveIx) Lane.F
  have z := (Z_coeff i).smooth_momOp (I := WaveIx)
  filter_upwards [m.mul_ap z.ready hx, z.ready.mul_ap m hx] with _ a b
  rw [← b, ← a, mirrorOp_momOp (cm_Z i (k := 0)).continuous, hv]

theorem mirror_cost {x : Hy Wave} (hx : Full x) {s : ℝ}
    (h : OBall puff (full s) x 1) (hm : OBall puff (full s) (momOp (Z i) x) 1) :
    OBall puff (full s) (momOp (Z i) (reflectWave .wall x)) 1 := by
  let K : Hy (COp WaveIx WaveIx) :=
    momOp (Z i) ⊚ curtainMat - curtainMat ⊚ momOp (Z i)
  have hv : Probe.Valid false puff (.vector (Z i)) := ⟨Z_coeff i, by simp⟩
  have k : Smooth puff 1 0 K := by
    have g := curtain_smooth.ad hv
    simp only [Probe.gain, sub_zero] at g
    exact g
  have m := ready_mirrorOp (I := WaveIx) Lane.F
  have y := m.ap hx
  have c := curtain_smooth.ready
  have z := (Z_coeff i).smooth_momOp (I := WaveIx)
  have e : Ev (K (mirrorOp x) + curtainMat (mirrorOp (momOp (Z i) x)) =
      momOp (Z i) (reflectWave .wall x)) := by
    filter_upwards [c.mul_ap m hx, c.mul_ap z.ready y, z.ready.mul_ap c y, mirror_spin i hx]
      with _ f a b g
    have r : reflectWave .wall = curtainMat ⊚ mirrorOp := MirrorOK.wave.factor .wall
    dsimp only [K]
    rw [MatOp.sub_ap, r, f, a, b, g, sub_add_cancel]
  refine RBall.congr ?_ e
  have mk := (shift_mirrorOp (I := WaveIx) (b := puff) (i := .F)).bound s
  have ck := curtain_smooth.shift.bound s
  have kk := k.shift.bound s
  simp only [Lane.wt_F, add_zero] at mk ck kk
  wprice [h, hm, mk, ck, kk]

/-! ### Piece estimate -/

theorem interpolate_cost {x : Hy Wave} {k : Hy ℝ} (hk : Ev (1 ≤ k))
    (a : OBall puff 1 x (k ^ (-0.06 : ℝ))) (b : OBall puff (full 1) x (k ^ (3:ℝ))) :
    OBall puff (full 0.01) x 1 := by
  have e : Ev (Ball (full 0.01) x
      (wnorm 1 x ^ (1-0.01 : ℝ) * wnorm (full 1) x ^ (0.01 : ℝ))) := by
    filter_upwards [a.fits, b.fits] with _ a b
    have h : Wt.mix 1 (full (I := WaveIx) 1) 0.01 = full 0.01 := by
      ext p
      rw [Wt.mix_apply, full_apply, full_apply, Wt.one_apply,
        Real.one_rpow, one_mul, Real.rpow_one]
    rw [← h]
    exact a.self.interp b.self (by constructor <;> norm_num)
  wprice [e, a, b, hk]

theorem boost_pair {x : Hy Wave} {k : Hy ℝ} (hk : Ev (1 ≤ k))
    (hx : Full x) (a : OBall puff 1 x (k ^ (-0.1 : ℝ)))
    (b : OBall puff (full 2) x (k ^ (3:ℝ)))
    (h : ∀ n, OBall puff 1 (spin i n x) (k ^ (8:ℝ))) :
    OBall puff (full 0.01) (momOp (Z i) (x + reflectWave .wall x)) 1 := by
  have mx := interpolate_mom hk (Z_coeff i) hx a h
  have mc := ((Z_coeff i).smooth_momOp (I := WaveIx)).shift.bound 1
  norm_num only [Lane.wt_F] at mc
  have hm := interpolate_cost hk mx (by wprice [mc, b])
  have e := b.fits.mono fun f => f.self.wmono (full.mono (by norm_num : (1:ℝ) ≤ 2))
  have xy : OBall puff (full 0.01) x 1 :=
    interpolate_cost hk (by wprice [hk, a]) (by wprice [b, e])
  simp only [map_add]
  wprice [hm, mirror_cost i hx xy hm]

variable [Pace] [Mosaic] [Span] [TieSym] [RawKit] [Vac]
variable [VacCost] [ExtractionCost] [BandsAPI] [CutAPI]
variable [StationAPI] [RawBasic] [RawStation] [VacStation] [VacBasic] [BeamAPI]
variable {j : Hy ℕ} {ρ : Hy Dens}

theorem piece_cost (ht : Pass.TuneUp i)
    (hi : Ev (50 ≤ date j ∧ date j ≤ Period.len - 40)) (hr : Spray ρ)
    {l : Hy Label} {p : Hy Raw} (h : Packet.Piece (pulse j ρ) l p) :
    OBall puff (full 0.01) (momOp (Z i) (p.clear + reflectWave .wall p.clear)) 1 := by
  obtain ⟨north, hn⟩ : ∃ north : Bool, Ev (l.north = north) := by
    by_cases e : Ev (l.north = true)
    · exact ⟨_, e⟩
    · exact ⟨false, (ev_not.mpr e).mono fun a => Bool.eq_false_iff.mpr a⟩
  let q : Hy Pass := ⟨j, ρ, l.k, l.tile⟩
  have hl : Ev (l = q.label north) := hn.mono fun e => by rw [← e]; rfl
  have ha : Pass.Active q :=
    ⟨h.mem.mono (fun f => (dyads_size (Finset.mem_filter.mp f.1).1).1), hi, hr, h.mem, h.size⟩
  exact boost_pair i ha.one h.full h.cost h.width (ha.spin_cost hl h ht)

theorem packet_cost (ht : Pass.TuneUp i)
    (hi : Ev (50 ≤ date j ∧ date j ≤ Period.len - 40)) (hr : Spray ρ)
    {f : Hy Wave} (h : Split (pulse j ρ) f) :
    OBall puff (full 0.01) (momOp (Z i) f) m := by
  obtain ⟨s, p, hc, he, h⟩ := h
  let g : Hy (Label → Wave) := fun l =>
    momOp (Z i) ((p l).clear + reflectWave .wall (p l).clear)
  have hz : OBall puff (full 0.01) (∑ l ∈ s, g l) (s.card * 1) :=
    RBall.hsum_const fun l hl => piece_cost i ht hi hr (h l hl)
  have e : Ev (-m • (∑ l ∈ s, g l) = momOp (Z i) f) :=
    he.mono fun e => by dsimp only at e; rw [e, MatOp.ap_smul, map_sum]
  refine RBall.congr ?_ e
  wprice [hc, hz]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold
