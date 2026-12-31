module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchFlat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.KID
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Splicing; harvesting Kerr density

Following Ig. The final assembly of the density
argument is at the end of this file. Here also the parts on supported
gluing.

Two splices:

* Fixed (`RoundAPI`), no columns: given vacuum data with exact Kerr
  end and a witness, perturb parameters to rational, staying vacuum
  with witness. Repair on a ball including the witness.
* Big (`GlueAPI`), columns detected by ten moments: splicing to Kerr
  on the shell. Here a sharp Sobolev estimate is important. For the
  asymptotic flux analysis, see Rank.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise

noncomputable section

section
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Topology Constraint ADS.Patch
open scoped _root_.ContDiff

/-! ## Preparing a splice -/

/-- Interpolate the data with an increasing radial cutoff. -/
def mix (φ : ℝ → ℝ) (i o : Data) : Data :=
  i + (fun x : V 3 => φ (rad x)) • (o - i)

/-- Requested change of residual, when planning to solve vacuum. -/
def forcing (v : Data) := -Res 0 v

/-- Corrected data given a solver. -/
def fix (c : ADS.Patch.Map) (v : Data) :=
  v + c 0 v (forcing v)

structure Ready (D : Set (V 3)) (v : Data) : Prop where
  good : Good univ v
  supp : Function.support (forcing v) ⊆ D

abbrev SmallTrial (w : Data) (D U : Set (V 3)) (δ : ℝ) (v : Data) :=
  Small 0 w D U δ 0 v (forcing v)

namespace Step

variable {a b : ℝ} {φ : ℝ → ℝ} {i o : Data} {x : V 3}

theorem left (h : Step a b φ) (hx : rad x ≤ a) : mix φ i o x = i x := by
  simp [mix, h.zero hx]

theorem right (h : Step a b φ) (hx : b ≤ rad x) : mix φ i o x = o x := by
  simp [mix, h.one hx]

theorem left_germ (h : Step a b φ) (hx : rad x < a) : mix φ i o =ᶠ[𝓝 x] i :=
  (continuous_rad.continuousAt.eventually (ge_mem_nhds hx)).mono fun _ hy => h.left hy

theorem right_germ (h : Step a b φ) (hx : b < rad x) : mix φ i o =ᶠ[𝓝 x] o :=
  (continuous_rad.continuousAt.eventually (le_mem_nhds hx)).mono fun _ hy => h.right hy

theorem valid (h : Step a b φ) (hi : i.ValidAt x) (ho : o.ValidAt x) :
    (mix φ i o).ValidAt x := by
  constructor
  · change (i.h x + φ (rad x) • (o.h x - i.h x)).PosDef
    rcases (h.nonneg (rad x)).eq_or_lt with e | e
    · rw [← e, zero_smul, add_zero]
      exact hi.pos
    rcases (h.le_one (rad x)).eq_or_lt with f | f
    · rw [f, one_smul, add_sub_cancel]
      exact ho.pos
    rw [smul_sub, add_comm, sub_add_eq_add_sub, add_sub_assoc]
    have pos := hi.pos.smul (sub_pos.mpr f)
    rw [sub_smul, one_smul] at pos
    exact (ho.pos.smul e).add pos
  · exact hi.symm.add ((ho.symm.sub hi.symm).smul _)

theorem ready [SecondAPI] {D : Set (V 3)} (h : Step a b φ) (hd : rad ⁻¹' Icc a b ⊆ D)
    (hi : i.SmoothVac) (ho : Vac {x | a ≤ rad x} o) :
    Ready D (mix φ i o) := by
  have hv (y) : ContDiffAt ℝ ∞ (mix φ i o) y ∧ (mix φ i o).ValidAt y := by
    rcases lt_or_ge (rad y) a with l|r
    · exact ⟨hi.cd.contDiffAt.congr_of_eventuallyEq (h.left_germ l),
        (hi.vac y).toValidAt.congr (h.left l.le)⟩
    · have ci := hi.cd.contDiffAt (x := y)
      exact ⟨ci.add (h.radial.contDiffAt.smul ((ho y r).1.sub ci)),
        h.valid (hi.vac y).toValidAt (ho y r).2.toValidAt⟩
  refine ⟨⟨fun y _ => (hv y).1.contDiffWithinAt, fun y _ => (hv y).2⟩, subset_trans ?_ hd⟩
  intro y hy
  have hn : ¬ (mix φ i o).VacAt y :=
    fun vac => hy (by rw [forcing, Pi.neg_apply, (vacAt_res (hv y).2).mp vac, neg_zero])
  exact ⟨le_of_not_gt fun l => hn ((hi.vac y).congr (h.left_germ l)),
    le_of_not_gt fun r => hn ((ho y (h.lt.trans r).le).2.congr (h.right_germ r))⟩

theorem tends (h : Step a b φ) {ι : Type} {l : Filter ι} {is os : ι → Data}
    (hi : TendsCAt ∞ l is i x) (ho : a ≤ rad x → TendsCAt ∞ l os o x) :
    TendsCAt ∞ l (fun t => mix φ (is t) (os t)) (mix φ i o) x := by
  rcases lt_or_ge (rad x) a with r | r
  · refine hi.congr ?_ (h.left_germ r).symm
    exact (tendsto_snd.eventually (continuous_rad.continuousAt.eventually
      (ge_mem_nhds r))).mono fun _ hr => (h.left hr).symm
  · exact hi.add (h.radial.contDiffAt.tendsCAt.smul ((ho r).sub hi))

end Step

section

variable {w : Data} {D U : Set (V 3)} {δ : ℝ} {S : Submodule ℝ Source}
variable {c : ADS.Patch.Map} {ι : Type} {l : Filter ι}

theorem eventually_smallTrial [Change.API]
    (hd : IsCompact D) (hu : IsCompact (closure U)) (hdu : D ⊆ closure U)
    (hδ : 0 < δ) (hw : w.SmoothVac)
    {v : ι → Data} (hv : ∀ᶠ t in l, Ready D (v t)) (ht : TendsCOn 12 l v w (closure U)) :
    ∀ᶠ t in l, SmallTrial w D U δ (v t) := by
  have near : ∀ᶠ t in l, PDE.CBall 10 (closure U) (v t - w) δ :=
    cBall_sub hu (fun x hx => (ht x hx).of_le (by decide)) hδ
  have z : Res 0 w = 0 := funext fun _ => (vac_univ.mpr hw).res trivial
  have low : TendsCOn ((10:ℕ):ℕ∞ω) l (fun t => forcing (v t)) 0 D := by
    intro x hx
    have hr := res_tendsCAt (n := ((10:ℕ):ℕ∞ω)) (by decide) isOpen_univ trivial
      (vac_univ.mpr hw).good (hv.mono fun _ r => r.good) (ht x (hdu hx))
      (tendsto_const_nhds (x := 0))
    simpa only [z, Pi.zero_apply, neg_zero] using! hr.neg
  filter_upwards [hv, near, cBall_zero hd low hδ] with t r n a
  have smooth := contDiffOn_univ.mp r.good.smooth
  exact ⟨by simpa using hδ.le, ⟨smooth.contDiffOn, fun y _ => r.good.valid y trivial⟩,
    n.restrict subset_closure,
    (contDiffOn_univ.mp (r.good.res_cd isOpen_univ _)).neg, r.supp,
    cBall_univ a hd.isClosed r.supp⟩

theorem fix_outside (sol : Solves 0 w D U S δ c)
    {v : Data} (sm : SmallTrial w D U δ v) {x} (hx : x ∉ D) :
    fix c v x = v x := by
  have z : c 0 v (forcing v) x = 0 := not_not.mp (mt (@sol.supp _ _ _ sm x) hx)
  rw [fix, Pi.add_apply, z, add_zero]

theorem fix_good (sol : Solves 0 w D U S δ c) (hs : D ⊆ U)
    {v : Data} (r : Ready D v) (sm : SmallTrial w D U δ v) :
    Good univ (fix c v) :=
  ⟨r.good.smooth.add (sol.smooth sm).contDiffOn,
    fun x _ => by
      by_cases h : x ∈ D
      · exact (sol.good sm).valid x (hs h)
      · exact (r.good.valid x trivial).congr (fix_outside sol sm h)⟩

theorem fix_col (sol : Solves 0 w D U S δ c)
    {v : Data} (sm : SmallTrial w D U δ v) :
    Res 0 (fix c v) ∈ S := by
  simpa only [fix, forcing, sub_neg_eq_add, sub_add_cancel] using sol.col sm

theorem smoothVac_of_no_res {v : Data} (h : Good univ v) (hz : Res 0 v = 0) :
    v.SmoothVac :=
  ⟨contDiffOn_univ.mp h.smooth, fun x =>
    (vacAt_res (h.valid x trivial)).mpr (congrFun hz _)⟩

theorem fix_tends [Change.API]
    (sol : Solves 0 w D U S δ c) (hw : w.SmoothVac)
    (hd : IsCompact D) (hu : IsCompact (closure U))
    {v₀ : Data} {v : ι → Data}
    (r : Ready D v₀) (sm : SmallTrial w D U δ v₀)
    (h : ∀ᶠ t in l, Ready D (v t) ∧ SmallTrial w D U δ (v t))
    (ht : ∀ x, TendsCAt ∞ l v v₀ x) (x) :
    TendsCAt ∞ l (fun t => fix c (v t)) (fix c v₀) x := by
  have tv : TendsCOn (∞+10) l v v₀ (closure U) := fun y _ => (ht y).of_le (by decide)
  have tf : TendsCOn (∞+10) l (fun t => forcing (v t)) (forcing v₀) D :=
    fun y _ => (res_tendsCAt (by decide) isOpen_univ trivial r.good
      (h.mono fun _ p => p.1.good)
      ((ht y).of_le (by decide)) tendsto_const_nhds).neg
  exact (ht x).add (sol.tendsCOn le_rfl hd hu (fun _ _ => hw.cd.contDiffAt)
    (h.mono fun _ p => p.2) sm tendsto_const_nhds tv tf x trivial)

end

/-! ## Fixed-scale splice -/

namespace Round

open Launch (SpliceWitness)

variable {d : Data}

/-- Witness persists under smooth convergence in vacuum.
The annulus is connected, so a subpatch witness suffices. -/
theorem persists [KID_API] (hd : d.SmoothVac) (hw : SpliceWitness d)
    {v : ℕ → Data} (hv : ∀ᶠ n in atTop, (v n).SmoothVac)
    (ht : ∀ x, TendsCAt ∞ atTop v d x) :
    ∀ᶠ n in atTop, SpliceWitness (v n) := by
  let U := ringSet 0.131 0.132
  have op : IsOpen U := isOpen_ringSet ..
  have con : IsPreconnected U := isPreconnected_Ioo.preimage_rad (by decide)
  have shape {e : Data} (h : e.SmoothVac) :
      ∀ x ∈ U, ContDiffAt ℝ 2 e x ∧ (e x).1.PosDef :=
    fun x _ => ⟨(h.cd.of_le (by decide)).contDiffAt, (h.vac x).pos⟩
  obtain ⟨W, ne, ho, hs, wk⟩ := hw
  have sub : W ⊆ U := fun x => hs x
  filter_upwards [KID_API.stable op con (shape hd) ho ne sub wk tendsto_const_nhds
    (fun x _ => (ht x).of_le (by decide)) (hv.mono fun _ h => shape h)] with n hn
  exact ⟨U, ne.mono sub, op, fun _ h => h, hn⟩

def ball (b : ℝ) : Set (V 3) := {x | rad x ≤ b}

variable [ADS.Patch.API] [Change.API]

/-- Solve with support in the ball (using the witness), retaining convergence. -/
theorem repair (hd : d.SmoothVac) (hw : SpliceWitness d) {b : ℝ} (hb : 1 < b)
    {v : ℕ → Data} (hr : ∀ᶠ n in atTop, Ready (ball b) (v n))
    (ht : ∀ x, TendsCAt ∞ atTop v d x) :
    ∃ e : ℕ → Data, (∀ x, TendsCAt ∞ atTop e d x) ∧
      ∀ᶠ n in atTop, (e n).SmoothVac ∧ ∀ x, b < rad x → e n x = v n x := by
  have region : Region (ball b) := by
    have h : ball b = ADS.Patch.shell 0 b :=
      Set.ext fun x => ⟨fun hx => ⟨rad_nonneg _, hx⟩, fun hx => hx.2⟩
    rw [h]
    exact API.shell (zero_lt_one.trans hb) (zero_lt_one.trans hb)
  let U := ringSet (-1) (b+1)
  have big : ball b ⊆ U := fun x hx =>
    ⟨(by norm_num : (-1:ℝ) < 0).trans_le (rad_nonneg x),
      lt_of_le_of_lt hx (lt_add_one _)⟩
  have cu : IsCompact (closure U) := (bounded_ringSet ..).isCompact_closure
  have good (s) : Good s d :=
    ⟨hd.cd.contDiffOn, fun x _ => (hd.vac x).toValidAt⟩
  obtain ⟨W, ne, op, bounds, hw⟩ := hw
  have sub : W ⊆ ball b := fun x hx =>
    ((bounds x hx).2.trans (lt_trans (by norm_num) hb)).le
  obtain ⟨δ, hδ, c, sol⟩ := API.solve region (isOpen_ringSet ..) big (good U)
    (API.none region (good _) op ne sub hw)

  have sm : ∀ᶠ n in atTop, SmallTrial d (ball b) U δ (v n) :=
    eventually_smallTrial region.compact cu (big.trans subset_closure) hδ hd hr
      (fun x _ => (ht x).of_le (by decide))

  -- At the limit datum the forcing and correction vanish
  have rz : forcing d = 0 :=
    neg_eq_zero.mpr (funext fun _ => (vac_univ.mpr hd).res trivial)
  have ready : Ready (ball b) d := ⟨good univ, by simp [rz]⟩
  have zero : Small 0 d (ball b) U δ 0 d 0 :=
    ⟨by simpa using hδ.le, good U,
      by rw [sub_self]; exact PDE.CBall.zero.mono hδ.le,
      contDiff_const, by simp, PDE.CBall.zero.mono hδ.le⟩
  have sm₀ : SmallTrial d (ball b) U δ d := by rwa [SmallTrial, rz]
  have fx : fix c d = d := by rw [fix, rz, sol.zero zero, add_zero]

  refine ⟨fun n => fix c (v n), fun x => ?_, ?_⟩
  · exact fx ▸ fix_tends sol hd region.compact cu ready sm₀ (hr.and sm) ht x
  · filter_upwards [hr, sm] with n r sm
    refine ⟨smoothVac_of_no_res (fix_good sol big r sm) ?_,
      fun x hx => fix_outside sol sm (not_le_of_gt hx)⟩
    exact fix_col sol sm

abbrev Params := ℝ × Dip

def datum (p : Params) := rest p.1 p.2.1 p.2.2

omit [ADS.Patch.API] [Change.API] in
theorem sequence (p : Params) :
    ∃ s, Tendsto s atTop (𝓝 p) ∧ ∀ n : ℕ, Rational (s n).1 (s n).2.1 (s n).2.2 := by
  choose r rat tends using fun x : ℝ => mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  let lift (v : V 3) (n : ℕ) : V 3 := fun i => r (v i) n
  have t (v) : Tendsto (lift v) atTop (𝓝 v) :=
    tendsto_pi_nhds.mpr fun i => tends (v i)
  exact ⟨fun n => (r p.1 n, lift p.2.1 n, lift p.2.2 n),
    (tends _).prodMk_nhds ((t _).prodMk_nhds (t _)),
    fun n => ⟨rat _ n, fun _ => rat _ n, fun _ => rat _ n⟩⟩

theorem splice [TailAPI] [SecondAPI]
    {p : Params} (seed : Seed p.1 p.2 d)
    {s : ℕ → Params} (ht : Tendsto s atTop (𝓝 p)) :
    ∃ (e : ℕ → Data) (r : ℝ), (∀ x, TendsCAt ∞ atTop e d x) ∧
      ∀ᶠ n in atTop, (e n).SmoothVac ∧ ∀ x, r ≤ rad x → e n x = datum (s n) x := by
  obtain ⟨r, hr⟩ := seed.exact
  obtain ⟨ρ, tail⟩ := TailAPI.stable seed.pos p.2
  obtain ⟨a, ha⟩ := exists_gt (max 1 (max r ρ))
  rw [max_lt_iff, max_lt_iff] at ha
  obtain ⟨b, hb⟩ := exists_gt a
  let φ := ramp a b
  have h : Step a b φ := step_ramp (zero_lt_one.trans ha.1) hb

  let v := fun n => mix φ d (datum (s n))
  have vr : ∀ᶠ n in atTop, Ready (ball b) (v n) := by
    filter_upwards [ht.eventually tail] with n hn
    refine h.ready (fun _ hm => hm.2) seed.valid (fun x hx => ?_)
    obtain ⟨vac, sm⟩ := hn x (ha.2.2.trans_le hx)
    exact ⟨sm.comp x (contDiffAt_const.prodMk contDiffAt_id), vac⟩

  have eq : mix φ d (datum p) = d := by
    funext x
    rcases le_total (rad x) a with hx | hx
    · exact h.left hx
    · have e : datum p x = d x := (hr x (ha.2.1.le.trans hx)).symm
      simp [mix, e]
  have vt (x) : TendsCAt ∞ atTop v d x := by
    have t (hx : a ≤ rad x) : TendsCAt ∞ atTop (fun n => datum (s n)) (datum p) x :=
      ((tendsCAt_const ht).prodMk tendsCAt_id).andThen
        (tail.self_of_nhds x (ha.2.2.trans_le hx)).2.tendsCAt
    exact eq ▸ h.tends seed.valid.cd.contDiffAt.tendsCAt t

  obtain ⟨e, et, he⟩ := repair seed.valid seed.witness (ha.1.trans hb) vr vt
  refine ⟨e, b+1, et, he.mono fun n hn => ⟨hn.1, fun x hx => ?_⟩⟩
  have h' := (lt_add_one b).trans_le hx
  exact (hn.2 x h').trans (h.right h'.le)

public theorem rounds [TailAPI] [SecondAPI] [KID_API] [WeightAPI] : RoundAPI where
  approximate {j v} hv {m q d} hd seed := by
    obtain ⟨s, ht, rat⟩ := sequence (m, q)
    obtain ⟨e, r, et, he⟩ := splice seed ht
    have vac := he.mono fun _ h => h.1
    have ok := WeightAPI.move hv hd seed ht.fst_nhds ht.snd_nhds vac
      (fun x => (et x).of_le (WithTop.coe_le_coe.mpr le_top))
      ⟨r, he.mono fun _ h => h.2⟩
    obtain ⟨n, mem, w, good, tail⟩ :=
      (ok.and ((persists seed.valid seed.witness vac et).and he)).exists
    exact ⟨(s n).1, (s n).2, e n, mem,
      ⟨(hv.strong _ _ _ mem).pos, good, w, r, tail⟩, rat n⟩

end Round

/-! ## Big splice -/

namespace Glue

open scoped _root_.Matrix
open MeasureTheory

lemma ready_flat : Data.euclidean.SmoothVac := by
  refine ⟨contDiff_const, fun x => ⟨Data.validAt_euclidean x, ?_, ?_⟩⟩
  · change Coord.ham (fun _ => 1) (fun _ => 0) x = 0
    simp [Coord.ham, Coord.scalar_const]
  · change Coord.mom (fun _ => 1) (fun _ => 0) x = 0
    ext; simp [Coord.mom, Coord.nabla, pd]

/-! ### Moments of a compact source -/

def density (f : Source) (x : V 3) := test x (f x)

structure SourceOK (S : Set (V 3)) (f : Source) : Prop where
  cd : Continuous f
  supp : tsupport f ⊆ S

section
variable {S : Set (V 3)} {f : Source}

lemma SourceOK.zero (ok : SourceOK S f) (x) (hx : x ∉ S) : density f x = 0 := by
  have : x ∉ tsupport f := fun h => hx (ok.supp h)
  rw [density, image_eq_zero_of_notMem_tsupport this, test_zero]

lemma SourceOK.integrable (ok : SourceOK S f) (hc : IsCompact S) :
    Integrable (density f) :=
  (continuous_test.comp (continuous_id.prodMk ok.cd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hc fun x hx => by
      by_contra h
      exact hx (ok.zero x h))

lemma moment_projection (hc : IsCompact S) (ok : SourceOK S f) (zero : moments f = 0)
    (p : Ten → ℝ) (a : ∀ x y, p (x + y) = p x + p y)
    (b : ∀ (c : ℝ) x, p (c • x) = c • p x) :
    (∫ x, p (density f x)) = 0 := by
  let L : Ten →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ⟨⟨p, a⟩, b⟩
  refine (L.integral_comp_comm (ok.integrable hc)).trans ?_
  change L (moments f) = _
  rw [zero, map_zero]

lemma no_moments (hc : IsCompact S) (ok : SourceOK S f) (zero : moments f = 0) :
    NoMoments f where
  mass := moment_projection hc ok zero (fun z => z.1.1) (fun _ _ => rfl) (fun _ _ => rfl)
  momentum i := moment_projection hc ok zero (fun z => z.1.2 i) (fun _ _ => rfl) (fun _ _ => rfl)
  boost i := by
    simpa only [density, test, Pi.smul_apply, smul_eq_mul, boost, mul_comm] using
      moment_projection hc ok zero (fun z => z.2.1 i) (fun _ _ => rfl) (fun _ _ => rfl)
  rotation i j := by
    let v : V 3 := Pi.single i 1 ⨯₃ Pi.single j 1
    simpa only [density, test, v, cross_dot_cross, dotProduct_single, mul_one, rotation] using
      moment_projection hc ok zero (fun z => z.2.2 ⬝ᵥ v)
        (fun _ _ => add_dotProduct ..) (fun _ _ => smul_dotProduct ..)

lemma tends_moments {ι : Type} {l : Filter ι} {g : ι → Source}
    (hc : IsCompact S) (ok : SourceOK S f) (good : ∀ᶠ i in l, SourceOK S (g i))
    (h : TendsCOn 0 l g f S) :
    Tendsto (fun i => moments (g i)) l (𝓝 (moments f)) := by
  have td : TendsCOn 0 l (fun i => density (g i)) (density f) S :=
    fun x hx => (tendsCAt_id.prodMk (h x hx)).post
      (contDiffAt_test contDiffAt_fst contDiffAt_snd)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let M := volume.real S + 1
  have p : 0 < M := by unfold M; positivity
  filter_upwards [good, cBall_sub (k := 0) hc td (div_pos he p)] with i hi hb
  rw [dist_eq_norm]
  change ‖(∫ x, density (g i) x) - ∫ x, density f x‖ < _
  rw [← integral_sub (hi.integrable hc) (ok.integrable hc),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  · calc
      _ ≤ ε / M * volume.real S :=
        norm_setIntegral_le_of_norm_le_const hc.measure_lt_top fun _ hx => hb.norm_le hx
      _ < ε / M * M := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos he p)
      _ = ε := div_mul_cancel₀ _ p.ne'
  · intro x hx
    rw [hi.zero x hx, ok.zero x hx, sub_self]

end

/-! ### The device on a fixed annulus -/

def D : Set (V 3) := rad ⁻¹' Icc 0.75 0.95
def U := ringSet 0.7 1

lemma op : IsOpen U := isOpen_ringSet ..

lemma compact : IsCompact D :=
  (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) fun _ h => h.2

lemma cu : IsCompact (closure U) := (bounded_ringSet ..).isCompact_closure

lemma sub : D ⊆ U :=
  fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans_lt (by norm_num)⟩

lemma csub : closure U ⊆ neck :=
  have : closure U ⊆ rad ⁻¹' Icc 0.7 1 :=
    closure_minimal (fun _ h => ⟨h.1.le, h.2.le⟩) (isClosed_Icc.preimage continuous_rad)
  fun _ h => ⟨lt_of_lt_of_le (by norm_num) (this h).1, (this h).2.trans_lt (by norm_num)⟩

lemma sub_neck : U ⊆ neck := subset_closure.trans csub

def OK (δ : ℝ) (v : Data) :=
  Ready D v ∧ SmallTrial Data.euclidean D U δ v

structure Device (j : ℕ) where
  δ : ℝ
  pos : 0 < δ
  c : ADS.Patch.Map
  S : Submodule ℝ Source
  col : FlatColumns D S
  sol : Solves 0 Data.euclidean D U S δ c
  sharp : ∃ C : ℝ, ∀ v i b, OK δ v → OK δ i → i.SmoothVac →
    energy j U (i - Data.euclidean) ≤ 1 →
    0 ≤ b → b ≤ 1 → energy j U (v - i) ≤ ENNReal.ofReal b ^ 2 →
    energy j univ (c 0 v (forcing v)) ≤ ENNReal.ofReal (C*b) ^ 2

variable {j : ℕ}

namespace Device
variable (M : Device j)

lemma source {v} (hv : OK M.δ v) : SourceOK D (Res 0 (fix M.c v)) :=
  let a := M.col.detection.cols _ (fix_col M.sol hv.2)
  ⟨a.1.continuous, a.2.trans interior_subset⟩

lemma joined {i o} (hv : OK M.δ (mix step i o)) :
    Joined i o (fix M.c (mix step i o)) where
  smooth := contDiffOn_univ.mp (fix_good M.sol sub hv.1 hv.2).smooth
  valid x := (fix_good M.sol sub hv.1 hv.2).valid x trivial
  inner _ hx := (fix_outside M.sol hv.2 (fun h => hx.not_ge h.1)).trans
    (step_ok.left (hx.le.trans (by norm_num)))
  outer _ hx := (fix_outside M.sol hv.2 (fun h => hx.not_ge h.2)).trans
    (step_ok.right (hx.le.trans' (by norm_num)))
  solves h := smoothVac_of_no_res (fix_good M.sol sub hv.1 hv.2)
    (M.col.separates _ (fix_col M.sol hv.2) (no_moments compact (M.source hv) h))

lemma continuous_charge [Change.API]
    {i : Data} {os : Ten → Data} {p : Ten}
    (hi : i.SmoothVac)
    (ho : ∀ x ∈ exterior, ContDiffAt ℝ ∞ (Function.uncurry os) (p, x))
    (good : ∀ᶠ q in 𝓝 p, OK M.δ (mix step i (os q))) :
    ContinuousAt (fun q => charge (fix M.c (mix step i (os q)))) p := by
  have p0 := good.self_of_nhds
  have ht x : TendsCAt ∞ (𝓝 p) (fun q => mix step i (os q)) (mix step i (os p)) x :=
    step_ok.tends hi.cd.contDiffAt.tendsCAt fun hx =>
      ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
        (ho x (lt_of_lt_of_le (by norm_num) hx)).tendsCAt
  have tf := fix_tends M.sol ready_flat compact cu p0.1 p0.2 good ht
  refine tends_moments compact (M.source p0) (good.mono (fun _ h => M.source h)) (fun x _ => ?_)
  exact res_tendsCAt (by decide) isOpen_univ trivial (fix_good M.sol sub p0.1 p0.2)
    (good.mono fun _ h => fix_good M.sol sub h.1 h.2)
    ((tf x).of_le (by decide)) tendsto_const_nhds

end Device

/-! ### Small errors on the neck -/

open Ultra

lemma neck_bounded : Bornology.IsBounded neck := bounded_ringSet ..

structure Fit (j : ℕ) (v : Hy Data) (t : Hy ℝ) : Prop where
  high : SmallH j neck v t
  low : SmallC 12 neck v t

variable {v w : Hy Data} {t : Hy ℝ}

lemma const_mul {b : Hy ℝ} (c : ℝ) (hb : b ≺ t) : c * b ≺ t := by
  simpa only [one_mul] using (Bound.const c).mul_strict hb (Ev.of_forall one_ne_zero)

namespace Fit

lemma mono (h : Fit j v t) {s : Hy ℝ} (hs : t ≲ s) : Fit j v s :=
  ⟨h.high.mono hs, h.low.mono hs⟩

lemma add (h : Fit j v t) (g : Fit j w t) : Fit j (v + w) t :=
  ⟨h.high.add g.high isOpen_neck, h.low.add g.low⟩

lemma sub (h : Fit j v t) (g : Fit j w t) : Fit j (v - w) t :=
  ⟨h.high.sub g.high isOpen_neck, h.low.sub g.low⟩

lemma of_C (hj : 100 ≤ j) (h : SmallC j neck v t) : Fit j v t :=
  ⟨h.smallH isOpen_neck.measurableSet neck_bounded, h.lower (by omega)⟩

lemma of_shell (hj : 100 ≤ j) (h : SmallH j shell v t) : Fit j v t :=
  ⟨h.restrict neck_shell, h.ring (by norm_num) (by norm_num) (by omega)⟩

lemma cut (hj : 100 ≤ j) (h : Fit j v t)
    {φ : V 3 → ℝ} (cd : ContDiff ℝ ∞ φ) : Fit j (φ • v) t := by
  obtain ⟨a, ha⟩ := PDE.exists_cBall (k := j) neck_bounded.isCompact_closure
    fun _ _ => cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hav := ha.restrict subset_closure
  refine ⟨h.high.cut isOpen_neck hav, ?_⟩
  have ha' := hav.lower (by omega : 12 ≤ j)
  obtain ⟨b, hb, cb⟩ := h.low
  refine ⟨_, const_mul (2 ^ 12 * a) hb, ?_⟩
  filter_upwards [cb] with _ g
  refine ⟨mul_nonneg (mul_nonneg (by positivity) ha'.nonneg) g.nonneg,
    fun x hx => (ha'.contDiffAt x hx).smul (g.contDiffAt x hx), fun x hx => ?_⟩
  refine (jnorm_smul (ha'.contDiffAt x hx) (g.contDiffAt x hx)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha'.bound _ hx) (by positivity))
    (g.bound _ hx) (jnorm_nonneg ..) (mul_nonneg (by positivity) ha'.nonneg)

lemma mixed (hj : 100 ≤ j) {z : Hy Data}
    (hv : Fit j (v-z) t) (hw : Fit j (w-z) t) :
    Fit j (mix step v w - z) t := by
  have d : Fit j (w - v) t := by simpa only [sub_sub_sub_cancel_right] using hw.sub hv
  simpa only [mix, sub_add_eq_add_sub] using hv.add (cut hj d step_ok.radial)

end Fit

lemma ev_le {b : Hy ℝ} (hb : b ≺ 1) {ε : ℝ} (he : 0 < ε) : Ev (b ≤ ε) := by
  filter_upwards [hb.little he] with _ h
  exact (le_abs_self _).trans (by simpa using h)

lemma energy_small (h : Fit j v 1) : Ev (energy j U v ≤ 1) := by
  obtain ⟨b,hb,e⟩ := (h.high.restrict sub_neck).tiny
  filter_upwards [ev_le hb zero_lt_one, e] with _ l g
  exact g.trans (pow_le_one' (by simpa using l) _)

lemma ready_actual {d : Data} (hd : d.SmoothVac) : Ready D d := by
  have h := vac_univ.mpr hd
  refine ⟨h.good, fun x hx => False.elim (hx ?_)⟩
  simp only [forcing, Pi.neg_apply, h.res (mem_univ x), neg_zero]

lemma ev_OK [Change.API] {δ} (hδ : 0 < δ) (r : Ev (Ready D v))
    (h : Fit j (v - Data.euclidean) 1) : Ev (OK δ v) := by
  refine r.and (eventually_smallTrial compact cu (sub.trans subset_closure) hδ ready_flat r ?_)
  obtain ⟨b,hb,cb⟩ := h.low
  intro x hx
  refine tend_sub (k := 12) ?_ (isOpen_neck.mem_nhds (csub hx)) contDiffAt_const
  intro ε he
  filter_upwards [cb, ev_le hb he] with _ h le using h.mono le

lemma Device.correction [Change.API] (M : Device j) (hj : 100 ≤ j)
    (ht : t ≲ 1) (ok : Ev (OK M.δ v))
    {i : Hy Data} (hi : Ev i.SmoothVac)
    (ih : Fit j (i - Data.euclidean) 1) (h : Fit j (v - i) t) :
    Fit j (M.c 0 v (forcing v)) t := by
  suffices h : SmallH j univ (M.c 0 v (forcing v)) t from
    Fit.of_shell hj (h.restrict (subset_univ _))
  refine ⟨ok.mono (fun h => ((M.sol.smooth h.2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn), ?_⟩
  obtain ⟨C, hc⟩ := M.sharp
  have oki := ev_OK M.pos (hi.mono ready_actual) ih
  obtain ⟨b, hb, e⟩ := (h.high.restrict sub_neck).tiny.exists_nonneg
  refine ⟨_, const_mul C hb, ?_⟩
  filter_upwards [ok, oki, hi, energy_small ih, ev_le (hb.trans_bound ht) zero_lt_one, e]
    with _ a b' c d l e using hc _ _ _ a b' c d e.1 l e.2

/-! ### Applying the device -/

lemma Device.glue [SecondAPI] [Change.API] (M : Device j) (hj : 100 ≤ j)
    {m : ℝ} {n : Hy ℕ} (hn : Huge n) (hb : Baseline m n)
    {i o : Hy Data} (hi : Stock j m n i) {p : Hy Ten} (ho : Sends m n p o) :
    Ev (OK M.δ (mix step i o)) ∧
    Join j m n i o (fix M.c (mix step i o)) := by
  have h3 : τ n ^ 3 ≲ 1 := by simpa using hn.τ_small.bound.pow 3
  have h2 : τ n ^ 2 ≺ 1 := by simpa using hn.τ_pow (by decide : 0 < 2)
  have f := Fit.of_C hj (((hb.near j).small h2).restrict neck_shell)
  have a := Fit.of_shell hj hi.small
  have g := Fit.mixed hj a (Fit.of_C hj (ho.near j))
  have r : Ev (Ready D (mix step i o)) := by
    filter_upwards [hi.global_vac, ho.vac] with _ h k
    exact step_ok.ready (fun _ x => ⟨le_trans (by norm_num) x.1, le_trans x.2 (by norm_num)⟩)
      h (k.mono (fun _ x => lt_of_lt_of_le (by norm_num : (0.25:ℝ) < 0.8) x))
  have ok : Ev (OK M.δ (mix step i o)) :=
    ev_OK M.pos r (j := j) (by simpa using (g.mono h3).add f)
  have c := M.correction hj h3 ok hi.global_vac
    (by simpa using (a.mono h3).add f) (by simpa using g.sub a)
  have final : Fit j (fix M.c (mix step i o) - base m n) (τ n ^ 3) := by
    simpa only [fix, sub_add_eq_add_sub] using g.add c
  exact ⟨ok, ok.mono M.joined, final.low.lower (by decide), final.high.restrict sub_neck⟩

lemma around {P : Hy (Ten → Prop)}
    (h : ∀ p : Hy Ten, ‖p‖ ≲ 1 → Ev (P p))
    {p : Hy Ten} (hp : ‖p‖ ≲ 1) :
    Ev (∀ᶠ q in 𝓝 p, P q) := by
  have all : Ev (∀ q, ‖q‖ < ‖p‖ + 1 → P q) := by
    rw [ev_forall]
    intro q
    rw [ev_imp]
    exact fun t => h q ((Bound.of_le (Ev.of_forall (norm_nonneg _)) (t.mono le_of_lt)).trans
      (hp.add Bound.rfl))
  exact all.mono fun g =>
    ((continuous_norm.continuousAt).eventually (gt_mem_nhds (lt_add_one _))).mono g

theorem can [ADS.Patch.API] [Sharp] (hj : 100 ≤ j) : Nonempty (Device j) := by
  have hd : Region D := ADS.Patch.API.shell (by norm_num) (by norm_num)
  obtain ⟨S,hS⟩ := ADS.Patch.API.flat hd
  obtain ⟨δ, pos, c, sol, est⟩ := Sharp.patch hd op sub hS.detection
  obtain ⟨C, _, hc⟩ := est j hj
  refine ⟨δ, pos, c, S, hS, sol, C, ?_⟩
  intro v i b vv ii hi
  have z : Res 0 i = 0 := funext fun x => (vac_univ.mpr hi).res (mem_univ x)
  refine hc v (forcing v) i b vv.2 ?_ ?_
  · simpa only [SmallTrial, forcing, z, neg_zero] using ii.2
  · rw [z, zero_sub]
    exact fun _ _ => rfl

public theorem works [SecondAPI] [ADS.Patch.API] [Change.API] [Sharp] : GlueAPI where
  make {_} hj {_ n} hn hb {i} hi {f} hf := by
    obtain ⟨M⟩ := can hj
    have glue (p : Hy Ten) (hp : ‖p‖ ≲ 1) := M.glue hj hn hb hi (hf.sends hn hp)
    refine ⟨fun p => fix M.c (mix step i (f n p)), fun p hp => ⟨(glue p hp).2, ?_⟩⟩
    have a : Ev (∀ᶠ q in 𝓝 p, OK M.δ (mix step i (f n q))) :=
      around (fun q hq => (glue q hq).1) hp
    filter_upwards [hi.global_vac, hf.joint hn hp, a] with _ iv ov ok
    exact M.continuous_charge iv ov ok

end Glue

end

/-! ## Harvest: final assembly for Kerr density -/

section

open Filter Topology Ultra
open scoped ContDiff

/-! ### Normalization of errors

Ten moments. The constant and linear tests each have their own
normalization that allows us to see the charges. For errors, being
little-o in the smaller of the two scales is certainly sufficient.
-/

theorem normalize_sub (n) (x y) :
    normalize n (x - y) = normalize n x - normalize n y := by
  simp [normalize, smul_sub]

theorem normalize_continuous (n) : Continuous (normalize n) :=
  by unfold normalize; fun_prop

theorem zero_of_normalize {n} {x} (h : normalize n x = 0) : x = 0 := by
  have nz := (τ_pos n).ne'
  simpa [normalize, Prod.ext_iff, nz] using h

theorem scaled_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {t : Hy ℝ} (ht : Ev (0 < t)) (hx : ‖x‖ ≺ t) :
    Near (𝓝 0) (t⁻¹ • x) := by
  rw [near_nhds_iff]
  have h := (Bound.refl (t⁻¹)).mul_strict hx (ht.mono fun h => inv_ne_zero h.ne')
  refine (Bound.of_ev_eq ?_).trans_strict (h.trans_bound (Bound.of_ev_eq ?_))
  · exact ht.mono fun h => by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  · exact ht.mono fun h => inv_mul_cancel₀ h.ne'

theorem small_normalize {n : Hy ℕ} (hn : Huge n) {x : Hy Ten} (hx : ‖x‖ ≺ τ n ^ 5) :
    Near (𝓝 0) (normalize n x) := by
  have pos k : Ev (0 < τ n ^ k) := Ev.of_forall (pow_pos (τ_pos _) (k : ℕ))
  have h1 := scaled_small (pos 5) hx
  have h2 := scaled_small (pos 4) (hx.trans (hn.τ_pow (by decide)))
  exact (h1.map_nhds continuousAt_fst).prodMk (h2.map_nhds continuousAt_snd)

/-! ### Degree-zero cancellation at order τ⁴

We use the telescoping estimate again, now on fixed Kerr ends.
-/

variable {m : ℝ}

theorem fixed_end [SecondAPI] {f} (hf : Family m f) (q : Dip) {n : Hy ℕ} (hn : Huge n) :
    let x : Hy Data := zoom (R n) (rest m q.1 q.2)
    Light m n x ∧
      SmallC 2 neck (x - base m n - τ n ^ 4 • A m q - τ n ^ 5 • B m 0) (τ n ^ 5) := by
  intro x
  have h := hf.sends hn (p := (0, q)) (Bound.const _)
  have eq : Ev (Set.EqOn x (f n (0, q)) exterior) :=
    h.at_rest.mono fun r => by simpa [outerRest, mass] using (r rfl).symm
  have hz : ‖(0 : Mono)‖ ≺ 1 := by
    simp only [norm_zero, strict_zero_iff]; exact Ev.of_forall one_ne_zero
  refine ⟨⟨(h.vac.and eq).mono (fun p => (p.1.congr isOpen_exterior p.2).mono band_exterior),
    ((h.bend 2 hz).restrict band_shell).congr isOpen_band ?_⟩,
    h.expansion.congr isOpen_neck ?_⟩
  · exact eq.mono fun e _ hx => sub_left_inj.mpr (e (band_exterior hx))
  · exact eq.mono fun e _ hx =>
      sub_left_inj.mpr (sub_left_inj.mpr (sub_left_inj.mpr (e (neck_exterior hx))))

theorem vanished {n : Hy ℕ} (hn : Huge n) {a z : Ten}
    (h : Near (𝓝 z) (normalize n (τ n ^ 4 • a))) : a.1 = 0 := by
  have small : Near (𝓝 (0:Mono)) (τ n • (normalize n (τ n ^ 4 • a)).1) := by
    simpa only [zero_smul] using! (tends_τ.comp hn).smul (h.map_nhds continuousAt_fst).tendsto
  refine (small.eq_of_const (Ev.of_forall ?_)).symm
  intro
  simp only [normalize, Prod.smul_fst, ← mul_smul]
  rw [show τ n * ((τ n ^ 5)⁻¹ * τ n ^ 4) = 1 by field_simp [(τ_pos n).ne'], one_smul]

section

variable [SecondAPI] [EchoAPI] [RankAPI] [TailAPI]

theorem flux_A_fst (hm : 0 < m) (q) : (flux (A m q)).1 = 0 := by
  obtain ⟨f, hf⟩ := TailAPI.family hm
  obtain ⟨z, hz⟩ := EchoAPI.telescope (TailAPI.baseline hm)
    (rest m q.1 q.2) (fun hn => (fixed_end hf q hn).1)
  obtain ⟨n, hn⟩ := exists_near (atTop (α := ℕ))
  let x : Hy Ten := flux (zoom (R n) (rest m q.1 q.2) - base m n)
  have hx : Near (𝓝 ((0,z):Ten)) (normalize n x) := by
    simp only [near_nhds_iff, dist_eq_norm]
    exact hz hn
  have h := EchoAPI.linear (Ev.of_forall (RankAPI.smoothA m q))
    (Ev.of_forall (RankAPI.smoothB m 0)) (fixed_end hf q hn).2
  obtain ⟨_, _, hr, _⟩ := RankAPI.rank hm
  simp only [hr, map_zero, Prod.mk_zero_zero, smul_zero, sub_zero] at h
  have hnear := small_normalize hn h
  refine vanished hn (z := (0,z)) ?_
  simpa only [x, normalize_sub, sub_sub_cancel, sub_zero] using!
    hx.tendsto.sub hnear.tendsto

theorem outgoing_readout (hm : 0 < m) :
    ∃ L : Ten ≃L[ℝ] Ten, (∀ z, (L.symm (0,z)).1 = 0) ∧
      ∀ {n : Hy ℕ} {p : Hy Ten} {o : Hy Data}, Huge n → Sends m n p o →
        Near (𝓝 0) (normalize n (flux (o - base m n)) - L p) := by
  obtain ⟨L₀, L₁, b, a⟩ := RankAPI.rank hm
  let L := L₀.prodCongr L₁
  refine ⟨L, fun _ => map_zero L₀.symm, ?_⟩
  have ae (q) : flux (A m q) = (0, L₁ q) := Prod.ext (flux_A_fst hm q) (a q)
  have charge_id (n : ℕ) (p : Ten) (x : Ten) :
      normalize n (x - τ n ^ 4 • flux (A m p.2) - τ n ^ 5 • flux (B m p.1))
        = normalize n x - L p := by
    have z (k : ℕ) : τ n ^ k ≠ 0 := pow_ne_zero _ (τ_pos n).ne'
    change _ = normalize n x - (L₀ p.1, L₁ p.2)
    rw [ae, b]
    simp [normalize, smul_sub, z]
  intro n p o hn sends
  have h := EchoAPI.linear (Ev.of_forall (RankAPI.smoothA m p.2))
    (Ev.of_forall (RankAPI.smoothB m p.1)) sends.expansion
  exact (small_normalize hn h).congr (Ev.of_forall (charge_id ..))

end

/-! ### Brouwer and final splice -/

/-- Solve equations that are approximated infinitesimally well (uniformly
on compact sets) by an invertible affine map. -/
theorem affine_zero
    (F : Hy (Ten → Ten)) (L : Ten ≃L[ℝ] Ten) (z : Ten)
    (h : ∀ p : Hy Ten, ‖p‖ ≲ 1 →
      Near (𝓝 z) (L p - F p) ∧ Ev (ContinuousAt F p)) :
    ∃ p : Hy Ten, ‖p‖ ≲ 1 ∧ Near (𝓝 (L.symm z)) p ∧ Ev (F p = 0) := by
  let G : Hy (Ten → Ten) := fun x => L.symm (L x - F x)
  let c := L.symm z
  let ball := Metric.closedBall c 1
  have compact : IsCompact ball := isCompact_closedBall ..
  have bd (p : Hy Ten) (hp : Ev (p ∈ ball)) : ‖p‖ ≲ 1 := by
    obtain ⟨r, hr⟩ := compact.isBounded.exists_norm_le
    exact bound_one_iff.mpr ⟨r, hp.mono fun h => by rw [abs_norm]; exact hr _ h⟩
  have introBall : Ev (∀ p ∈ ball, G p ∈ ball ∧ ContinuousAt G p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    obtain ⟨t, hc⟩ := h p (bd p hp)
    have tg : Near (𝓝 c) (G p) := t.map_nhds L.symm.continuous.continuousAt
    exact (tg.mem (Metric.closedBall_mem_nhds _ one_pos)).and (hc.mono fun hf =>
      L.symm.continuous.continuousAt.comp (L.continuous.continuousAt.sub hf))
  have exists_fixed : Ev (∃ p ∈ ball, G p = p) :=
    introBall.mono fun hi =>
      schauder ⟨c, Metric.mem_closedBall_self zero_le_one⟩ (convex_closedBall ..)
        compact (fun p hp => (hi p hp).2.continuousWithinAt) (fun p hp => (hi p hp).1)
  obtain ⟨p, hp⟩ := ev_exists.mp exists_fixed
  have b := bd p (hp.mono fun i => i.1)
  have tg : Near (𝓝 c) (G p) := (h p b).1.map_nhds L.symm.continuous.continuousAt
  refine ⟨p, b, tg.congr (hp.mono fun i => i.2), hp.mono fun i => ?_⟩
  have e : L p - F p = L p := (L.apply_symm_apply _).symm.trans (congrArg L i.2)
  exact sub_eq_self.mp e

theorem moment_algebra {out pred inp act : Hy Ten} {z : Ten}
    (hout : Near (𝓝 0) (out - pred))
    (hin : Near (𝓝 z) inp)
    (h : ‖act - (out - inp)‖ ≺ 1) :
    Near (𝓝 z) (pred - act) := by
  have t : Near (𝓝 0) (act - (out - inp)) := by
    simpa only [near_nhds_iff, dist_zero_right] using h
  have u : Near (𝓝 z) (inp - (out - pred) - (act - (out - inp))) := by
    simpa only [sub_zero] using! (hin.tendsto.sub hout.tendsto).sub t.tendsto
  exact u.congr (Ev.of_forall (by intro; abel))

variable [SecondAPI] [EchoAPI] [RankAPI] [TailAPI]
variable [WeightAPI] [GlueAPI]

theorem exact_end {j} (hj : 100 ≤ j) {v} (hv : StrongOpen j v)
    {d} (hd : (m, 0, d) ∈ v) (hw : Launch.SpliceWitness d) :
    ∃ m' q' d', (m', 0, d') ∈ v ∧ Seed m' q' d' := by
  have h := hv.strong _ _ _ hd
  have hm := h.pos

  -- glue
  obtain ⟨f, send⟩ := TailAPI.family hm
  obtain ⟨n, hn⟩ := exists_near (atTop (α := ℕ))
  have baseline := TailAPI.baseline hm hn
  have stock := WeightAPI.incoming hj h hn
  obtain ⟨w, glue⟩ := GlueAPI.make hj hn baseline stock send

  -- charges on each side
  obtain ⟨z, incoming⟩ := EchoAPI.telescope (TailAPI.baseline hm) d
    (fun g => (WeightAPI.incoming hj h g).toLight)
  obtain ⟨L, sep, outgoing⟩ := outgoing_readout hm

  -- actual moment equations, and their approximation
  let F : Hy (Ten → Ten) := fun p => normalize n (charge (w p))
  have approx (p : Hy Ten) (hp : ‖p‖ ≲ 1) :
      Near (𝓝 ((0,z) : Ten)) (L p - F p) ∧ Ev (ContinuousAt F p) := by
    obtain ⟨joints, cont⟩ := glue p hp
    have o := send.sends hn hp
    have bal := EchoAPI.balance hn baseline stock o joints
    refine ⟨moment_algebra (outgoing hn o) ?_ bal, cont.mono fun hc =>
      (normalize_continuous n).continuousAt.comp hc⟩
    simpa only [near_nhds_iff, dist_eq_norm] using incoming hn

  obtain ⟨p, hp, close, eq⟩ := affine_zero F L (0,z) approx
  have hp0 : ‖p.1‖ ≺ 1 := by
    simpa only [sep, near_nhds_iff, dist_zero_right] using close.map_nhds continuousAt_fst
  exact WeightAPI.harvest hj hv hd hw hn hp hp0 (send.sends hn hp) (glue p hp).1
    (eq.mono fun e => zero_of_normalize e)

public theorem density [RoundAPI] [SparkAPI] : Theory where
  dense {_} hj {_ _} hd hw ε he := by
    obtain ⟨v, hv, mem, test⟩ := WeightAPI.close hd he
    obtain ⟨_, _, _, h₁, s₁⟩ := exact_end hj hv mem hw
    obtain ⟨m', q', d', h₂, s₂, rat⟩ := RoundAPI.approximate hv h₁ s₁
    obtain ⟨e, h₃, spark⟩ := SparkAPI.approximate hv h₂ s₂ rat
    exact ⟨m', s₂.pos, q'.1, q'.2, d', e, rat, s₂.exact, spark,
      test _ _ _ _ h₂ (.inl s₂.exact), test _ _ _ _ h₃ (.inr spark), trivial, trivial⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.Round.rounds
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.Glue.works
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.density

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
