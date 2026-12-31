module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Basic
public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.Signature.Sig.DiscPanel
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint

/-!
# The state box

Algebra, plots and gauges for states. In particular the good-state
condition (which includes derivative tests) holds under uniform limits.
Ball estimates are in this box gauge. We also discuss tests on discs
of states (used for variation in tension).
-/

open OAI.Analysis AsymptoticField AnalyticDisc
open Signature NormEstimates
open scoped Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Box of good states -/

section

variable {A : ℝ} {f : AsymptoticVector3 → AsymptoticVector3}

theorem lip_of_jacobianWithin (hf : Regular f) (h : ∀ p, ‖jacobianWithin univ f p‖ ≤ A) (p q) :
    ‖f p - f q‖ ≤ A * ‖p - q‖ := by
  refine hf.step_to_univ fun _ _ => ?_
  rw [← jacobianWithin_mulVec]
  exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))

theorem jacobianWithin_of_lip (hA : 0 ≤ A)
    (h : ∀ p q, ‖f p - f q‖ ≤ A * ‖p - q‖) (p) :
    ‖jacobianWithin univ f p‖ ≤ A := by
  refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => ?_
  rw [jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ]
  refine ((fderiv 𝓡 f p).le_opNorm _).trans ?_
  rw [norm_asymptoticUnitVec, mul_one]
  exact norm_fderiv_le_of_lip' _ hA (.of_forall (fun _ => h _ _))

end

open Sig

lemma EvalParams.Lneg_pos (e : EvalParams) (n : ℕ) : 0 < e.L⁻¹ ^ n :=
  pow_pos e.Linv_pos _

namespace InTube

variable {Y : Type} [AddCommGroup Y] {f g : AsymptoticVector3 → Y} {s : 𝓡}

lemma add (h : InTube f s) (h' : InTube g s) : InTube (f + g) s :=
  .of_zero fun p hp => by rw [Pi.add_apply, h.eq_zero hp, h'.eq_zero hp, add_zero]

lemma sub (h : InTube f s) (h' : InTube g s) : InTube (f - g) s :=
  .of_zero fun p hp => by rw [Pi.sub_apply, h.eq_zero hp, h'.eq_zero hp, sub_self]

lemma smul [Module 𝓡 Y] (h : InTube f s) (a : 𝓡) : InTube (a • f) s :=
  .of_zero fun p hp => by rw [Pi.smul_apply, h.eq_zero hp, smul_zero]

end InTube

namespace State

variable {e : EvalParams} {big : Bool} {w w' : State}

theorem OK.lip (hw : w.OK e) (b p q) :
    ‖w.x b p - w.x b q‖ ≤ e.L⁻¹ ^ 6 * ‖p - q‖ :=
  lip_of_jacobianWithin (hw.bx b).reg (hw.dx b) p q

namespace OK

lemma of_lip (bx : ∀ b, Band e.R⁻¹ (w.x b) (e.L⁻¹ ^ 6))
    (bN : ∀ b, Band e.R⁻¹ (w.N b) e.R)
    (supp : ∀ b, InTube (w b) (3 / 4))
    (lip : ∀ b p q, ‖w.x b p - w.x b q‖ ≤ e.L⁻¹ ^ 6 * ‖p - q‖) :
    w.OK e :=
  ⟨bx, bN, fun b => jacobianWithin_of_lip (bx b).nonneg (lip b), supp⟩

theorem add (h : w.OK e) (h' : w'.OK e) : OK e (w + w') :=
  .of_lip (fun b => (h.bx b).add (h'.bx b))
    (fun b => (h.bN b).add (h'.bN b))
    (fun b => (h.supp b).add (h'.supp b)) fun b p q => by
      change ‖(w.x b p + _) - (w.x b q + _)‖ ≤ _
      rw [add_sub_add_comm]
      exact um_add (h.lip b p q) (h'.lip b p q)

theorem smul (h : w.OK e) {a : 𝓡} (ha : ‖a‖ ≤ 1) : OK e (a • w) :=
  .of_lip (fun b => (h.bx b).smul_le ha)
    (fun b => (h.bN b).smul_le ha)
    (fun b => (h.supp b).smul a) fun b p q => by
      change ‖a • w.x b p - a • _‖ ≤ _
      rw [← smul_sub]
      exact um_smul_left ha (h.lip b p q)

theorem neg (h : w.OK e) : OK e (-w) := by simpa using h.smul (a := -1) (by simp)

theorem sub (h : w.OK e) (h' : w'.OK e) : OK e (w - w') :=
  sub_eq_add_neg w w' ▸ h.add h'.neg

theorem curl_add (h : w.OK e) (h' : w'.OK e) (b p) :
    ccurl univ (N (w + w') b) p = ccurl univ (w.N b) p + ccurl univ (w'.N b) p :=
  (h.bN b).reg.atPoint.ccurl_add (h'.bN b).reg.atPoint

theorem curl_sub (h : w.OK e) (h' : w'.OK e) (b p) :
    ccurl univ (N (w - w') b) p = ccurl univ (w.N b) p - ccurl univ (w'.N b) p :=
  (h.bN b).reg.atPoint.ccurl_sub (h'.bN b).reg.atPoint

end OK

theorem Good.add (h : w.Good e big) (h' : w'.Good e big) : Good e big (w + w') := by
  refine ⟨h.ok.add h'.ok, fun hb b p => ?_⟩
  rw [h.ok.curl_add h'.ok]
  exact um_add (h.curl hb b p) (h'.curl hb b p)

lemma Good.smul (h : Good e big w) {a : 𝓡} (ha : ‖a‖ ≤ 1) : Good e big (a • w) := by
  refine ⟨h.ok.smul ha, fun hb b p => ?_⟩
  change ‖ccurl univ (fun p => a • w.N b p) p‖ ≤ _
  rw [ccurl_smul_post]
  exact um_smul_left ha (h.curl hb b p)

/-! ### Bounds in the gauge of good states -/

/-- We use this criterion for (integrated) increments. The tiny
sup radius on the covector field makes the curl test automatic. -/
lemma within {r} (hr : 0 ≤ r)
    (bx : ∀ b, Band e.R⁻¹ (w.x b) (r * e.L⁻¹ ^ 6))
    (bN : ∀ b, Band e.R⁻¹ (w.N b) (r * (e.R⁻¹ * e.L⁻¹ ^ 24)))
    (supp : ∀ b, InTube (w b) (3 / 4))
    (lip : ∀ b p q, ‖w.x b p - w.x b q‖ ≤ r * e.L⁻¹ ^ 6 * ‖p - q‖) :
    Within (Good e big) r w := by
  refine ⟨hr, fun a ha => ?_⟩
  have g := And.intro hr ha
  have h := Band.const (inv_pos.mpr e.R_pos) (le_refl ‖a⁻¹‖)
  have hN b := h.smul (bN b)
  refine ⟨.of_lip (fun b => (h.smul (bx b)).weaken (by eval_bound e g))
    (fun b => (hN b).weaken (by eval_bound e g))
    (fun b => (supp b).smul _) (fun b p q => ?_), fun _ b p => ?_⟩
  · change ‖a⁻¹ • w.x b p - a⁻¹ • _‖ ≤ _
    rw [← smul_sub]
    exact (norm_smul_le_of_le le_rfl (lip b p q)).trans (by eval_bound e g)
  · exact ((hN b).ccurl.bound p).trans (by eval_bound e g)

/-- A sup norm bound controls the box gauge, with loss. -/
lemma within_of_band {M} (h : ∀ b, Band e.R⁻¹ (w b) M) (hs : ∀ b, InTube (w b) (3 / 4)) :
    Within (Good e big) (e.L ^ 24 * e.R * M) w := by
  have hm := (h false).nonneg
  exact within (by eval_bound e hm)
    (fun b => (h b).fst.weaken (by eval_bound e hm))
    (fun b => (h b).snd.weaken (by eval_bound e hm)) hs
    (fun b => lip_of_jacobianWithin (h b).fst.reg fun p =>
      ((h b).fst.cjac.bound p).trans (by eval_bound e hm))

theorem Good.zero : Good e big 0 :=
  (within_of_band (fun _ => Band.zero (inv_pos.mpr e.R_pos) le_rfl)
    (fun _ => .of_zero fun _ _ => rfl)).mem (by rw [mul_zero]; exact zero_lt_one)

/-- Uniform limit: derivatives not explicitly passed to limit; use
small gauge to absorb an error. -/
theorem Good.limit {u : ℕ → State} (h : ∀ n, Good e big (u n))
    (l : ∀ ε > 0, ∀ᶠ n in atTop, ∀ b p, ‖w b p - u n b p‖ ≤ ε) : Good e big w := by
  have hl b : TendstoUniformly (fun n => u n b) (w b) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he =>
      (l _ (half_pos he)).mono fun _ hn p => ?_
    rw [dist_eq_norm]
    exact (hn b p).trans_lt (half_lt_self he)
  have hb b := Band.limit (fun n => (h n).ok.band b) (hl b)
  have hs b : InTube (w b) (3 / 4) :=
    .of_zero fun p hp => tendsto_nhds_unique ((hl b).tendsto_at p)
      (tendsto_const_nhds.congr fun n => (((h n).ok.supp b).eq_zero hp).symm)
  obtain ⟨n, hn⟩ := (l _ (pow_pos (inv_pos.mpr e.R_pos) 2)).exists
  have d : Good e big (w - u n) :=
    (within_of_band (fun b => ((hb b).sub ((h n).ok.band b)).rebind (hn b))
      (fun b => (hs b).sub ((h n).ok.supp b))).mem (by eval_bound e)
  simpa using d.add (h n)

theorem OK.zero : OK e 0 := (Good.zero (big := false)).ok

theorem OK.sum {ι : Type*} {s : Finset ι} {f : ι → State}
    (hf : ∀ i ∈ s, (f i).OK e) : OK e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OK e) (fun _ _ hx => hx.add) .zero hf

namespace Plot

variable {f g : 𝓡 → State}

theorem add (hf : Plot f) (hg : Plot g) : Plot (fun z => f z + g z) :=
  fun b p => (hf b p).add (hg b p)

theorem sub (hf : Plot f) (hg : Plot g) : Plot (fun z => f z - g z) :=
  fun b p => (hf b p).sub (hg b p)

theorem smul (hf : Plot f) {a : 𝓡 → 𝓡} (ha : Disc a) : Plot (fun z => a z • f z) :=
  fun b p => ha.smul (hf b p)

end Plot

end State

/-!
## Discs of states and material data

These carry an additional parameter, typically an overall tension
parameter. This file includes joint near-internality and some
coefficient calculus for band-limited fields.
-/

section Disk

section Coeff

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

attribute [local instance low] ModelVectorSpace.complete ModelVectorSpace.ultraDist

variable {f : 𝓡 → AsymptoticVector3 → Y} {r A : ℝ}

theorem Band.disc_dirDerivWithin (hf : ∀ z : 𝓡, ‖z‖ < 1 → Band r (f z) A)
    (hd : ∀ p, Disc (fun z => f z p))
    (d p : AsymptoticVector3) : Disc (fun z => AsymptoticField.dirDerivWithin univ d (f z) p) :=
  Disc.cd (.of_forall hd) (fun _ hz => (hf _ hz).reg.atPoint) d

theorem Band.dcoeff (hf : ∀ z : 𝓡, ‖z‖ < 1 → Band r (f z) A)
    (hd : ∀ p, Disc (fun z => f z p)) (n : ℕ) :
    Band r (fun p => dcoeff (fun z => f z p) n) A := by
  have hb (p) := (hd p).bdisc fun _ hz => (hf _ hz).bound p
  exact {
    pos := (hf 0 (by simp)).pos
    periodic := fun _ => dcoeff_congr (fun _ hz => (hf _ hz).periodic _) n
    ni := BDisc.ni_dcoeff (fun p _ => hb p) (fun _ hz => (hf _ hz).ni) n
    line := fun p v hv => (BDisc.param_dcoeff (p := fun t z => f z (p + t • v))
      (fun _ hz => (hf _ hz).bdisc p hv) (fun _ _ => hb _) n).disc
    bound := fun p => (hb p).norm_dcoeff_le n }

theorem Band.dirDerivWithin_dcoeff (hf : ∀ z : 𝓡, ‖z‖ < 1 → Band r (f z) A)
    (hd : ∀ p, Disc (fun z => f z p)) (n : ℕ) (d p : AsymptoticVector3) :
    AsymptoticField.dirDerivWithin univ d (fun q => AnalyticDisc.dcoeff (fun z => f z q) n) p =
      AnalyticDisc.dcoeff (fun z => AsymptoticField.dirDerivWithin univ d (f z) p) n := by
  have hn := Band.dcoeff hf hd n
  obtain ⟨a, v, rfl, _, hv⟩ := NormSurj.normalize 𝓡 hn.pos d
  have hb (q) := (hd q).bdisc fun _ hz => (hf _ hz).bound q
  have hc : AsymptoticField.dirDerivWithin univ v
    (fun q => AnalyticDisc.dcoeff (fun z => f z q) n) p =
      AnalyticDisc.dcoeff (fun z => AsymptoticField.dirDerivWithin univ v (f z) p) n := by
    rw [← hn.deriv_line, ← dcoeff_one, BDisc.dcoeff_comm
      (fun _ hz => (hf _ hz).bdisc p hv)
      (fun _ _ => hb _)]
    exact dcoeff_congr (fun _ hz => (dcoeff_one _).trans ((hf _ hz).deriv_line v p)) n
  simp only [dirDerivWithin_smul_dir, hc]
  exact (dcoeff_const_smul _ a n).symm

theorem InTube.dcoeff {s}
    (hf : ∀ z : 𝓡, ‖z‖ < 1 → InTube (f z) s) (n : ℕ) :
    InTube (fun p => dcoeff (fun z => f z p) n) s :=
  .of_zero fun _ hp =>
    (dcoeff_congr (fun _ hz => (hf _ hz).eq_zero hp) n).trans (dcoeff_zero_fn _)

theorem Band.ni_joint (hf : ∀ z : 𝓡, ‖z‖ < 1 → Band r (f z) A)
    (hd : ∀ p, Disc (fun z => f z p)) :
    NearlyInternalOn (fun p : 𝓡 × AsymptoticVector3 => f p.1 p.2) ({z | ‖z‖ < 1} ×ˢ univ) :=
  BDisc.ni_joint (fun p _ => (hd p).bdisc fun _ hz => (hf _ hz).bound p) fun _ hz => (hf _ hz).ni

end Coeff

variable {e : EvalParams}

theorem Force.Disk.ni {F} (h : Force.Disk e F) :
    Force.NIFam F {z | ‖z‖ < 1} where
  a b := Band.ni_joint (fun _ hz => (h.ok hz).ba b) (h.plot.a b)
  W b := Band.ni_joint (fun _ hz => (h.ok hz).bW b) (h.plot.W b)
  d b := Band.ni_joint (fun _ hz => (h.ok hz).bd b) (h.plot.d b)

namespace State

/-- Pointwise coefficient, as a state. -/
def coeff (w : 𝓡 → State) (n : ℕ) : State :=
  fun b p => dcoeff (fun z => w z b p) n

namespace Disk

variable {w w' : 𝓡 → State}

theorem add (h : Disk e w) (h' : Disk e w') : Disk e (fun z => w z + w' z) :=
  ⟨fun hz => (h.ok hz).add (h'.ok hz), h.plot.add h'.plot⟩

theorem sub (h : Disk e w) (h' : Disk e w') : Disk e (fun z => w z - w' z) :=
  ⟨fun hz => (h.ok hz).sub (h'.ok hz), h.plot.sub h'.plot⟩

theorem smul (h : Disk e w) {a} (ha : BDisc a 1) : Disk e (fun z => (a z : 𝓡) • w z) :=
  ⟨fun hz => (h.ok hz).smul (ha.norm_le hz), h.plot.smul ha.disc⟩

theorem bdisc (h : Disk e w) (b p) : BDisc (fun z => w z b p) e.R :=
  (h.plot b p).bdisc fun _ hz => (h.ok hz).bound b p

theorem ni (h : Disk e w) : NIFam w {z | ‖z‖ < 1} :=
  fun b => Band.ni_joint (fun _ hz => (h.ok hz).band b) (h.plot b)

theorem test (h : Disk e w) (j : Reader.Test) :
    BDisc (fun z => j.eval (w z)) e.R :=
  (j.eval_disc h.plot).bdisc fun _ hz =>
    (j.norm_eval_le _).trans ((h.ok hz).bound _ _)

theorem eval_coeff (h : Disk e w) (j : Reader.Test) (n : ℕ) :
    j.eval (coeff w n) = dcoeff (fun z => j.eval (w z)) n := by
  simp only [j.eval_eq]
  exact ((h.bdisc j.room j.point).dcoeff_map j.proj n).symm

theorem x_coeff (h : Disk e w) (b p) (n : ℕ) :
    (coeff w n).x b p = dcoeff (fun z => (w z).x b p) n :=
  ((h.bdisc b p).dcoeff_map (.fst ..) n).symm

theorem N_coeff (h : Disk e w) (b p) (n : ℕ) :
    (coeff w n).N b p = dcoeff (fun z => (w z).N b p) n :=
  ((h.bdisc b p).dcoeff_map (.snd ..) n).symm

theorem ok_coeff (h : Disk e w) (n : ℕ) : (coeff w n).OK e := by
  refine .of_lip
    (fun b => (Band.dcoeff (fun _ hz => (h.ok hz).bx b) (h.plot.x b) n).congr
      (fun p => (h.x_coeff b p n).symm))
    (fun b => (Band.dcoeff (fun _ hz => (h.ok hz).bN b) (h.plot.N b) n).congr
      (fun p => (h.N_coeff b p n).symm))
    (fun b => InTube.dcoeff (fun _ hz => (h.ok hz).supp b) n)
    (fun b p q => ?_)
  have hx (p) := (h.plot.x b p).bdisc fun _ hz => ((h.ok hz).bx b).bound p
  rw [h.x_coeff, h.x_coeff, ← (hx p).dcoeff_sub (hx q)]
  exact (((hx p).disc.sub (hx q).disc).bdisc fun _ hz =>
    (h.ok hz).lip b p q).norm_dcoeff_le n

end Disk

end State

end Disk

/-!
## Observation tests for the two actions

They separate states or discs (up to the open unit convention) and
detect the sup metric. The disc tests also admit patching of the
"bad" coordinates: order-zero and off-plane tangent tests.
-/

variable {e : EvalParams} {w v : 𝓡 → State}

namespace Reader

namespace TestDisk

theorem eval_zero (j : Test) (w : 𝓡 → State) : (zero j).eval w = j.eval (w 0) := rfl

theorem eval_tangent (j : Test) (w : 𝓡 → State) :
    (tangent j).eval w = dcoeff (fun z => j.eval (w z)) 1 :=
  (dcoeff_one _).symm

theorem eval_tangent' (j : Test) (h : State.Disk e w) :
    (tangent j).eval w = j.eval (State.coeff w 1) := by
  rw [eval_tangent, h.eval_coeff]

theorem eval_high (j : Test) (z hz) (w : 𝓡 → State) :
    (high j z hz).eval w = j.eval (w z) - j.eval (w 0) - z * (tangent j).eval w := rfl

theorem recover (j : Test) (w : 𝓡 → State) {z} (hz : ‖z‖ < 1) :
    j.eval (w z) = (high j z hz).eval w + (zero j).eval w + z * (tangent j).eval w := by
  rw [eval_high, eval_zero]
  abel

theorem eval_congr (i : TestDisk) (he : ∀ z : 𝓡, ‖z‖ < 1 → w z = v z) :
    i.eval w = i.eval v := by
  have ht (j : Test) : (tangent j).eval w = (tangent j).eval v := by
    rw [eval_tangent, eval_tangent]
    exact dcoeff_congr (fun _ hz => by rw [he _ hz]) 1
  cases i with
  | zero j => rw [eval_zero, eval_zero, he 0 (by simp)]
  | tangent j => exact ht j
  | high j z hz => rw [eval_high, eval_high, ht, he z hz, he 0 (by simp)]

theorem eval_ext (h : ∀ i : TestDisk, i.eval w = i.eval v) {z} (hz : ‖z‖ < 1) : w z = v z := by
  apply Test.eval_ext
  intro j
  rw [recover j w hz, recover j v hz, h, h, h]

theorem eval_sub (i : TestDisk) (hw : State.Disk e w) (hv : State.Disk e v) :
    i.eval (fun z => w z - v z) = i.eval w - i.eval v := by
  have ht (j : Test) :
      (tangent j).eval (fun z => w z - v z) = (tangent j).eval w - (tangent j).eval v := by
    simp only [eval_tangent, Test.eval_sub]
    exact (hw.test j).dcoeff_sub (hv.test j) 1
  cases i with
  | zero j => exact j.eval_sub _ _
  | tangent j => exact ht j
  | high j z hz =>
    simp only [eval_high, ht, Test.eval_sub, mul_sub]
    abel

theorem bound_iff (hw : State.Disk e w) {A : ℝ} :
    (∀ i : TestDisk, ‖i.eval w‖ ≤ A) ↔ ∀ z : 𝓡, ‖z‖ < 1 → ∀ b p, ‖w z b p‖ ≤ A := by
  simp only [← Test.bound_iff]
  constructor
  · intro h z hz j
    rw [recover j w hz]
    exact um_add (um_add (h _) (h _)) (um_mul_left hz.le (h _))
  · intro h i
    have ht (j : Test) : ‖(tangent j).eval w‖ ≤ A := by
      rw [eval_tangent]
      exact ((hw.test j).disc.bdisc fun _ hz => h _ hz j).norm_dcoeff_le 1
    cases i with
    | zero j => exact h 0 (by simp) j
    | tangent j => exact ht j
    | high j z hz => exact um_sub (um_sub (h z hz j) (h 0 (by simp) j)) (um_mul_left hz.le (ht j))

theorem bound (i : TestDisk) (hw : State.Disk e w) : ‖i.eval w‖ ≤ e.R :=
  (bound_iff hw).mpr (fun _ hz => (hw.ok hz).bound) i

end TestDisk

variable {α : Type} [Inhabited α] (r : Reader α)

theorem action_agrees (e : EvalParams) (F : Force) {x y : State} :
    (r.action e F).Agrees x y ↔ x = y :=
  ⟨eq_of_action_agrees, fun h => by subst y; exact fun _ => rfl⟩

theorem diskAction_agrees (e : EvalParams) (F : 𝓡 → Force) :
    (r.diskAction e F).Agrees w v ↔ ∀ z : 𝓡, ‖z‖ < 1 → w z = v z :=
  ⟨fun h _ hz => TestDisk.eval_ext (fun i => mul_left_cancel₀ (normalizer_ne e) (h i)) hz,
    fun h i => congrArg (normalizer e * ·) (i.eval_congr h)⟩

theorem obs_le (e : EvalParams) {x : 𝓡} {A : ℝ} :
    ‖normalizer e * x‖ ≤ A ↔ ‖x‖ ≤ e.R * A := by
  rw [norm_mul, norm_normalizer, inv_mul_le_iff₀ e.R_pos]

theorem action_near (e : EvalParams) (F : Force) {x y : State} {A} :
    (r.action e F).Near x y A ↔ ∀ b p, ‖x b p - y b p‖ ≤ e.R * A := by
  change (∀ j : Test, ‖normalizer e * j.eval x - normalizer e * j.eval y‖ ≤ A) ↔ _
  simp only [← mul_sub, obs_le, ← Test.eval_sub]
  exact Test.bound_iff

theorem diskAction_near (F : 𝓡 → Force) (hw : State.Disk e w) (hv : State.Disk e v) {A} :
    (r.diskAction e F).Near w v A ↔
      ∀ z : 𝓡, ‖z‖ < 1 → ∀ b p, ‖w z b p - v z b p‖ ≤ e.R * A := by
  change (∀ i : TestDisk, ‖normalizer e * i.eval w - normalizer e * i.eval v‖ ≤ A) ↔ _
  simp only [← mul_sub, obs_le, ← TestDisk.eval_sub _ hw hv]
  exact TestDisk.bound_iff (hw.sub hv)

end Reader

/-! ## Patching -/

namespace State

/-- Keep only the off-plane components. -/
def off (s : State) : State := fun b p =>
  (fun i => if i = 2 then s.x b p i else 0,
   fun i => if i ≠ 2 then s.N b p i else 0)

theorem x_off (s : State) (b p i) :
    s.off.x b p i = if i = 2 then s.x b p i else 0 := rfl
theorem N_off (s : State) (b p i) :
    s.off.N b p i = if i ≠ 2 then s.N b p i else 0 := rfl

theorem OK.off {s : State} (h : s.OK e) : s.off.OK e := by
  refine .of_lip (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b p q => ?_)
  · refine Band.pi fun i => ?_
    simp only [x_off]
    split
    · exact (h.bx b).apply i
    · exact Band.zero (h.bx b).pos (h.bx b).nonneg
  · refine Band.pi fun i => ?_
    simp only [N_off]
    split
    · exact (h.bN b).apply i
    · exact Band.zero (h.bN b).pos (h.bN b).nonneg
  · apply InTube.of_zero
    intro p hp
    simp [State.off, x, N, (h.supp b).eq_zero hp]
    rfl
  · have hn := mul_nonneg (h.bx b).nonneg (norm_nonneg (p - q))
    refine (pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_
    rw [Pi.sub_apply, x_off, x_off]
    split
    · exact (norm_le_pi_norm (s.x b p - s.x b q) i).trans (h.lip _ _ _)
    · simpa using hn

/-- Take the bad tests from w and the rest from v. -/
def patch (w v : 𝓡 → State) (z : 𝓡) : State :=
  v z + (w 0 - v 0) + z • off (coeff w 1 - coeff v 1)

theorem patch_zero (w v : 𝓡 → State) : patch w v 0 = w 0 := by simp [patch]

theorem Disk.patch (hw : Disk e w) (hv : Disk e v) : Disk e (patch w v) :=
  (hv.add ((hw.sub hv).ok (z := 0) (by simp)).disk_const).add
    (((hw.ok_coeff 1).sub (hv.ok_coeff 1)).off.disk_const.smul BDisc.id)

end State

namespace Reader

theorem Test.eval_off_yes (j : Test) (h : j.off) (s : State) : j.eval s.off = j.eval s := by
  rcases j with ⟨b, p, _ | _, i⟩ <;> exact ite_eq_left h

theorem Test.eval_off_no (j : Test) (h : ¬ j.off) (s : State) : j.eval s.off = 0 := by
  rcases j with ⟨b, p, _ | _, i⟩ <;> exact ite_eq_right h

namespace TestDisk

private theorem patch_tangent (hv : State.Disk e v) (j : Test) :
    (tangent j).eval (State.patch w v) =
      (tangent j).eval v + j.eval (State.off (State.coeff w 1 - State.coeff v 1)) := by
  have hd := ((hv.test j).differentiableAt (x := 0) (by simp)).hasDerivAt
  simp only [eval, State.patch, Test.eval_add, Test.eval_smul]
  simpa only [one_mul] using
    ((hd.add_const (j.eval (w 0 - v 0))).fun_add ((hasDerivAt_id' (0 : 𝓡)).mul_const
      (j.eval (State.off (State.coeff w 1 - State.coeff v 1))))).deriv

theorem patch_bad (hw : State.Disk e w) (hv : State.Disk e v) (i : TestDisk) (hi : i.bad) :
    i.eval (State.patch w v) = i.eval w := by
  cases i with
  | zero j => rw [eval_zero, eval_zero, State.patch_zero]
  | tangent j =>
    rw [patch_tangent hv, j.eval_off_yes hi, Test.eval_sub, eval_tangent' _ hw,
      eval_tangent' _ hv, add_sub_cancel]
  | high => exact False.elim hi

theorem patch_other (hv : State.Disk e v) (i : TestDisk) (hi : ¬ i.bad) :
    i.eval (State.patch w v) = i.eval v := by
  cases i with
  | zero j => exact absurd trivial hi
  | tangent j => rw [patch_tangent hv, j.eval_off_no hi, add_zero]
  | high j z hz =>
    rw [eval_high, eval_high, patch_tangent hv, State.patch_zero]
    rw [State.patch, Test.eval_add, Test.eval_add, Test.eval_sub, Test.eval_smul, mul_add]
    abel

end TestDisk

end Reader

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
