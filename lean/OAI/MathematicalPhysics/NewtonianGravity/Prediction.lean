module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Preflight
import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special
import OAI.MathematicalPhysics.NewtonianGravity.NC.Cheap
import OAI.MathematicalPhysics.NewtonianGravity.Estimate

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Perturb

open Filter
open scoped Topology Asymptotics FastNormed

variable {κ α : Type} {S : Late κ α}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Shooting

First a specialization of perturbed-prefix prediction.
We start with estimates on each fiber, at zero on radius-scale one.
Transfer to the total filter by relaxing the estimates slightly.
Keep the shooting problem square: cheap Jacobian inverse
then follows just by differentiating the predictor and inverting. -/

private abbrev R (S : Late κ α) (a) := S.L a ^ (-0.1 : ℝ)
private abbrev U (S : Late κ α) (a) := S.L a ^ (0.2 : ℝ)
private abbrev err (S : Late κ α) (a) := S.L a ^ (-1.9 : ℝ)

lemma joint_est {u u' : ℝ} {g : α → E → X}
    (h : ∀ᶠ k in S.outer, AEst (S.fiber k) (fun _ => 0) (fun _ => 1) g (fun a => S.L a ^ u))
    (hu : u < u') :
    AEst S.l (fun _ => 0) (R S) g (fun a => S.L a ^ u') := by
  refine Late.aEst_of_fiber_pow (d := 0) ?_ (by norm_num) hu
  simpa only [Real.rpow_zero]

lemma R_tendsto (S : Late κ α) k : Tendsto (R S) (S.fiber k) (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.1)).comp (S.tendsto_L_fiber k)

omit [NormedSpace ℝ E] in
lemma joint_event {P : α × E → Prop}
    (h : ∀ᶠ k in S.outer, ∀ᶠ a in near (S.fiber k) (fun _ => (0 : E)) (fun _ => 1), P a) :
    ∀ᶠ a in near S.l (fun _ => 0) (R S), P a := by
  refine eventually_near.mpr ⟨1, zero_lt_one, S.eventually_l.mpr ?_⟩
  filter_upwards [h] with k hk
  obtain ⟨d, hd, hk⟩ := eventually_near.mp hk
  filter_upwards [hk, (R_tendsto S k).eventually (gt_mem_nhds hd)] with a ha hlt
  exact fun z hz => ha z (Metric.ball_subset_ball (by simpa using hlt.le) hz)

variable {m : α → ℕ}

lemma size_fits (hm : S.Short m) :
    (fun i => m i * (U S i * err S i)) =O[S.l] (fun i => R S i * R S i) := by
  have h : ∀ᶠ i in S.l, (m i : ℝ) ≤ S.L i ^ (1 : ℝ) :=
    (hm 1 zero_lt_one).mono fun a ha => ha.trans
      (S.pow_mono a ((one_mul _).trans_le (S.rate_le_one _)))
  unfold U err R
  growth [h, S.tendsto_L]

lemma size_gain (S : Late κ α) :
    (fun i => U S i * U S i ^ 2 * err S i) =O[S.l] (fun i => R S i ^ 2 * R S i) := by
  unfold U err R
  growth [S.tendsto_L]

variable {u v e : ℝ} {q : α → ℕ → E → X} {f : α → ℕ → X → X}
variable {B : α → ℕ → E → X →L[ℝ] E}

lemma Controlled.congr {l : Filter α} {r w y d : α → ℝ} {x : α → E} {m' q' f' B'}
    (h : Controlled l m x r w y d q f B)
    (e : ∀ᶠ i in l, m i = m' i ∧ q i = q' i ∧ f i = f' i ∧ B i = B' i) :
    Controlled l m' x r w y d q' f' B' := by
  have eq (p : ℕ → Set ℕ) :
      wide l (fun i => p (m' i)) = wide l (fun i => p (m i)) := by
    refine Filter.ext fun P => ?_
    change (∀ᶠ a in _, a ∈ P) ↔ (∀ᶠ a in _, a ∈ P)
    rw [eventually_wide, eventually_wide]
    exact eventually_congr (e.mono fun _ h => by rw [h.1])
  have step : steps l m' = steps l m := eq _
  have pt : points l m' = points l m := eq (fun i => Set.Iio (i + 1))
  have hnear (p : α → Set ℕ) : Tendsto (fun a => a.1.1)
      (near (wide l p) (fun i => x i.1) (fun i => r i.1)) l :=
    wide_fst.comp tendsto_fst_near
  refine ⟨h.pos, h.eps, h.fits.congr' ?_ .rfl, h.small, ?_, ?_, ?_, ?_⟩
  · exact e.mono fun _ h => by simp only [h.1]
  · rw [pt]
    exact h.motion.congr (((hnear _).eventually e).mono fun _ h => by rw [h.2.1])
  · rw [step]
    exact h.err.congr (((hnear _).eventually e).mono fun _ h => by
      unfold residual; rw [h.2.1, h.2.2.1])
  · rw [step]
    exact h.linear.congr (((hnear _).eventually e).mono fun _ h => by rw [h.2.2.2])
  · rw [step]
    filter_upwards [h.right, (hnear _).eventually e] with a hr he
    rwa [← he.2.1, ← he.2.2.2]

lemma joint_control (hm : S.Short m) (hu : u < 0.2) (hv : v < 0.2) (he : e < -1.9)
    (h : ∀ᶠ k in S.outer, Controlled (S.fiber k) m (fun _ => 0) (fun _ => 1)
      (fun i => S.L i ^ u) (fun i => S.L i ^ v) (fun i => S.L i ^ e) q f B) :
    Controlled S.l m (fun _ => 0) (R S) (U S) (U S) (err S) q f B where
  pos := Eventually.of_forall fun _ => S.pow_pos ..
  eps := Eventually.of_forall fun _ => S.pow_pos ..
  fits := (size_fits hm).trans_isLittleO (by unfold R; growth [S.tendsto_L])
  small := (size_gain S).trans_isLittleO (by unfold R; growth [S.tendsto_L])
  motion := by
    unfold AMov points
    rw [← Late.l_index]
    refine joint_est ?_ hu
    exact h.mono fun k hk => hk.motion
  err := by
    unfold steps
    rw [← Late.l_index]
    refine joint_est ?_ he
    exact h.mono fun k hk => hk.err
  linear := by
    unfold steps
    rw [← Late.l_index]
    refine joint_est ?_ hv
    exact h.mono fun k hk => hk.linear
  right := by
    unfold steps
    rw [← Late.l_index]
    refine joint_event ?_
    exact h.mono fun k hk => hk.right

def Vanishes (S : Late κ α) (z : α → E) : Prop :=
  ∀ᶠ k in S.outer, Tendsto z (S.fiber k) (𝓝 0)

omit [NormedSpace ℝ E] in
lemma vanishes {z : α → E} (h : (fun i => z i - 0) =o[S.l] R S) :
    Vanishes S z := by
  simp only [sub_zero] at h
  filter_upwards [S.eventually_l.mp (h.bound zero_lt_one)] with k hk
  growth [R_tendsto S k, hk]

variable [Coord E] [Coord X]

lemma iso (dim : Module.finrank ℝ E = Module.finrank ℝ X)
    {A : E →L[ℝ] X} {B : X →L[ℝ] E} (h : ∀ w, A (B w) = w) :
    A.IsInvertible ∧ A.inverse = B := by
  have := Coord.finiteDimensional E
  have := Coord.finiteDimensional X
  have inj : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
      (f := A.toLinearMap)).mpr fun w => ⟨_, h w⟩
  let e := ContinuousLinearEquiv.equivOfInverse A B (fun w => inj (h _)) h
  exact ⟨⟨e, rfl⟩, ContinuousLinearMap.inverse_equiv e⟩

lemma cheap_jac (dim : Module.finrank ℝ E = Module.finrank ℝ X)
    {q : α → E → X} {B : α → E → X →L[ℝ] E}
    (hm : AMov S.l (fun _ => 0) (R S) q (U S))
    (he : AEst S.l (fun _ => 0) (R S) B (U S))
    (hr : ∀ᶠ a in near S.l (fun _ => (0 : E)) (R S), ∀ w,
      fderiv ℝ (q a.1) a.2 (B a.1 a.2 w) = w)
    (hc : ∀ z, Cheap S z → Vanishes S z → Cheap S (fun i => q i (z i)))
    {z} (hz : Cheap S z) (ho : (fun i => z i - 0) =o[S.l] R S) :
    Cheap S (fun i => B i (z i)) := by
  have cv := vanishes ho
  have hd : Cheap S (fun i => fderiv ℝ (q i) (z i)) := by
    refine (hz.fderiv (hm.move ho).est (.rpow _) (.rpow _) (-0.1) ?_).congr
      (Eventually.of_forall fun _ => fderiv_sub_const _)
    intro y hy hdist
    refine (hc _ hy ?_).sub (hc _ hz cv)
    filter_upwards [cv, S.eventually_l.mp hdist] with k hzk hb
    change ∀ᶠ i in _, dist (y i) (z i) ≤ R S i at hb
    have hdist := squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hb (R_tendsto S k)
    exact hzk.congr_dist (by simpa only [dist_comm] using hdist)
  have ht : Tendsto (fun i => (i, z i)) S.l (near S.l (fun _ => 0) (R S)) :=
    tendsto_near_iff.mpr ⟨tendsto_id, he.pos, ho⟩
  have hi := (ht.eventually hr).mono fun _ h => iso dim h
  have hb := Late.Moderate.of_isBigO (.rpow _) (he.move ho).isBigO
  exact (hd.clm_inverse (hi.mono fun _ h => h.1)
    (hb.congr (hi.mono fun _ h => h.2.symm))).congr (hi.mono fun _ h => h.2)

/-- A cheap final prefix adjustment, assuming analytic estimates on
each fiber and the ability to evaluate one step given any cheap
adjustment vanishing on fibers (uniformly cheap across indices).
No ability to evaluate the inverse differential assumed. -/
lemma shoot (dim : Module.finrank ℝ E = Module.finrank ℝ X)
    (hm : S.Short m) (hlen : Free S m)
    (hu : u < 0.2) (hv : v < 0.2) (he : e < -1.9)
    (h : ∀ᶠ k in S.outer, Controlled (S.fiber k) m (fun _ => 0) (fun _ => 1)
      (fun i => S.L i ^ u) (fun i => S.L i ^ v) (fun i => S.L i ^ e) q f B)
    (step : ∀ z, Cheap (S.index m) z → Vanishes (S.index m) z →
      Cheap (S.index m) (fun p => q p.1 (p.2 + 1) (z p)) ∧
      Cheap (S.index m) (fun p => f p.1 p.2 (q p.1 p.2 (z p)))) :
    ∃ z, Cheap S z ∧ Vanishes S z ∧
      ∀ᶠ i in S.l, chain (f i) (m i) (q i 0 0) = q i (m i) (z i) := by
  have := Coord.finiteDimensional X
  have := FiniteDimensional.complete ℝ X
  have H := joint_control hm hu hv he h
  have ht : Tendsto (fun i => (i, m i)) S.l (points S.l m) :=
    tendsto_wide.mpr ⟨tendsto_id, Eventually.of_forall fun _ => Nat.lt_succ_self _⟩
  refine ⟨_, ?_, ?_, ht.eventually ((tendsto_center_near H.motion.pos).eventually H.readout)⟩
  · refine (H.correct_cheap (by norm_num) (size_fits hm) (size_gain S)
      (hm.moderate.mul ((Late.Moderate.rpow _).mul (.rpow _))) (.rpow _) hm .zero
      ?_).select hlen (hm.add (.const 1)).moderate
      (Eventually.of_forall fun _ => Nat.lt_succ_self _)
    have eq : steps S.l m = (S.index m).l := (Late.l_index ..).symm
    have A := H.motion.reindex points_succ
    have L := H.linear
    have D := H.right
    rw [eq] at A L D ⊢
    intro z hz hn
    have ⟨hq, hf⟩ := step _ hz (vanishes hn)
    exact ⟨hq, hf.sub hq, cheap_jac dim A L D (fun y hy hv => (step y hy hv).1) hz hn⟩
  · exact vanishes ((H.correct_est.isBigO.comp_tendsto ht).trans_isLittleO H.fits)

end OAI.MathematicalPhysics.NewtonianGravity.NC.Perturb

/-! ## Prediction in the late context -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC Two Final CE
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {κ α : Type} {S : Late κ α}
variable {X : Show E S}

lemma Show.Good.short (h : X.Good) (c out) :
    S.Short (fun i => (X.trail c out i).len) := by
  intro r hr
  simp only [h.rate, Pi.one_apply, mul_one]
  refine S.eventually_l.mpr ?_
  filter_upwards [h.ready, h.tendsto_row, h.low.eventually (gt_mem_nhds hr)]
    with k hw ht hlow
  filter_upwards [ht.eventually (hw.nominal out), S.proj_ok k] with i hi hk
  rw [trail, stage, hk]
  refine (hi.1 c).short.trans (S.pow_mono i (le_trans ?_ hlow.le))
  have := hw.strong
  change (X.outer k).k.tiny ≤ (X.outer k).k.lo 28500
  cost

lemma cheap_args {x : α → D.WArgs} (hx : Cheap S x) :
    Cheap S (fun i => Arms.args (S.n i) (x i)) := by
  have h := Cheap.L.inv (S := S) <| (Late.Safe.const zero_lt_one).mono
    (Eventually.of_forall fun i => (S.one_le_L i).trans (le_abs_self _))
  have H := h.smul (Cheap.clm_one (E := V D.d))
  have b := ((h.pair (H.pair h)).pair hx.fst).pair hx.snd
  exact b

lemma cheap_h (S : Late κ α) (w : κ → Knobs) :
    Cheap S (fun i => (w (S.proj i)).h (S.n i)) ∧
    Cheap S (fun i => ((w (S.proj i)).h (S.n i))⁻¹) := by
  simp only [Knobs.h_def, inv_inv]
  let v (k : κ) (i : α) : ℝ := 2 ^ (w k).yawBits (S.n i)
  let a (i : α) := v (S.proj i) i
  have hm : S.Moderate a := by
    refine ⟨1, Eventually.of_forall fun i => ?_⟩
    rw [Real.norm_of_nonneg (pow_nonneg zero_le_two _), Real.rpow_one]
    refine pow_le_pow_right₀ one_le_two (Nat.ceil_le.mpr ?_)
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (Knobs.lo_le_one ..)
  have ha : Cheap S a := by
    refine .of_nc hm (Eventually.of_forall fun k => ?_)
    have h : RunsR .nc (S.ctx k) (v k) := by
      change RunsR .nc (S.ctx k) (fun i => (2 : ℝ) ^ ((w k).yawBits ((S.ctx k).n i)))
      nc
    exact h.congr ((S.proj_ok k).mono fun i hi => congrArg (fun k => v k i) hi.symm)
  exact ⟨ha.inv ((Late.Safe.const zero_lt_one).mono
    (Eventually.of_forall fun _ => (one_le_pow₀ one_le_two).trans (le_abs_self _))), ha⟩

lemma cheap_width (S : Late κ α) (w : κ → Knobs) :
    Cheap S (fun i => S.L i ^ (-10 * (w (S.proj i)).A)) := by
  have hu : Cheap S (fun i => (w (S.proj i)).A) := by
    refine .of_nc ⟨0, Eventually.of_forall fun i => ?_⟩ (Eventually.of_forall fun k => ?_)
    · rw [Real.norm_of_nonneg (Knobs.lo_pos ..).le, Real.rpow_zero]
      exact Knobs.lo_le_one ..
    · exact (RunsR.ratCast _).congr ((S.proj_ok k).mono fun i e =>
        congrArg (fun k => (w k).A) e.symm)
  refine Cheap.L.rpow (((Cheap.ofNat _).neg).mul hu)
    ((Late.Safe.const zero_lt_one).mono (Eventually.of_forall S.one_le_L))
    ⟨0, Eventually.of_forall fun i => ?_⟩
  rw [Real.norm_of_nonneg (S.pow_pos ..).le]
  exact S.pow_mono i (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Knobs.lo_pos ..).le)

/-- A call to the terminal arms in any late context. -/
structure Call (E : CB.Engine A) (S : Late κ α) where
  X : Show E S
  c : Arm
  out : Side
  K : κ → D.Env
  x : α → D.WArgs
  good : X.Good
  pre : ∀ᶠ k in S.outer, (X.outer k).Preflight (K k) c out
  cheap : Cheap S x
  extended : ∀ᶠ i in S.l, (X.stage i).Extended (K (S.proj i)) c (X.row i) (x i)

namespace Call

variable (g : Call E S)

abbrev scenes (i : α) : Scene E ℝ := (g.X.stage i).demo g.c g.out (g.X.row i) (g.x i)
abbrev m (i : α) := (g.scenes i).m
abbrev I (k : κ) := (g.X.outer k).I

local notation "σ" => scenes g

lemma prepared : ∀ᶠ k in S.outer, Scene.Prepared (g.I k) (S.fiber k) σ := by
  filter_upwards [g.pre, S.eventually_l.mp g.extended] with k hk he
  let s i := (g.X.outer k).demo g.c g.out (g.X.row i) (g.x i)
  have eq : s =ᶠ[S.fiber k] σ := by
    filter_upwards [S.proj_ok k] with i hi
    rw [scenes, Show.stage, hi]
  have p : Scene.Prepared (g.I k) (S.fiber k) s := by
    apply hk.prepared _ _ _ (S.big k)
    filter_upwards [S.proj_ok k, he] with i hi hd
    rwa [Show.stage, hi] at hd
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, _, h₁, h₂, h₃, env⟩ := p.env
    refine ⟨_, _, _, h₁, h₂, h₃, ?_⟩
    filter_upwards [env, tendsto_fst_near.eventually eq] with _ ha e
    exact e ▸ ha
  · refine p.control.congr ?_
    filter_upwards [eq] with _ e
    rw [e]
    exact ⟨rfl, rfl, rfl, rfl⟩

abbrev Correction (S : Late κ α) (z : α → Ω D ℝ) : Prop :=
  Cheap S z ∧ Perturb.Vanishes S z

lemma safe {z : α → Ω D ℝ} (hz : Correction S z) :
    ∀ᶠ k in S.outer, ∃ K₁ K₂ K₃, D.Bounded (g.I k) K₁ ∧
      D.Bounded (g.I k) K₂ ∧ D.Bounded (g.I k) K₃ ∧
      ∀ᶠ i in S.fiber k, (σ i).Local K₁ K₂ K₃ (z i) := by
  filter_upwards [g.prepared, hz.2] with k hk ht
  obtain ⟨_, _, _, h₁, h₂, h₃, env⟩ := hk.env
  refine ⟨_, _, _, h₁, h₂, h₃, ?_⟩
  obtain ⟨r, hr, env⟩ := eventually_near.mp env
  filter_upwards [env, ht.eventually (Metric.ball_mem_nhds _ hr)] with i hi hb
  apply hi
  rw [Pi.one_apply, mul_one]
  exact hb

lemma use_lift {a : α → D.Args} {b : α → Arr D.d} {src : α → Prim D.d}
    (ha : Cheap S a)
    (hs : ∀ᶠ k in S.outer, ∃ K, D.Bounded (g.I k) K ∧
      ∀ᶠ i in S.fiber k, (σ i).UseLift K (b i) (src i) (a i))
    (h : Cheap S (fun i => (a i).loc (σ i).I) →
      Cheap S (fun i => readout (σ i).g (b i) ((a i).loc (σ i).I))) :
    Cheap S (fun i => (σ i).lift (b i) (a i)) := by
  have env : S.Env g.I (fun i => ((a i).1, (a i).2.1)) := by
    filter_upwards [hs] with k hk
    obtain ⟨K, hK, hb⟩ := hk
    exact hK.lands (hb.mono fun _ hi => hi.env)
  have hl := ha.loc env
  have hr := h hl
  have hf := ha.fullLift (b := b) (t := fun i => (σ i).g) env hr
  apply hf
  filter_upwards [hs] with k hk
  obtain ⟨_, _, hb⟩ := hk
  refine squeeze_zero_norm' ?_ <|
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.5)).comp (S.tendsto_L_fiber k)
  exact hb.mono fun _ hi => hi.clock

section
variable {z : α → Ω D ℝ} (hz : Correction S z)
include hz

lemma safe_total :
    ∀ᶠ i in S.l, ∃ K₁ K₂ K₃, (σ i).Local K₁ K₂ K₃ (z i) := by
  refine S.eventually_l.mpr ?_
  filter_upwards [g.safe hz] with k hk
  obtain ⟨_, _, _, _, _, _, h⟩ := hk
  exact h.mono fun _ hi => ⟨_, _, _, hi⟩

lemma source : Cheap S (fun i => (σ i).source (z i).1) := by
  have ha := cheap_args g.cheap
  obtain ⟨hh, hh'⟩ := cheap_h S (fun k => (g.X.outer k).k)
  have hf : Cheap S (fun i => (σ i).fine (z i).1) := by
    have u := ha.fst.pair (ha.snd.fst.pair (hh'.smul ha.snd.snd))
    exact u
  have hu : Cheap S (fun i => (σ i).lift (σ i).ingress ((σ i).fine (z i).1)) := by
    refine g.use_lift (src := fun i => (σ i).ingressGauge) hf ?_ ?_
    · filter_upwards [g.safe hz] with k hk
      obtain ⟨_, _, _, hK, _, _, h⟩ := hk
      exact ⟨_, hK, h.mono fun _ hi => hi.ingress⟩
    intro hl
    have h : ∀ᶠ k in S.outer, (g.X.outer k).t.l.Good (g.X.outer k).k :=
      g.good.ready.mono fun _ hr => hr.kit.physical.choose_spec.lab
    have hv := Cheap.unit h hl
    refine hv ?_ hh ?_
    · filter_upwards [g.safe_total hz] with _ hi
      obtain ⟨_, _, _, h⟩ := hi
      exact h.dist
    · refine Eventually.of_forall fun i => ?_
      rw [Knobs.h_def]
      positivity
  change Cheap S (fun i => Paving.source _ g.c _ _)
  cases g.c
  · have hu := ha.fst.pair hu
    exact hu
  · exact ha

lemma shift : Cheap S (fun i => (σ i).shift (z i)) := by
  have hw := cheap_width S (fun k => (g.X.outer k).k)
  have h := g.source hz
  have u := h.fst.pair (h.snd.add (hw.smul hz.1.snd))
  exact u

lemma inside : g.X.Inside g.c (fun i => ((σ i).shift (z i)).loc (σ i).I) := by
  filter_upwards [g.safe_total hz] with i hi
  obtain ⟨_, _, _, h⟩ := hi
  exact h.on_chart

variable (access : Access)
include access

lemma ending : Cheap S (fun i => (σ i).ending (z i)) := by
  unfold Scene.ending
  refine g.use_lift (src := fun i => (σ i).g) (g.shift hz) ?_ ?_
  · filter_upwards [g.safe hz] with k hk
    obtain ⟨_, _, _, _, hK, _, h⟩ := hk
    exact ⟨_, hK, h.mono fun _ hi => hi.result⟩
  intro hl
  have h := (access _ g.good g.c g.out).result hl (g.inside hz)
  exact h

variable {j : α → ℕ} (hj : Free S j)
include hj

lemma q (hj' : ∀ᶠ i in S.l, j i ≤ g.m i) :
    Cheap S (fun i => (σ i).q (j i) (z i)) := by
  unfold Scene.q
  refine hz.1.fst.pair (g.use_lift (src := fun i => (σ i).g) (g.shift hz) ?_ ?_)
  · filter_upwards [g.safe hz, S.eventually_l.mp hj'] with k hk hj'
    obtain ⟨_, _, _, _, hK, _, h⟩ := hk
    refine ⟨_, hK, ?_⟩
    filter_upwards [h, hj'] with _ hi le
    exact hi.loc _ le
  intro hl
  have h := (access _ g.good g.c g.out).loc hj hj' hl (g.inside hz)
  exact h

lemma step (hj' : ∀ᶠ i in S.l, j i < g.m i) :
    Cheap S (fun i => (σ i).q (j i + 1) (z i)) ∧
    Cheap S (fun i => (σ i).f (j i) ((σ i).q (j i) (z i))) := by
  refine ⟨g.q hz access hj.succ hj', ?_⟩
  have hq := g.q hz access hj (hj'.mono fun _ h => h.le)
  have ha : Cheap S (fun i => (σ i).args ((σ i).q (j i) (z i))) := by
    have h := (g.source hz).fst.pair hq.snd
    exact h
  have ht := (access _ g.good g.c g.out).tag hj hj'
  have hs := ha.slot (p := fun k => (g.X.outer k).t.p) (c := g.out)
    (g.good.ready.mono fun _ h => h.kit.physical) g.good.rate g.good.high ht
  unfold Scene.f
  refine hq.fst.pair (hs ?_).fst
  filter_upwards [g.safe hz, g.good.ready, S.eventually_l.mp hj'] with k hk hw hj'
  obtain ⟨_, _, _, _, _, hK, h⟩ := hk
  refine ⟨_, hK, ?_⟩
  filter_upwards [h, hj', S.proj_ok k] with i hi hj' e
  have v := hi.slot _ hj'
  rw [← e] at hw ⊢
  exact v.mono (S.pow_mono i (neg_le_neg (hw.cost_le _)))

end

def index : Call E (S.index g.m) where
  X := g.X.pull _ Prod.fst
  c := g.c
  out := g.out
  K := g.K
  x := fun p => g.x p.1
  good := g.good.pull (.index S _)
  pre := g.pre
  cheap := g.cheap.index _
  extended := (Late.Ext.index S g.m).tendsto.eventually g.extended

lemma go (access : Access) :
    Cheap S (fun i => (g.X.stage i).go g.c g.out (g.X.row i) (g.x i)) := by
  have hm : S.Short g.m := g.good.short g.c g.out
  have hj := (access _ g.good g.c g.out).len
  have p := g.prepared.mono fun _ h => h.control
  have t := Perturb.shoot (S := S) (q := fun i => (σ i).q)
    (u := 0.01) (v := 0.01) (e := -2.99) rfl hm hj
    (by norm_num) (by norm_num) (by norm_num) p
  obtain ⟨z, hc, hv, eq⟩ := t (fun z hc hv =>
    g.index.step ⟨hc, hv⟩ access (.idx hm.moderate) S.mem_index)
  have hz : Correction S z := ⟨hc, hv⟩
  refine (g.ending hz access).congr ?_
  filter_upwards [g.safe_total hz, eq] with i hi h
  obtain ⟨_, _, _, ok⟩ := hi
  exact (ok.finish 0 h).2.symm

end Call

/-! ## Return to fixed parameters -/

namespace Stage

def Query (w : Stage E) (K : D.Env) (c : Arm) (out : Side)
    (n : ℕ) (s : Setting D) (x : D.WArgs) (y : D.Box) : Prop :=
  w.Extended K c (n, s) x ∧ y = w.go c out (n, s) x

abbrev Predicts (w : Stage E) (K : D.Env) (c : Arm) (out : Side) :=
  w.arms.Prediction w.t.S w.t.l w.k K c out

lemma predict {w : Stage E} {K c out} (h : w.Preflight K c out)
    (p : PredictExact (w.k.lo 22500) (w.k.hi 22500 + 1) (w.Query K c out)) :
    w.Predicts K c out := by
  apply predict_of_lipschitz p
  · filter_upwards [h.output] with n hn
    rintro s x _ ⟨hx, rfl⟩
    exact hn _ _ hx
  · filter_upwards [h.lip] with n hn
    rintro s x _ x' ⟨hx, rfl⟩ hd
    exact ⟨_, ⟨⟨x, hx, hd⟩, rfl⟩, hn _ _ _ hx hd⟩

end Stage

variable (access : Access) (pre : Preflight)
include access pre

lemma predict_fixed {l : Filter κ} (w : κ → Stage E) (K : κ → D.Env) (k : Knobs)
    (high : Tendsto (fun j => (w j).k.hi 28500) l atTop)
    (hw : ∀ᶠ j in l, (w j).k.hi 22500 = k.hi 22500 ∧
      (w j).Ready ∧ D.Bounded (w j).I (K j)) (c out) :
    ∀ᶠ j in l, (w j).Predicts (K j) c out := by
  have hp := hw.mono fun _ h => pre _ h.2.1 h.2.2 c out
  suffices h : ∀ᶠ j in l, PredictExact (k.lo 22500) (k.hi 22500 + 1)
      ((w j).Query (K j) c out) by
    filter_upwards [h, hp, hw] with j hj hf hi
    apply Stage.predict hf
    rwa [Knobs.lo_eq_inv, hi.1, ← Knobs.lo_eq_inv]
  refine eventually_predictExact (Knobs.lo_pos ..)
    ⟨_, tendsto_nat_ceil_atTop.comp high⟩ 100 ?_ ?_
  · filter_upwards [hp] with j hj
    filter_upwards [hj.input] with n hn
    exact fun s x _ h => hn s x h.1
  rintro α S rfl hr s x y hs hx hq
  have hg : Show.Good (S := S) ⟨w, s⟩ := by
    refine ⟨hr, hw.mono (fun _ h => h.2.1), high, hs, ?_⟩
    filter_upwards [hq] with i hi
    obtain ⟨⟨_, h, _⟩, _⟩ := hi
    exact h.setting
  let g : Call E S := ⟨_, c, out, K, x, hg, hp, hx, hq.mono fun _ h => h.1⟩
  exact (g.go access).congr (hq.mono fun _ h => h.2.symm)

/-- Terminal arm prediction, at the budget specified by its contract. -/
public theorem prediction : Prediction := by
  intro D A E
  refine (hierarchy_split 22501).mpr (Eventually.of_forall fun k => ?_)
  let l := wide hierarchy (fun j => {p : Stage E × D.Env |
    p.1.k = hybrid 22501 k j ∧ p.1.Ready ∧ D.Bounded p.1.I p.2})
  have arm c : ∀ᶠ p in l, ∀ out, p.2.1.Predicts p.2.2 c out := by
    refine eventually_all.mpr fun out =>
      predict_fixed (l := l) access pre (fun p => p.2.1) (fun p => p.2.2) k ?_ ?_ c out
    · have h : Tendsto Prod.fst l hierarchy := wide_fst
      refine ((tendsto_knob_hi 28500).comp h).congr' ?_
      filter_upwards [wide_mem] with p hp
      rw [Function.comp_apply, hp.1, Knobs.hi, Knobs.hiq, Knobs.hi, Knobs.hiq,
        hybrid_ge (by decide)]
    · filter_upwards [wide_mem] with p hp
      refine ⟨?_, hp.2⟩
      rw [hp.1, Knobs.hi, Knobs.hiq, hybrid_lt (by decide)]
      rfl
  filter_upwards [eventually_wide.mp ((arm .steer).and (arm .deliver))]
    with j hj w he hw K hK c
  obtain ⟨ha, hb⟩ := hj (w, K) ⟨he, hw, hK⟩
  cases c
  · exact ha
  · exact hb

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
