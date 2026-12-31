module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console.Rack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
## Quench

Analytic ingredients for the gauge estimate at and near stable shrinking
stations. The contraction itself (for the C propagation equation with
feedback) is outside this file.

1. A small neighborhood of stationary data gives sufficient control of
   env, of gauge itself in jets and of what appears on the source side
   of the Ward propagation identity.
2. When using a global-in-time robustness result on a large finite
   interval, we only need the input field there (plus a collar) and
   through a slightly bigger spatial chamber. Splice: extend it to a
   full field close to the station, retaining old calibration biases
   on the necessary cycles and setting other biases exactly for the
   extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter WJ PDE EAlg EAlg.Reduced Ha
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => V 10
local notation "Field" => X → Z
local notation "Track" => ℤ → ℝ
local notation "core" => (0.1324 : ℝ)

variable (d : Console)

def tune (u : Field) : Track := d.roll.listen (Ground.curry u)

def calm (u : Field) : X → Param :=
  (d.setup.shrink.env (Ground.curry u)).uncurry

def residual (δ : Track) (u : Field) : Field :=
  ((d.deck δ).F (Ground.curry u)).uncurry

def flux (δ : Track) (u : Field) (x : X) : X :=
  D (d.env δ u x, j1 u x) (j1 (fun y => normE (u y) *ᵥ d.residual δ u y) x)

def Foot (x : X) := rad (sp x) ≤ 0.133

structure Rest (n : ℕ) (v : Field) : Prop extends d.Timing where
  reg : Profile n (Ground.curry v)
  per_time : Function.Periodic (Ground.curry v) d.T
  good {x} : Foot x → Good (v x)

structure Mild (n : ℕ) (v u : Field) (δ : Track) (r : ℝ) : Prop where
  reg : Profile n (Ground.curry u)
  close : ∀ x, jnorm n (u - v) x ≤ r
  reading : ∀ i, |d.reading δ u i| ≤ r

lemma read_tune (u i) : d.reading (d.tune u) u i = 0 := sub_self _

lemma residual_eq (δ u x) :
    d.residual δ u x = form.resid (d.env δ u x, j2 u x) := by
  change form.resid (_, (Ground.curry u).j2.uncurry x) = _
  rw [Ground.uncurry_j2, Ground.uncurry_curry]
  rfl

variable {d : Console} {n : ℕ} {v u : Field} {δ : Track} {r : ℝ}

lemma Timing.env_tune (h : d.Timing) (u) : d.env (d.tune u) u = d.calm u := by
  funext x
  rw [h.env_add, read_tune, zero_smul, add_zero]
  rfl

lemma mild_mono (h : d.Mild n v u δ r) {s} (hs : r ≤ s) : d.Mild n v u δ s :=
  ⟨h.reg, fun _ => (h.close _).trans hs, fun _ => (h.reading _).trans hs⟩

lemma profile_cd {u : Field} (h : Profile n (Ground.curry u)) : ContDiff ℝ n u := by
  have hc := h.cd
  rw [Ground.uncurry_curry] at hc
  exact hc

namespace Rest
variable (h : d.Rest n v)
include h

lemma cd : ContDiff ℝ n v := profile_cd h.reg

lemma bounded : ∃ B > 0, ∀ x, jnorm n v x ≤ B := by
  simpa using profile_bound h.per.pos h.reg h.per_time

lemma compact (hn : 1 ≤ n) :
    ∃ K, ReadyK K ∧ ∀ x, Foot x → j1 v x ∈ K := by
  let D : Set X := (fun z => tx z.1 z.2) '' (Icc 0 d.T ×ˢ {z | rad z ≤ 0.133})
  have hd : IsCompact D := (isCompact_Icc.prod (isCompact_rad_le _)).image
    (continuous_fst.tx continuous_snd)
  have hc : Continuous (j1 v) := continuous_iff_continuousAt.mpr fun _ =>
    (j1_cd (m := 0) h.cd.contDiffAt (by simpa using hn)).continuousAt
  refine ⟨_, ⟨hd.image hc, ?_⟩, ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact h.good (by simpa [Foot] using hp.2)
  · intro x hx
    let m := SmoothBranching.cycle d.T (x 0)
    let y := tx (m * d.T) (0 : V 3)
    refine ⟨x - y, ⟨(_, _), ?_, tx_sp (x - y)⟩, ?_⟩
    · exact ⟨Ico_subset_Icc_self (phase_mem h.per.pos (x 0)),
        show Foot (x - y) by simpa [Foot, y, sp_sub] using hx⟩
    · have he : (fun z => v (z + y)) = v := funext fun z => by
        simpa using periodic_pad h.per_time z m
      simpa [he] using j1_translate v (x - y) y

lemma tune_mild (hr : 0 ≤ r) : d.Mild n v v (d.tune v) r :=
  ⟨h.reg, fun _ => by rw [sub_self, jnorm_zero_fun]; exact hr, fun _ => by simpa [read_tune]⟩

lemma jdist (hn : 1 ≤ n) (p : d.Mild n v u δ r) (x) :
    ‖j1 u x - j1 v x‖ ≤ r := by
  have hn' : 1 ≤ (n : ℕ∞ω) := by simpa using hn
  have hc := profile_cd p.reg
  rw [← j1_sub (hc.contDiffAt.of_le hn') (h.cd.contDiffAt.of_le hn')]
  exact ((norm_j1 ((hc.sub h.cd).contDiffAt.of_le hn')).trans (jnorm_mono hn)).trans
    (p.close x)

end Rest

def patch (d : Console) (δ : Track) (u : Field) (x : X) :=
  (d.env δ u x, j1 u x)

/-- Enough low-input compactness, and the high bounds (here n itself
stands for the finite reserve). -/
structure Condition (d : Console) (n : ℕ) (v : Field) (k : ℕ)
    (K : Set (Jet1 Z)) (B L : ℝ) (δ : Track) (u : Field) (r : ℝ) : Prop where
  reg : ContDiff ℝ n u
  compact {x} : Foot x → j1 u x ∈ K
  bound : ∀ x, jnorm n u x ≤ B
  env : ∀ x, jnorm k (d.env δ u) x ≤ B
  lip : ∀ x, jnorm k (d.env δ u - d.calm v) x ≤ L * r

lemma Stage.condition (h : d.Stage) (hv : d.Rest n v) (hn : 1 ≤ n) (k : ℕ) :
    ∃ K, ReadyK K ∧ ∃ B ≥ 1, ∃ L > 0, ∃ a > 0, ∀ {r u δ},
      r ≤ a → d.Mild n v u δ r → d.Condition n v k K B L δ u r := by
  obtain ⟨U, hU, b⟩ := hv.bounded
  obtain ⟨K₀, h₀, k₀⟩ := hv.compact hn
  obtain ⟨a, ha, s⟩ := h₀.compact.exists_cthickening_subset_open
    (isOpen_good.preimage continuous_fst) (fun _ hz => h₀.good _ hz)
  let K := Metric.cthickening a K₀
  have hk : ReadyK K := ⟨h₀.compact.cthickening, fun _ hz => s hz⟩
  obtain ⟨B, L, G, g⟩ := h.budget k K hk
  refine ⟨K, hk, max (1 + U) (B + B * L), le_max_of_le_left (le_add_of_nonneg_right hU.le),
    B * L, mul_pos g.Bpos (zero_lt_one.trans_le g.Lpos), min 1 a, lt_min zero_lt_one ha, ?_⟩
  intro r u δ hr p
  have rp : 0 ≤ r := (abs_nonneg _).trans (p.reading 0)
  obtain ⟨rone, ra⟩ := le_min_iff.mp hr
  have safe {w δ'} (hw : d.Mild n v w δ' r) {x} (hx : Foot x) : j1 w x ∈ K :=
    Metric.mem_cthickening_of_dist_le _ _ _ _ (k₀ x hx)
      ((dist_eq_norm _ _).le.trans ((hv.jdist hn hw x).trans ra))
  have dry {w δ'} (hw : d.Mild n v w δ' r) {x} : d.Dry x K w :=
    ⟨fun _ _ => (profile_cd hw.reg).contDiffAt.of_le (by simpa using hn),
      fun _ hy => safe hw (hy.2.2.trans (by norm_num))⟩
  have reg := profile_cd p.reg
  refine ⟨reg, safe p, ?_, ?_, ?_⟩
  · intro x
    apply le_max_of_le_left
    conv_lhs => rw [← sub_add_cancel u v]
    exact (jnorm_add (reg.sub hv.cd).contDiffAt hv.cd.contDiffAt).trans
      (add_le_add ((p.close _).trans rone) (b x))
  · exact fun x => le_max_of_le_right (g.env_bound (dry p)
      (fun _ => (p.reading _).trans rone))
  · intro x
    rw [← h.env_tune]
    exact g.difference (dry p) (dry (hv.tune_mild rp)) rp
      (fun y _ => hv.jdist hn p y) (.inr fun _ => by simpa [read_tune] using p.reading _)

section
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : X → G} {x : X} {B : ℝ} {k : ℕ}

lemma Hit.mono (h : Hit k x f B) {b} (hb : B ≤ b) : Hit k x f b :=
  ⟨h.1, h.2.trans hb⟩

lemma Hit.nonneg (h : Hit k x f B) : 0 ≤ B :=
  (jnorm_nonneg ..).trans h.2

lemma Hit.value (h : Hit k x f B) : ‖f x‖ ≤ B :=
  (norm_le_jnorm ..).trans h.2

lemma Hit.of_le (h : Hit k x f B) {j} (hj : j ≤ k) : Hit j x f B :=
  ⟨h.1.of_le (by exact_mod_cast hj), (jnorm_mono hj).trans h.2⟩

lemma Hit.jet (h : Hit (k + 1) x f B) : Hit k x (j1 f) B :=
  ⟨j1_cd h.1 (by simp), (jet_j1 (by simpa using h.1)).trans h.2⟩

lemma Hit.pair (h : Hit k x f B) {g : X → H} (w : Hit k x g B) :
    Hit k x (fun y => (f y, g y)) B :=
  ⟨h.1.prodMk w.1, (jnorm_prodMk h.1 w.1).le.trans (max_le h.2 w.2)⟩

lemma Hit.apply {g : X → G →L[ℝ] H} {A} (w : Hit k x g A) (h : Hit k x f B) :
    Hit k x (fun y => g y (f y)) (2 ^ k * A * B) :=
  ⟨w.1.clm_apply h.1, (jnorm_clm_apply w.1 h.1).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left w.2 (by positivity)) h.2
      (jnorm_nonneg ..) (mul_nonneg (by positivity) w.nonneg))⟩

lemma hit_comp (bp : 1 ≤ B) {K : Set G} (hc : IsCompact K) {φ : G → H}
    (hs : ∀ z ∈ K, ContDiffAt ℝ k φ z) :
    ∃ A > 0, ∀ {x} {f : X → G}, Hit k x f B → f x ∈ K → Hit k x (φ ∘ f) A := by
  obtain ⟨D, hd, h⟩ := jet_comp (E := X) hc hs
  exact ⟨D * B ^ k, by positivity, fun e hx => ⟨(hs _ hx).comp _ e.1, h e.1 hx bp e.2⟩⟩

end

def coat : Mat 10 10 →L[ℝ] (Z →L[ℝ] Z) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap

structure Guarded (d : Console) (n : ℕ) (v : Field) (k : ℕ)
    (A B L : ℝ) (δ : Track) (u : Field) (r : ℝ) : Prop where
  good : ∀ {x}, Foot x → Good (u x)
  lip : ∀ x, jnorm n (d.env δ u - d.calm v) x ≤ L * r
  gauge : ∀ {x}, Foot x → Hit k x (d.alarm δ u) A
  ward : ∀ {x}, Foot x → Hit k x (d.flux δ u) (B * jnorm (k + 1) (d.residual δ u) x)

lemma Stage.env_cd (h : d.Stage) (δ u) : ContDiff ℝ ∞ (d.env δ u) := by
  rw [env_eq]
  exact h.base_cd.add (h.act_cd _)

lemma Stage.residual_cd (h : d.Stage) {x k} (hu : ContDiffAt ℝ (k + 2) u x)
    (hg : Good (u x)) (hk : k ≤ ∞) :
    ContDiffAt ℝ k (d.residual δ u) x := by
  rw [show d.residual δ u = _ from funext (d.residual_eq δ u)]
  exact form_resid_cd ((h.env_cd δ u).contDiffAt.of_le hk |>.prodMk (j2_cd hu le_rfl)) hg

lemma Stage.guarded (h : d.Stage) (hv : d.Rest n v) {k} (hn : k + 3 ≤ n) :
    ∃ A > 0, ∃ B > 0, ∃ L > 0, ∃ a > 0, ∀ {r u δ},
      r ≤ a → d.Mild n v u δ r → d.Guarded n v k A B L δ u r := by
  obtain ⟨K, hK, M, m, L, l, a, ha, g⟩ := h.condition hv (by omega) n
  let Γ := Metric.closedBall (0 : Param) M ×ˢ K
  have cg : IsCompact Γ := (isCompact_closedBall ..).prod hK.compact
  obtain ⟨A, hA, c⟩ := hit_comp (k := k) (φ := C) m cg
    (fun z hz => C_cd contDiffAt_id (hK.good _ hz.2))
  obtain ⟨T, hT, e⟩ := hit_comp (k := k) (φ := D) m cg
    (fun z hz => D_cd contDiffAt_id (hK.good _ hz.2))
  obtain ⟨S, hS, f⟩ := hit_comp (k := k + 1) (φ := fun z => coat (normE z.2.1)) m cg
    (fun _ hz => coat.contDiff.contDiffAt.fun_comp _
      (normE_cd contDiffAt_snd.fst (hK.good _ hz.2)))
  refine ⟨A, hA, 2 ^ k * T * (2 ^ (k + 1) * S), by positivity, L, l, a, ha, ?_⟩
  intro r u δ hr p
  have q := g hr p
  have good {x} (hx : Foot x) : Good (u x) := hK.good _ (q.compact hx)
  have env (x) : Hit n x (d.env δ u) M :=
    ⟨(h.env_cd ..).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), q.env _⟩
  have reg (x) : Hit n x u M := ⟨q.reg.contDiffAt, q.bound _⟩
  have pt (x) : Hit (k + 1) x (d.patch δ u) M :=
    ((env _).of_le (by omega)).pair ((reg _).of_le (by omega)).jet
  have mem {x} (hx : Foot x) : d.patch δ u x ∈ Γ :=
    ⟨mem_closedBall_zero_iff.mpr (env _).value, q.compact hx⟩
  refine ⟨good, q.lip, fun {x} hx => ?_, fun {x} hx => ?_⟩
  · rw [show d.alarm δ u = C ∘ d.patch δ u from funext (d.alarm_eq δ u)]
    exact c ((pt x).of_le (by omega)) (mem hx)
  · have b := h.residual_cd (δ := δ) (k := ((k + 1 : ℕ) : ℕ∞ω))
      (by simpa using ((reg x).of_le (j := k + 1 + 2) hn).1)
      (good hx) (WithTop.coe_le_coe.mpr le_top)
    rw [mul_assoc]
    exact (e ((pt x).of_le (by omega)) (mem hx)).apply
      ((f (pt x) (mem hx)).apply ⟨b, le_rfl⟩).jet

/-! ### Target estimate -/

def Box (a b R : ℝ) : Set X :=
  {x | x 0 ∈ Icc a b ∧ rad (sp x) ≤ R}

def Error (d : Console) (k : ℕ) (δ : Track) (u : Field) (S : Set X) (ε : ℝ) : Prop :=
  ∀ x ∈ S, jnorm k (d.residual δ u) x ≤ ε

def Quench (d : Console) (n k : ℕ) (v : Field) (r A : ℝ) : Prop :=
  ∀ {δ u}, d.Mild n v u δ r → ∀ {R}, (R = core ∨ R = 0.133) →
    ∀ (m : ℤ) {x : X}, m * d.T < x 0 → rad (sp x) ≤ R →
    ∀ {ε}, 0 ≤ ε → d.Error k δ u (Box (m * d.T) (x 0) R) ε →
    ‖d.alarm δ u x‖ ≤ A * (Real.exp (m * d.T - x 0) + ε)

lemma Timing.alarm_tune (h : d.Timing) (u) :
    d.alarm (d.tune u) u = (d.setup.shrink.C (Ground.curry u)).uncurry := by
  funext x
  rw [alarm_eq, h.env_tune]
  change C (_, _) = C (_, (Ground.curry u).j1.uncurry x)
  rw [Ground.uncurry_j1, Ground.uncurry_curry]
  rfl

lemma Timing.residual_tune (h : d.Timing) (u) :
    d.residual (d.tune u) u = (d.setup.shrink.F (Ground.curry u)).uncurry := by
  funext x
  rw [residual_eq, h.env_tune]
  change form.resid (_, _) = form.resid (_, (Ground.curry u).j2.uncurry x)
  rw [Ground.uncurry_j2, Ground.uncurry_curry]
  rfl

lemma Quench.stationary {A k} (p : d.Quench n k v r A) (h : d.Timing)
    (reg : Profile n (Ground.curry u)) (close : ∀ x, jnorm n (u - v) x ≤ r)
    {ε} (he : 0 ≤ ε) (err : ∀ x, Foot x →
      jnorm k (d.setup.shrink.F (Ground.curry u)).uncurry x ≤ ε)
    {x} (hx : Foot x) :
    ‖(d.setup.shrink.C (Ground.curry u)).uncurry x‖ ≤ A * ε := by
  rw [← h.alarm_tune]
  have mild : d.Mild n v u (d.tune u) r :=
    ⟨reg, close, fun _ => by
      rw [read_tune, abs_zero]
      exact (jnorm_nonneg ..).trans (close x)⟩
  have hl : Tendsto (fun m : ℤ => (m : ℝ) * d.T) atBot atBot :=
    Tendsto.atBot_mul_const h.per.pos (tendsto_atBot.mpr fun b =>
      (eventually_le_atBot ⌊b⌋).mono fun m hm => Int.le_floor.mp hm)
  have lim := ((Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (-(x 0)) hl)).add_const
    ε).const_mul A
  rw [zero_add] at lim
  apply ge_of_tendsto lim
  filter_upwards [hl.eventually (eventually_lt_atBot (x 0))] with m hm
  apply p mild (Or.inr rfl) m hm hx he
  intro y hy
  rw [h.residual_tune]
  exact err _ hy.2

/-! ### Rewind and extend -/

local notation "rim" => (0.13245 : ℝ)
local notation "back" => (0.1325 : ℝ)

structure Recent (d : Console) (n : ℕ) (v u : Field) (δ : Track) (a b r : ℝ) : Prop where
  close : ∀ x ∈ Box (a - d.T - 2) (b + d.T + 2) back, Hit n x (u - v) r
  reading : ∀ t ∈ Icc (a - 1) (b + 1), |d.reading δ u (SmoothBranching.cycle d.T t)| ≤ r

def Rewind (d : Console) (n k : ℕ) (v : Field) (r A : ℝ) : Prop :=
  ∀ (m : ℤ) {x : X}, m * d.T < x 0 → rad (sp x) ≤ core →
    ∀ {δ u}, d.Recent n v u δ (m * d.T) (x 0) r →
    ∀ {ε}, 0 ≤ ε → d.Error k δ u (Box (m * d.T) (x 0) core) ε →
    ‖d.alarm δ u x‖ ≤ A * (Real.exp (m * d.T - x 0) + ε)

namespace Blend

/- Clip with unchanged time. Its action on jets has fixed cost. -/

def lens (x : X) : X := tx (x 0) (clipRad rim back (sp x))

lemma lens_per (t : ℝ) : IsPeriodic (slice lens t) := by
  intro x j
  simp only [slice, lens, tx_zero, sp_tx]
  rw [isPeriodic_clipRad _ _ x j]

lemma hit_lens (n : ℕ) :
    ∃ A > 0, ∀ {x f r}, Hit n (lens x) f r → Hit n x ((f : Field) ∘ lens) (A * r) := by
  have cd : ContDiff ℝ n lens :=
    (contDiff_apply ℝ ℝ _).tx
      (((contDiff_clipRad (by norm_num) (by norm_num) (by norm_num)).of_le
        (WithTop.coe_le_coe.mpr le_top)).comp contDiff_sp)
  obtain ⟨B, b, h⟩ := per_bound cd lens_per (isCompact_singleton (x := 0))
  refine ⟨n.factorial * (max 1 B) ^ n, mul_pos (Nat.cast_pos.mpr n.factorial_pos)
    (by positivity), fun {x f r} hf => ⟨hf.1.comp _ cd.contDiffAt, ?_⟩⟩
  let e := tx (x 0) (0 : V 3)
  have he (y) : lens y + e = lens (y + e) := by simp [lens, e, sp_add, ← tx_add]
  have hx : lens (x - e) + e = lens x := by rw [he, sub_add_cancel]
  have hz : jnorm n lens (x - e) ≤ B := h _ (sub_self _)
  let g : Field := fun z => f (z + e)
  have hg : ContDiffAt ℝ n g (lens (x - e)) := by
    apply ContDiffAt.fun_comp _ _ (contDiffAt_id.add contDiffAt_const)
    simpa only [id_eq, hx] using! hf.1
  rw [← sub_add_cancel x e, ← jnorm_comp_add_right,
    show (fun z => (f ∘ lens) (z + e)) = g ∘ lens from funext fun z => congrArg _ (he z).symm]
  apply (jnorm_comp hg cd.contDiffAt).trans
  unfold g
  rw [jnorm_comp_add_right, hx, mul_right_comm _ _ r]
  gcongr
  · exact mul_nonneg (by positivity) hf.nonneg
  · exact hf.2

open Real smoothTransition

def fade (x : X) : ℝ := smoothTransition (x 0)
def start (a : ℝ) (x : X) : ℝ := smoothTransition (x 0 - a)

lemma hit_start (n : ℕ) : ∃ A > 0, ∀ a x, Hit n x (start a) A := by
  have cd : ContDiff ℝ n fade := smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ _)
  obtain ⟨B, -, h⟩ := per_bound cd (fun _ _ _ => rfl) (isCompact_Icc (a := 0) (b := 1))
  suffices b : ∀ x, jnorm n fade x ≤ max 1 B by
    refine ⟨max 1 B, lt_max_of_lt_left zero_lt_one, fun a x => ?_⟩
    let e := tx (-a) (0 : V 3)
    change Hit n x (fun z => fade (z + e)) _
    refine ⟨(cd.comp (contDiff_id.add contDiff_const)).contDiffAt, ?_⟩
    rw [jnorm_comp_add_right]
    exact b _
  intro x
  rcases lt_or_ge (x 0) 0 with hn | hn
  · have eq : fade =ᶠ[𝓝 x] 0 :=
      ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds hn)).mono
        fun _ hy => zero_of_nonpos hy.le
    rw [jnorm_congr eq, jnorm_zero_fun]
    exact le_max_of_le_left zero_le_one
  rcases lt_or_ge 1 (x 0) with hp | hp
  · have eq : fade =ᶠ[𝓝 x] fun _ => 1 :=
      ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hp)).mono
        fun _ hy => one_of_one_le hy.le
    rw [jnorm_congr eq, jnorm_const, norm_one]
    exact le_max_left ..
  exact le_max_of_le_right (h x ⟨hn, hp⟩)

def excerpt (l g : ℝ) (f : Field) : Field :=
  (start (l - 1) - start g) • (f ∘ lens)

lemma excerpt_eq {l g x} (f) (hx : x ∈ Box l g rim) : excerpt l g f x = f x := by
  change (start _ x - start _ x) • (f ∘ lens) x = _
  rw [start, start,
    one_of_one_le (by rarith [hx.1.1]),
    zero_of_nonpos (by rarith [hx.1.2]), sub_zero, one_smul, Function.comp_apply, lens,
    clipRad_eq (by norm_num) (by norm_num) (by norm_num) hx.2, tx_sp]

lemma excerpt_per (l g f t) :
    IsPeriodic (slice (excerpt l g f) t) :=
  fun z j => congrArg (fun y => (smoothTransition (t - (l - 1)) -
    smoothTransition (t - g)) • f y) (lens_per t z j)

lemma excerpt_off {l g : ℝ} (hl : l ≤ g) (f : Field) {x : X}
    (hx : x 0 ∉ Icc (l - 1) (g + 1)) : excerpt l g f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (isClosed_Icc.isOpen_compl.eventually_mem hx)] with y hy
  change (start _ y - start _ y) • (f ∘ lens) y = 0
  rw [start, start]
  rcases lt_or_ge (y 0) (l - 1) with hn | hn
  · rw [zero_of_nonpos (sub_nonpos.mpr hn.le), zero_of_nonpos (by rarith [hn, hl]),
      sub_self, zero_smul]
  have hp : g + 1 < y 0 := lt_of_not_ge fun a => hy ⟨hn, a⟩
  rw [one_of_one_le (by rarith [hp, hl]), one_of_one_le (by rarith [hp]), sub_self, zero_smul]

lemma hit_excerpt (n : ℕ) :
    ∃ A ≥ 1, ∀ {l g r}, l ≤ g → 0 ≤ r →
      ∀ {f}, (∀ x ∈ Box (l - 1) (g + 1) back, Hit n x f r) →
      ∀ x, Hit n x (excerpt l g f) (A * r) := by
  obtain ⟨B, b, h⟩ := hit_start n
  obtain ⟨L, c, e⟩ := hit_lens n
  refine ⟨max 1 (2 ^ n * (B + B) * L), le_max_left .., ?_⟩
  intro l g r hl hr f hf x
  by_cases hx : x 0 ∈ Icc (l - 1) (g + 1)
  · have hy : lens x ∈ Box (l - 1) (g + 1) back :=
      ⟨hx, (clipRad_lt (by norm_num) (by norm_num) _).le⟩
    have hg := e (hf _ hy)
    have h1 := h (l - 1) x
    have h2 := h g x
    refine ⟨(h1.1.sub h2.1).smul hg.1,
      (jnorm_smul (h1.1.sub h2.1) hg.1).trans ?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr)
    rw [mul_assoc _ L]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left ((jnorm_sub h1.1 h2.1).trans (add_le_add h1.2 h2.2))
        (by positivity)) hg.2 (jnorm_nonneg ..) (by positivity)
  · have eq := excerpt_off hl f hx
    refine ⟨contDiffAt_const.congr_of_eventuallyEq eq, ?_⟩
    rw [jnorm_congr eq, jnorm_zero_fun]
    positivity

end Blend
lemma mem_interior_box {a b R : ℝ} {x : X} (ht : x 0 ∈ Ioo a b) (hr : rad (sp x) < R) :
    x ∈ interior (Box a b R) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(continuous_apply 0).continuousAt (isOpen_Ioo.mem_nhds ht),
    (continuous_rad.comp continuous_sp).continuousAt (gt_mem_nhds hr)] with y t r
  exact ⟨Ioo_subset_Icc_self t, le_of_lt r⟩

def collar (a b : ℝ) : Set ℝ := Icc (a - 1) (b + 1)
def rail (d : Console) (a b : ℝ) := Box (a - d.T - 1) (b + d.T + 1) rim

variable {a b : ℝ}

namespace Timing
variable (h : d.Timing)
include h

lemma port_rail {t} (ht : t ∈ collar a b) :
    d.roll.port (SmoothBranching.cycle d.T t) ⊆ d.rail a b := by
  intro x hx
  refine ⟨?_, hx.2.trans (by norm_num)⟩
  obtain ⟨l, r⟩ := (cycle_eq_iff h.per.pos).mp (show SmoothBranching.cycle d.T t = _ from rfl)
  obtain ⟨l', r'⟩ := (cycle_eq_iff h.per.pos).mp
    (show SmoothBranching.cycle d.T (x 0) = SmoothBranching.cycle d.T t from h.valid.period_port hx)
  exact ⟨by rarith [l', r, ht.1], by rarith [r', l, ht.2]⟩

lemma bias_restore {w}
    (hu : d.Recent n v u δ a b r) (hr : 0 ≤ r)
    (he : EqOn u w (d.rail a b)) :
    ∃ γ, (∀ t ∈ collar a b, δ (SmoothBranching.cycle d.T t) = γ (SmoothBranching.cycle d.T t)) ∧
      ∀ i, |d.reading γ w i| ≤ r := by
  classical
  let S := SmoothBranching.cycle d.T '' collar a b
  refine ⟨fun i => if i ∈ S then δ i else d.tune w i, ?_, fun i => ?_⟩
  · exact fun t ht => (ite_eq_left (mem_image_of_mem _ ht)).symm
  by_cases hi : i ∈ S
  · obtain ⟨t, ht, rfl⟩ := hi
    have same := h.valid.listen_congr (u := Ground.curry u) (v := Ground.curry w)
      (j := SmoothBranching.cycle d.T t) (by simpa using he.mono (h.port_rail ht))
    rw [reading, ite_eq_left (mem_image_of_mem _ ht), ← same]
    exact hu.reading t ht
  rw [reading, ite_eq_right hi, tune, sub_self, abs_zero]
  exact hr

lemma listeners_inside {x : X} (hx : x 0 ∈ collar a b) :
    d.listens x ⊆ interior (d.rail a b) := by
  intro y hy
  have ycell := h.first (h.sites_first hy.2)
  obtain ⟨l, r⟩ := (h.cell_iff (x 0) _).mp rfl
  obtain ⟨l', r'⟩ := (h.cell_iff (y 0) _).mp ycell
  have s : d.setup.span ≤ d.T := h.span ▸ h.valid.span_le
  have t : y 0 ∈ Ioo (a - d.T - 1) (b + d.T + 1) :=
    ⟨by rarith [l', r, hx.1, s], by rarith [r', l, hx.2, s]⟩
  exact mem_interior_box t (hy.2.2.trans_lt (by norm_num))

end Timing

lemma Stage.restore (h : d.Stage) {w γ}
    (he : EqOn u w (d.rail a b))
    (hd : ∀ t ∈ collar a b, δ (SmoothBranching.cycle d.T t) = γ (SmoothBranching.cycle d.T t)) {x}
    (hx : x ∈ Box a b core) :
    d.alarm δ u x = d.alarm γ w x ∧
      d.residual δ u =ᶠ[𝓝 x] d.residual γ w := by
  have cx : x 0 ∈ Ioo (a - 1) (b + 1) := ⟨by rarith [hx.1.1], by rarith [hx.1.2]⟩
  have rx : x ∈ interior (d.rail a b) :=
    mem_interior_box ⟨by rarith [cx.1, h.per.pos], by rarith [cx.2, h.per.pos]⟩
      (hx.2.trans_lt (by norm_num))
  have eq {y} (hy : y ∈ interior (d.rail a b)) : u =ᶠ[𝓝 y] w :=
    Eventually.mono (mem_interior_iff_mem_nhds.mp hy) fun _ hm => he hm
  have ef {y : X} (hy : y 0 ∈ collar a b) :
      d.env δ u y = d.env γ w y :=
    (h.congr δ (fun _ hz => j1_congr (eq (h.listeners_inside hy hz)))).trans
      (h.env_congr w y (hd _ hy))
  constructor
  · rw [alarm_eq, alarm_eq, j1_congr (eq rx), ef (Ioo_subset_Icc_self cx)]
  filter_upwards [isOpen_interior.mem_nhds rx, (continuous_apply 0).continuousAt
    (isOpen_Ioo.mem_nhds cx)] with y ry cy
  rw [residual_eq, residual_eq, j2_congr (eq ry), ef (Ioo_subset_Icc_self cy)]

open Blend

lemma Rest.blend (hv : d.Rest n v) :
    ∃ A ≥ 1, ∀ {u δ a b r}, 0 ≤ r → a ≤ b → d.Recent n v u δ a b r →
      ∃ w γ, d.Mild n v w γ (A * r) ∧ EqOn u w (d.rail a b) ∧
      (∀ t ∈ collar a b, δ (SmoothBranching.cycle d.T t) = γ (SmoothBranching.cycle d.T t)) := by
  obtain ⟨A, hA, g⟩ := hit_excerpt n
  refine ⟨A, hA, ?_⟩
  intro u δ a b r hr hab hu
  let f := excerpt (a - d.T - 1) (b + d.T + 1) (u - v)
  have hf (x) : Hit n x f (A * r) :=
    g (by rarith [hab, hv.per.pos]) hr (fun y hy => hu.close y
      ⟨⟨by rarith [hy.1.1], by rarith [hy.1.2]⟩, hy.2⟩) x
  let w := v + f
  have eq : EqOn u w (d.rail a b) := by
    intro x hx
    rw [show w x = _ from Pi.add_apply .., show f x = _ from excerpt_eq _ hx]
    exact (add_sub_cancel ..).symm
  obtain ⟨γ, e, hg⟩ := hv.bias_restore hu hr eq
  refine ⟨w, γ, ⟨⟨?_, ?_⟩, ?_, fun i => (hg i).trans (le_mul_of_one_le_left hr hA)⟩, eq, e⟩
  · rw [Ground.uncurry_curry]
    exact hv.cd.add (contDiff_iff_contDiffAt.mpr fun x => (hf x).1)
  · exact fun t x k => congrArg₂ (· + ·) (hv.reg.per t x k) (excerpt_per _ _ _ t x k)
  · intro x
    rw [show w - v = f from add_sub_cancel_left ..]
    exact (hf x).2

lemma Quench.rewind (h : d.Stage) (hv : d.Rest n v) {A k}
    (p : d.Quench n k v r A) (hr : 0 < r) :
    ∃ r' > 0, d.Rewind n k v r' A := by
  obtain ⟨B, b, g⟩ := hv.blend
  have bp := zero_lt_one.trans_le b
  refine ⟨r / B, div_pos hr bp, ?_⟩
  intro m x hx hy δ u hu ε he err
  obtain ⟨w, γ, hw, eq, e⟩ := g (by positivity) hx.le hu
  rw [mul_div_cancel₀ _ bp.ne'] at hw
  have box : x ∈ Box (m * d.T) (x 0) core := ⟨⟨hx.le, le_rfl⟩, hy⟩
  rw [(h.restore eq e box).1]
  apply p hw (.inl rfl) m hx hy he
  intro y hy
  rw [← jnorm_congr (h.restore eq e hy).2]
  exact err y hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console
