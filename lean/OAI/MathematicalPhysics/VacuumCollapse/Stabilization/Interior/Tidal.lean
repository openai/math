module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior.Decay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Geometric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior

open Stabilization

/-!
# Collapse signature

First a scalar contraction test. Then a Jacobi calculation
with a pencil in a fast eigendirection. Then read off the signature
from alignment.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg Real MeasureTheory SmoothBranching.Coord
open scoped Topology Matrix.Norms.Elementwise

/-! ## Scalar test

f is transverse length squared. B is half its affine derivative.
Since f shrinks from echo to echo, B is negative somewhere.
If f shrinks *more slowly* than the affine parameter,
B then becomes still more negative after a period. Hence
the "concavity" `K := -density * deriv B` is positive somewhere.
It scales like f.
-/

section

variable {P : ℝ} {f : ℝ → ℝ}

lemma echo_deriv {z : ℝ} (h : ∀ t, f (t + P) = z * f t)
    (diff : Differentiable ℝ f) (t : ℝ) :
    deriv f (t + P) = z * deriv f t := by
  rw [← deriv_comp_add_const, funext h, deriv_const_mul _ (diff _)]

lemma negative_deriv (diff : Differentiable ℝ f)
    (hp : 0 < P) {t : ℝ} (h : f (t + P) < f t) :
    ∃ s, deriv f s < 0 := by
  by_contra! hall
  exact h.not_ge (monotone_of_deriv_nonneg diff hall (le_add_of_nonneg_right hp.le))

lemma contraction {q z : ℝ} {d B : ℝ → ℝ} (hp : 0 < P)
    (hq : 0 < q) (hqz : q < z) (hz : z < 1)
    (ed : ∀ t, d (t + P) = q * d t) (ef : ∀ t, f (t + P) = z * f t)
    (hd : ∀ t, 0 < d t) (hf : ∃ t, 0 < f t)
    (df : ∀ t, HasDerivAt f (2 * d t * B t) t) (db : Differentiable ℝ B)
    (pos : ∀ t, 0 < -(d t * deriv B t) → 0 < f t) :
    ∃ c > 0, ∃ s : ℝ, ∀ n : ℕ,
      let t := s + n * P
      0 < f t ∧ c * f t = -(d t * deriv B t) := by
  have diff (t) := (df t).differentiableAt
  have eb (t) : B (t + P) = z / q * B t := by
    have e := echo_deriv ef diff t
    rw [(df _).deriv, ed, (df t).deriv] at e
    rw [div_mul_eq_mul_div, eq_div_iff hq.ne']
    apply mul_left_cancel₀ (hd t).ne'
    linarith only [e]
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := negative_deriv diff hp ((ef v).trans_lt (mul_lt_of_lt_one_left hv hz))
  rw [(df w).deriv, ← mul_zero (2 * d w), mul_lt_mul_iff_right₀ (mul_pos zero_lt_two (hd w))] at hw
  obtain ⟨s, hs⟩ := negative_deriv db hp
    ((eb w).trans_lt (mul_lt_of_one_lt_left hw ((one_lt_div hq).mpr hqz)))
  have p := neg_pos.mpr (mul_neg_of_pos_of_neg (hd s) hs)
  have fs := pos s p
  refine ⟨_, div_pos p fs, s, fun n => ?_⟩
  dsimp only
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero, div_mul_cancel₀ _ fs.ne']
    exact ⟨fs, rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ef, ed, echo_deriv eb db,
      mul_left_comm _ z, ih.2]
    refine ⟨mul_pos (hq.trans hqz) ih.1, ?_⟩
    field_simp

end

/-! ## A pencil of null rays (slice-time gauge)

Two parameters: slice time t, ray parameter s. Velocity v is parallel
along each ray and ∂_t γ = d v. We compute with

* X = ∂_s γ,
* Y = D_s v,
* f = g(X,X) and B = g(X,Y) along the s=0 ray.

We have D_t X = d Y modulo v; D_t Y given by curvature.
Moreover Y is normal (vary g(v,v)=0). Thus, if X is normal,

    f' = 2 d B
    B' = d (g(Y,Y) − tide)

with g(Y,Y) ≥ 0. Therefore concavity gives a lower bound for
d² times tidal curvature.
-/

open scoped SmoothBranching.FastInstances

lemma line_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V 2 → E} {t s : ℝ} (h : DifferentiableAt ℝ F ![t, s]) :
    HasDerivAt (fun t => F ![t, s]) (pd 0 F ![t, s]) t := by
  apply h.hasFDerivAt.comp_hasDerivAt t
  rw [hasDerivAt_pi]
  intro i; fin_cases i <;> simp [hasDerivAt_id', hasDerivAt_const]

lemma line_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V 2 → E} {t s : ℝ} (h : DifferentiableAt ℝ F ![t, s]) :
    HasDerivAt (fun s => F ![t, s]) (pd 1 F ![t, s]) s := by
  apply h.hasFDerivAt.comp_hasDerivAt s
  rw [hasDerivAt_pi]
  intro i; fin_cases i <;> simp [hasDerivAt_id', hasDerivAt_const]

lemma pair_establish {motive : V 2 → Prop} (z : V 2)
    (h : ∀ t s, motive ![t, s]) : motive z := by
  have e : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  rw [← e]
  apply h

structure Fan where
  u : Ground (Ten ℝ)
  a : ℝ → Ray

namespace Fan

variable (F : Fan)

abbrev g := physical F.u

def γ (z : V 2) := (F.a (z 1)).event (z 0)
def v (z : V 2) := (F.a (z 1)).v (z 0)
def d (z : V 2) := (F.a (z 1)).density (z 0)

def X := pd 1 F.γ
def Y (z : V 2) := along F.g F.γ F.v z 1

abbrev inner (z : V 2) := bil (F.g (F.γ z))

def f (t : ℝ) := F.inner ![t, 0] (F.X ![t, 0]) (F.X ![t, 0])
def B (t : ℝ) := F.inner ![t, 0] (F.X ![t, 0]) (F.Y ![t, 0])

structure Valid (z : V 2) : Prop where
  reg : Regular F.g (F.γ z)
  good : ∀ᶠ p in 𝓝 z, (F.a (p 1)).Good F.u (p 0)
  cd : ContDiffAt ℝ 2 F.γ z
  cd_v : ContDiffAt ℝ 2 F.v z

namespace Valid

variable {F} {z : V 2} (h : F.Valid z)

include h

lemma diff : DifferentiableAt ℝ F.γ z := h.cd.differentiableAt (by decide)
lemma diff_v : DifferentiableAt ℝ F.v z := h.cd_v.differentiableAt (by decide)
lemma pos : 0 < F.v z 0 := h.good.self_of_nhds.positive

lemma metric₂ : IsMetricAt 2 F.g (F.γ z) :=
  ⟨h.reg.cd, h.reg.sliced_near.mono fun _ a => a.isSymm, h.reg.sliced.det_ne⟩

lemma metric : IsMetricAt 1 F.g (F.γ z) := h.metric₂.of_le (by decide)

lemma near : ∀ᶠ y in 𝓝 z, F.Valid y := by
  filter_upwards [h.cd.continuousAt.eventually h.reg.eventually, h.good.eventually_nhds,
    h.cd.eventually (by decide), h.cd_v.eventually (by decide)]
    with _ a b c d using ⟨a, b, c, d⟩

lemma diff_d : DifferentiableAt ℝ F.d z :=
  ((differentiableAt_apply (0 : Fin 4) (F.v z)).comp z h.diff_v).inv h.pos.ne'

lemma cd_X : ContDiffAt ℝ 1 F.X z := h.cd.pd _ (by decide)

lemma diff_X : DifferentiableAt ℝ F.X z := h.cd_X.differentiableAt (by decide)

lemma diff_Y : DifferentiableAt ℝ F.Y z := by
  apply ContDiffAt.differentiableAt (n := 1) _ (by decide)
  exact (h.cd_v.pd _ (by decide)).add
    (h.metric₂.christApply_contDiffAt (by decide)
      (h.cd.of_le (by decide)) h.cd_X (h.cd_v.of_le (by decide)))

lemma moving : pd 0 F.γ z = F.d z • F.v z := by
  induction z using pair_establish
  exact (line_left h.diff).unique h.good.self_of_nhds.moving

lemma parallel : along F.g F.γ F.v z 0 = 0 := by
  induction z using pair_establish
  rw [along, h.moving, (line_left h.diff_v).unique h.good.self_of_nhds.parallel]
  exact neg_add_cancel _

lemma null : F.inner z (F.v z) (F.v z) = 0 := h.good.self_of_nhds.null

variable [SecondAPI]

lemma D_X :
    along F.g F.γ F.X z 0 = pd 1 F.d z • F.v z + F.d z • F.Y z := by
  have e : pd 0 F.γ =ᶠ[𝓝 z] fun p => F.d p • F.v p :=
    h.near.mono fun _ hp => hp.moving
  refine (SecondAPI.acc_symm h.metric h.cd 0 1).trans ?_
  rw [acc, along, e.pd_eq, pd_fun_smul h.diff_d h.diff_v, h.moving, christApply_smul_right,
    add_assoc, ← smul_add]
  rfl

lemma D_Y :
    along F.g F.γ F.Y z 0 =
      -(F.d z • riemannOp F.g (F.γ z) (F.v z) (F.X z) (F.v z)) := by
  have e : (fun p => along F.g F.γ F.v p 0) =ᶠ[𝓝 z] 0 :=
    h.near.mono fun _ hp => hp.parallel
  have k : along F.g F.γ (fun p => along F.g F.γ F.v p 0) z 1 = 0 := by
    rw [along, e.pd_eq, pd_zero, h.parallel, christApply_zero_right, add_zero]
  have c := SecondAPI.along_comm h.metric₂ h.cd h.cd_v 1 0
  rw [k, zero_sub, h.moving, riemannOp_linear3.map_smul, neg_eq_iff_eq_neg] at c
  exact c

lemma Y_perp : bil (F.g (F.γ z)) (F.v z) (F.Y z) = 0 := by
  have e : (fun p => bil (F.g (F.γ p)) (F.v p) (F.v p)) =ᶠ[𝓝 z] 0 :=
    h.near.mono fun _ hp => hp.null
  have k := SecondAPI.pd_bil_along h.metric h.diff h.diff_v h.diff_v 1
  rw [e.pd_eq, pd_zero, h.reg.sliced.bil_comm, ← two_mul] at k
  exact (mul_eq_zero.mp k.symm).resolve_left (by norm_num)

lemma Y_nonneg : 0 ≤ F.inner z (F.Y z) (F.Y z) :=
  h.reg.sliced.perp_nonneg' h.null.le
    (fun e => h.pos.ne' (congrFun e 0)) h.Y_perp

end Valid

variable [SecondAPI] {F}

lemma Valid.deriv_inner {A B : V 2 → V 4} {t : ℝ} (h : F.Valid ![t, 0])
    (hA : DifferentiableAt ℝ A ![t, 0]) (hB : DifferentiableAt ℝ B ![t, 0]) :
    HasDerivAt (fun t => F.inner ![t, 0] (A ![t, 0]) (B ![t, 0]))
      (bil (F.g (F.γ ![t, 0])) (along F.g F.γ A ![t, 0] 0) (B ![t, 0]) +
       bil (F.g (F.γ ![t, 0])) (A ![t, 0]) (along F.g F.γ B ![t, 0] 0)) t := by
  rw [← SecondAPI.pd_bil_along h.metric h.diff hA hB]
  exact line_left (((h.reg.cd.differentiableAt (by decide)).comp _ h.diff).bil hA hB)

lemma Valid.deriv_f {t : ℝ} (h : F.Valid ![t, 0])
    (perp : bil (F.g (F.γ ![t, 0])) (F.v ![t, 0]) (F.X ![t, 0]) = 0) :
    HasDerivAt F.f (2 * (F.a 0).density t * F.B t) t := by
  have k := h.deriv_inner h.diff_X h.diff_X
  rw [h.reg.sliced.bil_comm (F.X _) _, ← two_mul, h.D_X, bil_add_left,
    bil_smul_left, perp, mul_zero, zero_add, bil_smul_left, h.reg.sliced.bil_comm,
    ← mul_assoc] at k
  exact k

def tide (F : Fan) (z : V 2) :=
  riemannApply F.g (F.γ z) (F.X z) (F.v z) (F.X z) (F.v z)

lemma Valid.deriv_B {t : ℝ} (h : F.Valid ![t, 0]) :
    HasDerivAt F.B
      (F.d ![t, 0] * (F.inner ![t, 0] (F.Y ![t, 0]) (F.Y ![t, 0]) - F.tide ![t, 0])) t := by
  have k := h.deriv_inner h.diff_X h.diff_Y
  rw [h.D_X, h.D_Y, bil_add_left, bil_smul_left, h.Y_perp, mul_zero, zero_add, bil_smul_left,
    bil_neg_right, bil_smul_right, bil_riemannOp, ← sub_eq_add_neg, ← mul_sub] at k
  exact k

lemma Valid.tide_ge {t : ℝ} (h : F.Valid ![t, 0]) :
    -((F.a 0).density t * deriv F.B t) ≤ F.d ![t, 0] ^ 2 * F.tide ![t, 0] := by
  change -(F.d ![t, 0] * _) ≤ _
  rw [h.deriv_B.deriv, ← mul_assoc, ← pow_two, ← mul_neg, neg_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ h.Y_nonneg) (sq_nonneg _)

lemma tidal (good : ∀ t, F.Valid ![t, 0])
    (perp : ∀ t, F.inner ![t, 0] (F.v ![t, 0]) (F.X ![t, 0]) = 0)
    (pos : ∀ t, F.X ![t, 0] ≠ 0 → 0 < F.f t)
    (start : ∃ t, F.X ![t, 0] ≠ 0)
    {P q z : ℝ} (hp : 0 < P) (hq : 0 < q) (hqz : q < z) (hz : z < 1)
    (ed : ∀ t, (F.a 0).density (t + P) = q * (F.a 0).density t)
    (ef : ∀ t, F.f (t + P) = z * F.f t) :
    (F.a 0).Tidal P F.u := by
  have concave t (h : 0 < -((F.a 0).density t * deriv F.B t)) : 0 < F.f t := by
    refine pos t fun e => ?_
    have k := h.trans_le (good t).tide_ge
    rw [tide, e, riemannApply_linear1.map_zero, mul_zero] at k
    exact lt_irrefl _ k
  obtain ⟨c, hc, s, h⟩ := contraction hp hq hqz hz ed ef
    (fun t => inv_pos.mpr (good t).pos) (start.imp pos)
    (fun t => (good t).deriv_f (perp t))
    (fun t => (good t).deriv_B.differentiableAt) concave
  exact ⟨c, hc, s, fun n => ⟨_, perp _, (h n).1, (h n).2.trans_le (good _).tide_ge⟩⟩

end Fan

/-! ## Rays from bicharacteristics -/

def launch (u : Ground (Ten ℝ)) (e : Phase) : Ray where
  x t := (ray (physical u) 0 e t).1
  v t := beam (physical u) t (ray (physical u) 0 e t)

variable {u : Ground (Ten ℝ)} {e w : Phase} {t : ℝ}

lemma momentum (h : Lives (physical u) 0 e t) :
    (launch u e).p u t = (ray (physical u) 0 e t).2 :=
  mom_light h.finish.1.sliced _

lemma good [CurvatureAPI] (h : Lives (physical u) 0 e t) :
    (launch u e).Good u t := by
  have pos : 0 < (launch u e).v t 0 := beam_pos h.finish
  have tan : (launch u e).density t • (launch u e).v t =
      tang (physical u ((launch u e).event t)) (ray (physical u) 0 e t).2 := by
    rw [Ray.density, inv_smul_eq_iff₀ pos.ne']
    exact light_eq h.finish.1.sliced h.finish.2
  exact
    { positive := pos
      null := beam_null h.finish
      moving := by rw [tan]; exact h.base_deriv
      parallel := by rw [tan]; exact h.parallel
      nonzero := by rw [momentum h]; exact h.finish.2 }

def fan (u : Ground (Ten ℝ)) (e w : Phase) : Fan :=
  ⟨u, fun s => launch u (e + s • w)⟩

lemma center : (fan u e w).a 0 = launch u e := by
  simp [fan]

structure SmoothRay (u : Ground (Ten ℝ)) (e : Phase) : Prop where
  lives (t : ℝ) : Lives (physical u) 0 e t
  cd (t : ℝ) : ContDiffAt ℝ (2 + 1) (physical u) ((launch u e).event t)

namespace SmoothRay

variable [CurvatureAPI] (h : SmoothRay u e)

include h

lemma valid (w : Phase) (t : ℝ) : (fan u e w).Valid ![t, 0] := by
  have l : ∀ t, Lives (physical u) 0 (e + (0 : ℝ) • w) t := by simpa using h.lives
  have c := (l t).cd (k := 2) (by decide) (by decide)
    (fun s _ => by rw [zero_smul, add_zero]; exact h.cd s)
  have i : ContDiffAt ℝ 2
      (fun z : V 2 => ((0 : ℝ), e + z 1 • w, z 0)) ![t, 0] := by fun_prop
  have r := Function.swap (ContDiffAt.comp _) i c
  have x : ContDiffAt ℝ 2 (fan u e w).γ ![t, 0] :=
    (show ContDiffAt ℝ 2 (fun z : V 2 => z 0) _ by fun_prop).tx r.fst
  obtain ⟨reg, ne⟩ := (l t).finish
  exact
    { reg := reg
      good := (i.continuousAt.eventually (l t).eventually).mono fun _ lp => good lp
      cd := x
      cd_v := Function.swap (ContDiffAt.comp _)
        ((Function.swap (ContDiffAt.comp _) x reg.cd).prodMk r.snd) (cd_light reg.sliced ne) }

lemma X_eq (w : Phase) (t : ℝ) :
    (fan u e w).X ![t, 0] = tx 0 (footD (physical u) 0 e t w) := by
  have d := phaseD_deriv (h.lives t).cd1
  have i : HasDerivAt (fun s : ℝ => e + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add e
  have k := d.comp_hasDerivAt_of_eq 0 i (by simp)
  exact (line_right (h.valid w t).diff).unique ((hasDerivAt_const _ t).tx k.fst)

lemma perp (hw : taut e w = 0) (t : ℝ) :
    (fan u e w).inner ![t, 0] ((fan u e w).v ![t, 0]) ((fan u e w).X ![t, 0]) = 0 := by
  rw [h.X_eq]
  change bil (physical u (((fan u e w).a 0).event t)) (((fan u e w).a 0).v t) _ = _
  have m : Sliced (physical u ((launch u e).event t)) := (h.lives t).finish.1.sliced
  rw [center, bil_eq_dot m.isSymm, dot_tx, mul_zero, zero_add]
  have k := (h.lives t).footD_dot w
  rwa [hw, ← momentum (h.lives t), Ray.p, sp_neg, neg_dotProduct, neg_eq_zero] at k

lemma tidal [SecondAPI] {P κ b : ℝ} (hp : 0 < P)
    (metric : ∀ t, physical u ((launch u e).event (t + P)) =
      exp (-2 * P) • physical u ((launch u e).event t))
    (density : ∀ t, (launch u e).density (t + P) =
      exp (-(2 - κ) * P) * (launch u e).density t)
    (hw : taut e w = 0)
    (nz : ∀ c : ℝ, w ≠ c • radial e)
    (fast : κ / 2 < b) (hb : b < 1)
    (foot : ∀ t, footD (physical u) 0 e (t + P) w =
      exp (P * b) • footD (physical u) 0 e t w) :
    (launch u e).Tidal P u := by
  have z : exp (-(2 - κ) * P) < exp ((2 * b - 2) * P) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith only [fast]) hp)
  have shrink : exp ((2 * b - 2) * P) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith only [hb]) hp)
  rw [← center (w := w)]
  refine Fan.tidal (h.valid w) (h.perp hw) ?_ ?_ hp (exp_pos _) z shrink ?_ ?_
  · intro t hn
    refine (h.valid w t).reg.sliced.bil_pos ?_ hn
    rw [h.X_eq, tx_zero]
  · obtain ⟨t, ht⟩ := ((h.lives 0).eventually_nonvertical nz).exists
    refine ⟨t, ?_⟩
    rw [h.X_eq]
    exact fun e => ht (by simpa using congrArg sp e)
  · rw [center]
    exact density
  · intro t
    have eX : (fan u e w).X ![t + P, 0] = exp (P * b) • (fan u e w).X ![t, 0] := by
      rw [h.X_eq, h.X_eq, foot, ← tx_smul, mul_zero]
    have eq (s : ℝ) : (fan u e w).γ ![s, 0] = (launch u e).event s :=
      congrArg (fun a : Ray => a.event s) (center (w := w))
    simp only [Fan.f, Fan.inner, eX, eq, show (fan u e w).g = physical u by rfl]
    rw [metric, smul_bil, bil_smul_left, bil_smul_right, ← mul_assoc,
      ← mul_assoc, ← exp_add, ← exp_add,
      show -2 * P + P * b + P * b = (2 * b - 2) * P by ring]

end SmoothRay

/-! ## Echoes and the fast pencil

Transfer Lives, ray and phase variation from rescaled metric to physical
by conformal invariance. From the slow angular exponent bᵢ, red phase
theory gives a fast partner with exponent κ − bᵢ. Its eigenvector is
the pencil parameter direction w used above. The linear variation's
footpoint (footD) scales hence the squared length f scales by
exp((2(κ − bᵢ) − 2)P), in the range of our contraction test.
-/

variable {P : ℝ}

lemma scale (per : Function.Periodic (Ha.met u) (tx P 0)) (z : V 4) :
    physical u (z + tx P 0) = exp (-2 * P) • physical u z := by
  rw [physical, physical, per, smul_smul, ← exp_add, Pi.add_apply]
  simp only [tx_zero]
  rw [mul_add, add_comm]

lemma finite {f : ℝ → ℝ} {a : ℝ} (ha : a < 0) (hp : 0 < P) (hf : Continuous f)
    (eq : ∀ t, f (t + P) = exp (a * P) * f t) :
    IntegrableOn f (Ici 0) := by
  let g t := f t / exp (a * t)
  have p : Function.Periodic g P := by
    intro t
    unfold g
    rw [eq, mul_add, exp_add, mul_comm _ (exp (a * P)), mul_div_mul_left _ _ (exp_pos _).ne']
  have c : Continuous g :=
    hf.div (continuous_const.mul continuous_id').rexp (fun _ => (exp_pos _).ne')
  obtain ⟨C, b⟩ := (p.compact_of_continuous hp.ne' c).exists_bound_of_continuousOn
    (f := id) continuousOn_id
  refine IntegrableOn.mono_set ?_ (Ici_subset_Ioi.mpr (show (-1 : ℝ) < 0 by simp))
  apply ((integrableOn_exp_mul_Ioi ha (-1)).const_mul C).mono' hf.aestronglyMeasurable
  filter_upwards with t
  have h : ‖f t / exp (a * t)‖ ≤ C := b _ ⟨t, rfl⟩
  rwa [norm_div, Real.norm_of_nonneg (exp_pos _).le, div_le_iff₀ (exp_pos _)] at h

lemma translated {a : Ray} (p : Function.Periodic a.x P) (t : ℝ) :
    a.event (t + P) = a.event t + tx P 0 := by
  unfold Ray.event
  rw [p, ← tx_add, add_zero]

lemma launch_density (u : Ground (Ten ℝ)) (e : Phase) (t : ℝ) :
    (launch u e).density t =
      (-aff (physical u ((launch u e).event t)) (ray (physical u) 0 e t).2)⁻¹ :=
  congrArg Inv.inv (light_time _ _)

lemma cd {z : V 4} {k : WithTop ℕ∞} (h : ContDiffAt ℝ k (Ha.met u) z) :
    ContDiffAt ℝ k (physical u) z := by
  have c : ContDiffAt ℝ k (fun z : V 4 => exp (-2 * z 0)) z := by fun_prop
  exact c.smul h

lemma regular {z : V 4} (h : Regular (Ha.met u) z) :
    Regular (physical u) z := by
  refine ⟨cd h.cd, ?_⟩
  filter_upwards [h.sliced_near] with y hy using hy.smul (exp_pos _)

lemma conformal (h : ∀ t, Lives (Ha.met u) 0 e t) (t : ℝ) :
    Lives (physical u) 0 e t ∧
    ray (physical u) 0 e t = ray (Ha.met u) 0 e t ∧
    phaseD (ray (physical u)) 0 e t = phaseD (ray (Ha.met u)) 0 e t := by
  let U := {z | Regular (Ha.met u) z}
  have o : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hz => Regular.eventually hz
  have a : Through (Ha.met u) U 0 e t := ⟨h t, fun s _ => (h s).finish.1⟩
  have b := a.conformal_on o.uniqueDiffOn (fun _ hz => regular hz)
    (fun z _ => ⟨exp (-2 * z 0), exp_pos _, rfl⟩)
  exact ⟨b.1.lives, b.2⟩

variable [Frame.ReadingAPI] [CurvatureAPI] [SecondAPI]
  {n : ℕ} {r : Frame.Rates}

lemma signature (h : Frame.Red n P (Ha.met u) e r)
    (reg : Frame.RayReg P (Ha.met u) e (n + 2 : ℕ))
    (hk : r.κ < 1) (hi : ∀ t, rad ((launch u e).x t) < 0.130) :
    (launch u e).Signature P r.κ u := by
  have lives := h.facts.lives
  have cf := conformal lives
  have smooth : SmoothRay u e := by
    refine ⟨fun t => (cf t).1, fun t => cd ?_⟩
    change ContDiffAt _ _ _ (tx t (ray (physical u) 0 e t).1)
    rw [(cf t).2.1]
    apply (h.facts.reg reg t).of_le
    have := h.valid.large
    exact_mod_cast (show 2 + 1 ≤ n + 2 by omega)
  have echo (t) : ray (physical u) 0 e (t + P) =
      rescale (exp (-r.κ * P)) (ray (physical u) 0 e t) := by
    rw [(cf _).2.1, (cf _).2.1, h.facts.echo, show -P * r.κ = -r.κ * P by ring]
  have p : Function.Periodic (launch u e).x P :=
    fun t => (congrArg Prod.fst (echo t)).trans rfl
  have metric (t) : physical u ((launch u e).event (t + P)) =
      exp (-2 * P) • physical u ((launch u e).event t) := by
    rw [translated p, scale h.periodic]
  have d (t) : (launch u e).density (t + P) =
      exp (-(2 - r.κ) * P) * (launch u e).density t := by
    rw [launch_density, launch_density, metric, echo, rescale_snd,
        aff_scale (exp_pos _), aff_smul _ _ (exp_pos _).le,
        ← mul_assoc, ← exp_neg, ← exp_add, ← mul_neg, mul_inv, ← exp_neg,
        show -(-(-2 * P) + -r.κ * P) = -(2 - r.κ) * P by ring]
  have g t := good (smooth.lives t)
  refine ⟨g, hi, p, ?_, d, finite (by linarith only [hk]) h.pos ?_ d, ?_⟩
  · intro t
    rw [momentum (smooth.lives _), momentum (smooth.lives _), echo, rescale_snd]
  · have v : Continuous (launch u e).v :=
      continuous_iff_continuousAt.mpr fun t => (g t).parallel.continuousAt
    exact ((continuous_apply _).comp v).inv₀ (fun t => (g t).positive.ne')
  -- Choose a contact eigenvector in a fast mode.
  obtain ⟨w, ne, eigen, taut, -⟩ := h.facts.contact_eigen 0 (Or.inr rfl)
  have fast : r.κ / 2 < r.κ - r.b 0 := by linarith only [h.valid.half 0]
  refine smooth.tidal h.pos metric d taut ?_ fast
    ((sub_lt_self _ (h.valid.b_pos _)).trans hk) ?_
  · rintro c rfl
    rw [map_smul, (lives P).p_phaseD_radial, smul_zero] at eigen
    exact ne ((smul_eq_zero.mp eigen.symm).resolve_left (exp_pos _).ne')
  · intro t
    rw [footD_apply, footD_apply, (cf _).2.2, (cf _).2.2,
      ← (lives _).p_phaseD_fst, ← (lives _).p_phaseD_fst, h.echo_eigen eigen]
    rfl

public lemma Program.Data.marked {θ : Turf} {p : Program θ}
    (d : p.Data) : p.Marked := by
  have cf := conformal d.red.facts.lives
  have x (t) : (launch p.base.u (Frame.seam p.frame)).x t = (p.frame t).X 0 := by
    have z := congrArg Prod.fst (d.aligned.facts.ray_eq t)
    exact (congrArg Prod.fst (cf t).2.1).trans z.symm
  refine ⟨_, x, ?_, signature d.red d.aligned.facts.rayReg d.range.2 ?_⟩
  · rw [momentum (cf 0).1]
    change normed (ray _ _ _ _) = _
    rw [ray_self, Frame.seam, normed_normed]
  · intro t
    rw [x]
    exact (d.footprint t 0 (by simpa using (d.view t).pos.le)).1.trans (by norm_num)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior
