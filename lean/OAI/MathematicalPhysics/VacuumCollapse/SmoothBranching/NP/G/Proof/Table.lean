module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Sphere

/-!
# Connection table and tangential curvature

Intrinsic formulas on the cone (cf. CLK §NP). We first extract a normalized
frame from a marking. Parallelism of the scale tractor identifies it as
the generator tractor. Torsion and the algebraic form of curvature then pin
down, in terms of the shear, the *whole* tangential connection table. Also
compute curvature in tangential slots directly from that table.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open scoped TangentTactic TensorLinear

open Set Filter News Cartan Dir
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {p : V 4} {σ : News} {T : SkyFrame} {A : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ}

variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {I : V 4 → V 6}

/-! ## Normalization -/

def middleY (T : SkyFrame) (p : V 4) (t : V 6) :=
  t - pair t (T.N p) • T.L p - pair t (T.L p) • T.N p -
    ∑ i, pair t (T.E i p) • T.E i p

def makeY (T : SkyFrame) (p : V 4) (t : V 6) :=
  let u := middleY T p t
  u - (pair u u / 2) • T.ξ p

lemma mk_basis (hp : p ∈ cyl) (t : V 6) (ht : pair (T.ξ p) t = 1)
    (ξξ : pair (T.ξ p) (T.ξ p) = 0)
    (ξL : pair (T.ξ p) (T.L p) = 0)
    (ξN : pair (T.ξ p) (T.N p) = 0)
    (ξE : ∀ j, pair (T.ξ p) (T.E j p) = 0)
    (LL : pair (T.L p) (T.L p) = 0)
    (LN : pair (T.L p) (T.N p) = 1)
    (LE : ∀ i, pair (T.L p) (T.E i p) = 0)
    (NN : pair (T.N p) (T.N p) = 0)
    (NE : ∀ i, pair (T.N p) (T.E i p) = 0)
    (EE : ∀ i j, pair (T.E i p) (T.E j p) = q p i j)
    (tan : ∑ i, sp p i • T.E i p = 0)
    (hy : T.Y p = makeY T p t) : BasisAt T p := by
  have u : pair (T.ξ p) (middleY T p t) = 1 := by
    tensor_linear unfolding [pair, bil, middleY] [ξL, ξN, ξE, ht]
  refine ⟨hp, ξξ, ?_, ξL, ξN, ξE, ?_, ?_, ?_, ?_, LL, LN, LE, NN, NE, EE, tan⟩
  · tensor_linear unfolding [pair, bil, makeY] [hy, ξξ, u]
  · tensor_linear unfolding [pair, bil, makeY] [hy, ξξ, u, transpose_tau]
  all_goals
    tensor_linear unfolding [pair, bil, q, makeY]
      [hy, ξL, ξN, ξE, show middleY T p t = _ from middleY.eq_def ..,
       LL, LN, LE, NN, NE, EE, tan, transpose_tau]

lemma round_basis (h : Around p (MarkAt A g Ω I z w v))
    (ha : AdaptedAt T (e (A (z p))) z w v p)
    (hy : T.Y p = makeY T p ((w p)⁻¹ • Y₀)) : BasisAt T p := by
  have r := h.here.round
  have gmet := h.here.representative.metric_eq
  have ho := h.here.regular.good.frame.orth
  have null (s : Dir) : w p * bil (g (z p)) (pd 0 z p) (tang s z p) = 0 := by
    rw [← r.gradient]
    have dz := h.here.cdZ.differentiableAt (by decide)
    have e := tang_congr (f := fun y => Ω (z y)) (g := fun _ => 0) h.hp
      (h.ev.mono fun _ h => h.zero) (h.here.diffΩ.comp _ dz) (differentiableAt_const _) s
    rw [tang, fderiv_fun_comp p h.here.diffΩ dz, tang, fderiv_const_apply] at e
    exact e
  have lift (u u' : V 4) (s t : ℝ) :
      pair (w p • evalOne (e (A (z p))) u + s • X) (w p • evalOne (e (A (z p))) u' + t • X) =
        w p ^ 2 * bil (g (z p)) u u' := by
    rw [gmet]
    tensor_linear unfolding [pair, bil, metric, gram, evalOne] [ho, pair_X, transpose_tau]
  obtain ⟨_, hN⟩ := ha.N
  refine mk_basis h.hp _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hy
  · rw [ha.ξ, pair_smul_left, pair_smul_right, pair_X_left, Y₀_zero, mul_one, mul_inv_cancel₀ ha.positive.ne']
  · tensor_linear unfolding [pair, bil] [ha.ξ, pair_X]
  · tensor_linear unfolding [pair, bil, evalOne] [ha.ξ, ha.L, ho, pair_X]
  · tensor_linear unfolding [pair, bil, evalOne] [ha.ξ, hN, ho, pair_X]
  · tensor_linear unfolding [pair, bil, evalOne] [ha.ξ, ha.E, ho, pair_X]
  · rw [ha.L, lift, sq, mul_assoc]
    exact mul_eq_zero_of_right _ (null time)
  · rw [Cartan.pair_comm, hN, ha.L, lift, r.transverse]
  · intro i
    rw [ha.L, ha.E, lift, sq, mul_assoc]
    exact mul_eq_zero_of_right _ (null (ang i))
  · rw [hN, lift, r.null, mul_zero]
  · intro; rw [hN, ha.E, lift, r.normal, mul_zero]
  · intro i j; rw [ha.E, ha.E, lift, r.cut]
  · tensor_linear unfolding [evalOne] [ha.E, da_tangent z h.hp, da_tangent w h.hp]

def iniN (A : Conn) (z : V 4 → V 4) (w : V 4 → ℝ) (v : V 4 → V 4) (p : V 4) :=
  w p • evalOne (e (A (z p))) (v p)

def makeN (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (w : V 4 → ℝ) (v : V 4 → V 4)
    (p : V 4) :=
  let n := iniN A z w v p
  n + ((∑ i, pair n (cov A z (ang i) (T.E i) p)) / 2) • T.ξ p

lemma canonical_adapt (hw : 0 < w p) :
    AdaptedAt (canonical A z w v) (e (A (z p))) z w v p := by
  refine ⟨hw, rfl, rfl, fun _ => rfl, ?_⟩
  change ∃ _, makeN (canonical A z w v) A z w v p = _
  unfold makeN
  dsimp only
  rw [show (canonical A z w v).ξ p = w p • X from rfl, smul_smul]
  exact ⟨_, rfl⟩

lemma canonical_smooth (h : MarkAt A g Ω I z w v p) :
    SmoothAt (canonical A z w v) p := by
  let t := canonical A z w v
  have hz := h.cdZ
  have hw := h.round.cdW
  have hv := h.round.cdV
  have ha := h.regular.cd
  have hf : ContDiffAt ℝ ∞ (fun y => e (A (z y))) p := cd_e (ha.comp p hz)
  have hξ : ContDiffAt ℝ ∞ t.ξ p := hw.smul contDiffAt_const
  have hL : ContDiffAt ℝ ∞ t.L p := by
    dsimp only [t, canonical]
    cov_cd
  have hE (i) : ContDiffAt ℝ ∞ (t.E i) p := by
    dsimp only [t, canonical]
    cov_cd
  have hN : ContDiffAt ℝ ∞ t.N p := by
    change ContDiffAt ℝ ∞ (makeN t A z w v) p
    unfold makeN iniN
    cov_cd
  have hi : ContDiffAt ℝ ∞ (fun y => (w y)⁻¹) p := hw.inv h.round.positive.ne'
  have hm : ContDiffAt ℝ ∞ (fun y => middleY t y ((w y)⁻¹ • Y₀)) p := by
    unfold middleY
    cov_cd
  refine ⟨hξ, hL, hE, ?_, hN⟩
  change ContDiffAt ℝ ∞ (fun y => makeY t y ((w y)⁻¹ • Y₀)) p
  unfold makeY
  cov_cd

/-! ## Parallel scale, torsion, and metric compatibility -/

/-- Collect data to derive the table. `J` is the pulled-back scale tractor. -/
structure Start (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (J : V 4 → V 6)
    (p : V 4) : Prop where
  b : BasisAt T p
  sm : SmoothAt T p
  a : ContDiffAt ℝ ∞ A (z p)
  zcd : ContDiffAt ℝ ∞ z p
  j : ContDiffAt ℝ ∞ J p
  g : Good (A (z p))
  lξ : cov A z time T.ξ p = T.L p
  eξ : ∀ i, cov A z (ang i) T.ξ p = T.E i p
  par : ∀ s, cov A z s J p = 0
  line : T.L p = J p + (-pair (T.Y p) (J p)) • T.ξ p
  tor : ∀ s t, curv A z p s t *ᵥ T.ξ p = 0
  fixN : ∃ n, T.N p = n + ((∑ i, pair n (cov A z (ang i) (T.E i) p)) / 2) • T.ξ p

lemma start_line (h : MarkAt A g Ω I z w v p) (b : BasisAt T p)
    (ha : AdaptedAt T (e (A (z p))) z w v p) :
    T.L p = I (z p) + (-pair (T.Y p) (I (z p))) • T.ξ p := by
  have he (u : V 4) (s : ℝ) :
      pair (I (z p)) (w p • evalOne (e (A (z p))) u + s • X) =
      pair (T.L p) (w p • evalOne (e (A (z p))) u + s • X) := by
    rw [pair_add_right, pair_smul_right, pair_smul_right, h.orth, ← h.representative.scale_deriv,
      h.round.gradient, h.representative.metric_eq, ha.L]
    tensor_linear unfolding [pair, bil, evalOne, metric, gram]
      [h.regular.good.frame.orth, pair_X, transpose_tau]
  have eξ : pair (I (z p)) (T.ξ p) = 0 := by rw [ha.ξ, pair_smul_right, h.orth, mul_zero]
  have eL : pair (I (z p)) (T.L p) = 0 := by rw [ha.L, he, ← ha.L, b.LL]
  have eE (i) : pair (I (z p)) (T.E i p) = 0 := by rw [ha.E, he, ← ha.E, b.LE]
  have eN : pair (I (z p)) (T.N p) = 1 := by
    obtain ⟨_, hr⟩ := ha.N
    rw [hr, he, ← hr, b.LN]
  apply basis_ext b <;> frame_linear b [eξ, eL, eE, eN]

lemma canonical_start (h : Around p (MarkAt A g Ω I z w v)) :
    Start (canonical A z w v) A z (fun y => I (z y)) p := by
  let t := canonical A z w v
  have h₀ := h.here
  have ha : AdaptedAt t (e (A (z p))) z w v p := canonical_adapt h₀.round.positive
  have b := round_basis h ha rfl
  have formula (s : Dir) :
      cov A z s t.ξ p =
      w p • evalOne (e (A (z p))) (tang s z p) + tang s w p • X := by
    rw [show t.ξ = fun y => w y • X from rfl,
      cov_smul (h₀.round.cdW.differentiableAt (by decide)) (differentiableAt_const _)]
    simp [cov, tang]
    tensor_linear unfolding [pot, e, evalOne, tang]
  refine ⟨b, canonical_smooth h₀, h₀.regular.cd, h₀.cdZ, h₀.cdI.comp p h₀.cdZ, h₀.regular.good,
    formula time, fun i => formula (ang i), ?_, start_line h₀ b ha, ?_, ⟨iniN A z w v p, rfl⟩⟩
  · intro s
    rw [cov_pull (h₀.cdI.differentiableAt (by decide)) (h₀.cdZ.differentiableAt (by decide)), h₀.parallel]
    tensor_linear unfolding [evalOne]
  · intro s t'
    rw [ha.ξ]
    tensor_linear unfolding [curv, evalTwo, K] [h₀.k]

lemma cov_const (h : Around p (fun y => Good (A (z y)))) {f g : V 4 → V 6}
    {c : ℝ} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (he : ∀ᶠ y in 𝓝[cyl] p, pair (f y) (g y) = c) (s : Dir) :
    pair (cov A z s f p) (g p) + pair (f p) (cov A z s g p) = 0 := by
  rw [cov_pair h.here (by cov_cd) (by cov_cd),
      tang_congr h.hp he (by cov_cd) (differentiableAt_const c)]
  simp [tang]

lemma cov_add {f g : V 4 → V 6} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (s : Dir) :
    cov A z s (fun y => f y + g y) p = cov A z s f p + cov A z s g p := by
  unfold cov tang
  rw [fderiv_fun_add hf hg, add_apply, Matrix.mulVec_add]
  exact add_add_add_comm ..

abbrev Base (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (J : V 4 → V 6) (p : V 4) :=
  Around p (Start T A z J)

variable {J : V 4 → V 6}

namespace Base

variable (h : Base T A z J p)
include h

lemma good : Around p (fun y => Good (A (z y))) := h.imp fun _ h => h.here.g

lemma EE (s : Dir) (i j : Fin 3) :
    pair (cov A z s (T.E i) p) (T.E j p) + pair (T.E i p) (cov A z s (T.E j) p) =
    tang s q p i j := by
  have e := h.here.sm.cdE
  rw [cov_pair h.here.g (by cov_cd) (by cov_cd)]
  rw [tang_congr h.hp (g := fun y => q y i j) (h.ev.mono fun _ h => h.b.EE i j) (by cov_cd) (by cov_cd)]
  tangent_deriv (along := tang) (disch := cov_cd)
  rfl

lemma twiceL (s : Dir) :
    cov A z s (cov A z time T.ξ) p = cov A z s T.L p := by
  have := h.here.a
  have := h.here.zcd
  cases h.here.sm
  exact cov_congr h.hp (h.ev.mono fun _ h => h.lξ) (by cov_cd) (by cov_cd) s

lemma twiceE (s : Dir) (i : Fin 3) :
    cov A z s (cov A z (ang i) T.ξ) p = cov A z s (T.E i) p := by
  have := h.here.a
  have := h.here.zcd
  cases h.here.sm
  exact cov_congr h.hp (h.ev.mono fun _ h => h.eξ i) (by cov_cd) (by cov_cd) s

lemma commL (i : Fin 3) :
    cov A z time (T.E i) p = cov A z (ang i) T.L p := by
  have e := cov_comm h.here.a h.here.zcd h.here.sm.cdξ time (ang i)
  simpa [h.twiceE, h.twiceL, h.here.tor, br, sub_eq_zero] using e

lemma commE (i j : Fin 3) :
    cov A z (ang i) (T.E j) p - cov A z (ang j) (T.E i) p =
      sp p i • T.E j p - sp p j • T.E i p := by
  simpa [h.twiceE, h.here.tor, h.here.eξ, br] using
    cov_comm h.here.a h.here.zcd h.here.sm.cdξ (ang i) (ang j)

lemma identify : T.L p = J p := by
  let c := fun y => -pair (T.Y y) (J y)
  have he : T.L =ᶠ[𝓝[cyl] p] fun y => J y + c y • T.ξ y := h.ev.mono fun _ h => h.line
  have cj := h.here.j
  cases h.here.sm
  have cc : ContDiffAt ℝ ∞ c p := by unfold c; cov_cd
  have e (i) : cov A z time (T.E i) p = tang (ang i) c p • T.ξ p + c p • T.E i p := by
    rw [h.commL, cov_congr h.hp he (by cov_cd) (by cov_cd), cov_add (by cov_cd) (by cov_cd),
      h.here.par, zero_add, cov_smul (by cov_cd) (by cov_cd), h.here.eξ]
  have pairings (i j : Fin 3) : q p i j • c p = q p i j • (0 : ℝ) := by
    have d := h.EE time i j
    rw [tang_time, pd0_q, e, e] at d
    rw [← h.here.b.EE]
    frame_linear h.here.b [d => [1], q_symm p]
  simpa only [q_cancel h.hp pairings, zero_smul, add_zero] using he.self_of_nhdsWithin h.hp

lemma dL (s : Dir) : cov A z s T.L p = 0 := by
  cases h.here.sm
  have := h.here.j
  rw [← h.here.par s]
  exact cov_congr h.hp (h.near.mono fun _ h => identify h) (by cov_cd) (by cov_cd) s

lemma lE (i : Fin 3) : cov A z time (T.E i) p = 0 := by rw [h.commL, h.dL]

lemma screen (i j k : Fin 3) :
    pair (cov A z (ang i) (T.E j) p) (T.E k p) = -sp p j * q p i k := by
  have d (a b c) := h.EE (ang a) b c
  simp_rw [tang_ang, da_q] at d
  frame_linear h.here.b [d, h.commE, q_symm p]

lemma ξE (s : Dir) (i : Fin 3) :
    pair (cov A z s T.ξ p) (T.E i p) + pair (T.ξ p) (cov A z s (T.E i) p) = 0 :=
  cov_const h.good h.here.sm.cdξ (h.here.sm.cdE i) (h.ev.mono fun _ h => h.b.ξE i) s

lemma LE (s : Dir) (i : Fin 3) :
    pair (cov A z s T.L p) (T.E i p) + pair (T.L p) (cov A z s (T.E i) p) = 0 :=
  cov_const h.good h.here.sm.cdL (h.here.sm.cdE i) (h.ev.mono fun _ h => h.b.LE i) s

lemma YE (s : Dir) (i : Fin 3) :
    pair (cov A z s T.Y p) (T.E i p) + pair (T.Y p) (cov A z s (T.E i) p) = 0 :=
  cov_const h.good h.here.sm.cdY (h.here.sm.cdE i) (h.ev.mono fun _ h => h.b.YE i) s

lemma NE (s : Dir) (i : Fin 3) :
    pair (cov A z s T.N p) (T.E i p) + pair (T.N p) (cov A z s (T.E i) p) = 0 :=
  cov_const h.good h.here.sm.cdN (h.here.sm.cdE i) (h.ev.mono fun _ h => h.b.NE i) s

lemma ξY (s : Dir) :
    pair (cov A z s T.ξ p) (T.Y p) + pair (T.ξ p) (cov A z s T.Y p) = 0 :=
  cov_const h.good h.here.sm.cdξ h.here.sm.cdY (h.ev.mono fun _ h => h.b.ξY) s

lemma ξN (s : Dir) :
    pair (cov A z s T.ξ p) (T.N p) + pair (T.ξ p) (cov A z s T.N p) = 0 :=
  cov_const h.good h.here.sm.cdξ h.here.sm.cdN (h.ev.mono fun _ h => h.b.ξN) s

lemma YL (s : Dir) :
    pair (cov A z s T.Y p) (T.L p) + pair (T.Y p) (cov A z s T.L p) = 0 :=
  cov_const h.good h.here.sm.cdY h.here.sm.cdL (h.ev.mono fun _ h => h.b.YL) s

lemma LN (s : Dir) :
    pair (cov A z s T.L p) (T.N p) + pair (T.L p) (cov A z s T.N p) = 0 :=
  cov_const h.good h.here.sm.cdL h.here.sm.cdN (h.ev.mono fun _ h => h.b.LN) s

lemma YY (s : Dir) :
    pair (cov A z s T.Y p) (T.Y p) + pair (T.Y p) (cov A z s T.Y p) = 0 :=
  cov_const h.good h.here.sm.cdY h.here.sm.cdY (h.ev.mono fun _ h => h.b.YY) s

lemma NN (s : Dir) :
    pair (cov A z s T.N p) (T.N p) + pair (T.N p) (cov A z s T.N p) = 0 :=
  cov_const h.good h.here.sm.cdN h.here.sm.cdN (h.ev.mono fun _ h => h.b.NN) s

lemma YN (s : Dir) :
    pair (cov A z s T.Y p) (T.N p) + pair (T.Y p) (cov A z s T.N p) = 0 :=
  cov_const h.good h.here.sm.cdY h.here.sm.cdN (h.ev.mono fun _ h => h.b.YN) s

lemma ξshape (i j : Fin 3) :
    pair (T.ξ p) (cov A z (ang i) (T.E j) p) = -q p i j := by
  frame_linear h.here.b [h.ξE (ang i) j => [1], h.here.eξ]

end Base

lemma frameShear_def (T : SkyFrame) (A : Conn) (z : V 4 → V 4) :
    frameShear T A z = fun p => Matrix.of fun i j =>
      -pair (T.N p) (cov A z (ang i) (T.E j) p) := rfl

lemma cov_tangent (hp : p ∈ cyl) (f : V 4 → V 6) :
    ∑ i, sp p i • cov A z (ang i) f p = 0 := by
  unfold cov pot
  simp_rw [tang_ang]
  tensor_linear unfolding [evalOne] [da_tangent z hp, da_tangent f hp]

lemma Base.angular (h : Base T A z J p) : AngularAt (frameShear T A z) p := by
  have sy : (frameShear T A z p)ᵀ = frameShear T A z p := by
    rw [frameShear_def]
    frame_linear h.here.b [h.commE]
  refine ⟨?_,sy,?_,?_⟩
  · rw [frameShear_def]
    cases h.here.sm
    have := h.here.a
    have := h.here.zcd
    cov_cd
  · rw [← sy, frameShear_def]
    tensor_linear unfolding [pair, bil]
      [fun i => cov_tangent (A := A) (z := z) h.hp (T.E i)]
  · change ∑ i, frameShear T A z p i i = 0
    obtain ⟨n, he⟩ := h.here.fixN
    rw [frameShear_def]
    tensor_linear unfolding [pair, bil] [he, h.ξshape, q_trace h.hp]

/-- Table with some coefficients as yet undetermined. -/
structure OpenTable (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (σ P : News)
    (t : V 4 → V 3) (u : V 4 → ℝ) (p : V 4) : Prop where
  b : BasisAt T p
  sm : SmoothAt T p
  a : ContDiffAt ℝ ∞ A (z p)
  zcd : ContDiffAt ℝ ∞ z p
  angσ : AngularAt σ p
  cdP : ContDiffAt ℝ ∞ P p
  lξ : cov A z time T.ξ p = T.L p
  lL : cov A z time T.L p = 0
  lE : ∀ i, cov A z time (T.E i) p = 0
  lY : cov A z time T.Y p = u p • T.L p
  lN : cov A z time T.N p = -(T.Y p) - u p • T.ξ p
  eξ : ∀ i, cov A z (ang i) T.ξ p = T.E i p
  eL : ∀ i, cov A z (ang i) T.L p = 0
  eE : ∀ i j, cov A z (ang i) (T.E j) p =
    -(sp p j • T.E i p) - σ p i j • T.L p - q p i j • T.Y p -
    P p i j • T.ξ p
  eY : ∀ i, cov A z (ang i) T.Y p =
    (∑ j, P p i j • T.E j p) + t p i • T.L p
  eN : ∀ i, cov A z (ang i) T.N p =
    (∑ j, σ p i j • T.E j p) - t p i • T.ξ p

def tempP (T : SkyFrame) (A : Conn) (z : V 4 → V 4) : News :=
  fun p => Matrix.of fun i j => -pair (T.Y p) (cov A z (ang i) (T.E j) p)

def twist (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (p : V 4) (s : Dir) :=
  pair (cov A z s T.Y p) (T.N p)

lemma Base.toOpen (h : Base T A z J p) :
    OpenTable T A z (frameShear T A z) (tempP T A z)
      (fun y i => twist T A z y (ang i)) (fun y => twist T A z y time) p := by
  refine ⟨h.here.b, h.here.sm, h.here.a, h.here.zcd, h.angular, ?_, h.here.lξ,
    h.dL time, h.lE, ?_, ?_, h.here.eξ, fun _ => h.dL _, ?_, ?_, ?_⟩
  · have := h.here.a
    have := h.here.zcd
    cases h.here.sm
    unfold tempP
    cov_cd
  · refine (basis_expand h.here.b _).symm.trans ?_
    frame_linear h.here.b unfolding [twist] [h.ξY time => [1], h.here.lξ, h.YL time,
      h.dL time, h.YE time, h.lE, h.YY time]
  · refine (basis_expand h.here.b _).symm.trans ?_
    frame_linear h.here.b unfolding [twist] [h.ξN time => [1], h.here.lξ,
      h.LN time => [1], h.dL time, h.NE time, h.lE, h.NN time, h.YN time => [1]]
  · intro i j
    refine (basis_expand h.here.b _).symm.trans ?_
    rw [frameShear_def]
    frame_linear h.here.b unfolding [tempP] [h.screen, h.ξshape, h.LE (ang i) => [1], h.dL (ang i)]
  · intro i
    refine (basis_expand h.here.b _).symm.trans ?_
    frame_linear h.here.b unfolding [tempP, twist] [h.ξY (ang i) => [1], h.here.eξ,
      h.YL (ang i), h.dL (ang i), h.YE (ang i), h.YY (ang i)]
  · intro i
    refine (basis_expand h.here.b _).symm.trans ?_
    rw [frameShear_def]
    frame_linear h.here.b unfolding [twist] [h.ξN (ang i) => [1], h.here.eξ, h.LN (ang i) => [1],
      h.dL (ang i), h.NE (ang i), h.NN (ang i), h.YN (ang i) => [1]]

/-! ## Tangential curvature with some coefficients open -/

variable {P : News} {t : V 4 → V 3} {u : V 4 → ℝ}

abbrev Setup (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (σ P : News)
    (t : V 4 → V 3) (u : V 4 → ℝ) (p : V 4) :=
  Around p (OpenTable T A z σ P t u)

namespace Setup

variable (h : Setup T A z σ P t u p)
include h

lemma sh : Shear σ p := h.imp fun _ h => h.here.angσ

lemma ddE (s : Dir) (i j : Fin 3) :
    cov A z s (cov A z (ang i) (T.E j)) p =
      -(tang s sp p j • T.E i p + sp p j • cov A z s (T.E i) p) -
      (tang s σ p i j • T.L p + σ p i j • cov A z s T.L p) -
      (tang s q p i j • T.Y p + q p i j • cov A z s T.Y p) -
      (tang s P p i j • T.ξ p + P p i j • cov A z s T.ξ p) := by
  cases h.here.sm
  have := h.here.a
  have := h.here.zcd
  have := h.here.cdP
  have := h.sh.cd
  rw [cov_congr h.hp (h.ev.mono fun _ h => h.eE i j) (by cov_cd) (by cov_cd)]
  unfold cov
  tangent_deriv (along := tang) (disch := cov_cd)
  tensor_linear

lemma LE (i j : Fin 3) :
    curv A z p time (ang i) *ᵥ T.E j p =
      -((pd 0 σ p i j + u p * q p i j + P p i j) • T.L p) -
      pd 0 P p i j • T.ξ p := by
  have e := cov_comm h.here.a h.here.zcd (h.here.sm.cdE j) time (ang i)
  cases h.here.sm
  have := h.here.a
  have := h.here.zcd
  rw [h.ddE, cov_congr h.hp (h.ev.mono fun _ h => h.lE j) (by cov_cd) (by cov_cd), cov_zero,
    h.here.lξ, h.here.lL, h.here.lY, h.here.lE] at e
  simp only [tang_time, pd0_q, pd0_sp, br, zero_smul, sub_zero, zero_add] at e
  rw [← e]
  tensor_linear

end Setup

def curlP (P : News) (p : V 4) (i j k : Fin 3) :=
  da i P p j k - da j P p i k + sp p j * P p i k - sp p i * P p j k

namespace Setup

variable (h : Setup T A z σ P t u p)
include h

lemma EE (sy : (P p)ᵀ = P p) (i j k : Fin 3) :
    curv A z p (ang i) (ang j) *ᵥ T.E k p =
      (q p j k • T.E i p - q p i k • T.E j p -
        q p j k • (∑ a, P p i a • T.E a p) + q p i k • (∑ a, P p j a • T.E a p) -
        P p j k • T.E i p + P p i k • T.E j p) +
      (q p j k * (divT σ p i - t p i) - q p i k * (divT σ p j - t p j)) • T.L p -
      curlP P p i j k • T.ξ p := by
  have e := cov_comm h.here.a h.here.zcd (h.here.sm.cdE k) (ang i) (ang j)
  simp only [h.ddE, tang_ang, da_sp, da_q, br, h.here.eξ, h.here.eL,
    h.here.eY, h.here.eE] at e
  rw [← sub_eq_iff_eq_add'] at e
  rw [← e]
  tensor_linear unfolding [curlP] [sy, h.sh.codazzi, q_symm p, h.sh.stf.sy]

lemma Gauss
    (hp : ∀ i j, P p i j = -pd 0 σ p i j - u p * q p i j) (i j k : Fin 3) :
    curv A z p (ang i) (ang j) *ᵥ T.E k p =
      (1 + 2 * u p) • (q p j k • T.E i p - q p i k • T.E j p) +
      (q p j k * (divT σ p i - t p i) - q p i k * (divT σ p j - t p j)) • T.L p -
      curlP P p i j k • T.ξ p := by
  have s := h.sh.time.stf
  rw [h.EE (by tensor_linear [hp, s.sy, q_symm p])]
  tensor_linear [hp, s.wedge, q_symm p, basis_pr h.here.b]

/-- Vanishing projected curvature forces the rest of the table. -/
lemma close
    (hn : ∀ s t' i, pair (curv A z p s t' *ᵥ T.E i p) (T.N p) = 0)
    (he : ∀ s t' i j, pair (curv A z p s t' *ᵥ T.E i p) (T.E j p) = 0) :
    Table T A z σ p := by
  have hp (i j) : P p i j = -pd 0 σ p i j - u p * q p i j := by
    have e := hn time (ang i) j
    rw [h.LE, pair_sub_left, pair_neg_left, pair_smul_left, pair_smul_left,
      h.here.b.LN, h.here.b.ξN] at e
    tensor_linear [e => [2]]
  have eN (i j k) :
      q p j k * (divT σ p i - t p i) - q p i k * (divT σ p j - t p j) = 0 := by
    rw [← hn (ang i) (ang j) k, h.Gauss hp]
    frame_linear h.here.b
  have eE (i j k l) : (q p j k * q p i l - q p i k * q p j l) * (1 + 2 * u p) = 0 := by
    rw [← he (ang i) (ang j) k l, h.Gauss hp]
    frame_linear h.here.b
  have ue : u p = -(2⁻¹ : ℝ) := by
    suffices u p + 2⁻¹ = 0 from eq_neg_of_add_eq_zero_left this
    calc
      _ = (∑ i, ∑ j, (q p j j * q p i i - q p i j * q p j i) * (1 + 2 * u p)) / 4 := by
        tensor_linear [q_mul h.hp, q_trace h.hp]
      _ = _ := by tensor_linear [eE]
  have tm : (2:ℝ) • (divT σ p - t p) = q p *ᵥ (divT σ p - t p) := by
    tensor_linear [eN => [2], q_trace h.hp]
  have te : t p = divT σ p := by
    tensor_linear degree 3 [tm, q_mul h.hp]
  have pe : P p = screenP σ p := by
    tensor_linear unfolding [screenP] [hp, ue]
  exact ⟨h.here.lξ, h.here.lL, h.here.lE, by rw [h.here.lY, ue, neg_smul],
    by rw [h.here.lN, ue, neg_smul, sub_neg_eq_add],
    h.here.eξ, h.here.eL, fun i j => by rw [h.here.eE, pe],
    fun i => by rw [h.here.eY, te, pe], fun i => by rw [h.here.eN, te]⟩

end Setup

lemma mark_curv (h : MarkAt A g Ω I z w v p)
    (ha : AdaptedAt T (e (A (z p))) z w v p)
    {a b : V 6} (h₁ : pair (T.ξ p) a = 0) (h₂ : pair (T.ξ p) b = 0)
    (s t : Dir) : pair (curv A z p s t *ᵥ a) b = 0 := by
  rw [ha.ξ, pair_smul_left, mul_eq_zero, or_iff_right ha.positive.ne'] at h₁ h₂
  have e (i j) : pair (F A (z p) i j *ᵥ a) b = 0 := by
    obtain ⟨_, _, he⟩ := h.simple i j
    rw [he]
    tensor_linear unfolding [pair, bil, wedge, dyad] [h₁, h₂, transpose_tau]
  tensor_linear unfolding [curv, evalTwo, pair, bil] [e]

lemma canonical_config (hp : p ∈ cyl)
    (hm : ∀ᶠ y in 𝓝[cyl] p, MarkAt A g Ω I z w v y) :
    let T := canonical A z w v
    let σ := frameShear T A z
    ConfigAt T A z w v σ p ∧ T.L p = I (z p) := by
  intro T σ
  have h : Around p (MarkAt A g Ω I z w v) := ⟨hp, hm⟩
  have base : Base T A z (fun y => I (z y)) p := h.imp fun _ h => canonical_start h
  have ha : AdaptedAt T (e (A (z p))) z w v p := canonical_adapt h.here.round.positive
  have b := base.here.b
  refine ⟨⟨b, ha, base.here.sm, h.here.regular, h.here.cdZ,
    h.here.round.cdW, h.here.round.cdV, base.angular, Table.toRows ?_⟩, base.identify⟩
  exact Setup.close (base.imp fun _ h => Base.toOpen h)
    (fun s t i => mark_curv h.here ha (b.ξE i) b.ξN s t)
    (fun s t i j => mark_curv h.here ha (b.ξE i) (b.ξE j) s t)

/-! ## Tangential curvature from the table -/

abbrev Trace (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (w : V 4 → ℝ)
    (v : V 4 → V 4) (σ : News) (p : V 4) :=
  Around p (ConfigAt T A z w v σ)

namespace Trace

variable (h : Trace T A z w v σ p)
include h

lemma sh : Shear σ p := h.imp fun _ h => h.here.angular
lemma b : BasisAt T p := h.here.basis
lemma sm : SmoothAt T p := h.here.smooth
lemma r : Table T A z σ p := table h.here
lemma reg : Regular A ∞ (z p) := h.here.regular

lemma setup :
    Setup T A z σ (screenP σ) (divT σ) (fun _ => -2⁻¹) p := by
  refine h.imp fun y h => ?_
  change Trace .. at h
  exact ⟨h.b, h.sm, h.reg.cd, h.here.cdZ, h.here.angular, h.sh.cd_P,
    h.r.lξ, h.r.lL, h.r.lE, by rw [neg_smul, h.r.lY],
    by rw [neg_smul, sub_neg_eq_add, h.r.lN], h.r.eξ, h.r.eL, h.r.eE, h.r.eY, h.r.eN⟩

lemma LE (i j : Fin 3) :
    curv A z p time (ang i) *ᵥ T.E j p = radA σ p i j • T.ξ p := by
  rw [h.setup.LE, h.sh.pd_P]
  tensor_linear unfolding [screenP]

lemma curl (i j k : Fin 3) :
    curlP (screenP σ) p i j k = q p i k * radB σ p j - q p j k * radB σ p i := by
  have := h.sh.time.cd
  unfold curlP screenP
  sky_deriv
  tensor_linear unfolding [radB] [h.sh.time.codazzi, da_q p, q_symm p]

lemma EE (i j k : Fin 3) :
    curv A z p (ang i) (ang j) *ᵥ T.E k p =
      (radB σ p i * q p j k - radB σ p j * q p i k) • T.ξ p := by
  rw [h.setup.Gauss (by tensor_linear unfolding [screenP]), h.curl]
  tensor_linear

lemma curvL (s t : Dir) :
    curv A z p s t *ᵥ T.L p = 0 := by
  have d (t) : cov A z t T.L =ᶠ[𝓝[cyl] p] fun _ => 0 := by
    filter_upwards [h.ev] with _ h
    cases t with
    | time => exact (table h).lL
    | ang i => exact (table h).eL i
  have a := h.reg.cd
  have zcd := h.here.cdZ
  have l := h.sm.cdL
  have dd (s t : Dir) : cov A z s (cov A z t T.L) p = 0 := by
    rw [cov_congr h.hp (d _) (by cov_cd) (by cov_cd), cov_zero]
  tensor_linear [cov_comm a zcd l s t => [4], dd s t, dd t s,
    (d s).self_of_nhdsWithin h.hp, (d t).self_of_nhdsWithin h.hp]

lemma ddξL (s : Dir) :
    cov A z s (cov A z time T.ξ) p = cov A z s T.L p := by
  have := h.reg.cd
  have := h.here.cdZ
  cases h.sm
  exact cov_congr h.hp (h.ev.mono fun _ h => (table h).lξ) (by cov_cd) (by cov_cd) s

lemma ddξE (s : Dir) (i : Fin 3) :
    cov A z s (cov A z (ang i) T.ξ) p = cov A z s (T.E i) p := by
  have := h.reg.cd
  have := h.here.cdZ
  cases h.sm
  exact cov_congr h.hp (h.ev.mono fun _ h => (table h).eξ i) (by cov_cd) (by cov_cd) s

lemma Lξ (i : Fin 3) : curv A z p time (ang i) *ᵥ T.ξ p = 0 := by
  symm
  simpa [h.ddξE, h.ddξL, h.r.lE, h.r.eL, br] using
    cov_comm h.reg.cd h.here.cdZ h.sm.cdξ time (ang i)

lemma Eξ (i j : Fin 3) : curv A z p (ang i) (ang j) *ᵥ T.ξ p = 0 := by
  have e := cov_comm h.reg.cd h.here.cdZ h.sm.cdξ (ang i) (ang j)
  rw [← sub_eq_iff_eq_add'] at e
  rw [← e, h.ddξE, h.ddξE, h.r.eE, h.r.eE, h.r.eξ, h.r.eξ]
  dsimp [br]
  tensor_linear unfolding [screenP] [h.sh.stf.sy, h.sh.time.stf.sy, q_symm p]

lemma ddNL (s : Dir) :
    cov A z s (cov A z time T.N) p =
      -cov A z s T.Y p + (2⁻¹ : ℝ) • cov A z s T.ξ p := by
  have := h.reg.cd
  have := h.here.cdZ
  cases h.sm
  rw [cov_congr h.hp (h.ev.mono fun _ h => (table h).lN) (by cov_cd) (by cov_cd)]
  unfold cov
  tangent_deriv (along := tang) (disch := cov_cd)
  tensor_linear

lemma ddNE (s : Dir) (i : Fin 3) :
    cov A z s (cov A z (ang i) T.N) p =
      (∑ j, (tang s σ p i j • T.E j p + σ p i j • cov A z s (T.E j) p)) -
      (tang s (divT σ) p i • T.ξ p + divT σ p i • cov A z s T.ξ p) := by
  have := h.reg.cd
  have := h.here.cdZ
  have := h.sh.cd
  have := h.sh.cd_div
  cases h.sm
  rw [cov_congr h.hp (h.ev.mono fun _ h => (table h).eN i) (by cov_cd) (by cov_cd)]
  unfold cov
  tangent_deriv (along := tang) (disch := cov_cd)
  tensor_linear

lemma LN (i : Fin 3) :
    curv A z p time (ang i) *ᵥ T.N p = radB σ p i • T.ξ p := by
  have e := cov_comm h.reg.cd h.here.cdZ h.sm.cdN time (ang i)
  rw [← sub_eq_iff_eq_add'] at e
  rw [← e, h.ddNE, h.ddNL]
  simp only [br, h.r.lE, h.r.lξ, h.r.eξ, h.r.eY, tang_time, h.sh.pd_div]
  tensor_linear unfolding [screenP] [basis_pr h.b]

lemma EN (i j : Fin 3) :
    curv A z p (ang i) (ang j) *ᵥ T.N p = mag σ p i j • T.ξ p := by
  have e := cov_comm h.reg.cd h.here.cdZ h.sm.cdN (ang i) (ang j)
  rw [← sub_eq_iff_eq_add'] at e
  rw [← e, h.ddNE, h.ddNE]
  simp only [br, tang_ang, h.r.eE, h.r.eN, h.r.eξ]
  tensor_linear unfolding [mag, screenP] [basis_pr h.b, h.sh.codazzi,
    h.sh.stf.tan, h.sh.stf.sy, h.sh.stf.pr, q_symm p]

end Trace

lemma skew_ext (b : BasisAt T p) {a c : Mat 6 6} (ha : skew a) (hc : skew c)
    (hξ : a *ᵥ T.ξ p = c *ᵥ T.ξ p)
    (hL : a *ᵥ T.L p = c *ᵥ T.L p)
    (hE : ∀ i, a *ᵥ T.E i p = c *ᵥ T.E i p)
    (hN : a *ᵥ T.N p = c *ᵥ T.N p) : a = c := by
  apply matrix_ext b hξ hL hE _ hN
  apply basis_ext b <;>
    tensor_linear unfolding [pair, bil] [ha, hc, hξ, hL, hE, hN, transpose_tau]

def goalLE (T : SkyFrame) (σ : News) (i : Fin 3) (p : V 4) :=
  wedge (T.ξ p) ((∑ j, radA σ p i j • T.E j p) + radB σ p i • T.L p)

def goalEE (T : SkyFrame) (σ : News) (i j : Fin 3) (p : V 4) :=
  wedge (T.ξ p) (radB σ p i • T.E j p - radB σ p j • T.E i p + mag σ p i j • T.L p)

lemma Trace.curvLE (h : Trace T A z w v σ p) (i : Fin 3) :
    curv A z p time (ang i) = goalLE T σ i p := by
  have s := h.sh.radA_shear.stf
  unfold goalLE
  apply skew_ext h.b (curv_skew h.reg ..) (skew_wedge ..)
  · rw [h.Lξ]; frame_linear h.b
  · rw [h.curvL]; frame_linear h.b
  · intro; rw [h.LE]; frame_linear h.b [s.pr, s.sy, q_symm p]
  · rw [h.LN]; frame_linear h.b

lemma Trace.curvEE (h : Trace T A z w v σ p) (i j : Fin 3) :
    curv A z p (ang i) (ang j) = goalEE T σ i j p := by
  unfold goalEE
  apply skew_ext h.b (curv_skew h.reg ..) (skew_wedge ..)
  · rw [h.Eξ]; frame_linear h.b
  · rw [h.curvL]; frame_linear h.b
  · intro; rw [h.EE]; frame_linear h.b
  · rw [h.EN]; frame_linear h.b

/-! ## Full curvature and its constraints -/

inductive Slot
| l
| e (i : Fin 3)
| n

def arg (z v : V 4 → V 4) (s : Slot) : V 4 → V 4 :=
  match s with
  | .l => pd 0 z
  | .e i => da i z
  | .n => v

def vec (T : SkyFrame) (s : Slot) : V 4 → V 6 :=
  match s with
  | .l => T.L
  | .e i => T.E i
  | .n => T.N

def field (A : Conn) (x u v : V 4) : Mat 6 6 := evalTwo (F A x) u v

def R (A : Conn) (z v : V 4 → V 4) (s t : Slot) (p : V 4) :=
  field A (z p) (arg z v s p) (arg z v t p)

def bar (A : Conn) (z : V 4 → V 4) (w : V 4 → ℝ) (p : V 4) :=
  w p ^ 2 • metric (A (z p))

lemma field_flip (A : Conn) (x u v : V 4) : field A x u v = -field A x v u := by
  tensor_linear unfolding [field, evalTwo, F]

lemma field_entry (A : Conn) (x : V 4) (i j : Fin 4) :
    field A x (Pi.single i 1) (Pi.single j 1) = F A x i j := by
  simp [field, evalTwo, Pi.single_apply]

lemma R_flip (A : Conn) (z v : V 4 → V 4) (s t : Slot) (p : V 4) :
    R A z v s t p = -R A z v t s p := field_flip ..

namespace Trace

variable (h : Trace T A z w v σ p)
include h

lemma pos : 0 < w p := h.here.adapted.positive
lemma ξ : T.ξ p = w p • X := h.here.adapted.ξ

lemma rep (s : Slot) : ∃ r : ℝ, vec T s p =
    w p • evalOne (e (A (z p))) (arg z v s p) + r • X := by
  cases s with
  | l => exact ⟨_, h.here.adapted.L⟩
  | e i => exact ⟨_, h.here.adapted.E i⟩
  | n => exact h.here.adapted.N

lemma slots :
    Screen p (bar A z w p) (pd 0 z p) (fun i => da i z p) ∧
    LastSlot (bar A z w p) (pd 0 z p) (fun i => da i z p) (v p) :=
  adapted_screen h.b h.here.adapted h.reg.good.frame.orth

lemma test {E : Type*} [AddCommGroup E] [Module ℝ E] (f : V 4 → E)
    (ha : ∀ u v, f (u + v) = f u + f v) (hs : ∀ (r : ℝ) u, f (r • u) = r • f u)
    (he : ∀ s, f (arg z v s p) = 0) (u : V 4) :
    f u = 0 := by
  let F := (⟨⟨f, ha⟩, hs⟩ : V 4 →ₗ[ℝ] E)
  have hl : F (pd 0 z p) = 0 := he .l
  have hn : F (v p) = 0 := he .n
  have hd (i) : F (da i z p) = 0 := he (.e i)
  change F u = 0
  rw [← spacetime_expand h.slots.1 h.slots.2 u]
  simp [hl, hn, hd]

lemma inverse : (metric (A (z p)))⁻¹ =
    w p ^ 2 •
      (Matrix.vecMulVec (pd 0 z p) (v p) + Matrix.vecMulVec (v p) (pd 0 z p) +
       ∑ i, Matrix.vecMulVec (da i z p) (da i z p)) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, ← Matrix.mul_smul]
  exact spacetime_complete h.slots.1 h.slots.2

lemma ann {f : V 6}
    (he : ∀ s t, R A z v s t p *ᵥ f = 0) (i j : Fin 4) :
    F A (z p) i j *ᵥ f = 0 := by
  rw [← field_entry]
  suffices ∀ x y, field A (z p) x y *ᵥ f = 0 from this ..
  intro x
  refine h.test _ ?_ ?_ (fun s => ?_)
  · intros; tensor_linear unfolding [field, evalTwo]
  · intros; tensor_linear unfolding [field, evalTwo]
  · refine h.test (fun y => field A (z p) y _ *ᵥ f) ?_ ?_ (fun t => he t s) x
    · intros; tensor_linear unfolding [field, evalTwo]
    · intros; tensor_linear unfolding [field, evalTwo]

lemma ext_R {B : Conn} (he : ∀ s t, R A z v s t p = R B z v s t p) :
    F A (z p) = F B (z p) := by
  funext i j
  rw [← field_entry, ← field_entry, ← sub_eq_zero]
  suffices ∀ x y, field A (z p) x y - field B (z p) x y = 0 from this ..
  intro x
  refine h.test _ ?_ ?_ (fun s => ?_)
  · intros; tensor_linear unfolding [field, evalTwo]
  · intros; tensor_linear unfolding [field, evalTwo]
  · refine h.test (fun y => field A (z p) y _ - field B (z p) y _) ?_ ?_
      (fun t => sub_eq_zero.mpr (he t s)) x <;> intros <;> tensor_linear unfolding [field, evalTwo]

end Trace

lemma R_self (A : Conn) (z v : V 4 → V 4) (s : Slot) (p : V 4) :
    R A z v s s p = 0 := by
  tensor_linear [R_flip A z v s s p]

lemma pairs (P : Slot → Slot → Prop) (flip : ∀ s t, P t s → P s t)
    (self : ∀ s, P s s) (le : ∀ i, P .l (.e i)) (ln : P .l .n)
    (ne : ∀ i, P .n (.e i)) (ee : ∀ i j, P (.e i) (.e j)) :
    ∀ s t, P s t := by
  rintro (_|_|_) (_|_|_)
  · apply self
  · apply le
  · exact ln
  · apply flip; apply le
  · apply ee
  · apply flip; apply ne
  · exact flip _ _ ln
  · apply ne
  · apply self

lemma triples (P : Slot → Slot → Slot → Prop)
    (cycle : ∀ s t u, P t u s → P s t u) (flip : ∀ s t u, P s u t → P s t u)
    (self : ∀ s t, P s t t)
    (lne : ∀ i, P .l .n (.e i)) (lee : ∀ i j, P .l (.e i) (.e j))
    (nee : ∀ i j, P .n (.e i) (.e j)) (eee : ∀ i j k, P (.e i) (.e j) (.e k)) :
    ∀ s t u, P s t u := by
  have l : ∀ t u, P .l t u :=
    pairs _ (flip _) (self _) (fun _ => cycle _ _ _ (cycle _ _ _ (self ..)))
      (cycle _ _ _ (cycle _ _ _ (self ..))) lne lee
  have n : ∀ t u, P .n t u :=
    pairs _ (flip _) (self _) (fun _ => cycle _ _ _ (l ..)) (cycle _ _ _ (l ..))
      (fun _ => cycle _ _ _ (cycle _ _ _ (self ..))) nee
  rintro (_ | i | _)
  · exact l
  · exact pairs _ (flip _) (self _) (fun _ => cycle _ _ _ (l ..)) (cycle _ _ _ (l ..))
      (fun _ => cycle _ _ _ (n ..)) (eee i)
  · exact n

namespace Trace

variable (h : Trace T A z w v σ p)
include h

lemma le (i : Fin 3) : R A z v .l (.e i) p = goalLE T σ i p := h.curvLE i
lemma ee (i j : Fin 3) : R A z v (.e i) (.e j) p = goalEE T σ i j p := h.curvEE i j

lemma leE (i j : Fin 3) :
    R A z v .l (.e i) p *ᵥ T.E j p = radA σ p i j • T.ξ p := h.LE i j

lemma eeE (i j k : Fin 3) :
    R A z v (.e i) (.e j) p *ᵥ T.E k p =
      (radB σ p i * q p j k - radB σ p j * q p i k) • T.ξ p := h.EE i j k

lemma leN (i : Fin 3) :
    R A z v .l (.e i) p *ᵥ T.N p = radB σ p i • T.ξ p := h.LN i

lemma eeN (i j : Fin 3) :
    R A z v (.e i) (.e j) p *ᵥ T.N p = mag σ p i j • T.ξ p := h.EN i j

variable {c : V 4 → ℝ} {b : V 4 → V 3} (m : MixedAt T A z v σ c b p)
include m

omit h in
lemma ln : R A z v .l .n p = goalLV T σ c p := m.lv

omit h in
lemma ne (i : Fin 3) :
    R A z v .n (.e i) p = goalVA T σ c b p i := congrFun m.va i

lemma lnN : R A z v .l .n p *ᵥ T.N p = c p • T.ξ p := by
  rw [ln m]
  frame_linear h.b unfolding [goalLV]

lemma lnE (i : Fin 3) :
    R A z v .l .n p *ᵥ T.E i p = radB σ p i • T.ξ p := by
  rw [ln m]
  frame_linear h.b unfolding [goalLV] [h.sh.B_pr, q_symm p]

lemma neE (i j : Fin 3) :
    R A z v .n (.e i) p *ᵥ T.E j p =
      ((c p * q p i j - mag σ p i j) / 2) • T.ξ p := by
  rw [ne m]
  frame_linear h.b unfolding [goalVA] [h.sh.mag_pr, mag_sy σ p, q_symm p, q_mul h.hp]

lemma RL : ∀ s t, R A z v s t p *ᵥ T.L p = 0 := by
  apply pairs
  · intro s t e; rw [R_flip, Matrix.neg_mulVec, e, neg_zero]
  · intro s; rw [R_self, Matrix.zero_mulVec]
  · intro i; exact h.curvL time (ang i)
  · rw [ln m]; frame_linear h.b unfolding [goalLV]
  · intro; rw [ne m]; frame_linear h.b unfolding [goalVA]
  · intro i j; exact h.curvL (ang i) (ang j)

lemma Rξ : ∀ s t, R A z v s t p *ᵥ T.ξ p = 0 := by
  apply pairs
  · intro s t e; rw [R_flip, Matrix.neg_mulVec, e, neg_zero]
  · intro s; rw [R_self, Matrix.zero_mulVec]
  · intro i; exact h.Lξ i
  · rw [ln m]; frame_linear h.b unfolding [goalLV]
  · intro; rw [ne m]; frame_linear h.b unfolding [goalVA]
  · intro i j; exact h.Eξ i j

lemma RX (s t : Slot) : R A z v s t p *ᵥ X = 0 := by
  have e := h.Rξ m s t
  rwa [h.ξ, Matrix.mulVec_smul, smul_eq_zero, or_iff_right h.pos.ne'] at e

lemma Rcyclic : ∀ s t u, R A z v s t p *ᵥ vec T u p +
    R A z v t u p *ᵥ vec T s p + R A z v u s p *ᵥ vec T t p = 0 := by
  have swap := fun s t => R_flip A z v s t p
  apply triples
  · intro s t u e; tensor_linear [e]
  · intro s t u e; tensor_linear [e, swap s t, swap t u, swap u s]
  · intro s t; tensor_linear [swap s t, swap t t]
  · intro i
    dsimp [vec]
    rw [h.lnE m, h.RL m, swap _ .l, Matrix.neg_mulVec, h.leN, add_zero, add_neg_cancel]
  · intro i j
    dsimp [vec]
    rw [h.leE, h.RL m, swap _ .l, Matrix.neg_mulVec, h.leE]
    tensor_linear [h.sh.radA_shear.stf.sy]
  · intro i j
    dsimp [vec]
    rw [h.neE m, h.eeN, swap _ .n, Matrix.neg_mulVec, h.neE m]
    tensor_linear [mag_sy σ p, q_symm p]
  · intro i j k
    dsimp [vec]
    tensor_linear [h.eeE, q_symm p]

lemma Rtrace : ∀ s,
    R A z v .l s p *ᵥ vec T .n p +
    R A z v .n s p *ᵥ vec T .l p +
    ∑ i, R A z v (.e i) s p *ᵥ vec T (.e i) p = 0 := by
  intro s
  dsimp [vec]
  rw [h.RL m, add_zero]
  cases s with
  | l =>
    simp_rw [R_self, fun i => R_flip A z v (.e i) .l p, Matrix.neg_mulVec, h.leE]
    tensor_linear [h.sh.radA_shear.stf.tr]
  | n =>
    simp_rw [h.lnN m, fun i => R_flip A z v (.e i) .n p, Matrix.neg_mulVec, h.neE m]
    tensor_linear [mag_sy σ p, q_trace h.hp]
  | e i =>
    simp_rw [h.leN, h.eeE]
    tensor_linear [q_trace h.hp, h.sh.B_pr]

lemma apply_rep (s t u : Slot) : R A z v s t p *ᵥ vec T u p =
    w p • (R A z v s t p *ᵥ evalOne (e (A (z p))) (arg z v u p)) := by
  obtain ⟨_, e⟩ := h.rep u
  tensor_linear [e, h.RX m s t]

lemma normal : Normal A (z p) := by
  refine ⟨funext fun i => funext fun j => h.ann (h.RX m) i j, ?_⟩
  suffices ∀ x, evalOne (L A (z p)) x = 0 by
    funext i
    simpa only [evalOne_single, Pi.zero_apply] using this (Pi.single i 1)
  apply h.test
  · intros; tensor_linear unfolding [evalOne]
  · intros; tensor_linear unfolding [evalOne]
  · intro s
    have e := h.Rtrace m s
    simp_rw [h.apply_rep m] at e
    dsimp only [R, arg] at e ⊢
    tensor_linear unfolding [evalOne, L, field, evalTwo] [h.inverse, e]

end Trace

def cyc (A : Conn) (x u v w : V 4) :=
  field A x u v *ᵥ evalOne (e (A x)) w +
  field A x v w *ᵥ evalOne (e (A x)) u +
  field A x w u *ᵥ evalOne (e (A x)) v

lemma cyc_step (h : Trace T A z w v σ p) (x y : V 4)
    (he : ∀ s, cyc A (z p) y (arg z v s p) x = 0) :
    ∀ u, cyc A (z p) x y u = 0 := by
  apply h.test
  · intros; tensor_linear unfolding [cyc, field, evalOne, evalTwo]
  · intros; tensor_linear unfolding [cyc, field, evalOne, evalTwo]
  · intro s
    tensor_linear unfolding [cyc] [he s]

variable {c : V 4 → ℝ} {b : V 4 → V 3}

lemma mixed_normal (h : Trace T A z w v σ p) (m : MixedAt T A z v σ c b p) :
    Normal A (z p) ∧ dK A (z p) = 0 ∧ ∀ i j, F A (z p) i j *ᵥ T.L p = 0 := by
  refine ⟨h.normal m, ?_, h.ann (h.RL m)⟩
  suffices ∀ x y u, cyc A (z p) x y u = 0 by
    funext i j k
    have e := this (Pi.single j 1) (Pi.single k 1) (Pi.single i 1)
    simp only [cyc, field_entry, evalOne_single] at e
    exact e
  intro x y
  apply cyc_step h
  intro s
  apply cyc_step h
  intro t
  apply cyc_step h
  intro u
  have e := h.Rcyclic m t u s
  simp_rw [h.apply_rep m, ← smul_add] at e
  exact (smul_eq_zero.mp e).resolve_left h.pos.ne'

/-! ## Vanishing radiation -/

namespace Trace

variable (h : Trace T A z w v σ p)
include h

lemma vecX (s : Slot) : pair (vec T s p) X = 0 := by
  obtain ⟨_, he⟩ := h.rep s
  tensor_linear unfolding [pair, bil, evalOne] [he, h.reg.good.frame.orth, pair_X, transpose_tau]

lemma test_pair (s : Slot) (u : V 4) : bil (bar A z w p) (arg z v s p) u =
    w p * pair (vec T s p) (evalOne (e (A (z p))) u) := by
  obtain ⟨_, he⟩ := h.rep s
  tensor_linear unfolding [bar, pair, bil, evalOne, metric, gram] [he, h.reg.good.frame.orth]

lemma expand (u : V 4) :
    w p • (pair (T.N p) (evalOne (e (A (z p))) u) • pd 0 z p +
      pair (T.L p) (evalOne (e (A (z p))) u) • v p +
      ∑ i, pair (T.E i p) (evalOne (e (A (z p))) u) • da i z p) = u := by
  refine Eq.trans ?_ (spacetime_expand h.slots.1 h.slots.2 u)
  have hl := h.test_pair .l u
  have hn := h.test_pair .n u
  have he i := h.test_pair (.e i) u
  dsimp [arg, vec] at hl hn he
  tensor_linear [hl, hn, he]

lemma silent_iff :
    Silent A (z p) (T.L p) ↔ ∀ i, R A z v .l (.e i) p = 0 := by
  constructor
  · intro hs i
    have he : pair (T.L p) (evalOne (e (A (z p))) (da i z p)) = 0 := by
      have e := h.test_pair .l (da i z p)
      rw [arg, h.slots.1.le, eq_comm, mul_eq_zero, or_iff_right h.pos.ne'] at e
      exact e
    rw [← smul_eq_zero_iff_right h.pos.ne']
    refine Eq.trans ?_ (hs (w p • pd 0 z p) _ (-pd 0 w p) ?_ he)
    · dsimp [R, arg]
      tensor_linear unfolding [field, evalTwo]
    · tensor_linear unfolding [evalOne] [h.here.adapted.L]
  · intro hs u u' r hu hu'
    have e : u = w p • pd 0 z p := by
      refine (h.expand u).symm.trans ?_
      rw [hu]
      have el := h.vecX .l
      have en := h.vecX .n
      have ee i := h.vecX (.e i)
      dsimp [vec] at el en ee
      frame_linear h.b [el, en, ee]
    rw [e, ← h.expand u', hu']
    have he := R_self A z v .l p
    dsimp [R, arg] at hs he
    tensor_linear unfolding [field, evalTwo] [hs, he]

lemma silent_rad (hs : Silent A (z p) (T.L p)) :
    divT (pd 0 σ) p = 0 := by
  have e (i) := h.leN i
  simp_rw [h.silent_iff.mp hs, Matrix.zero_mulVec] at e
  have hz : T.ξ p ≠ 0 := by
    rw [h.ξ, ne_eq, smul_eq_zero, or_iff_right h.pos.ne']
    exact X_ne
  have eb i := (smul_eq_zero.mp (e i).symm).resolve_right hz
  tensor_linear unfolding [radB] [eb]

end Trace

lemma silent_of_zero (h : Trace T A z w v 0 p) :
    Silent A (z p) (T.L p) := by
  rw [h.silent_iff]
  intro i
  rw [h.le]
  have d : pd 0 (0 : News) = 0 := by funext p; simp [pd]
  simp [goalLE, radA, radB, divT, d, da, wedge, dyad]

lemma above {s : Set ℝ} (hs : IsOpen s) (hp : p ∈ cyl) (hx : p 0 ∈ s)
    {P : V 4 → Prop} (ht : ∀ y ∈ cyl, y 0 ∈ s → P y) :
    Around p P := by
  refine ⟨hp, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (continuous_apply 0).continuousWithinAt.eventually (hs.mem_nhds hx)] with y hy hy'
  exact ht y hy hy'

lemma pd_zero_of_silent {s : Set ℝ}
    (hs : IsOpen s)
    (ht : ∀ p ∈ cyl, p 0 ∈ s →
      ConfigAt T A z w v σ p ∧ Silent A (z p) (T.L p)) :
    ∀ p ∈ cyl, p 0 ∈ s → pd 0 σ p = 0 := by
  have tr (p) (hp : p ∈ cyl) (hx : p 0 ∈ s) : Trace T A z w v σ p :=
    above hs hp hx fun y hy hy' => (ht y hy hy').1
  intro p hp hx
  apply tt hp
  intro y hy e
  have hy' : y 0 ∈ s := e.symm ▸ hx
  refine ⟨(tr y hy hy').sh.time, ?_⟩
  exact (above hs hy hy' fun r hr hr' => (tr r hr hr').silent_rad (ht r hr hr').2).ev

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof
