module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sector.Averaging
public import OAI.MathematicalPhysics.NewtonianGravity.Two.QA
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox

import OAI.MathematicalPhysics.NewtonianGravity.Two.Sector.Patch.Prediction
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Back to real data

See the guide in `Quasi` (scaled equation and exactness).
We formulate a real input and output for W3–5: see `System.predict`.
To apply our complex analytic results we extend the system data to
the complex domain. In particular we continue an exactness
identity involving loops.

## Real system
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

open Set Filter
open scoped Topology Real OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox CB

namespace RealData

@[expose] public section

abbrev Par (M : Type) := (ℝ × M) × ℝ
abbrev Vec (B : Type) := ℝ × B

variable {M B : Type}

/-- The real D. -/
def gap (u : Par M) := (u.2 ^ 2 - u.1.1 ^ 2) / 2

/-- Multiply the action component by D⁴. -/
def unpack (u : Par M) (y : Vec B) : Vec B :=
  (gap u ^ 4 * y.1, y.2)

/-- Data for the real scaled equation. The split `G = (0,f) + D⁴H`
comes from preliminary finite averaging. -/
structure System (M B : Type) [FastBox M] [FastBox B] where
  k : ℝ × M → ℝ
  f : Par M × Vec B → B
  H : Par M × Vec B → Loop (Vec B)
  ω : Vec B →L[ℝ] Vec B →L[ℝ] ℝ
  pos : 0 < k 0
  analytic_k : AnalyticAt ℝ k 0
  analytic_f : AnalyticAt ℝ f 0
  analytic_H : AnalyticAt ℝ H 0
  skew x y : ω x y = -ω y x

variable [FastBox M] [FastBox B] (S : System M B)

def System.G (u : Par M) (y : Vec B) (t : Phase) : Vec B :=
  (0, S.f (u, y)) + gap u ^ 4 • S.H (u, y) t

def System.field (u : Par M) (y : Vec B) (t : Phase) : Vec B :=
  unpack u (S.G u y t)

/-- Real exactness, formulated by a loop potential. -/
def System.IsExact : Prop :=
  ∀ᶠ z : Par M × Loop (Vec B) × Loop (Vec B) in 𝓝 0,
    gap z.1 ≠ 0 → Turns z.2.1 z.2.2 →
    ∃ pot : ℝ → ℝ, pot (2 * π) = pot 0 ∧ ∀ t : ℝ,
      let v := S.field z.1 (z.2.1 t) t
      HasDerivAt pot (S.ω v (unpack z.1 (z.2.2 t)) - v.1) t

/-- Velocity in momentum with respect to reference phase. -/
def System.v (x : ℝ × M) (p : ℝ) : ℝ := -(S.k x * gap (x, p) ^ 2)

/-- A real trajectory on `w<p≤c`, in scaled variables.
The equation only needs to hold for small values. -/
def System.End (δ c ψ : ℝ) (x : ℝ × M) (b : B) (y : ℝ → Vec B) : Prop :=
  let I := Ioc x.1 c
  ContinuousOn y I ∧ Tendsto y (𝓝[>] x.1) (𝓝 (0, b)) ∧
  ∃ φ : ℝ → ℝ, φ c = ψ ∧
    (∀ p ∈ I, HasDerivWithinAt φ (S.v x p)⁻¹ I p) ∧
    ∀ p ∈ I, ‖y p‖ ≤ δ → HasDerivWithinAt (fun q => unpack (x, q) (y q))
      (S.field (x, p) (y p) (φ p)) I p

end
end RealData

/-! ## Analytic identities continued from real forms -/

open Complex (I)

/-- A real form `A` of `X`, with complex decomposition.
We only use isometric embeddings. -/
private structure Form (A X : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [CB X] where
  i : A →L[ℝ] X
  re : X →L[ℝ] A
  im : X →L[ℝ] A
  norm a : ‖i a‖ = ‖a‖
  split x : i (re x) + I • i (im x) = x
  real a b : re (i a + I • i b) = a
  imag a b : im (i a + I • i b) = b

local instance {A : Type} [FastBox A] : CB (Cplx A) := {}

namespace Form

private def scalar : Form ℝ ℂ :=
  ⟨Complex.ofRealCLM, Complex.reCLM, Complex.imCLM, Complex.norm_real,
   fun x => by apply Complex.ext <;> simp, by simp, by simp⟩

private def canonical (A : Type) [FastBox A] : Form A (Cplx A) where
  i := Cplx.ofRealL
  re := Cplx.reL
  im := Cplx.imL
  norm := Cplx.norm_ofReal
  split x := by ext <;> simp
  real a b := by simp
  imag a b := by simp

variable {A B X Y : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [CB X] [CB Y]
  (F : Form A X) (G : Form B Y)

private def prod : Form (A × B) (X × Y) where
  i := F.i.prodMap G.i
  re := F.re.prodMap G.re
  im := F.im.prodMap G.im
  norm a := congrArg₂ max (F.norm a.1) (G.norm a.2)
  split x := Prod.ext (F.split x.1) (G.split x.2)
  real a b := Prod.ext (F.real a.1 b.1) (G.real a.2 b.2)
  imag a b := Prod.ext (F.imag a.1 b.1) (G.imag a.2 b.2)

private def loop : Form (Loop A) (Loop X) where
  i := F.i.compLeftContinuous ℝ Phase
  re := F.re.compLeftContinuous ℝ Phase
  im := F.im.compLeftContinuous ℝ Phase
  norm a := by
    let x := F.i.compLeftContinuous ℝ Phase a
    exact le_antisymm
      ((x.norm_le (norm_nonneg a)).mpr
        (fun t => (F.norm (a t)).trans_le (a.norm_coe_le_norm t)))
      ((a.norm_le (norm_nonneg x)).mpr
        (fun t => (F.norm (a t)).symm.trans_le (x.norm_coe_le_norm t)))
  split x := ContinuousMap.ext (fun t => F.split (x t))
  real a b := ContinuousMap.ext (fun t => F.real (a t) (b t))
  imag a b := ContinuousMap.ext (fun t => F.imag (a t) (b t))

private lemma left (a) : F.re (F.i a) = a := by
  simpa only [map_zero, smul_zero, add_zero] using F.real a 0

section extension

variable [CompleteSpace A]

private lemma exists_pull : ∃ L : X →L[ℂ] Cplx A, ∀ a, L (F.i a) = Cplx.ofReal a := by
  let L := Cplx.lift F.i
  have inj : Function.Injective L := by
    intro z w h
    unfold L at h
    rw [Cplx.lift_apply, Cplx.lift_apply] at h
    exact Cplx.ext (by rw [← F.real z.re z.im, h, F.real])
      (by rw [← F.imag z.re z.im, h, F.imag])
  have surj : Function.Surjective L := by
    intro x
    exact ⟨⟨F.re x, F.im x⟩, (Cplx.lift_apply ..).trans (F.split x)⟩
  let e := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  refine ⟨e.symm.toContinuousLinearMap, fun a => e.symm_apply_eq.mpr ?_⟩
  exact (Cplx.lift_ofReal F.i a).symm

private def pull := F.exists_pull.choose

private lemma pull_i (a) : F.pull (F.i a) = Cplx.ofReal a := F.exists_pull.choose_spec a

private def extend (f : A → B) (x : X) : Y :=
  Cplx.lift G.i (Cplx.extend f (F.pull x))

private lemma extend_i (f : A → B) (a : A) :
    F.extend G f (F.i a) = G.i (f a) := by
  rw [extend, F.pull_i, Cplx.extend_ofReal, Cplx.lift_ofReal]

private lemma hol [CompleteSpace B] {f : A → B} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℂ (F.extend G f) 0 := by
  unfold extend
  cd [(AnalyticAt.extend hf)]
  rw [map_zero, Cplx.ofReal_zero]

end extension

private lemma skew [CompleteSpace A] (ω : A →L[ℝ] A →L[ℝ] ℝ)
    (h : ∀ x y, ω x y = -ω y x) :
    ∃ K : Skew X, ∀ x y : A, K.ω (F.i x) (F.i y) = ω x y := by
  let e := Cplx.realEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let w := Cplx.mapBilin ω
  let b := (ContinuousLinearMap.compL ℂ X _ _ e).comp (w.bilinearComp F.pull F.pull)
  have defn x y : b x y = e (w (F.pull x) (F.pull y)) := rfl
  have s (z t : Cplx A) : w z t = -w t z := by
    apply Cplx.ext
    · simp only [w, Cplx.re_mapBilin, Cplx.re_neg]
      vector [h]
    · simp only [w, Cplx.im_mapBilin, Cplx.im_neg]
      vector [h]
  have skew x y : b x y = -b y x := by rw [defn, defn, s, map_neg]
  refine ⟨⟨b, skew⟩, fun x y => (defn (F.i x) (F.i y)).trans ?_⟩
  unfold w
  rw [F.pull_i, F.pull_i, Cplx.mapBilin_ofReal]
  exact Cplx.realEquiv_ofReal _

private def line (x : X) (t : ℂ) : X := F.i (F.re x) + t • F.i (F.im x)

/-- Propagation of zeros with a side condition (later: the graph of
phase differentiation). -/
private lemma vanish {f : X → ℂ} (hf : AnalyticAt ℂ f 0)
    {Q : A → Prop} {P : X → Prop}
    (h : ∀ᶠ a in 𝓝 (0 : A), Q a → f (F.i a) = 0)
    (hp : ∀ x, P x → ∀ t : ℝ, Q (F.re x + t • F.im x)) :
    ∀ᶠ x in 𝓝 (0 : X), P x → f x = 0 := by
  have hc : Continuous (Function.uncurry F.line) :=
    (F.i.continuous.comp (F.re.continuous.comp continuous_fst)).add
      (continuous_snd.smul (F.i.continuous.comp (F.im.continuous.comp continuous_fst)))
  have hL : ∀ᶠ x in 𝓝 0, ∀ t ∈ Metric.closedBall 0 1, AnalyticAt ℂ f (F.line x t) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t _
    have ht := hc.tendsto (0, t)
    rw [show Function.uncurry F.line (0, t) = 0 by simp [Function.uncurry, line]] at ht
    exact ht.eventually hf.eventually_analyticAt
  have hr := F.re.continuous.tendsto 0
  rw [map_zero] at hr
  filter_upwards [hL, hr.eventually h.eventually_nhds] with x ha hz hP
  have hℓ (t) : AnalyticAt ℂ (F.line x) t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  suffices hs : EqOn (f ∘ F.line x) (fun _ => 0) (Metric.closedBall 0 1) by
    simpa [line, F.split] using hs (show I ∈ Metric.closedBall 0 1 by simp)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun t ht => (ha t ht).comp (hℓ _)) (fun _ _ => analyticAt_const)
    (convex_closedBall _ _).isPreconnected (Metric.mem_closedBall_self zero_le_one) ?_
  have h₀ : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => Complex.ofReal_ne_zero.mpr h)
  apply h₀.frequently
  apply Eventually.frequently
  have hT : Tendsto (fun t : ℝ => F.re x + t • F.im x) (𝓝[≠] 0) (𝓝 (F.re x)) := by
    have c : Continuous (fun t : ℝ => F.re x + t • F.im x) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  filter_upwards [hT.eventually hz] with t ht
  simpa only [Function.comp_apply, line, Complex.coe_smul, map_add, map_smul]
    using ht (hp x hP t)

end Form

open RealData

/-! ## Complexification of the system -/

variable {M B X Y : Type} [FastBox M] [FastBox B] [CB X] [CB Y]

namespace Form

private def vec (G : Form B Y) : Form (Vec B) (V Y) := scalar.prod G
private def par (F : Form M X) : Form (Par M) (Param X) := F.vec.prod scalar

private lemma i_vec (G : Form B Y) (y : Vec B) : G.vec.i y = ((y.1 : ℂ), G.i y.2) := rfl

private lemma i_par (F : Form M X) (u : Par M) : F.par.i u = (F.vec.i u.1, (u.2 : ℂ)) := rfl

private lemma i_den (F : Form M X) (u : Par M) : den (F.par.i u) = gap u := by
  simp [den, D, gap, i_par, i_vec]

private lemma i_scale (G : Form B Y) (F : Form M X) (u : Par M) (y : Vec B) :
    scale (den (F.par.i u) ^ 4) (G.vec.i y) = G.vec.i (unpack u y) := by
  rw [i_den, i_vec, i_vec, scale_apply]
  simp [unpack]

end Form

private structure Extends (S : System M B) (F : Form M X) (G : Form B Y) (C : Model X Y) :
    Prop where
  k (x) : C.k (F.vec.i x) = S.k x
  eq (u : Par M) (y : Vec B) (t : Phase) :
    C.G ((F.par.i u).1, (F.par.i u).2, G.vec.i y) t = G.vec.i (S.G u y t)

namespace Extends

variable {S : System M B} {F : Form M X} {G : Form B Y} {C : Model X Y}

private def R (C : Model X Y) (u : Param X) (y : Loop (V Y)) :=
  rescale (den u ^ 4) (C.run (u, y))

-- Multiply the identity by D so we can state it without D ≠ 0.
private def obstruction (C : Model X Y) (K : Skew (V Y))
    (z : Param X × Loop (V Y) × Loop (V Y)) :=
  den z.1 * (K.pair (R C z.1 z.2.1) (rescale (den z.1 ^ 4) z.2.2) -
    avgA (R C z.1 z.2.1))

private lemma analytic (C : Model X Y) (K : Skew (V Y)) :
    AnalyticAt ℂ (obstruction C K) 0 := by
  unfold obstruction R
  cd [@hol_den, @rescale_hol, C.hol_run]
  rfl

private lemma via_potential {K : Skew (V Y)} (r t : Loop (V Y))
    (pot : ℝ → ℝ) (period : pot (2 * π) = pot 0)
    (hd : ∀ s : ℝ, HasDerivAt (fun x => (pot x : ℂ)) (K.ω (r s) (t s) - (r s).1) s) :
    K.pair r t - avgA r = 0 := by
  have e : avgA r = avg (mapLoop (ContinuousLinearMap.fst ℂ ℂ Y) r) :=
    (avg_map (ContinuousLinearMap.fst ..) r).symm
  rw [K.pair_def, e, ← map_sub]
  exact avg_exact (fun x => (pot x : ℂ)) (congrArg _ period) hd

private lemma eval_R (h : Extends S F G C) :
    ∀ᶠ a : Par M × Loop (Vec B) in 𝓝 0, ∀ t : Phase,
      R C (F.par.i a.1) (G.vec.loop.i a.2) t = G.vec.i (S.field a.1 (a.2 t) t) := by
  let L := F.par.i.prodMap G.vec.loop.i
  have ht := L.continuous.tendsto 0
  rw [map_zero] at ht
  filter_upwards [ht.eventually C.run_eq] with ⟨u, y⟩ hr t
  have eq : C.run (F.par.i u, G.vec.loop.i y) t = G.vec.i (S.G u (y t) t) :=
    (hr t).trans (h.eq u (y t) t)
  change scale (den (F.par.i u) ^ 4) (C.run (F.par.i u, G.vec.loop.i y) t) = _
  rw [eq, G.i_scale F]
  rfl

private def domain (F : Form M X) (G : Form B Y) :=
  F.par.prod (G.vec.loop.prod G.vec.loop)

private lemma obstruction_real (h : Extends S F G C) (he : S.IsExact)
    {K : Skew (V Y)} (hK : ∀ x y, K.ω (G.vec.i x) (G.vec.i y) = S.ω x y) :
    ∀ᶠ z in 𝓝 0, Turns z.2.1 z.2.2 → obstruction C K ((domain F G).i z) = 0 := by
  have ht : Tendsto (fun z : Par M × Loop (Vec B) × Loop (Vec B) => (z.1, z.2.1))
      (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_snd.fst).tendsto _
  filter_upwards [ht.eventually h.eval_R, he] with ⟨u, y, v⟩ hr he turn
  change obstruction C K (F.par.i u, G.vec.loop.i y, G.vec.loop.i v) = 0
  unfold obstruction
  dsimp only
  by_cases hd : gap u = 0
  · rw [F.i_den, hd, Complex.ofReal_zero, zero_mul]
  obtain ⟨pot, period, hs⟩ := he hd turn
  refine mul_eq_zero_of_right _ (via_potential _ _ pot period (fun s => ?_))
  have hv : rescale (den (F.par.i u) ^ 4) (G.vec.loop.i v) s =
      G.vec.i (unpack u (v s)) := G.i_scale F u _
  rw [hr, hv, hK, G.i_vec, ← Complex.ofReal_sub]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hs s)

private lemma turn_real {y v : Loop (V Y)} (turn : Turns y v) (G : Form B Y) (t : ℝ) :
    Turns (G.vec.loop.re y + t • G.vec.loop.im y) (G.vec.loop.re v + t • G.vec.loop.im v) :=
  fun s => (G.vec.re + t • G.vec.im).hasFDerivAt.comp_hasDerivAt s (turn s)

private lemma tangent (h : Extends S F G C) (he : S.IsExact)
    {K : Skew (V Y)} (hK : ∀ x y, K.ω (G.vec.i x) (G.vec.i y) = S.ω x y) :
    ∀ᶠ z : Param X × Loop (V Y) × Loop (V Y) in 𝓝 0,
      den z.1 ≠ 0 → Turns z.2.1 z.2.2 →
      K.Tangent (rescale (den z.1 ^ 4) z.2.2) (R C z.1 z.2.1) := by
  have hv := (domain F G).vanish (analytic C K) (P := fun z => Turns z.2.1 z.2.2)
    (Q := fun z => Turns z.2.1 z.2.2)
    (h.obstruction_real he hK)
    (fun _ turn t => turn_real turn G t)
  filter_upwards [hv] with z hz hd turn
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (hz turn)).resolve_left hd)).symm

end Extends

/-- Extend an exact real system and apply `Exact.disk`. -/
private lemma complexify (S : System M B) (he : S.IsExact) (F : Form M X) (G : Form B Y) :
    ∃ C : Model X Y, Extends S F G C ∧ C.Disk := by
  let k := F.vec.extend Form.scalar S.k
  let P := F.par.prod G.vec
  let f := P.extend G S.f
  let H := P.extend G.vec.loop S.H
  have hk : AnalyticAt ℂ k 0 := F.vec.hol _ S.analytic_k
  have hf : AnalyticAt ℂ f 0 := P.hol _ S.analytic_f
  have hH : AnalyticAt ℂ H 0 := P.hol _ S.analytic_H
  have ek x : k (F.vec.i x) = S.k x := F.vec.extend_i Form.scalar _ _
  have ef (u) (y) : f (F.par.i u, G.vec.i y) = G.i (S.f (u, y)) :=
    P.extend_i G _ (u, y)
  have eH (u) (y) : H (F.par.i u, G.vec.i y) = G.vec.loop.i (S.H (u, y)) :=
    P.extend_i G.vec.loop _ (u, y)
  clear_value k f H
  let C : Model X Y := {
    a := S.k 0
    k := k
    G := fun z => pureB (f ((z.1, z.2.1), z.2.2)) +
      den (z.1, z.2.1) ^ 4 • H ((z.1, z.2.1), z.2.2)
    pos := S.pos
    value := by simpa only [map_zero] using ek 0
    hol_k := hk
    hol_G := by
      cd [hf, hH, @hol_den]
      all_goals rfl }
  have h : Extends S F G C := by
    refine ⟨ek, fun u y t => ?_⟩
    change (pureB (f (F.par.i u, G.vec.i y)) +
      den (F.par.i u) ^ 4 • H (F.par.i u, G.vec.i y)) t = _
    rw [ef, F.i_den, ← Complex.ofReal_pow, eH, System.G, map_add, map_smul,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, Complex.coe_smul,
      G.i_vec (0, S.f (u, y)), Complex.ofReal_zero]
    rfl
  obtain ⟨K, hK⟩ := G.vec.skew S.ω S.skew
  refine ⟨C, h, Exact.disk { f := fun z => f (z.1, 0, z.2)
                             H := fun z => H (z.1, 0, z.2)
                             K := K
                             hol_f := ?_
                             hol_H := ?_
                             trace_eq := fun _ _ => rfl
                             tangent := h.tangent he hK }⟩
  · cd [hf]
    rfl
  · cd [hH]
    rfl

/-! ## Matching the real trajectory -/

private lemma phase_speed {f : ℝ → ℝ}
    (h : ∀ t ≥ 0, HasDerivWithinAt f 1 (Ici 0) t) {t} (ht : 0 ≤ t) :
    f t = t + f 0 := by
  have bound : ‖(f t - t) - (f 0 - 0)‖ ≤ 0 - 0 := by
    refine variation (f := fun s => f s - s) (g := fun _ => 0) ht (fun s hs => ?_)
    exact ⟨_, _, ((h s hs.1).sub (hasDerivAt_id' s).hasDerivWithinAt).mono
      (fun _ hu => hu.1), (hasDerivAt_const s _).hasDerivWithinAt, by simp⟩
  simpa only [sub_zero, norm_le_zero_iff, sub_eq_zero, sub_eq_iff_eq_add', add_zero] using bound

private lemma agrees {S : System M B} {F : Form M X} {G : Form B Y} {C : Model X Y}
    {P : Patch C} {δ : ℝ} (hr : P.r ≤ δ) (h : Extends S F G C)
    {x : ℝ × M} {b : B} {y : ℝ → Vec B}
    (hs : P.InSector (F.vec.i x) (G.i b)) (hb : ‖G.i b‖ < P.r / 2)
    (hw : 0 ≤ x.1) (hk : 0 < S.k x) (he : S.End δ P.c P.ψ x b y) :
    P.forecast (F.vec.i x) (G.i b) = G.vec.i (y P.c) := by
  obtain ⟨yc, yt, φ, hψ, hφ, dy⟩ := he
  let p (t) := (P.p (F.vec.i x) t).re
  have p₀ : p 0 = P.c := by simp only [p, Patch.p, contour_zero, Complex.ofReal_re]
  have adm t (ht : 0 ≤ t) : Adm C.a P.c (S.k x) x.1 t := by
    rw [← h.k]
    exact (hs.valid ht).toAdm
  have real t (ht : 0 ≤ t) : P.p (F.vec.i x) t = p t := by
    unfold p Patch.p
    rw [h.k]
    exact (adm t ht).ofReal.symm
  have maps : MapsTo p (Ici 0) (Ioc x.1 P.c) := by
    intro t ht
    unfold p Patch.p
    rw [h.k]
    exact (adm t ht).right
  have vel_eq t (ht : 0 ≤ t) : P.v (F.vec.i x) t = S.v x (p t) := by
    rw [Patch.v, h.k, real t ht, vel, D, System.v, gap]
    push_cast
    rfl
  have dp t (ht : 0 ≤ t) : HasDerivAt p (S.v x (p t)) t := by
    have h' := deriv_re (hs.valid ht).deriv_p
    rw [vel_eq t ht, Complex.ofReal_re] at h'
    exact h'
  have phase t (ht : 0 ≤ t) : φ (p t) = t + P.ψ := by
    rw [← hψ, ← p₀]
    refine phase_speed (f := φ ∘ p) (fun s hs => ?_) ht
    have d := (hφ _ (maps hs)).comp s (dp s hs).hasDerivWithinAt maps
    have hg : 0 < gap (x, p s) := by
      change 0 < (p s ^ 2 - x.1 ^ 2) / 2
      est [(maps hs).1, hw]
    have hv : S.v x (p s) ≠ 0 := neg_ne_zero.mpr (mul_pos hk (pow_pos hg _)).ne'
    rwa [inv_mul_cancel₀ hv] at d
  have plim : Tendsto p atTop (𝓝[>] x.1) := by
    have hl : Tendsto (P.p (F.vec.i x)) atTop (𝓝 (x.1 : ℂ)) :=
      Adm.tendsto C.pos (fun _ ht => (hs.valid ht).toAdm)
    exact tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_re.tendsto _).comp hl,
        (eventually_ge_atTop 0).mono (fun _ ht => (maps ht).1)⟩
  let z := G.vec.i ∘ y ∘ p
  have z₀ : z 0 = G.vec.i (y P.c) := by simp only [z, Function.comp_apply, p₀]
  rw [← z₀]
  refine hs.agrees hb (y := z) ?_ ?_ ?_
  · exact G.vec.i.continuous.comp_continuousOn
      (yc.comp (fun t ht => (dp t ht).continuousAt.continuousWithinAt) maps)
  · have hz := (G.vec.i.continuous.tendsto _).comp (yt.comp plim)
    rwa [G.i_vec, Complex.ofReal_zero] at hz
  intro t ht hsmall
  have small : ‖y (p t)‖ ≤ δ := (G.vec.norm _).symm.trans_le (hsmall.trans hr)
  have d := (dy _ (maps ht) small).scomp t (dp t ht).hasDerivWithinAt maps
  rw [phase t ht] at d
  have dz := G.vec.i.hasFDerivAt.comp_hasDerivWithinAt t d
  have scale_i s (hs : 0 ≤ s) v : scale (P.d (F.vec.i x) s) (G.vec.i v) =
      G.vec.i (unpack (x, p s) v) := by
    rw [Patch.d, real s hs]
    exact G.i_scale F (x, p s) v
  have rhs (θ : Phase) : C.G (F.vec.i x, P.p (F.vec.i x) t, z t) θ =
      G.vec.i (S.G (x, p t) (y (p t)) θ) := by
    rw [real t ht]
    exact h.eq (x, p t) _ θ
  unfold Patch.Step Patch.g
  rw [rhs, map_smul, scale_i t ht, vel_eq t ht, Complex.coe_smul, ← map_smul]
  exact dz.congr (fun s hs => scale_i s hs _) (scale_i t ht _)

/-! ## Prediction theorem -/

namespace RealData.System

private def Predict (S : System M B) (δ c ψ : ℝ) : Prop :=
  ∃ f : ℝ × M × B → Vec B, QA 3 f 0 ∧
    ∀ᶠ t in qaNhds 0, ∀ y, S.End δ c ψ (t.1, t.2.1) t.2.2 y → f t = y c

private lemma predictPatch [QALaws] {S : System M B} {F : Form M X} {G : Form B Y}
    {C : Model X Y} (P : Patch C) (h : Extends S F G C) (hd : C.Disk)
    {δ : ℝ} (hr : P.r ≤ δ) : Predict S δ P.c P.ψ := by
  let U (t : ℝ × M × B) := (t.1, t.2.1)
  let Bc (t : ℝ × M × B) := (F.i t.2.1, G.i t.2.2)
  have q : QA 3 Bc 0 := by
    refine QA.of_analyticAt (by decide) ?_
    unfold Bc
    cd
  have q' : QA 3 (fun t : ℝ × M × B => P.forecast (F.vec.i (U t)) (G.i t.2.2)) 0 := by
    refine QA.comp (g := fun v => P.forecast (v.1, v.2.1) v.2.2) ?_ q
    have eq : Bc (0, 0) = 0 := Prod.ext (map_zero _) (map_zero _)
    rw [eq]
    exact P.qa hd
  refine ⟨_, q'.analytic_comp (G.vec.re.analyticAt _), ?_⟩
  have hu : Tendsto U (qaNhds 0) (𝓝 0) :=
    ((continuous_fst.prodMk continuous_snd.fst).tendsto (0,0)).mono_left nhdsWithin_le_nhds
  have hk := hu.eventually (S.analytic_k.continuousAt.eventually (lt_mem_nhds S.pos))
  let r := min (P.c / 10) (P.r / 2)
  have hp : 0 < r := lt_min (by est [P.c_pos]) (half_pos P.r_pos)
  have hs : Metric.ball 0 r ∈ qaNhds (0 : M × B) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hp)
  filter_upwards [hk, hs, self_mem_nhdsWithin] with t hk hs (hw : 0 ≤ t.1) y he
  have ht := mem_ball_zero_iff.mp hs
  rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff] at ht
  have hb : ‖G.i t.2.2‖ < P.r / 2 :=
    (G.norm _).trans_lt (ht.2.2.trans_le (min_le_right ..))
  have inside : P.InSector (F.vec.i (U t)) (G.i t.2.2) := by
    rw [F.i_vec]
    refine ⟨?_, ?_, ?_, hb.le⟩
    · change ‖(t.1 : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact ht.1.le.trans (min_le_left ..)
    · change 5 / 6 * ‖(t.1 : ℂ)‖ ≤ t.1
      rw [Complex.norm_real, Real.norm_of_nonneg hw]
      est [hw]
    · exact (F.norm _).trans_le (ht.2.1.le.trans ((min_le_right ..).trans
        (half_le_self P.r_pos.le)))
  rw [agrees hr h inside hb hw hk he, G.vec.left]

/-- For every sufficiently small cut `c` and every phase reference `ψ`,
there is an index-3 quasianalytic function predicting any `End`'s cut
value, locally at zero parameters and zero speed, including the
boundary. -/
public theorem predict [QALaws] (S : System M B) (he : S.IsExact) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ ψ, ∃ f : ℝ × M × B → Vec B, QA 3 f 0 ∧
      ∀ᶠ t in qaNhds 0, ∀ y, S.End δ c ψ (t.1, t.2.1) t.2.2 y → f t = y c := by
  obtain ⟨C, h, hd⟩ := complexify S he (Form.canonical M) (Form.canonical B)
  filter_upwards [C.patch hδ] with c hc ψ
  obtain ⟨P, rfl, rfl, hr⟩ := hc ψ
  exact predictPatch P h hd hr

end RealData.System
end OAI.MathematicalPhysics.NewtonianGravity.Two.Sector
