module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

open Stabilization

/-!
# Second-order paths for the vacuum operator

Using Einstein covariance to gauge-adjust periodic metric variations
through second order. This works even with a non-periodic second
variation.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

/-!
## Second-order paths

Dividing out a path parameter with one derivative loss. For jointly regular
fields we can read pointwise Taylor coefficients as regular fields. Simple
calculus of errors o(t²) for second-order expansions.
-/

@[expose] public section

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def diffQ (f : ℝ → E) (t : ℝ) : E :=
  if t = 0 then deriv f 0 else t⁻¹ • (f t - f 0)

theorem diffQ_zero (f : ℝ → E) : diffQ f 0 = deriv f 0 := ite_eq_left rfl

theorem smul_diffQ (f : ℝ → E) (t : ℝ) : t • diffQ f t = f t - f 0 := by
  by_cases ht : t = 0
  · rw [ht, zero_smul, sub_self]
  · rw [diffQ, ite_eq_right ht, smul_inv_smul₀ ht]

/-- Second order remainder, including the second coefficient at zero. -/
def q2 (f : ℝ → E) := diffQ (diffQ f)

theorem expand (f : ℝ → E) (t : ℝ) :
    f t = f 0 + t • deriv f 0 + t^2 • q2 f t := by
  rw [q2, sq, mul_smul, smul_diffQ, diffQ_zero, smul_sub, smul_diffQ]
  abel

variable {F : ℝ → Z → E} {z : Z}

theorem cd_diffQ [CompleteSpace E] {m : ℕ∞ω}
    (hf : ContDiffAt ℝ (m+1) (fun p : ℝ × Z => F p.1 p.2) (0,z)) (hm : m ≠ ω) :
    ContDiffAt ℝ m (fun p : ℝ × Z => diffQ (fun t => F t p.2) p.1) (0,z) := by
  let f (p : ℝ × Z) := F p.1 p.2
  let g (p : ℝ × Z) := ((0 : ℝ), p.2)
  have hg : ContDiffAt ℝ m g (0,z) := contDiffAt_const.prodMk contDiffAt_snd
  have ht : TendsCOn (m+1) (pure ()) (fun _ => f) f (segment ℝ (g (0,z)) (0,z)) := by
    rw [show g (0,z) = (0,z) from rfl, segment_same]
    rintro _ rfl
    exact hf.tendsCAt
  have hs : ContDiffAt ℝ m (fun p => segDeriv f (g p) p (1,0)) (0,z) :=
    (hg.tendsCAt.segDeriv tendsCAt_id ht le_rfl hm).contDiffAt.clm_apply contDiffAt_const
  apply hs.congr_of_eventuallyEq
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    ((hf.of_le (show 1 ≤ m + 1 from le_add_self)).eventually (by decide))
  filter_upwards [Metric.ball_mem_nhds (0,z) hr,
    hg.continuousAt (Metric.ball_mem_nhds (g (0,z)) hr)] with ⟨t,y⟩ hp h0
  by_cases h : t = 0
  · subst t
    change diffQ _ 0 = segDeriv f (0,y) (0,y) _
    rw [diffQ_zero, segDeriv_self]
    have hp' : HasDerivAt (fun s => (s,y)) (1,0) (0 : ℝ) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ y)
    exact ((hr' hp).differentiableAt_one.hasFDerivAt.comp_hasDerivAt _ hp').deriv
  · apply smul_right_injective E h
    have he : t • ((1,0) : ℝ × Z) = (t,y) - (0,y) := by
      ext <;> simp
    dsimp only
    rw [smul_diffQ, ← map_smul, he]
    exact (segDeriv_apply_sub (Φ := f) (u := (0,y)) (fun p hp' =>
      hr' ((convex_ball _ _).segment_subset h0 hp hp'))).symm

theorem cd_q2 [CompleteSpace E] (n : ℕ)
    (hf : ContDiffAt ℝ (n+2) (fun p : ℝ × Z => F p.1 p.2) (0,z)) :
    ContDiffAt ℝ n (fun p : ℝ × Z => q2 (fun t => F t p.2) p.1) (0,z) :=
  cd_diffQ (F := fun t z => diffQ (fun s => F s z) t)
    (cd_diffQ (F := F) (by simpa only [add_assoc, one_add_one_eq_two] using hf) (by simp)) (by simp)

variable {f g : ℝ → E}

def Tiny (f : ℝ → E) : Prop :=
  Tendsto (fun t => (t^2)⁻¹ • f t) (𝓝[≠] 0) (𝓝 0)

theorem tiny_iff (hf : f 0 = 0) : Tiny f ↔ f =o[𝓝 0] fun t => t^2 := by
  have hc := continuousAt_iff_punctured_nhds (f := fun t => (t^2)⁻¹ • f t) (a := 0)
  rw [ContinuousAt, hf, smul_zero] at hc
  rw [Tiny, ← hc, tendsto_zero_iff_norm_tendsto_zero,
    ← Asymptotics.isLittleO_norm_left, Asymptotics.isLittleO_iff_tendsto]
  · simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_sq, div_eq_inv_mul]
  · intro t ht
    rw [sq_eq_zero_iff] at ht
    rw [ht, hf, norm_zero]

theorem Tiny.combine {h : ℝ → E}
    (hf : Tiny (fun t => f t - g t)) (hg : Tiny (fun t => g t - h t)) :
    Tiny (fun t => f t - h t) := by
  simpa only [Tiny, ← smul_add, sub_add_sub_cancel, zero_add] using Tendsto.add hf hg

theorem Tiny.flip (hf : Tiny (fun t => f t - g t)) :
    Tiny (fun t => g t - f t) := by
  simpa only [Tiny, ← smul_neg, neg_sub, neg_zero] using Tendsto.neg hf

theorem Tiny.congr (hf : Tiny f) (h : f =ᶠ[𝓝 0] g) : Tiny g := by
  apply Tendsto.congr' _ hf
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  rw [ht]

theorem Tiny.map {φ : E → Z} {x : E} (ht : Tiny (fun t => f t - g t))
    (hf : Tendsto f (𝓝 0) (𝓝 x)) (hg : Tendsto g (𝓝 0) (𝓝 x))
    (hp : ContDiffAt ℝ 1 φ x) :
    Tiny (fun t => φ (f t) - φ (g t)) := by
  have := hp.tendsCAt.tendsto_smul_sub (hg.mono_left nhdsWithin_le_nhds)
    (hf.mono_left nhdsWithin_le_nhds) ht
  rwa [map_zero] at this

theorem tiny_of_sq (hg : Tendsto g (𝓝 0) (𝓝 0)) (he : f =ᶠ[𝓝 0] fun t => t^2 • g t) :
    Tiny f := by
  apply (hg.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht h
  rw [h, inv_smul_smul₀ (pow_ne_zero _ ht)]

theorem tiny_expand (hf : ContinuousAt (q2 f) 0) :
    Tiny (fun t => f t - (f 0 + t • deriv f 0 + t^2 • q2 f 0)) := by
  apply tiny_of_sq (tendsto_sub_nhds_zero_iff.mpr hf)
  refine .of_forall fun t => ?_
  dsimp only
  rw [expand f t, add_sub_add_left_eq_sub, smul_sub]

theorem Tiny.sq (ht : Tiny f) (h0 : f 0 = 0) (t : ℝ) : f t = t^2 • q2 f t := by
  have hd : HasDerivAt f 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [h0, smul_zero, sub_zero]
    refine ((tiny_iff h0).mp ht).trans ?_
    rw [Asymptotics.isLittleO_iff_tendsto (fun t (h : t = 0) => by rw [h]; simp)]
    simp only [pow_two, mul_self_div_self]
    exact tendsto_id
  rw [expand f t, h0, hd.deriv, smul_zero, zero_add, zero_add]

theorem Tiny.q2_zero (ht : Tiny f) (h0 : f 0 = 0)
    (hc : ContinuousAt (q2 f) 0) : q2 f 0 = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (continuousAt_iff_punctured_nhds.mp hc) ht
  filter_upwards [self_mem_nhdsWithin] with t htt
  rw [ht.sq h0 t, inv_smul_smul₀ (pow_ne_zero _ htt)]

variable [CompleteSpace E]

theorem continuousAt_q2
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × Z => F p.1 p.2) (0,z)) :
    ContinuousAt (fun p : ℝ × Z => q2 (fun t => F t p.2) p.1) (0,z) :=
  (cd_q2 (F := F) 0 (by simpa only [Nat.cast_zero, zero_add])).continuousAt

theorem continuousAt_q2_slice
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × Z => F p.1 p.2) (0,z)) :
    ContinuousAt (q2 (fun t => F t z)) 0 :=
  (continuousAt_q2 hf).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

theorem tiny_moving {φ : ℝ → Z} (hp : Tendsto φ (𝓝 0) (𝓝 z))
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × Z => F p.1 p.2) (0,z))
    (ht : ∀ y, Tiny (fun t => F t y)) (h0 : ∀ y, F 0 y = 0) :
    Tiny (fun t => F t (φ t)) := by
  have h := (continuousAt_q2 hf).tendsto.comp (tendsto_id.prodMk_nhds hp)
  rw [(ht z).q2_zero (h0 z) (continuousAt_q2_slice hf)] at h
  exact tiny_of_sq h (.of_forall fun t => (ht _).sq (h0 _) t)

end

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

/-!
## Pointwise two-jets in the expansion parameter

On sufficiently regular curves of metrics, equality of pointwise
two-jets in the parameter implies the same for the vacuum operators.
We set up a convenient form of this calculation to test `JetOK`
by comparison with an auxiliary metric curve.
-/

@[expose] public section

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {F F' : ℝ → X → E}

theorem cd_slice {t : ℝ} {z : X}
    (hf : ContDiffAt ℝ n (Function.uncurry F) (t,z)) :
    ContDiffAt ℝ n (F t) z :=
  hf.comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem tends_line {t : ℝ} {z : X}
    (hf : ContDiffAt ℝ n (Function.uncurry F) (t,z)) :
    Tendsto (fun t => F t z) (𝓝 t) (𝓝 (F t z)) :=
  hf.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {p : A × X} {F : A → X → E}

theorem cd_pd
    (hf : ContDiffAt ℝ (n+1) (Function.uncurry F) p) (i) :
    ContDiffAt ℝ n (Function.uncurry (fun t => pd i (F t))) p := by
  have h : ContDiffAt ℝ n (fun q : A × X => fderiv ℝ (F q.1) q.2) p :=
    .fderiv (f := fun q => F q.1)
      (hf.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd le_rfl
  exact h.clm_apply contDiffAt_const

theorem cd_j2
    (hf : ContDiffAt ℝ (n+2) (Function.uncurry F) p) :
    ContDiffAt ℝ n (Function.uncurry (fun t => WJ.j2 (F t))) p := by
  rw [← one_add_one_eq_two, ← add_assoc] at hf
  exact ((hf.of_le (le_self_add.trans le_self_add)).prodMk
    (contDiffAt_pi.mpr fun i => (cd_pd hf i).of_le le_self_add)).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => cd_pd (cd_pd hf j) i)

end

theorem tiny_j2 [CompleteSpace E]
    (hf : ∀ z, ContDiffAt ℝ 4 (Function.uncurry F) (0,z))
    (hg : ∀ z, ContDiffAt ℝ 4 (Function.uncurry F') (0,z))
    (h0 : F 0 = F' 0)
    (ht : ∀ z, Tiny (fun t => F t z - F' t z))
    (z : X) : Tiny (fun t => WJ.j2 (F t) z - WJ.j2 (F' t) z) := by
  let D t x := F t x - F' t x
  have d0 x : D 0 x = 0 := sub_eq_zero.mpr (congrFun h0 x)
  let R t x := q2 (fun s => D s x) t
  have hc x : ContDiffAt ℝ 2 (Function.uncurry R) (0,x) :=
    cd_q2 (F := D) 2 ((hf x).sub (hg x))
  have r0 : R 0 = 0 :=
    funext fun x => (ht x).q2_zero (d0 x) (tends_line (hc x))
  have jt : Tendsto (fun t => WJ.j2 (R t) z) (𝓝 0) (𝓝 0) := by
    have hj : ContDiffAt ℝ 0 (Function.uncurry (fun t => WJ.j2 (R t))) (0,z) :=
      cd_j2 (by rw [zero_add]; exact hc z)
    have := tends_line hj
    have j0 : WJ.j2 (R 0) z = 0 := by
      simpa only [zero_smul, ← r0] using EAlg.j2_smul 0 (R 0) z
    rwa [j0] at this
  apply tiny_of_sq jt
  have hh : Tendsto (fun t : ℝ => (t,z)) (𝓝 0) (𝓝 (0,z)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hh.eventually ((hf z).eventually (by decide)),
    hh.eventually ((hg z).eventually (by decide))] with t hf hg
  have hft := cd_slice (hf.of_le (by decide : 2 ≤ (4 : ℕ∞ω)))
  have hgt := cd_slice (hg.of_le (by decide : 2 ≤ (4 : ℕ∞ω)))
  have hj := EAlg.j2_add (show ContDiffAt ℝ 2 (F t - F' t) z from hft.sub hgt) hgt
  have hD : F t - F' t = t^2 • R t := funext fun x => (ht x).sq (d0 x) t
  rw [sub_add_cancel, hD, EAlg.j2_smul] at hj
  exact sub_eq_iff_eq_add.mpr hj

end

def poly (u h k : Ground G) (t : ℝ) := u + t • h + t^2 • k

theorem poly_zero (u h k) : poly u h k 0 = u := by simp [poly]

variable {u h k : Ground G} {n : ℕ}

theorem cd_poly (hu : u.Class n univ) (hh : h.Class n univ) (hk : k.Class n univ)
    {p : ℝ × X} :
    ContDiffAt ℝ n (fun p : ℝ × X => (poly u h k p.1).uncurry p.2) p :=
  (((hu.at trivial).comp p contDiffAt_snd).add
    (contDiffAt_fst.smul ((hh.at trivial).comp p contDiffAt_snd))).add
    ((contDiffAt_fst.pow 2).smul ((hk.at trivial).comp p contDiffAt_snd))

def curve (u h k : Ground G) (t : ℝ) : X → G :=
  gland .e (poly u h k t)

theorem curve_zero (u h k) : curve u h k 0 = gland .e u := by rw [curve, poly_zero]

theorem cd_curve (hu : u.Class n univ) (hh : h.Class n univ) (hk : k.Class n univ)
    {p : ℝ × X} :
    ContDiffAt ℝ n (Function.uncurry (curve u h k)) p :=
  Reduced.phys_cd ((seam_cd .e).comp p contDiffAt_snd) (cd_poly hu hh hk)

theorem jetOK_iff : JetOK u h k ↔
    ∀ z, Tiny (fun t => weft .e (poly u h k t) z - weft .e u z) :=
  forall_congr' fun z => (tiny_iff (by simp)).symm

section

variable (hu : u.Class 4 univ) (hh : h.Class 4 univ) (hk : k.Class 4 univ)
    (hg : ∀ z, Reduced.Good (u.uncurry z))
include hu hh hk hg

theorem jetOK_moving (hj : JetOK u h k) {φ : ℝ → X} {z}
    (hp : Tendsto φ (𝓝 0) (𝓝 z)) :
    Tiny (fun t => weft .e (poly u h k t) (φ t) - weft .e u (φ t)) := by
  refine tiny_moving (F := fun t z => weft .e (poly u h k t) z - weft .e u z)
    hp ?_ (jetOK_iff.mp hj) (fun z => by rw [poly_zero, sub_self])
  refine ContDiffAt.sub ?_ ((weft_cd .e (hu.at trivial) (hg z)).comp (0,z) contDiffAt_snd)
  unfold weft
  refine ein_cd contDiffAt_const (cd_j2 (F := curve u h k) (cd_curve hu hh hk)) ?_
  change (mat (curve u h k 0 z)).det ≠ 0
  rw [curve_zero]
  exact gland_det _ (hg z)

theorem jetOK_of_curve {F : ℝ → X → G}
    (hf : ∀ z, ContDiffAt ℝ 4 (Function.uncurry F) (0,z))
    (h0 : F 0 = gland .e u)
    (hclose : ∀ z, Tiny (fun t => curve u h k t z - F t z))
    (ht : ∀ z, Tiny (fun t => ein 0 (WJ.j2 (F t) z) - weft .e u z)) :
    JetOK u h k := by
  refine jetOK_iff.mpr fun z => Tiny.combine ?_ (ht z)
  have he := (curve_zero u h k).trans h0.symm
  have tj := tiny_j2 (fun _ => cd_curve hu hh hk) hf he hclose z
  unfold weft
  exact tj.map (φ := ein 0) (tends_line (cd_j2 (n := 2) (cd_curve hu hh hk)))
    (by rw [he]; exact tends_line (cd_j2 (n := 2) (hf z)))
    (ein_cd contDiffAt_const contDiffAt_id (by
      rw [curve_zero]
      exact gland_det _ (hg z)))

end

end

/-!
## Gauge covariance of periodic extensions

Given a two-jet, pull by the map id + εw. Return to reduced field
coordinates. The first coefficient acquires the Lie derivative. If we
had solved the vacuum equation through order two, we still have.
This follows directly by covariance and comparison of curves matching to
order two. No global diffeomorphism needed here.

For regularity of the new second coefficient, we allow two spare derivatives
on base and metric variations, but the diffeomorphism generator only needs
the usual one extra derivative.
-/

section

open _root_.Matrix Stabilization.Branching.EAlg.Reduced

local notation "M" => Mat 4 4
local notation "Data" => X × X × M

variable {u h k : Ground G} {w : Ground X} {z : X} {t P : ℝ}
    {n : ℕ} {D : Set (V 3)}

def dataW (w : Ground X) (z : X) : Data :=
  (z, w.uncurry z, jacmat w.uncurry z)

def move (t : ℝ) (d : Data) := d.1 + t • d.2.1

def jac (t : ℝ) (d : Data) := (1 : M) + t • d.2.2

def phi (w : Ground X) (t : ℝ) (z : X) := move t (dataW w z)

def pull (u h k : Ground G) (t : ℝ) (d : Data) :=
  pullMat (jac t d) *ᵥ curve u h k t (move t d)

def F (u h k : Ground G) (w : Ground X) (t : ℝ) (z : X) :=
  pull u h k t (dataW w z)

def raw (u h k : Ground G) (t : ℝ) (d : Data) :=
  mat ((Real.exp (seam .e d.1))⁻¹ • pull u h k t d)

def ret (u h k : Ground G) (t : ℝ) (d : Data) :=
  encode (raw u h k t d)

def U (u h k : Ground G) (w : Ground X) (t : ℝ) (z : X) :=
  ret u h k t (dataW w z)

def K (u h k : Ground G) (w : Ground X) : Ground G :=
  SmoothBranching.Ground.curry fun z => q2 (fun t => U u h k w t z) 0

theorem uncurry_K (u h k w z) :
    (K u h k w).uncurry z = q2 (fun t => U u h k w t z) 0 := by rw [K, uncurry_curry]

theorem move_zero (d) : move 0 d = d.1 := by rw [move, zero_smul, add_zero]

theorem jac_zero (d) : jac 0 d = 1 := by rw [jac, zero_smul, add_zero]

theorem phi_zero (w z) : phi w 0 z = z := move_zero (dataW w z)

theorem pull_zero (u h k d) : pull u h k 0 d = gland .e u d.1 := by
  rw [pull, move_zero, jac_zero, pullMat_one, one_mulVec, curve_zero]

theorem F_zero (u h k w) : F u h k w 0 = gland .e u :=
  funext fun _ => pull_zero ..

theorem raw_zero (u h k d) : raw u h k 0 d = decode (u.uncurry d.1) := by
  rw [raw, pull_zero, map_smul, mat_gland, inv_smul_smul₀ (Real.exp_ne_zero _)]

theorem U_zero (good : ∀ z, Good (u.uncurry z)) (h k w) : U u h k w 0 = u.uncurry := by
  funext z
  rw [U, ret, raw_zero, encode_decode (good _), dataW]

theorem cd_dataW (hw : w.Class (n+1) univ) : ContDiffAt ℝ n (dataW w) z :=
  contDiffAt_id.prodMk ((cd hw n (by omega)).prodMk
    ((hw.at trivial).jacmat (by rw [Nat.cast_add_one])))

section

variable {r : ℕ∞ω} {p : ℝ × Data}

theorem cd_move : ContDiffAt ℝ r (Function.uncurry move) p :=
  contDiffAt_snd.fst.add (contDiffAt_fst.smul contDiffAt_snd.snd.fst)

theorem cd_jac : ContDiffAt ℝ r (Function.uncurry jac) p :=
  contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_snd.snd.snd)

end

section

variable (hu : u.Class n univ) (hh : h.Class n univ) (hk : k.Class n univ)
    {p : ℝ × Data} {d : Data}
include hu hh hk

omit hu hh hk in
theorem cd_subst {Y : ℝ → Data → G} (hw : w.Class (n+1) univ)
    (hy : ContDiffAt ℝ n (Function.uncurry Y) (t,dataW w z)) :
    ContDiffAt ℝ n (Function.uncurry (fun t z => Y t (dataW w z))) (t,z) :=
  hy.comp (t,z) (f := fun p => (p.1, dataW w p.2))
    (contDiffAt_fst.prodMk ((cd_dataW hw).comp _ contDiffAt_snd))

omit hu hh hk in
theorem tends_data {Y : ℝ → Data → M}
    (hy : ContDiffAt ℝ n (Function.uncurry Y) (0,d)) :
    Tendsto (fun t => Y t d) (𝓝 0) (𝓝 (Y 0 d)) :=
  hy.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

theorem cd_pull : ContDiffAt ℝ n (Function.uncurry (pull u h k)) p :=
  (pullMat_cd cd_jac).matrix_mulVec
    ((cd_curve hu hh hk).comp p (contDiffAt_fst.prodMk cd_move))

theorem cd_F (hw : w.Class (n+1) univ) :
    ContDiffAt ℝ n (Function.uncurry (F u h k w)) (t,z) :=
  cd_subst (Y := pull u h k) hw (cd_pull hu hh hk)

theorem cd_raw : ContDiffAt ℝ n (Function.uncurry (raw u h k)) p :=
  mat.contDiff.comp_contDiffAt p ((((seam_cd .e).comp p contDiffAt_snd.fst).exp.inv
    (Real.exp_ne_zero _)).smul (cd_pull hu hh hk))

variable (good : ∀ z, Good (u.uncurry z))
include good

theorem cd_ret : ContDiffAt ℝ n (Function.uncurry (ret u h k)) (0,d) :=
  encode_cd (cd_raw hu hh hk)
    (show Sliced (raw _ _ _ 0 d) by rw [raw_zero, sliced_decode]; exact good _)

theorem cd_U (hw : w.Class (n+1) univ) :
    ContDiffAt ℝ n (Function.uncurry (U u h k w)) (0,z) :=
  cd_subst (Y := ret u h k) hw (cd_ret hu hh hk good)

/-- Recover pulled metric from the reduced path, for parameter small at a fixed point. -/
theorem recover (w z) : (fun t => phys (seam .e z) (U u h k w t z)) =ᶠ[𝓝 0]
    fun t => F u h k w t z := by
  let d := dataW w z
  have ht : Tendsto (fun t => raw u h k t d) (𝓝 0) (𝓝 (raw u h k 0 d)) :=
    tends_data (cd_raw hu hh hk)
  have hp : Sliced (raw u h k 0 d) := by rw [raw_zero, sliced_decode]; exact good _
  filter_upwards [ht.eventually_sliced hp (.of_forall fun _ => isSymm_mat _)] with t ht
  apply mat_injective
  rw [mat_phys, U, ret, decode_encode_sliced ht, raw, map_smul]
  exact smul_inv_smul₀ (Real.exp_ne_zero _) _

end

theorem class_K (hu : u.Class (n+2) univ) (hh : h.Class (n+2) univ) (hk : k.Class (n+2) univ)
    (hw : w.Class (n+1) univ) (good : ∀ z, Good (u.uncurry z)) :
    (K u h k w).Class n univ := by
  intro t _ x
  rw [K, uncurry_curry]
  have hret := cd_ret (d := dataW w (tx t x)) hu hh hk good
  rw [Nat.cast_add, Nat.cast_ofNat] at hret
  exact (cd_q2 n (F := ret u h k) hret).comp (tx t x) (f := fun z => (0,dataW w z))
    (contDiffAt_const.prodMk (cd_dataW hw))

section

theorem raw_eq (u h k t d) :
    raw u h k t d = Real.exp (seam .e (t • d.2.1)) •
      ((jac t d)ᵀ * decode ((poly u h k t).uncurry (move t d)) * jac t d) := by
  have he : seam .e (move t d) = seam .e d.1 + seam .e (t • d.2.1) := by
    rw [move, seam, seam, seam, Cyl.scaleLog, Cyl.scaleLog, Cyl.scaleLog,
      Pi.add_apply, mul_add, mul_add]
  rw [raw, pull, curve, map_smul, mat_pullMat, mat_gland,
    Matrix.mul_smul, Matrix.smul_mul, he, Real.exp_add, mul_smul,
    inv_smul_smul₀ (Real.exp_ne_zero _)]

theorem periodic_K {a} (hu : Function.Periodic u.uncurry a)
    (hh : Function.Periodic h.uncurry a) (hk : Function.Periodic k.uncurry a)
    (hw : Function.Periodic w.uncurry a) :
    Function.Periodic (K u h k w).uncurry a := by
  intro z
  have hj : jacmat w.uncurry (z+a) = jacmat w.uncurry z := by
    apply (matCL _ _).injective
    rw [matCL_jacmat, matCL_jacmat, periodic_fderiv hw z]
  have he (t) : U u h k w t (z+a) = U u h k w t z := by
    have hp : Function.Periodic (poly u h k t).uncurry a :=
      (hu.add (hh.smul t)).add (hk.smul (t^2))
    simp only [U, ret, raw_eq, move, jac, dataW, hw z, hj]
    rw [add_right_comm z, hp _]
  rw [uncurry_K, uncurry_K, funext he]

theorem vanishing_K (hz : h.uncurry z = 0) (hz' : k.uncurry z = 0)
    (hw : w.uncurry z = 0) (hj : jacmat w.uncurry z = 0) (good : Good (u.uncurry z)) :
    (K u h k w).uncurry z = 0 := by
  have he (t) : U u h k w t z = u.uncurry z := by
    have hp : (poly u h k t).uncurry z = u.uncurry z := by
      change u.uncurry z + t • h.uncurry z + t^2 • k.uncurry z = _
      rw [hz, hz', smul_zero, smul_zero, add_zero, add_zero]
    have hs : seam .e 0 = 0 := by simp [seam, Cyl.scaleLog]
    simp only [U, ret, raw_eq, move, jac, dataW, hw, hj, smul_zero, add_zero, hp, hs,
      Real.exp_zero, one_smul, transpose_one, one_mul, mul_one, encode_decode good]
  have hd : diffQ (fun _ => u.uncurry z) = fun _ => 0 := by
    funext t
    simp [diffQ]
  rw [uncurry_K, q2, funext he, diffQ_zero, hd, deriv_const]

theorem outside_jac (hw : Supported D n w) (hD : IsOpen D) (hz : sp z ∈ D) :
    jacmat w.uncurry z = 0 := by
  have he : w.uncurry =ᶠ[𝓝 z] 0 :=
    Filter.eventuallyEq_of_mem ((hD.preimage continuous_sp).mem_nhds hz) hw.eqZero
  apply (matCL _ _).injective
  rw [matCL_jacmat, he.fderiv_eq, fderiv_zero, map_zero]
  rfl

theorem periodic_via_tx {E : Type} (v : Ground E) :
    Function.Periodic v P ↔ Function.Periodic v.uncurry (tx P 0) := by
  rw [periodic_iff]
  constructor
  · intro h z
    rw [← congrFun (advance_uncurry _ _) z, h]
  · intro h
    apply ext_field
    rw [advance_uncurry]
    exact funext h

end

theorem cycle_K (hu : Background P D (n+2) u) (hh : Cycle P D (n+2) h)
    (hk : Cycle P D (n+2) k) (hw : Cycle P D (n+1) w) :
    Cycle P D n (K u h k w) := by
  refine ⟨⟨class_K hu.regular hh.regular hk.regular hw.regular hu.good, per_iff.mpr (fun i =>
    periodic_K (per_iff.mp hu.per i) (per_iff.mp hh.per i)
      (per_iff.mp hk.per i) (per_iff.mp hw.per i)), ?_⟩, ?_⟩
  · intro t x hx
    have hz : sp (tx t x) ∈ D := by rwa [sp_tx]
    rw [← uncurry_tx (K _ _ _ _) t x]
    exact vanishing_K (hh.toSupported.eqZero hz) (hk.toSupported.eqZero hz)
      (hw.toSupported.eqZero hz) (outside_jac hw.toSupported hu.isOpen hz) (hu.good _)
  · rw [periodic_via_tx]
    exact periodic_K ((periodic_via_tx _).mp hu.periodic) ((periodic_via_tx _).mp hh.periodic)
      ((periodic_via_tx _).mp hk.periodic) ((periodic_via_tx _).mp hw.periodic)

/-! ## First coefficient -/

theorem deriv_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a

theorem deriv_diagonal {B : ℝ → X → M} {c} (hb : DifferentiableAt ℝ
      (Function.uncurry B) (0,z))
    (hc : HasDerivAt (fun t => B t z) c 0)
    {y : ℝ → X} {v} (hy : y 0 = z) (hd : HasDerivAt y v 0) :
    HasDerivAt (fun t => B t (y t)) (c + fderiv ℝ (B 0) z v) 0 := by
  subst z
  have db := hb.hasFDerivAt
  have dx := db.comp_hasDerivAt (f := fun t => (t,y 0)) _
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 _))
  have dy := db.comp_hasDerivAt (f := fun t => (0,y t)) _
    ((hasDerivAt_const 0 _).prodMk hd)
  have db0 : DifferentiableAt ℝ (B 0) (y 0) :=
    hb.comp _ (f := fun x => (0,x)) (differentiableAt_const _ |>.prodMk differentiableAt_id)
  rw [hc.unique dx, (db0.hasFDerivAt.comp_hasDerivAt _ hd).unique dy, ← map_add]
  rw [show ((1,0)+(0,v) : ℝ × X) = (1,v) by simp]
  exact db.comp_hasDerivAt (f := fun t => (t,y t)) _ ((hasDerivAt_id 0).prodMk hd)

theorem deriv_mul {b c : ℝ → M} {b' c'}
    (hb : HasDerivAt b b' 0) (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun t => b t * c t) (b' * c 0 + b 0 * c') 0 :=
  (matrixMulB.hasFDerivAt.comp_hasDerivAt 0 hb).clm_apply hc

theorem deriv_frame {b : ℝ → M} {b'} (hb : HasDerivAt b b' 0) (d : Data) :
    HasDerivAt (fun t => (jac t d)ᵀ * b t * jac t d)
      (b' + (d.2.2ᵀ * b 0 + b 0 * d.2.2)) 0 := by
  have hT : HasDerivAt (fun t => (jac t d)ᵀ) (d.2.2)ᵀ 0 := by
    simp only [jac, transpose_add, transpose_smul, transpose_one]
    exact deriv_line _ _
  have h : HasDerivAt (fun t => jac t d) d.2.2 0 := deriv_line _ _
  have := deriv_mul (deriv_mul hT hb) h
  simp only [jac_zero, transpose_one, one_mul, mul_one] at this
  rwa [add_comm _ b', add_assoc] at this

theorem deriv_phys {f : ℝ → G}
    (h0 : f 0 = u.uncurry z) (hf : HasDerivAt f (h.uncurry z) 0) :
    HasDerivAt (fun t => mat (phys (seam .e z) (f t))) (mat (dGland .e u h z)) 0 := by
  have d : ContDiffAt ℝ 1 decode (f 0) := decode_cd contDiffAt_id
  simp only [mat_phys]
  rw [mat_dGland, ← h0]
  exact (d.differentiableAt_one.hasFDerivAt.comp_hasDerivAt _ hf).const_smul (Real.exp _)

def B (u h k : Ground G) (t : ℝ) (z : X) := mat (curve u h k t z)

theorem B_zero (u h k) : B u h k 0 = fun z => mat (gland .e u z) := by
  funext z
  rw [B, curve_zero]

theorem deriv_B (u h k z) :
    HasDerivAt (fun t => B u h k t z) (mat (dGland .e u h z)) 0 := by
  refine deriv_phys (f := fun t => (poly u h k t).uncurry z) (by rw [poly_zero]) ?_
  have d : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    simpa only [Nat.reduceSub, pow_one, mul_zero] using (hasDerivAt_pow 2 (0 : ℝ))
  have := (deriv_line (u.uncurry z) (h.uncurry z)).add (d.smul_const (k.uncurry z))
  rw [zero_smul, add_zero] at this
  exact this

theorem tends_poly (u h k z) :
    Tendsto (fun t => (poly u h k t).uncurry z) (𝓝 0) (𝓝 (u.uncurry z)) := by
  have hc : Continuous (fun t => (poly u h k t).uncurry z) :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_id.pow 2).smul continuous_const)
  simpa only [poly_zero] using hc.tendsto 0

section

variable (hu : u.Class 4 univ) (hh : h.Class 4 univ) (hk : k.Class 4 univ)
include hu hh hk

variable (good : ∀ z, Good (u.uncurry z))
include good

theorem deriv_F (w z) :
    HasDerivAt (fun t => mat (F u h k w t z))
      (mat (dGland .e u (h + pureGauge u w) z)) 0 := by
  have hb : DifferentiableAt ℝ (Function.uncurry (B u h k)) (0,z) :=
    mat.differentiableAt.comp _ ((cd_curve hu hh hk).differentiableAt (by decide))
  have hd : HasDerivAt (fun t => phi w t z) (w.uncurry z) 0 := deriv_line _ _
  have hp := deriv_frame (deriv_diagonal hb (deriv_B ..) (phi_zero _ _) hd) (dataW w z)
  have hg := (gland_cd .e (hu.at (z := z) trivial)).differentiableAt (by decide)
  have he := (eq_drape_iff _ (good _)).mp (congrFun (uncurry_pureGauge u w) z)
  simp only [F, pull, mat_pullMat]
  rw [dGland_add, map_add, he, lie_j1 hg]
  rw [phi_zero, B_zero, add_assoc] at hp
  exact hp

theorem deriv_U (hw : w.Class 5 univ) (z) :
    deriv (fun t => U u h k w t z) 0 = (uncurry (h + pureGauge u w)) z := by
  let v : Ground G := fun _ _ => deriv (fun t => U u h k w t z) 0
  change v.uncurry z = _
  rw [← dGland_inj .e (good _), ← mat_injective.eq_iff]
  refine HasDerivAt.unique ?_ (deriv_F hu hh hk good w z)
  have hc : DifferentiableAt ℝ (fun t => U u h k w t z) 0 :=
    ((cd_U hu hh hk good hw).differentiableAt (by decide)).comp
      (f := fun t => (t,z)) _ (differentiableAt_id.prodMk (differentiableAt_const _))
  exact (deriv_phys (h := v) (congrFun (U_zero good h k w) z)
      hc.hasDerivAt).congr_of_eventuallyEq
    ((recover hu hh hk good w z).symm.mono fun _ h => congrArg mat h)

theorem tiny_pull (hw : w.Class 5 univ) (z) :
    Tiny (fun t => curve u (h + pureGauge u w) (K u h k w) t z - F u h k w t z) := by
  have hc := cd_U (z := z) hu hh hk good hw
  have ht := tiny_expand (continuousAt_q2_slice
    (hc.of_le (by decide : (2 : ℕ∞ω) ≤ ↑(4 : ℕ))))
  rw [deriv_U hu hh hk good hw, ← uncurry_K, U_zero good] at ht
  let v := poly u (h + pureGauge u w) (K u h k w)
  have ht' : Tiny (fun t => (v t).uncurry z - U u h k w t z) := ht.flip
  have tu := tends_line hc
  rw [U_zero good] at tu
  have hp : ContDiffAt ℝ 1 (phys (seam .e z)) (u.uncurry z) :=
    phys_cd contDiffAt_const contDiffAt_id
  apply (ht'.map (tends_poly ..) tu hp).congr
  filter_upwards [recover hu hh hk good w z] with t ht
  rw [ht]
  rfl

end

/-! ## Covariance of the vacuum residual -/

theorem tends_phi (w z) :
    Tendsto (fun t => phi w t z) (𝓝 0) (𝓝 z) := by
  have hc : Continuous (fun t => phi w t z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [phi_zero] using hc.tendsto 0

theorem cd_phi (hw : w.Class 5 univ) : ContDiffAt ℝ 3 (phi w t) z :=
  contDiffAt_id.add ((show ContDiffAt ℝ 3 (fun _ => t) z from contDiffAt_const).smul
    (cd hw 3 (by decide)))

theorem jac_phi (hw : w.Class 5 univ) (t z) :
    jacmat (phi w t) z = jac t (dataW w z) := by
  apply (matCL _ _).injective
  rw [matCL_jacmat, jac, map_add, map_smul, dataW, matCL_jacmat]
  rw [← jacmat_id (z := z), matCL_jacmat]
  have hd : HasFDerivAt id (fderiv ℝ id z) z := differentiableAt_id.hasFDerivAt
  exact (hd.add (((hw.at trivial).differentiableAt (by decide)).hasFDerivAt.const_smul t)).fderiv

theorem tends_jac (d) : Tendsto (fun t => jac t d) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (fun t => jac t d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [jac_zero] using hc.tendsto 0

def weight (w : Ground X) (t : ℝ) (z : X) :=
  weigh (jac t (dataW w z))

theorem tiny_weight (w z) {f : ℝ → G} (hf : Tiny f) :
    Tiny (fun t => weight w t z *ᵥ f t) := by
  have hc : ContDiffAt ℝ 1 weigh 1 := weigh_cd contDiffAt_id (by simp)
  have ht : Tendsto (fun t => weight w t z) (𝓝[≠] 0) (𝓝 (weigh 1)) :=
    (hc.continuousAt.tendsto.comp (tends_jac _)).mono_left nhdsWithin_le_nhds
  simpa only [Tiny, mulVec_smul, mulVec_zero] using ht.matrix_mulVec hf

theorem weight_background (hu : Background P D 4 u) (hw : Supported D 5 w) (z) :
    ∀ᶠ t in 𝓝 0, weight w t z *ᵥ weft .e u (phi w t z) = weft .e u z := by
  by_cases he : w.uncurry z = 0
  · refine .of_forall fun t => ?_
    have hp : phi w t z = z := by simp [phi, move, dataW, he]
    rw [hp]
    by_cases hz : sp z ∈ D
    · simp only [weight, jac, dataW, outside_jac hw hu.isOpen hz, smul_zero,
        add_zero, weigh_one, one_mulVec]
    · rw [hu.vacuum hz, mulVec_zero]
  have vac x (h : w.uncurry x ≠ 0) := hu.vacuum (fun hx => h (hw.eqZero hx))
  filter_upwards [((hw.regular.at trivial).continuousAt.tendsto.comp
    (tends_phi w z)).eventually (eventually_ne_nhds he)] with t ht
  rw [vac z he, vac (phi w t z) ht, mulVec_zero]

variable [CovarianceAPI]

theorem tiny_covariance (hu : Background P D 4 u) (hh : h.Class 4 univ)
    (hk : k.Class 4 univ) (hw : Supported D 5 w) (hj : JetOK u h k) (z) :
    Tiny (fun t => ein 0 (WJ.j2 (F u h k w t) z) - weft .e u z) := by
  let g := curve u h k
  have cg (p) : ContDiffAt ℝ 2 (Function.uncurry g) p :=
    (cd_curve hu.regular hh hk).of_le (by decide)
  have hd : ∀ᶠ t in 𝓝 0, (mat (g t (phi w t z))).det ≠ 0 := by
    have ht := ((mat.continuous.tendsto _).comp (cg (0,z)).continuousAt.tendsto).matrix_det
    exact (ht.comp (tendsto_id.prodMk_nhds (tends_phi w z))).eventually
      (eventually_ne_nhds (show (mat (curve u h k 0 z)).det ≠ 0 by
        rw [curve_zero]; exact gland_det _ (hu.good z)))
  apply (tiny_weight w z (jetOK_moving hu.regular hh hk hu.good hj
    (φ := fun t => phi w t z) (tends_phi w z))).congr
  filter_upwards [hd, weight_background hu hw z,
    (tends_jac (dataW w z)).matrix_det.eventually
      (eventually_ne_nhds (show (1 : M).det ≠ 0 by simp))]
      with t hd hbg hjac
  rw [← jac_phi hw.regular] at hjac
  have he := CovarianceAPI.ein_pullMat (cd_phi hw.regular) hjac (cd_slice (cg _)) hd 0
  simp only [jac_phi hw.regular] at he
  rw [mulVec_sub, hbg]
  unfold weft
  exact congrArg (· - _) he.symm

/-! ## Correction independent of second coefficient -/

omit [CovarianceAPI] in
theorem second_limit {a b : Ground G} (hu : u.Class 4 univ) (hh : h.Class 4 univ)
    (ha : a.Class 4 univ) (hb : b.Class 4 univ) {y : ℝ → X}
    (hy : Tendsto y (𝓝 0) (𝓝 z)) :
    Tendsto (fun t => (t^2)⁻¹ • (curve u h (a+b) t (y t) - curve u h b t (y t)))
      (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (fun p : X × G => phys (seam .e p.1) p.2)
        (z,u.uncurry z) (0,a.uncurry z))) := by
  let x r t := (y t, (poly u h r t).uncurry (y t))
  have lim (r : Ground G) (hr : r.Class 4 univ) : Tendsto (x r) (𝓝[≠] 0) (𝓝 (z,u.uncurry z)) := by
    have p := (cd_poly hu hh hr (p := (0,z))).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds hy)
    rw [poly_zero] at p
    exact (hy.prodMk_nhds p).mono_left nhdsWithin_le_nhds
  have hp : ContDiffAt ℝ 1 (fun p : X × G => phys (seam .e p.1) p.2) (z,u.uncurry z) :=
    phys_cd ((seam_cd .e).comp _ contDiffAt_fst) contDiffAt_snd
  apply hp.tendsCAt.tendsto_smul_sub (lim _ hb) (lim _ (ha.add hb))
  have s := (ha.at trivial).continuousAt.tendsto.comp hy
  refine ((tendsto_const_nhds.prodMk_nhds s).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (0,a.uncurry (y t)) = ((t^2)⁻¹ • (y t - y t),
    (t^2)⁻¹ • (_ + t^2 • (a.uncurry (y t) + b.uncurry (y t)) -
      (_ + t^2 • b.uncurry (y t))))
  rw [sub_self, smul_zero, add_sub_add_left_eq_sub, smul_add, add_sub_cancel_right,
    inv_smul_smul₀ (pow_ne_zero _ ht)]

omit [CovarianceAPI] in
theorem tiny_pull_update {h' l : Ground G}
    (hu : u.Class 4 univ) (hh : h.Class 4 univ)
    (hh' : h'.Class 4 univ) (hl : l.Class 4 univ) (hk : k.Class 4 univ)
    (ht : Tiny (fun t => curve u h' l t z - F u h 0 w t z)) :
    Tiny (fun t => curve u h' (k+l) t z - F u h k w t z) := by
  have a := second_limit hu hh' hk hl (z := z) tendsto_const_nhds
  have c : ContDiffAt ℝ 1 pullMat 1 := pullMat_cd contDiffAt_id
  have q := (c.continuousAt.tendsto.comp (tends_jac (dataW w z))).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have b := q.matrix_mulVec (second_limit hu hh hk .zero (tends_phi w z))
  rw [pullMat_one, one_mulVec, add_zero] at b
  simp only [mulVec_smul, mulVec_sub] at b
  change Tendsto (fun t => (t^2)⁻¹ • (F u h k w t z - F u h 0 w t z)) _ _ at b
  have p := (a.add ht).sub b
  simpa only [Tiny, add_zero, sub_self, ← smul_add, sub_add_sub_cancel, ← smul_sub,
    sub_sub_sub_cancel_right] using p

/-- Gauge covariance even for non-periodic second coefficient;
    the change to that coefficient is periodic. -/
public theorem Background.gauge_path (hn : 4 ≤ n) (hu : Background P D (n+2) u)
    (hh : Cycle P D (n+2) h) (hw : Cycle P D (n+1) w) :
    ∃ l, Cycle P D n l ∧ ∀ k : Ground G, k.Class 4 univ →
      JetOK u h k → JetOK u (h + pureGauge u w) (k + l) := by
  have hl := cycle_K hu hh Cycle.zero hw
  refine ⟨_, hl, fun k hk hj => ?_⟩
  have hm : Cycle P D n (h + pureGauge u w) :=
    (hh.of_le (by omega)).add (hu.cycle (by omega) hw)
  have hu' := hu.of_le (by omega : 4 ≤ n+2)
  have hh' := hh.regular.of_le (by omega : 4 ≤ n+2)
  have hh'' := hm.regular.of_le hn
  have hw' := hw.toSupported.of_le (by omega : 5 ≤ n+1)
  have hl' := hl.regular.of_le hn
  exact jetOK_of_curve hu'.regular hh'' (hk.add hl') hu.good
    (fun _ => cd_F hu'.regular hh' hk hw'.regular)
    (F_zero ..)
    (fun z => tiny_pull_update hu'.regular hh' hh'' hl' hk
      (tiny_pull hu'.regular hh' .zero hu.good hw'.regular z))
    (tiny_covariance hu' hh' hk hw' hj)

public theorem Background.gauge_jet (hn : 4 ≤ n) (hu : Background P D (n+2) u)
    (hh : Cycle P D (n+2) h) (hk : Cycle P D (n+2) k) (hj : JetOK u h k)
    (hw : Cycle P D (n+1) w) :
    ∃ l, Cycle P D n l ∧ JetOK u (h + pureGauge u w) l := by
  obtain ⟨l,hl,h⟩ := hu.gauge_path hn hh hw
  exact ⟨_, (hk.of_le (by omega)).add hl,
         h k (hk.regular.of_le (by omega)) hj⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction
