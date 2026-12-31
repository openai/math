module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WKBAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.PrimitivesAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPowerSync
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionPowerReg
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPhaseGL
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.DifferentialSecond
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WaveOutput
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Project
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Next
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WaveReg

/-!
# WKB verification

Provider of WKBAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WKB

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Micro SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Stat.Rf

/-!
## Polarization transport on one eikonal jet

Apply the Cartan transport calculation in coordinates on a patch.
Here the answer is expressed in auxiliary-frame variables (the ones
ultimately used in the system's slots).
-/

section
open SmoothBranching.Extensions

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (σ : Bool)

def expansion (t : ℝ) (z : PS 3) : ℝ :=
  (F.phaseDt (a.phase σ) (a.flux σ) t z 0 +
    ∑ i : Fin 3, px i (a.flux σ t) z i.succ) / a.flux σ t z 0

def pw (v : Pol) : ℝ → PS 3 → Spin :=
  a.eval fun m ξ => pwSpin m σ ξ v

def rate (t : ℝ) (z : PS 3) (v : Pol) : Pol :=
  let m := a.m (tx t z.1)
  let d := F.lineOf (a.phase σ) t z (pw a σ v)
  let r := a.dSpin.eval t (fun x => d (tx t x)) z.1 + (tail (pd 0 d (tx t z.1)), 0)
  readTT m σ (a.ξ z.1 z.2) (hout m r).1

lemma coord_read (u : V 4) (r : Two LorAlg) (s : ℝ) (n : V 3) :
    left (a.e u) s n (hout (a.e u) (pull₂ (a.P (sp u)) r)).1 =
      left (a.m u) s n (hout (a.m u) r).1 := by
  simp only [hout, hread]
  rw [← a.m_decomp, colegs_mul, hWedge_pull, Auxiliary.P,
    EA_mul_block _ (a.F_pos _).ne', left_mul_block _ (a.F_pos _).ne']

variable (t : ℝ) {z : PS 3}

lemma joint_pw (hz : z.2 ≠ 0) (v : Pol) :
    F.Joint (pw a σ v) t z := by
  have hm := (a.m_adapt (tx t z.1)).toTimeFrame
  have hn := a.ξ_ne z.1 hz
  refine ((a.eval_cd t (g := fun m ξ => pwSpin m σ ξ v) ?_)).differentiableAt (by simp)
  exact cd_pwSpin hm hn σ v

local notation "u" => tx t (Prod.fst z)
local notation "η" => fun y => Prod.snd (Prod.snd (F.staff (a.phase σ) t z y))
local notation "line" => F.lineOf (a.phase σ) t z
local notation "s" => fun y => F.size (a.e y) σ (η y)
local notation "n" => fun y => F.normal (a.e y) σ (η y)

private lemma η_cd : ContDiff ℝ ∞ η := by
  simp only [F.staff]
  fun_prop

private lemma pulled (y : V 4) (v : Pol) :
    waveA (a.e y) (s y) (n y) v = pull₁ (a.P (sp y)) (line (pw a σ v) y) := by
  simp only [F.lineOf, pw, Auxiliary.eval, pwSpin, F.staff, tx_sp]
  rw [a.size_eq, a.normal_eq, ← a.m_decomp, waveA_mul]

variable (hz : z.2 ≠ 0)
include hz

private lemma nearby : ∀ᶠ y in 𝓝 u, η y ≠ 0 :=
  (η_cd a σ t).continuous.continuousAt.eventually_ne (by rw [F.base_staff]; exact hz)

private lemma closed :
    d₁ (parts (fun y => Wave.freq (a.e y) (s y) (n y)) u) = 0 := by
  let k := fun r p => tx (a.phase σ r p) p.2
  have e : (fun y => Wave.freq (a.e y) (s y) (n y)) =ᶠ[𝓝 u] line k := by
    filter_upwards [nearby a σ t hz] with y hy
    rw [F.freq_eq (a.adapt y).toTimeFrame hy, F.root_tx]
    simp only [k, F.lineOf, F.staff, Auxiliary.phase, tx_sp]
  have he : parts _ u = parts (line k) u :=
    funext fun _ => DFunLike.congr_fun e.fderiv_eq _
  have dk : F.Joint k t z :=
    ((a.phase_cd σ t hz).tx contDiffAt_snd.snd).differentiableAt (by simp)
  rw [he, dk.parts_line]
  exact F.jet_closed ((a.phase_cd σ t hz).differentiableAt (by simp))

private lemma div_flux :
    let g := fun y => (a.e y).det • Wave.ray (a.e y) (s y) (n y)
    d₃ (parts g u) / (2 * g u 0) = expansion a σ t z / 2 := by
  intro g
  have e : g =ᶠ[𝓝 u] line (a.flux σ) := by
    filter_upwards [nearby a σ t hz] with y hy
    unfold g
    rw [F.ray_eq (a.adapt y).toTimeFrame hy]
    simp only [F.lineOf, F.staff, Auxiliary.flux, tx_sp]
  have he : parts g u = parts (line (a.flux σ)) u :=
    funext fun _ => DFunLike.congr_fun e.fderiv_eq _
  have df : F.Joint (a.flux σ) t z := (a.flux_cd σ t hz).differentiableAt (by simp)
  rw [he, df.parts_line, e.eq_of_nhds, F.line_here, mul_comm, ← div_div, expansion,
    d₃, F.jetOf, Fin.sum_univ_three]
  simp only [sum4, add_assoc]
  rfl

lemma pair_rate [InteractionAPI] [GeoAPI] {v : Pol}
    (hv : tt (F.normal (a.m u) σ (a.ξ z.1 z.2)) v = v) :
    dotPol v (rate a σ t z v) = dotPol v v * (expansion a σ t z / 2) := by
  have hm := (a.adapt u).toTimeFrame
  have hp := η_cd a σ t (z := z)
  have hn := (nearby a σ t hz).self_of_nhds
  have ds : ContDiffAt ℝ ∞ s u :=
    F.cd_size σ a.e_cd.contDiffAt hp.contDiffAt hm hn
  have dn : ContDiffAt ℝ ∞ n u :=
    F.cd_normal σ a.e_cd.contDiffAt hp.contDiffAt hm hn
  have hs : s u = F.size (a.m u) σ (a.ξ z.1 z.2) := by
    simp only [F.base_staff]
    rw [a.size_eq, sp_tx]
  have he : n u = F.normal (a.m u) σ (a.ξ z.1 z.2) := by
    simp only [F.base_staff]
    rw [a.normal_eq, sp_tx]
  have hv' : tt (n u) v = v := he.symm ▸ hv
  have ht := InteractionAPI.transport
    (a.e_cd.contDiffAt.differentiableAt (by simp))
    (ds.differentiableAt (by simp)) (dn.differentiableAt (by simp))
    (a.adapt u) (F.size_ne hm hn)
    ((nearby a σ t hz).mono fun y h => F.normal_unit (a.adapt y).toTimeFrame h)
    (closed a σ t hz) (a.facts.torsion u) hv'
  have hw : (fun y => waveA (a.e y) (s y) (n y) v) = _ :=
    funext (fun y => pulled a σ t (z := z) y v)
  rw [hw] at ht
  have hd := (joint_pw a σ t hz v).on_line (a.phase σ)
  rw [← div_flux a σ t hz]
  simp only [rate, readTT]
  rw [← he, ← hs, ← coord_read, sp_tx, a.facts.dSpin_spec.eval_dt t z.1 hd]
  simp only [hout, hread]
  dsimp only at ht
  exact ht

lemma rate_eq (v : Pol) :
    rate a σ t z v =
      readTT (a.m u) σ (a.ξ z.1 z.2)
        (hout (a.m u)
          (a.dSpin.eval t (fun x => pw a σ v t (x,z.2)) z.1 +
            (tail (F.phaseDt (a.phase σ) (pw a σ v) t z), 0))).1 := by
  unfold rate
  have he : (fun x => line (pw a σ v) (tx t x)) =
      (fun x => pw a σ v t (x,z.2)) := by
    funext x; simp [F.lineOf, F.staff]
  have ht : pd 0 (line (pw a σ v)) u = F.phaseDt (a.phase σ) (pw a σ v) t z :=
    congrFun ((joint_pw a σ t hz v).parts_line (a.phase σ)) 0
  dsimp only
  rw [he, ht]

end

/-!
## Gas transport and geometric-optics expansion

Read the transported scalar density on the two characteristic
branches at actual frequencies. Its ticket has exactly the rate
needed for the covariance commutator.
-/

section

open SmoothBranching.Bichar
open SmoothBranching.Stat.Rf.F.Project

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (σ : Bool) (t : ℝ)
variable {z : PS 3} {N : ℝ}

open SmoothBranching.Stat.Rf.F.Studio (step)

private lemma regular (x : V 3) : Bichar.Regular a.G (tx t x) :=
  ⟨(a.G_cd.of_le (by decide)).contDiffAt, .of_forall a.sliced⟩

lemma flux_vel (hz : z.2 ≠ 0) (i : Fin 3) :
    a.flux σ t z i.succ = -(pξ i (a.phase σ t) z * a.flux σ t z 0) :=
  F.Studio.flux_velocity one_pos (fun x => a.e (tx t x))
      (regular a t) (fun _ => (a.metric _).symm) hz σ i

lemma drift_eq (hN : 0 < N) (hz : z.2 ≠ 0) :
    rescale (step N σ) (drift (a.phase σ t) z) =
      field a.G (t,rescale (step N σ) z) := by
  have e : _ = drift (a.phase σ t) z :=
    F.Studio.field_eq hN (fun x => a.e (tx t x))
      (regular a t) (fun _ => (a.metric _).symm) hz σ
  rw [← e, ← rescale_mul, mul_inv_cancel₀ (F.Studio.step_ne hN σ), rescale_one]

/-! The derivative of ticket × time flux along a ray vanishes. -/

variable (hN : 0 < N) (hz : z.2 ≠ 0) (hc : Carries a.G a.f (tx t z.1))
include hN hz hc

lemma constant_along {p : ℝ → PS 3} (hp : p t = z)
    (dp : HasDerivAt p (drift (a.phase σ t) z) t) :
    HasDerivAt (fun u => a.ticket N σ u (p u) * a.flux σ u (p u) 0) 0 t := by
  subst z
  let s := step N σ
  let r := fun u => rescale s (p u)
  have dr : HasDerivAt r (field a.G (t,r t)) t := by
    rw [← drift_eq a σ t hN hz]
    exact (deriv_fst dp).prodMk ((deriv_snd dp).const_smul s)
  have dd := (a.f_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (f := fun u => (tx u (p u).1, (r u).2))
    (((txCLE 3).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (deriv_fst dr))).prodMk (deriv_snd dr))
  have dc : HasDerivAt (fun u => a.f (tx u (p u).1) (s • (p u).2)) 0 t := by
    rw [← hc _ (smul_ne_zero (F.Studio.step_ne hN σ) hz)]
    exact dd
  have da := dc.const_mul (-s * (2 * Real.pi)^3)
  rw [mul_zero] at da
  refine da.congr_of_eventuallyEq ?_
  have hs : phaseSign σ / N = s := by cases σ <;> simp [s, step, phaseSign, div_eq_mul_inv]
  filter_upwards [dp.continuousAt.snd.eventually_ne hz] with u hu
  simp only [Auxiliary.ticket, hs, div_mul_cancel₀ _ (a.flux_ne σ u hu)]

lemma paid :
    F.Project.rate (a.phase σ) (a.ticket N σ) t z +
      a.ticket N σ t z * expansion a σ t z = 0 := by
  let v := drift (a.phase σ t) z
  let p := fun u => z + (u - t) • v
  have hp : p t = z := by simp [p]
  have dp : HasDerivAt p v t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).sub_const t).smul_const v).const_add z
  have df := (a.flux_cd σ t hz).differentiableAt (by simp)
  have dt := (a.ticket_cd σ t N hz).differentiableAt (by simp)
  exact pay (a.phase σ) (a.flux σ) dt df (a.flux_ne σ t hz)
    (F.Project.spatial ((a.phase_cd σ t hz).of_le (by decide)))
    ((continuousAt_snd.eventually_ne hz).mono fun _ hy => flux_vel a σ t hy)
    hp dp (constant_along a σ t hN hz hc hp dp)

end

/-!
## Covariance transport from amplitude transport

To test the second-order paired equation, it is enough to know
the polarized action of the second symbol on the pure-wave lift.
The inherited Project calculation also takes care of testing
against the *other* characteristic projection.
-/

section

open SmoothBranching.Stat.Rf.F.Project

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (σ : Bool) (t : ℝ) {z : PS 3}

private lemma reindex_vec (M : Matrix I (Idx Pol) ℂ) (v : Pol) :
    M.submatrix id polIndex *ᵥ F.flatPol v = M *ᵥ enc v := by
  funext i
  exact polIndex.sum_comp (fun j => M i j * enc v j)

private lemma reindex_pair (L M : Matrix I (Idx Pol) ℂ) :
    L.submatrix id polIndex * (M.submatrix id polIndex)ᴴ = L * Mᴴ :=
  Matrix.ext fun i k => polIndex.sum_comp (fun j => L i j * star (M k j))

variable [PrimitivesAPI]

lemma q_gram {N : ℝ} (hN : 0 < N) :
    a.q N σ = fun u y => Gram (a.ticket N σ u y) (a.lift σ u y) := by
  funext u y
  by_cases h : y.2 ≠ 0
  · exact a.q_ticket σ u hN h
  push Not at h
  have he : a.price σ u (y.1,0) = 0 := by
    by_contra hn
    exact a.price_ne_freq σ hn rfl
  simp [Auxiliary.q, Auxiliary.scaledPower, Auxiliary.shade, Gram, a.ticket_eq σ u hN, h, he]

variable [LiftAPI] [InteractionAPI] [GeoAPI]

lemma side_pair (hz : z.2 ≠ 0) (W : Matrix I (Idx Pol) ℂ)
    (hw : ∀ v, a.listen σ t z *ᵥ (W *ᵥ enc v) = enc (rate a σ t z v)) :
    side (a.lift σ t z) (a.lift σ t z * a.listen σ t z * W) =
      Gram (expansion a σ t z) (a.lift σ t z) := by
  let L := a.lift σ t z
  let V := L * a.listen σ t z * W
  let n := F.normal (a.m (tx t z.1)) σ (a.ξ z.1 z.2)
  have hn : dot n n = 1 :=
    F.normal_unit (a.m_adapt _).toTimeFrame (a.ξ_ne _ hz)
  change V * Lᴴ + L * Vᴴ = _ • (L * Lᴴ)
  rw [← reindex_pair, ← reindex_pair L V, ← reindex_pair L L]
  refine F.pair_sym _ _ (tt n) (rate a σ t z) _ (LiftAPI.linear_tt n)
    (LiftAPI.tt_idem hn) (LiftAPI.dotPol_tt n) ?_ (fun _ => pair_rate a σ t hz) ?_ ?_
  · intro v w
    apply enc_injective
    simp only [map_add, ← hw, Matrix.mulVec_add]
  · intro v
    rw [reindex_vec, reindex_vec]
    simp only [L, n, Auxiliary.lift, Auxiliary.eval, sing_enc]
    exact (a.gauge t hz).song_tt σ v
  · intro v
    rw [reindex_vec, reindex_vec, ← hw]
    simp only [V, ← Matrix.mulVec_mulVec]

/-- Apply the covariance transport test on our sheets. -/
lemma projected {N : ℝ} (hN : 0 < N) (hz : z.2 ≠ 0)
    (hc : Carries a.G a.f (tx t z.1))
    {X : Indices} (s : Sys I X) (H : ℝ → MSym 3 I I)
    (diag : ∀ y : PS 3, y.2 ≠ 0 → Diagonal s t y)
    (phase : ∀ i (y : PS 3), y.2 ≠ 0 → s.phase i t 0 y = a.phase i t y)
    (factor : ∀ i (y : PS 3), y.2 ≠ 0 → s.wave i t 0 y = a.lift i t y * a.listen i t y)
    (dg : ContDiffAt ℝ 2 (s.G t 0) z)
    (hw : ∀ i v, a.listen i t z *ᵥ
      (F.wkb (a.phase i) (fun u => s.G u 0) H (a.lift i) t z *ᵥ enc v) =
        enc (rate a i t z v)) :
    s.wave σ t 0 z * s.covDefect H (qsum (a.q N)) t z * (s.wave σ t 0 z)ᴴ = 0 := by
  have lift (i) (y : PS 3) (hy : y.2 ≠ 0) :
      s.wave i t 0 y * a.lift i t y = a.lift i t y := by
    rw [factor i y hy, a.lift_listen i t hy]
  have dl (i) : smooth (a.lift i) t z := (a.lift_cd i t hz).of_le (by decide)
  have dt (i) : Both (a.ticket N i) t z :=
    slice_diff ((a.ticket_cd i t N hz).differentiableAt (by simp))
  refine paid_projected a.phase a.lift (a.ticket N) (fun i => expansion a i t z)
    (fun i => q_gram a i hN) H hz dt (fun i => paid a i t hN hz hc)
    diag phase lift dg (fun i => F.Project.spatial ((a.phase_cd i t hz).of_le (by decide)))
    dl (fun i => ?_) σ
  rw [factor i z hz]
  exact side_pair a i t hz _ (hw i)

end

/-!
## Principals and seconds in the two paths
-/

section

section

variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Principal of one of the two paths through the generator. -/
def via (v : F.Sym μ ν) (c : F.Sym κ μ) (u : F.Sym ι κ) : F.Sym ι ν :=
  fun z => v z * (c z * u z)

/-- Second symbol, with no second symbol in the multiplication slot. -/
def viaNext (v v' : F.Sym μ ν) (c : F.Sym κ μ) (u u' : F.Sym ι κ) : F.Sym ι ν :=
  F.behind v v' (fun z => c z * u z) (F.behind c 0 u u')

end

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (p : Plan Y) {o : Ops Y}

def c₀ (t : ℝ) (z : PS 3) : MatC In₀ Out₁ := p.c₀ t z.1 0
def c₁ (t : ℝ) (z : PS 3) : MatC In₁ Out₀ := p.c₁ t z.1 0

/-- Second symbol furnished by the two-step algebra. -/
def nextG (w : Weave a o) (t : ℝ) : MSym 3 I I :=
  viaNext (a.eval topV₁ t) (w.v t) (c₀ p t) (a.eval topU₀ t) (w.u t) +
  viaNext (a.eval topV₀ t) 0 (c₁ p t) (a.eval topU₁ t) (nextU₁ a t)

lemma principal (t : ℝ) :
    (base a p o).G t 0 =
      via (a.eval topV₁ t) (c₀ p t) (a.eval topU₀ t) +
      via (a.eval topV₀ t) (c₁ p t) (a.eval topU₁ t) := by
  funext z
  rw [Sys.G, Matrix.mul_assoc, Matrix.mul_assoc]
  rfl

end

/-!
## WKB action along a path
-/

section

variable {ι κ μ ν η : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype η]
    {v : F.Sym μ ν} {c : F.Sym κ μ} {u : F.Sym ι κ}
    {z : PS 3} (dv : DifferentiableAt ℝ v z) (dc : DifferentiableAt ℝ c z)
    (du : DifferentiableAt ℝ u z)
include dv dc du

lemma diff_via : DifferentiableAt ℝ (via v c u) z :=
  F.diff_mm dv (F.diff_mm dc du)

/-- If the last stage's symbol variations are inaudible on the
incoming wave (factors may be frozen at different points), all
remaining WKB corrections must come through the first stage. -/
lemma act_via {v' : F.Sym μ ν} (u' : F.Sym ι κ)
    {f : PS 3 → Arr ι} (df : DifferentiableAt ℝ f z)
    (pos : ∀ ξ, c (z.1,ξ) = c z)
    (L : Matrix η ν ℂ)
    (mute : ∀ᶠ y in 𝓝 z, ∀ᶠ x in 𝓝 z,
      L *ᵥ v y *ᵥ c x *ᵥ u x *ᵥ f x = L *ᵥ v z *ᵥ c x *ᵥ u x *ᵥ f x)
    (mute' : L * v' z = 0) :
    L *ᵥ F.act (via v c u) (viaNext v v' c u u') f z =
      L *ᵥ v z *ᵥ c z *ᵥ F.act u u' f z := by
  unfold via viaNext
  rw [F.act_comp dv (F.diff_mm dc du) df,
    F.act_comp dc du df, F.act_position dc pos, add_zero, Matrix.mulVec_add]
  suffices L *ᵥ F.act v v' (fun x => (c x * u x) *ᵥ f x) z = 0 by rw [this, add_zero]
  have h := F.act_mute dv (F.diff_mv (F.diff_mm dc du) df) L
    (by simpa only [← Matrix.mulVec_mulVec] using mute)
  rw [F.act, Matrix.mulVec_add, Matrix.mulVec_mulVec, mute', Matrix.zero_mulVec, zero_add]
  simpa only [F.act, Pi.zero_apply, Matrix.zero_mulVec, zero_add] using h

end

/-!
## Discard inaudible WKB paths
-/

section

open SmoothBranching.Ultra
local notation "ii" => Complex.I

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (p : Plan Y) (o : Ops Y)
variable (σ : Bool) (v : Pol)

def note : ℝ → PS 3 → CV State :=
  a.eval (fun m ξ => song m σ ξ v)

variable [PrimitivesAPI] (t : ℝ) {z : PS 3} (hz : z.2 ≠ 0)
include hz

lemma joint_note : F.Joint (note a σ v) t z :=
  (a.eval_cd t (g := fun m ξ => song m σ ξ v) ((a.gauge t hz).cd_song σ v)).differentiableAt (by simp)

lemma act_reduce (hp : Conforms a p) (ho : ReadyOps a o) (w : Weave a o)
    (left : mSnd LegSp SpinSp * inLeft LegSp SpinSp = 0)
    (mute : ∀ x : PS 3, x.2 ≠ 0 →
      mSnd SpinSp HP *ᵥ c₁ p t x *ᵥ a.eval topU₁ t x *ᵥ note a σ v t x = 0) :
    a.listen σ t z *ᵥ
      F.wkb (a.phase σ) (fun r => (base a p o).G r 0)
        (nextG a p w) (a.lift σ) t z *ᵥ enc v =
    a.listen σ t z *ᵥ F.phaseDt (a.phase σ) (note a σ v) t z -
    a.listen σ t z *ᵥ a.eval topV₀ t z *ᵥ c₁ p t z *ᵥ
      F.act (a.eval topU₁ t) (nextU₁ a t) (note a σ v t) z := by
  have lf (s y) : a.lift σ s y *ᵥ enc v = note a σ v s y := sing_enc ..
  have dl : F.Joint (a.lift σ) t z := (a.lift_cd σ t hz).differentiableAt (by simp)
  rw [F.wkb_vec _ _ _ dl, Matrix.mulVec_sub]
  simp only [lf, principal, nextG, sub_right_inj, Pi.add_def]

  have sys := hp.valid o ho
  have u₀ := ev_const.mp (F.dif ho.U₀.top) t z hz
  have u₁ := ev_const.mp (F.dif ho.U₁.top) t z hz
  have v₀ := ev_const.mp (F.dif ho.V₀.top) t z hz
  have v₁ := ev_const.mp (F.dif ho.V₁.top) t z hz
  have d₀ : DifferentiableAt ℝ (c₀ p t) z :=
    ev_const.mp (F.dif (sys.c₀.freeze 0).hom) t z hz
  have d₁ : DifferentiableAt ℝ (c₁ p t) z :=
    ev_const.mp (F.dif (sys.c₁.freeze 0).hom) t z hz
  have df := (joint_note a σ v t hz).fixed
  have quiet (y) : a.listen σ t z * a.eval topV₁ t y = 0 := by
    simp only [Auxiliary.listen, Auxiliary.eval, listen, topV₁, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mSnd LegSp SpinSp), left]
    simp

  rw [F.act_add (diff_via v₁ d₀ u₀) (diff_via v₀ d₁ u₁), Matrix.mulVec_add,
    act_via v₁ d₀ u₀ _ df (fun _ => rfl), Matrix.mulVec_mulVec,
    quiet, Matrix.zero_mulVec, zero_add, act_via v₀ d₁ u₁ _ df (fun _ => rfl)]
  · refine .of_forall (fun y => ?_)
    filter_upwards [continuousAt_snd.eventually_ne hz] with x hx
    simp only [show ∀ y, a.eval topV₀ t y = topV₀ (a.m (tx t y.1)) (a.ξ y.1 y.2)
      from fun _ => rfl, topV₀, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, mute x hx,
      Matrix.mulVec_zero]
  · simp
  · refine .of_forall (fun y => .of_forall (fun x => ?_))
    rw [Matrix.mulVec_mulVec, quiet, Matrix.zero_mulVec, Matrix.mulVec_mulVec, quiet,
      Matrix.zero_mulVec]
  · simp only [Auxiliary.listen, Auxiliary.eval, listen, Matrix.smul_mul, Matrix.mul_assoc, w.mute,
      Matrix.mul_zero, smul_zero]

/-- Variational contribution of the reconstruction is purely temporal. -/
lemma act_topSpin (f : PS 3 → CV State) :
    DifferentiableAt ℝ (a.eval topSpin t) z ∧
    ∃ u, F.act (a.eval topSpin t) 0 f z = temporal LorAlg *ᵥ u := by
  have de : F.Joint (a.eval timeSpin) t z :=
    (a.eval_cd t (PrimitivesAPI.well_timeSpin.cd (a.m_adapt _) (a.ξ_ne _ hz))).differentiableAt
      (by simp)
  let b := fun y => a.eval timeSpin t y * mSnd LegSp SpinSp
  let T := temporal LorAlg
  let S := spatial LorAlg * mSnd LegSp SpinSp
  have eq : a.eval topSpin t = fun y => T * b y + S := by
    funext y
    simp only [Auxiliary.eval, topSpin, Matrix.add_mul, Matrix.mul_assoc]
    rfl
  rw [eq]
  have db : DifferentiableAt ℝ b z := F.diff_mm de.fixed (differentiableAt_const _)
  have dt := F.diff_mm (differentiableAt_const T) db
  refine ⟨dt.add (differentiableAt_const _), F.act b 0 f z, ?_⟩
  change _ = T *ᵥ _
  rw [← F.act_left T db]
  simpa [F.act_const] using! F.act_add dt (differentiableAt_const S) 0 0 f

end

/-!
## Variational connection derivative
-/

section

open SmoothBranching.Ultra
local notation "ii" => Complex.I

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (p : Plan Y) (o : Ops Y)
variable (σ : Bool) (v : Pol)

variable (t : ℝ) {z : PS 3} (hz : z.2 ≠ 0)

local notation "ξ" => a.ξ (Prod.fst z) (Prod.snd z)
local notation "m" => a.m (tx t (Prod.fst z))
local notation "right" => inRight Leg (Two LorAlg)

variable [PrimitivesAPI]
include hz

lemma mute [MaxwellAPI] [LiftAPI] (hp : Conforms a p) :
    mSnd SpinSp HP *ᵥ c₁ p t z *ᵥ a.eval topU₁ t z *ᵥ note a σ v t z = 0 := by
  simp only [Auxiliary.eval, c₁, topU₁, note, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec (M := p.c₁ t z.1 0), hp.c₁_zero_high, (a.gauge t hz).topSpin_song,
    Matrix.mulVec_smul, symD_enc]
  simp only [Matrix.mulVec_smul, mtx_enc (lin_hout _),
    hout_wave_sp (a.m_adapt _).toTimeFrame (a.ξ_ne _ hz), mSnd_enc]
  simp

local notation "δ" => a.dSpin.eval t (fun x => pw a σ v t (x,Prod.snd z)) (Prod.fst z)

/-- The only other term is a pure temporal reconstruction. -/
lemma act_u [GeoAPI] :
    ∃ u, F.act (a.eval topU₁ t) (nextU₁ a t) (note a σ v t) z =
      right *ᵥ (symD LorAlg ξ *ᵥ temporal LorAlg *ᵥ u + ii • enc δ) := by
  have h := a.facts.dSpin_spec.good
  have principal (y : PS 3) :
      a.dSpin.principal t y = symD LorAlg (a.ξ y.1 y.2) := by
    rw [FirstOrder.principal, funext (a.facts.dSpin_spec.top t y.1 y.2)]
    rfl
  have dp := ((h.cd_principal t).differentiable (by simp)) z
  obtain ⟨ds, u, act⟩ := act_topSpin a t hz (note a σ v t)
  refine ⟨u, ?_⟩
  rw [show a.eval topU₁ t =
    (fun y => right * (a.dSpin.principal t y * a.eval topSpin t y)) from
      funext fun y => by rw [principal]; rfl]
  unfold nextU₁
  rw [F.act_left _ (F.diff_mm dp ds),
    F.act_comp dp ds (joint_note a σ v t hz).fixed, principal, act,
    ← h.act_principal t (joint_pw a σ t hz v).fixed]
  have e : (fun y => a.eval topSpin t y *ᵥ note a σ v t y) =ᶠ[𝓝 z]
      (fun y => ii • enc (pw a σ v t y)) := by
    filter_upwards [continuousAt_snd.eventually_ne hz] with y hy
    exact (a.gauge t hy).topSpin_song σ v
  simp only [F.act, px]
  rw [e.fderiv_eq, e.eq_of_nhds]
  rfl

variable [FeedbackAPI]
local notation "rTT" => readTT m σ ξ
local notation "dt" => fun f => F.phaseDt (a.phase σ) f t z

lemma listen_dt :
    a.listen σ t z *ᵥ dt (note a σ v) = enc (rTT (tail (dt (pw a σ v)))) := by
  let snd := fun x => mSnd LegSp SpinSp *ᵥ x
  have l : IsLinearMap ℝ snd :=
    ⟨fun _ _ => Matrix.mulVec_add .., fun _ _ => Matrix.mulVec_smul ..⟩
  let g := fun x : Spin => ii • enc (tail x)
  have k : IsLinearMap ℝ g := by
    constructor
    · intro x y
      simp only [g, show tail (x+y) = tail x + tail y from rfl, map_add, smul_add]
    · intro c x
      simp only [g, show tail (c • x) = c • tail x from rfl, map_smul, smul_comm ii c]
  have he : snd (dt (note a σ v)) = g (dt (pw a σ v)) := by
    rw [← (joint_note a σ v t hz).phase_lin _ l, ← (joint_pw a σ t hz v).phase_lin _ k]
    congr 3
    funext s y
    exact mSnd_song ..
  simp only [Auxiliary.listen, Auxiliary.eval, listen, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  simp only [snd, g] at he
  rw [he, Matrix.mulVec_smul, mtx_enc (lin_readTT ..), smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]

variable [MaxwellAPI] [GeoAPI]

lemma listen_act (hp : Conforms a p) :
    a.listen σ t z *ᵥ a.eval topV₀ t z *ᵥ c₁ p t z *ᵥ
      F.act (a.eval topU₁ t) (nextU₁ a t) (note a σ v t) z =
    -enc (rTT (hout m δ).1) := by
  have cross : cross3 ξ (0 : SpinSp) = 0 := by
    funext i
    simp [cross3, w11Sp]
    fin_cases i <;> rfl
  have hm := a.m_adapt (tx t z.1)
  have hl := lin_readTT m σ ξ
  have kill (b : LorAlg) :
      rTT (hout m (wedgeK (join 0 ξ) (join b 0))).1 = 0 := by
    rw [wedgeK_join, join_zero, tail_join, zero_smul, zero_sub, cross, hout_mixed hm.toTimeFrame,
      hl.map_neg, readTT_long hm (a.ξ_ne _ hz), neg_zero]
  obtain ⟨u, e⟩ := act_u a σ v t hz
  rw [e, c₁, Matrix.mulVec_mulVec (M := p.c₁ t z.1 0), hp.c₁_zero_high]
  simp only [Auxiliary.listen, Auxiliary.eval]
  apply probe_ext; intro c
  rw [(a.gauge t hz).listen_V₀, Matrix.mulVec_add, map_add, Prod.fst_add, hl.map_add,
    probe_mtx (lin_hout _), probe_symD, probe_temporal, kill, zero_add,
    Matrix.mulVec_smul, mtx_enc (lin_hout _), probe_csmul, probe_enc, Prod.smul_fst,
    hl.map_smul, mul_assoc, Complex.I_mul_I, mul_neg_one, Complex.neg_re,
    neg_smul, map_neg, probe_enc]

/-- Polarized WKB action in terms of a Cartan transport. -/
lemma polar [LiftAPI] (hp : Conforms a p) (ho : ReadyOps a o) (w : Weave a o) :
    a.listen σ t z *ᵥ F.wkb (a.phase σ) (fun r => (base a p o).G r 0)
      (nextG a p w) (a.lift σ) t z *ᵥ enc v = enc (rate a σ t z v) := by
  rw [act_reduce a p o σ v t hz hp ho w (mSnd_left ..)
      (fun _ hx => mute a p σ v t hx hp), listen_dt a σ v t hz, listen_act a p σ v t hz hp,
    rate_eq a σ t hz, (lin_hout _).map_add, hout_mixed (a.m_adapt _).toTimeFrame,
    Prod.fst_add, (lin_readTT ..).map_add, map_add, sub_neg_eq_add, add_comm]

end

/-!
## Remaining pair-model obligations
-/

section

open SmoothBranching.Ultra SmoothBranching.Stat

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

open SmoothBranching.Bichar in
lemma carries_joined {t : ℝ} {x : V 3} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : joined (pcut Y) x ≠ 0) :
    Carries a.G a.f (tx t x) := by
  obtain ⟨i, k, hk⟩ := (pmask_pcut Y).joined_mem hx
  let δ := tx 0 (grid k)
  have shift (z : V 4) : z + δ = tx (z 0) (sp z + grid k) := by
    simpa using (tx_add (z 0) 0 (sp z) (grid k)).symm
  have hb : tx t x + δ ∈ box i := by
    rw [shift, tx_zero, sp_tx]
    exact ⟨ht, sp_tx .. ▸ disk_target (by norm_num) hk⟩
  have g (z) : a.G (z + δ) = a.G z := by
    rw [shift]
    simpa only [tx_sp] using a.G_per (z 0) (sp z) k
  have f : (fun w : V 4 × V 3 => Function.uncurry a.f (w + (δ,0))) =
      Function.uncurry a.f := by
    funext w
    change a.f (_ + δ) (w.2 + 0) = a.f w.1 w.2
    rw [add_zero, shift]
    simpa only [tx_sp] using congrFun (a.f_per (w.1 0) (sp w.1) k) w.2
  intro p hp
  have f' := congrArg (fun h => fderiv ℝ h (tx t x,p)) f
  simp only [fderiv_comp_add_right, Prod.mk_add_mk, add_zero] at f'
  have grad' : grad (fun y => ham (a.G y) p) (tx t x + δ) =
      grad (fun y => ham (a.G y) p) (tx t x) := by
    funext j
    unfold grad pd
    rw [← fderiv_comp_add_right]
    simp only [g]
  simpa only [f', g, force, grad'] using a.carries hb p hp

variable [PrimitivesAPI] [Freq]
local notation "N" => Freq.N

lemma model (p : Plan Y) (o : Ops Y) (hp : Conforms a p)
    (ht : ∃ h : Hy (ℝ → MSym 3 I I), RF.PairTransport (stage a p o) (qsum (a.q N)) h) :
    RF.PairModel (stage a p o) (a.q N) where
  rapid i := (a.state_profile i).rapid
  band := a.scaledPower_band a.lift
  amplitude i t z :=
    Budget.uniform_std sharp (fun _ => True)
      (fun w : ℝ × PS 3 => ‖a.shade a.lift i w.1 w.2‖) (fun _ => 1)
      (fun w _ => (a.state_profile i).macroParam.val w.1 w.2.1 w.2.2)
      (t,z.1,N⁻¹ • z.2) (.of_forall trivial)
  wave := by
    filter_upwards [Freq.huge.pos] with _ hN i t _ z hz
    change p.wave i t 0 z * _ * (p.wave i t 0 z)ᴴ = _
    rw [hp.wave_zero i t hz]
    exact a.q_project i hN t hz
  sync := Freq.huge.pos.mono fun hN t _ =>
    a.scaledPower_synced t Rad.buffer_ok
      (fun σ => a.lift_synced σ t Rad.buffer.lt_one.le) hN.ne'
  transport := ht
  mean t h := RBall.zero.congr
    ((Freq.huge.pos.and h).mono fun ⟨hN,ht⟩ => (hp.mean o hN ht).symm)

end

/-!
## Conclude pair model
-/

section

open SmoothBranching.Ultra SmoothBranching.Stat

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (p : Plan Y) (o : Ops Y)

private lemma layered [FIO.API] [QTAPI] [DeliveryAPI]
    (hp : Conforms a p) (ho : ReadyOps a o) (w : Weave a o) :
    TwoLayer (a.bundle State) (a.bundle State) 1 (base a p o).H
      (fun t => (base a p o).G t 0) (nextG a p w) := by
  have v := hp.valid o ho
  have h₀ := w.V₁.comp ((TwoLayer.coeff v.c₀ v.c₀_sync 0).comp w.U₀)
  have h₁ := w.V₀.comp ((TwoLayer.coeff v.c₁ v.c₁_sync 0).comp w.U₁)
  simp_rw [principal]
  simp only [zero_add, add_zero] at h₀ h₁
  unfold Sys.H
  exact h₀.add h₁

public theorem provide [FIO.API] [QTAPI] [DeliveryAPI]
    [PrimitivesAPI] [GeoAPI] [LiftAPI] [FeedbackAPI] [InteractionAPI] [MaxwellAPI] : WKBAPI := by
  constructor
  intro _ _ _ a p o hp ho hw
  obtain ⟨w⟩ := hw
  have h := layered a p o hp ho w
  refine model a p o hp ⟨nextG a p w, h.next.cong_degree (by norm_num),
    fun t _ => ((h.expansion t).mono_rad Rad.core_lt_wide.le).cong_order (by norm_num), ?_⟩
  filter_upwards [Freq.huge.pos, (hp.valid o ho).diagonal, h.top.smooth 2]
    with _ hN diag dg σ t ht z hx hz
  exact projected a σ t hN hz (carries_joined a ht hx) (base a p o) (nextG a p w)
    (diag t) (fun i _ => hp.phase_zero i t) (fun i _ => hp.wave_zero i t)
    (F.Project.spatial (f := fun t => (base a p o).G t 0) (dg (t,z) hz))
    (fun i v => polar a p o i v t hz hp ho w)

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Reduction.WKB.provide

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WKB
