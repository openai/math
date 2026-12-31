module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Cove

import Mathlib.Analysis.Calculus.LineDeriv.Basic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Time-frequency columns

Flat wave operator and Helmholtz, and dephased reconstruction of time harmonics,
for a slice at fixed slow time.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Stab.Laser.Columns Complex

namespace Cove
open Stabilization

local notation "G" => Ten ℝ
local notation "Z" => Ten ℂ

/-! ### Finite sampling channels -/

variable {m n : ℕ} {k : ℤ} {j : Bool}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι]

def gather (a : ι → ℝ) : (ι → E) →L[ℝ] E :=
  ∑ i, a i • ContinuousLinearMap.proj i

lemma gather_apply (a : ι → ℝ) (x : ι → E) :
    gather a x = ∑ i, a i • x i := by simp [gather]

def samples (m : ℕ) {X : Type} (u : ℝ → X) (i : Trig.Index m) := u (Trig.node i)

def tuneMap (m : ℕ) (k : ℤ) : (Trig.Index m → G) →L[ℝ] Z :=
  ∑ i, harm k (fun t => Trig.wt i t) • (cVec.comp (ContinuousLinearMap.proj i))

lemma harmon_eq {u : ℝ → G} (hu : Trig m u) (k : ℤ) :
    harmon k u = tuneMap m k (samples m u) := by
  ext i : 1
  simp [tuneMap, samples, hu.harmon_sample]

lemma harmon_cd {u : E → ℝ → G} {x : E}
    (h : ∀ y, Trig m (u y)) (hc : ∀ θ, ContDiffAt ℝ ∞ (fun y => u y θ) x)
    (k : ℤ) : ContDiffAt ℝ ∞ (fun y => harmon k (u y)) x := by
  simp_rw [harmon_eq (h _)]
  exact (tuneMap m k).contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun _ => hc _)

lemma samples_jet {u : duo → ℝ → E}
    (hc : ∀ θ, ContDiffAt ℝ ∞ (fun p => u p θ) 0) :
    jetCol n (fun p => samples m (u p)) j =
      samples m (fun θ => jetCol n (fun p => u p θ) j) :=
  have hs : ContDiffAt ℝ ∞ (fun p => samples m (u p)) 0 := contDiffAt_pi.mpr fun _ => hc _
  funext fun i => (jetCol_clm (ContinuousLinearMap.proj i) hs).symm

lemma trig_jet {u : duo → ℝ → E} (h : ∀ p, Trig m (u p))
    (hc : ∀ θ, ContDiffAt ℝ ∞ (fun p => u p θ) 0) :
    Trig m (fun θ => jetCol n (fun p => u p θ) j) := by
  have hs : ContDiffAt ℝ ∞ (fun p => samples m (u p)) 0 := contDiffAt_pi.mpr fun _ => hc _
  refine Trig.of_reconstruct fun θ => ?_
  have e : (fun p => u p θ) = fun p => gather (fun i => Trig.wt i θ) (samples m (u p)) :=
    funext fun p => ((gather_apply ..).trans ((h p).reconstruct θ)).symm
  rw [e, jetCol_clm _ hs, samples_jet hc, gather_apply]
  rfl

lemma harmon_jet {u : duo → ℝ → G} (h : ∀ p, Trig m (u p))
    (hc : ∀ θ, ContDiffAt ℝ ∞ (fun p => u p θ) 0) (k : ℤ) :
    harmon k (fun θ => jetCol n (fun p => u p θ) j) =
      jetCol n (fun p => harmon k (u p)) j := by
  have hs : ContDiffAt ℝ ∞ (fun p => samples m (u p)) 0 := contDiffAt_pi.mpr fun _ => hc _
  simp_rw [harmon_eq (trig_jet h hc), harmon_eq (h _)]
  rw [jetCol_clm _ hs, samples_jet hc]

/-! ### Wave versus Helmholtz -/

structure Strum (m : ℕ) (v : V 4 → G) : Prop where
  cd : ContDiff ℝ ∞ v
  trig (x) : Trig m (fun T => v (tx T x))

lemma surface_diag (v : V 4 → E) (z : V 4) : surface v z =
    -pd 0 (pd 0 v) z + ∑ i : Fin 3, pd i.succ (pd i.succ v) z := by
  simp [surface, boxJet, SmoothBranching.eta, j2, hess, Matrix.diagonal_apply, ite_smul]
  rw [Fin.sum_univ_succ]
  simp

def pitch (v : V 4 → G) (k : ℤ) (x : V 3) := harmon k (fun T => v (tx T x))

namespace Strum
open SmoothBranching.Extensions

variable {v : V 4 → G} (h : Strum m v)
include h

lemma diff : Differentiable ℝ v := h.cd.differentiable (by simp)

lemma pitch_cd (k) : ContDiff ℝ ∞ (pitch v k) :=
  contDiff_iff_contDiffAt.mpr fun _ => harmon_cd h.trig
    (fun _ => (h.cd.comp (contDiff_const.tx contDiff_id)).contDiffAt) k

lemma pdT (x) : (fun T => pd 0 v (tx T x)) = deriv (fun T => v (tx T x)) :=
  funext fun _ => (hasDerivAt_tx_left (h.diff _)).deriv.symm

lemma pdX (T x) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => v (tx T (x+s • Pi.single i 1)))
      (pd i.succ v (tx T x)) 0 := by
  rw [← pd_tx_right (h.diff _)]
  have hd : DifferentiableAt ℝ (fun x => v (tx T x)) x :=
    (h.diff _).comp _ ((differentiableAt_const _).tx differentiableAt_id)
  exact hd.hasFDerivAt.hasLineDerivAt _

lemma pd_strum (i) : Strum m (pd i v) where
  cd := h.cd.pd i (by simp)
  trig x := by
    cases i using Fin.cases with
    | zero => rw [h.pdT]; exact (h.trig x).deriv
    | succ i =>
      apply Trig.of_hasDerivAt _ (fun T => h.pdX T x i)
      exact Eventually.of_forall fun _ => h.trig _

lemma pitch_time (k x) :
    pitch (pd 0 v) k x = (I * k) • pitch v k x :=
  harmon_hasDerivAt (h.trig x).periodic ((h.pd_strum 0).trig x).continuous
    (fun _ => hasDerivAt_tx_left (h.diff _)) k

lemma pitch_space (k : ℤ) (i : Fin 3) :
    pitch (pd i.succ v) k = pd i (pitch v k) := by
  funext x
  have hd := Trig.harmon_hasDerivAt_param
    (Eventually.of_forall fun _ => h.trig _) (fun T => h.pdX T x i) k
  exact hd.unique (((h.pitch_cd k).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)

lemma trig_surface (x) : Trig m (fun T => surface v (tx T x)) := by
  simp_rw [surface_diag]
  exact (((h.pd_strum _).pd_strum _).trig x).neg.add
    (Trig.sum (fun i _ => ((h.pd_strum i.succ).pd_strum i.succ).trig x))

lemma pitch_surface (k x) :
    pitch (surface v) k x = lap3 (pitch v k) x + (k : ℂ)^2 • pitch v k x := by
  have hc i : Continuous (fun T => pd i (pd i v) (tx T x)) :=
    (((h.pd_strum _).pd_strum _).trig x).continuous
  have hs : Continuous (fun T => ∑ i : Fin 3, pd i.succ (pd i.succ v) (tx T x)) :=
    continuous_finsetSum _ (fun _ _ => hc _)
  rw [pitch]
  simp_rw [surface_diag]
  have hn : Continuous (fun T => -pd 0 (pd 0 v) (tx T x)) := (hc 0).neg
  rw [harmon_add hn hs, harmon_neg, harmon_sum (fun i _ => hc i.succ)]
  change -pitch (pd 0 (pd 0 v)) k x + ∑ i : Fin 3, pitch (pd i.succ (pd i.succ v)) k x = _
  simp_rw [(h.pd_strum 0).pitch_time, h.pitch_time,
    (h.pd_strum _).pitch_space, h.pitch_space]
  rw [smul_smul, ← pow_two, mul_pow, I_sq, neg_one_mul, neg_smul, neg_neg, add_comm]
  rfl

lemma helm_surface (k x i) :
    pitch (surface v) k x i = helm k (fun x => pitch v k x i) x := by
  have hd := h.pitch_cd k
  have e l : pd l (fun x => pitch v k x i) = fun x => pd l (pitch v k) x i :=
    funext fun x => pd_apply (hd.differentiable (by simp) x) i
  rw [h.pitch_surface]
  simp only [helm, lap3, e]
  rw [Pi.add_apply, Finset.sum_apply]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ =>
    (pd_apply (((hd.pd l (show ∞+1 ≤ ∞ by simp)).differentiable (by simp)) x) i).symm) rfl

end Strum

/-! ### Dephased modes

Each time frequency column has a finite expansion in terms of columns of the
fields before shifting to fast time. The deposited phase is the inner phase Ψ.
-/

variable {d t : ℝ} {c : Cove} {z : V 4}

def chirp (k : ℤ) (x : V 3) := oscK k (innerPhase x)

lemma chirp_ne_zero (k x) : chirp k x ≠ 0 := oscK_ne_zero _ _

namespace Roll

variable (r : Roll duo)

/-- Time Fourier component of the physical field column. -/
def pitchAt (j : Bool) (n : ℕ) (k : ℤ) (z : V 4) :=
  harmon k (fun T => column r.U j n (z,T))

/-- Fourier coefficient in θ before phase shift. -/
def ring (j : Bool) (n : ℕ) (k : ℤ) (z : V 4) :=
  harmon k (fun θ => column r.A j n (z,θ))

def dry (j : Bool) (n : ℕ) (k : ℤ) (z : V 4) :=
  (chirp k (sp z))⁻¹ • r.pitchAt j n k z

def gust (j : Bool) (n : ℕ) (k : ℤ) (z : V 4) :=
  jetCol n (fun p => oscK k (r.χ (p,z)-innerPhase (sp z))) j

lemma play (z) : chirp k (sp z) • r.dry j n k z = r.pitchAt j n k z :=
  smul_inv_smul₀ (chirp_ne_zero _ _) _

lemma peek (t x) :
    pitch (column (r.probe t) j n) k x = r.pitchAt j n k (tx t x) := by
  simp [pitch, pitchAt, column, probe, stage]

lemma quart (t) : Quart.mode (r.probe t) j n k =
    fun x => r.pitchAt j n k (tx t x) :=
  funext fun _ => r.peek ..

end Roll

lemma harmon_const (v : G) (k : ℤ) :
    harmon k (fun _ => v) = if k = 0 then cVec v else 0 := by
  ext i : 1
  by_cases hk : k = 0 <;> simp [harmon, harm_const, hk]

namespace Free

variable {r : Roll duo} (h : c.Free d m r)
include h

lemma U_trig (p z) : Trig m (fun T => r.U (p,z,T)) :=
  (Trig.const (r.M (p,z))).add ((h.trig p z).shift (r.χ (p,z)))

lemma A_trig_col (hz : slab d z) :
    Trig m (fun θ => column r.A j n (z,θ)) :=
  trig_jet (fun p => h.trig p z) (fun θ => cd_fix (h.As hz θ))

lemma U_trig_col (hz : slab d z) :
    Trig m (fun T => column r.U j n (z,T)) :=
  trig_jet (fun p => h.U_trig p z) (fun θ => cd_fix (h.Us hz θ))

lemma strum (ht : |t| < d) :
    Strum m (column (r.probe t) j n) where
  cd := contDiff_iff_contDiffAt.mpr fun x => column_cd (h.probe_cd ht x)
  trig x := (h.U_trig_col (j := j) (n := n) (z := tx t x) ht).congr (fun _ => by
    simp [column, Roll.probe, stage])

lemma read_ring (hz : slab d z) :
    jetCol n (fun p => harmon k (fun θ => r.A (p,z,θ))) =
      fun j => r.ring j n k z :=
  funext fun _ => (harmon_jet (fun p => h.trig p z) (fun θ => cd_fix (h.As hz θ)) k).symm

lemma A_center (p z) : harmon 0 (fun θ => r.A (p,z,θ)) = 0 :=
  funext fun i => by rw [harmon_freq_zero (h.trig p z).continuous, h.centered]; simp

lemma ring_center (hz : slab d z) : r.ring j n 0 z = 0 := by
  have e := congrFun (h.read_ring (n := n) (k := 0) hz).symm j
  simp only [h.A_center, jetCol_const, ite_self] at e
  exact e

lemma read_pitch (hz : slab d z) :
    r.pitchAt j n k z =
      jetCol n (fun p => if k = 0 then cVec (r.M (p,z)) else
        oscK k (r.χ (p,z)) • harmon k (fun θ => r.A (p,z,θ))) j := by
  refine (harmon_jet (fun p => h.U_trig p z) (fun T => cd_fix (h.Us hz T)) k).trans ?_
  congr 1
  funext p
  have hu := ((h.trig p z).shift (r.χ (p,z))).continuous
  simp only [Roll.U]
  rw [harmon_add continuous_const hu, harmon_const,
    harmon_shift (h.trig p z).periodic]
  split
  · subst k; rw [h.A_center, smul_zero, add_zero]
  · rw [zero_add]

lemma pitch_mean (hz : slab d z) :
    r.pitchAt j n 0 z = cVec (column r.M j n z) := by
  simp only [h.read_pitch hz, ↓reduceIte]
  have hs := jetCol_clm (j := j) (n := n) cVec (cd_fix (h.Ms hz))
  exact hs

lemma dry_mean (hz : slab d z) :
    r.dry j n 0 z = cVec (column r.M j n z) := by simp [Roll.dry, h.pitch_mean hz, chirp]

lemma dry_mode (hz : slab d z) (hk : k ≠ 0) :
    r.dry j n k z =
      ∑ a ∈ Finset.antidiagonal n,
        tangent (fun (x : ℂ) (v : Z) => x • v)
          (fun b => r.gust b a.1 k z) (fun b => r.ring b a.2 k z) j := by
  have ha := harmon_cd (fun p => h.trig p z) (fun θ => cd_fix (h.As hz θ)) k
  have ho : ContDiffAt ℝ ∞ (fun p => oscK k (r.χ (p,z)-innerPhase (sp z))) 0 :=
    (contDiff_oscK k).contDiffAt.comp _ ((cd_fix (h.χs hz)).sub contDiffAt_const)
  refine smul_right_injective _ (chirp_ne_zero k (sp z)) ?_
  beta_reduce
  rw [Roll.play]
  simp only [h.read_pitch hz, ite_eq_right hk]
  have e (x : ℝ) (v : Z) : oscK k x • v =
      ContinuousLinearMap.lsmul ℝ ℂ (chirp k (sp z))
        (ContinuousLinearMap.lsmul ℝ ℂ (oscK k (x-innerPhase (sp z))) v) := by
    simp [chirp, smul_smul, ← oscK_add]
  simp_rw [e]
  rw [jetCol_clm _ (((ContinuousLinearMap.lsmul ℝ ℂ).contDiff.contDiffAt.laser_comp ho rfl).clm_apply ha),
    jetCol_bilinear _ ho ha]
  simp_rw [h.read_ring hz]
  rfl

lemma gust_init : r.gust false 0 k z = 1 := by simp [Roll.gust, jetCol_zero, h.χz]

private lemma gust_fderiv (hz : slab d z) (x : ℝ) :
    jetCol n (fun p =>
        fderiv ℝ (fun y => oscK k (y-innerPhase (sp z))) (r.χ (p,z))) j x =
      x • (I*k*r.gust j n k z) := by
  let g := fun y => oscK k (y-innerPhase (sp z))
  have hg : ContDiff ℝ ∞ g := (contDiff_oscK k).comp (contDiff_id.sub contDiff_const)
  have hc := cd_fix (h.χs hz)
  have hdf := ((hg.fderiv_right (m := ∞) (by simp)).contDiffAt.laser_comp hc rfl)
  refine (jetCol_clm (ContinuousLinearMap.apply ℝ ℂ x) hdf).symm.trans ?_
  let L : ℂ →L[ℝ] ℂ := x • ((I*(k : ℂ)) • ContinuousLinearMap.id ℝ ℂ)
  have hs := jetCol_clm (j := j) (n := n) L (hg.contDiffAt.comp _ hc)
  refine Eq.trans ?_ hs
  congr 1
  funext p
  have hd (y) : HasDerivAt g (I*k*g y) y := by
    have ht := (hasDerivAt_oscK k (y-innerPhase (sp z))).scomp y
      ((hasDerivAt_id' y).sub_const (innerPhase (sp z)))
    rw [one_smul] at ht
    exact ht
  rw [(hd _).hasFDerivAt.fderiv]
  rfl

lemma gust_var (hz : slab d z) :
    r.gust true 0 k z = column r.χ true 0 z • (I*k) := by
  have hg : ContDiff ℝ ∞ (fun y => oscK k (y-innerPhase (sp z))) :=
    (contDiff_oscK k).comp (contDiff_id.sub contDiff_const)
  rw [Roll.gust, jetCol_comp_true (cd_fix (h.χs hz)) hg.contDiffAt]
  simp [h.gust_fderiv hz, h.gust_init, column]

lemma gust_step (hz : slab d z) :
    r.gust j (n+1) k z = ((n : ℝ)+1)⁻¹ •
      ∑ a ∈ Finset.antidiagonal n, ((a.2 : ℝ)+1) •
        tangent (fun (x : ℂ) (y : ℝ) => y • (I*k*x))
          (fun b => r.gust b a.1 k z) (fun b => column r.χ b (a.2+1) z) j := by
  have hg : ContDiff ℝ ∞ (fun y => oscK k (y-innerPhase (sp z))) :=
    (contDiff_oscK k).comp (contDiff_id.sub contDiff_const)
  rw [Roll.gust, jetCol_comp (cd_fix (h.χs hz)) hg.contDiffAt]
  cases j <;> simp only [tangent, h.gust_fderiv hz, column]

lemma gust_one (hz : slab d z) (hz1 : ∀ s, column r.χ s 1 z = 0) :
    r.gust j 1 k z = 0 := by
  rw [h.gust_step hz]
  cases j <;> simp [tangent, hz1]

lemma ring_outer0 (k z) : r.ring false 0 k z = 0 := by
  simp [Roll.ring, column, jetCol_zero, h.Az, harmon_zero]

lemma dry_response (hz : slab d z) (hk : k ≠ 0) :
    r.dry true 0 k z = r.ring true 0 k z := by
  rw [h.dry_mode hz hk]
  simp [tangent, h.gust_init, h.ring_outer0]

end Free

structure Mild (d : ℝ) (r : Roll duo) : Prop where
  mean0 {z : V 4} : slab d z → column r.M true 0 z = 0
  osc0 {z : V 4} : slab d z → ∀ θ, column r.A true 0 (z,θ) = 0
  mean1 {z : V 4} : slab d z → ∀ j, column r.M j 1 z = 0
  phase1 {z : V 4} : slab d z → ∀ j, column r.χ j 1 z = 0

private lemma ad1 : Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide

namespace Mild

variable {r : Roll duo} (l : Mild d r) (h : c.Free d m r)
include l h

lemma ring_z (hz : slab d z) (j k) : r.ring j 0 k z = 0 := by
  cases j
  · exact h.ring_outer0 ..
  · simp [Roll.ring, l.osc0 hz, harmon_zero]

lemma pitch_z (hz : slab d z) (k) : r.pitchAt true 0 k z = 0 := by
  by_cases hk : k = 0
  · rw [hk, h.pitch_mean hz, l.mean0 hz, map_zero]
  rw [← r.play, h.dry_response hz hk, l.ring_z h hz, smul_zero]

lemma U_z (hz : slab d z) (T) : column r.U true 0 (z,T) = 0 := by
  refine congrFun ((h.U_trig_col hz).ext_harmon (Trig.zero (n := 0)) ?_) T
  intro k _
  exact (l.pitch_z h hz k).trans (harmon_zero _).symm

lemma asset_z (ht : |t| < d) (x) : jetCol 0 (r.asset t x) true = 0 := by
  rw [h.asset_col ht, setup_jetCol_low _ (by decide), jetCol_const]
  refine Prod.ext rfl ((fullJet_congr ?_).trans (ReadsJet.fullJet.zero _))
  filter_upwards [(continuous_fst.continuousAt (x := stage t x)).eventually
    (stage_slab ht x).eventually] with y hy
  exact l.U_z h hy _

lemma dry_low (hz : slab d z) (hk : k ≠ 0) (hn : n = 1 ∨ n = 2) :
    r.dry j n k z = r.ring j n k z +
      if j then (I*k*column r.χ true 0 z) • r.ring false n k z else 0 := by
  rw [h.dry_mode hz hk]
  have hgv : r.gust true 0 k z = I*k*column r.χ true 0 z := by
    rw [h.gust_var hz, real_smul, mul_comm]
  rcases hn with rfl|rfl <;>
    cases j <;>
      simp [show Finset.antidiagonal 2 = ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)) by decide,
        ad1, tangent, h.gust_init, hgv, h.gust_one hz (l.phase1 hz), l.ring_z h hz, add_comm]

private lemma gust_two (hz : slab d z) :
    r.gust j 2 1 z = I * column r.χ j 2 z +
      if j then (I*column r.χ true 0 z)*(I*column r.χ false 2 z) else 0 := by
  rw [h.gust_step hz]
  cases j <;>
    simp [ad1, tangent, h.gust_init, h.gust_var hz, l.phase1 hz, real_smul] <;> ring

lemma dry_three (hz : slab d z) :
    r.dry j 3 1 z - (I * column r.χ false 2 z) • r.dry j 1 1 z =
      r.ring j 3 1 z +
        if j then
          (I * column r.χ true 0 z) • r.ring false 3 1 z +
          (I * column r.χ true 2 z) • r.ring false 1 1 z
        else 0 := by
  rw [l.dry_low h hz (by decide) (.inl rfl), h.dry_mode hz (by decide)]
  have hgv : r.gust true 0 1 z = I * column r.χ true 0 z := by
    rw [h.gust_var hz, real_smul, Int.cast_one, mul_one, mul_comm]
  have ad : Finset.antidiagonal (3 : ℕ) = {(0,3),(1,2),(2,1),(3,0)} := by decide
  cases j <;>
    simp [ad, tangent, h.gust_init, hgv, h.gust_one hz (l.phase1 hz),
      l.gust_two h hz, l.ring_z h hz]
  module

end Mild

/-! ### Low rules furnished by story regularity and parity -/

lemma odd_zero {v : ℝ → E} {w}
    (h : Expands v w) (hs : ∀ᶠ b in 𝓝[≠] 0, v (-b) = v b) (L) : w 1 L = 0 := by
  have kt : Tendsto (fun b : ℝ => -b) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  have kp := kt.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have kp' : Tendsto (fun b : ℝ => -b) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨kp, by
      filter_upwards [self_mem_nhdsWithin] with b hb using neg_ne_zero.mpr hb⟩
  have he : Expands (fun b => v (-b)) (fun n L => (-1:ℝ)^n • w n L) := by
    intro n
    obtain ⟨g,w',lj,hv,hh⟩ := h n
    refine ⟨_, fun b L => w' (-b) L, {
      eqn := (kp'.eventually lj.eqn).mono fun b h => by simpa using h
      poly := lj.poly.imp fun _ hh => kt.eventually hh
      smooth := fun L => (lj.smooth L).laser_comp contDiffAt_id.neg (by simp) },
      hv.comp_neg, fun L => ?_⟩
    beta_reduce
    rw [← hh]
    simpa using coeffD_scale n (-1) (fun b => w' b L)
  have eq := (he.congr hs).eq h 1 L
  have eh : ((-1:ℝ)^1 - 1) • w 1 L = 0 := by rw [sub_smul, eq, one_smul, sub_self]
  exact (smul_eq_zero.mp eh).resolve_left (by norm_num)

lemma mild_of_lift {a : ℝ} (ha : 0 < a) (g : c.Shell d)
    {H D : Story} (hH : Symmetric a d H) (hD : Symmetric a d D)
    (hM : Molds d (trim 0 D)) {K} {r : Roll (Panel K)}
    (h : c.Lifted d m H D r) (L) : Mild d (r.slice L) where
  mean0 {z} hz := by
    refine (h.expand_M g hz true).low (n := 0) ?_ L
    have hw := (Expands.of_shape hM.g hz).leading.weak
    refine (((Weak.mon 2).smul hw).mono (by decide)).congr ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    change b^2 • _ = (D b).1 _
    simp [gum, trim, lower, smul_inv_smul₀ (pow_ne_zero 2 hb)]
  osc0 {z} hz θ := by
    refine (h.expand_A hz true θ).low (n := 0) ?_ L
    have hw := (Expands.of_shape (hM.w θ) hz).leading.weak
    refine (((Weak.mon 1).smul hw).const_smul (kap 1 z)⁻¹).congr ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb' : b ≠ 0 := hb
    simp only [hem, trim, lower, lane, rho_sh (pow_four_pos hb).le (mul_one _), pow_one,
      Prod.smul_snd, Pi.smul_apply, smul_smul, ↓reduceIte]
    refine congrArg (· • _) ?_
    field_simp [(kap_one_pos z).ne']
  mean1 {z} hz j := by
    refine odd_zero (h.expand_M g hz j) ?_ L
    filter_upwards [eventually_bOK ha, h.ev hz] with b hb ev
    simp only [show (-b)^4 = b^4 by ring, meal, gum, (hH b hb _ ev.2.1).1, (hD b hb _ ev.2.1).1]
  phase1 {z} hz j := by
    refine odd_zero (h.expand_χ g hz j) ?_ L
    filter_upwards [eventually_bOK ha, h.ev hz] with b hb ev
    simp only [show (-b)^4 = b^4 by ring, silk, peel, weave, pom, (hH b hb _ ev.2.1).2.1, (hD b hb _ ev.2.1).2.1,
      phase, offset, frac, rho_neg]

/-- All ordinary roll hypotheses, including the B shapes, before specializing
to particular aperture estimates. -/
structure Concert (c : Cove) (d : ℝ) (m : ℕ) (f : MeanFn) (H D : Story) {K : ℕ}
    (r : Roll (Panel K)) : Prop extends ShowTime c d m f H D r where
  meal (j : Bool) : BShape d (c.meal H D j)
  silk (j : Bool) : BShape d (c.silk H D j)
  hem (j : Bool) (θ) : BShape d (Cove.hem (lane j H D) θ)
  mild (L) : Mild d (r.slice L)

end Cove

namespace Pier

variable {d : ℝ} {c : Pier}
open Cove (Roll mild_of_lift)

lemma concert (g : c.Hall d) {H D : Hy Story} {f : Hy MeanFn}
    (hH : c.Fit d 2 H) (hD : c.Fit d 0 D) (hf : Ev (c.c.Oil d f)) :
    ∃ m : ℕ, Ev (∃ K, ∃ r : Roll (Panel K), c.c.Concert d m f H D r) := by
  obtain ⟨m,hr⟩ := showTime g hH.first hD.reg hf
  refine ⟨m, ?_⟩
  filter_upwards [hr, meal_shapes g hH.reg hD.reg, silk_shapes g hH.reg hD.reg,
    hH.reg.molds, hD.reg.molds, c.a_pos, hH.symmetric, hD.symmetric, hD.trimmed.molds]
    with i h p q u v a b s e
  obtain ⟨K,r,h⟩ := h
  refine ⟨K, r, h, p, q, ?_, mild_of_lift a h.room b s e h.toLifted⟩
  rintro (_|_)
  · exact u.w
  · exact v.w

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
