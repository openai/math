module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Speed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SpeedJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.VacuumLimit

/-!
# Pointwise metric estimates for stability

Three ingredients in reading a metric off the raw-field solver and
measuring its error:

* Smooth composition estimates on weighted conormal jets
* Error control in terms of solver leg errors and parameter errors
* Control of normal speed, both in solver and pre-solver gauges
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix

/-!
## Lipschitz estimates in conormal norms

Smooth postcomposition acts locally Lipschitz also for the norm with
two extra derivatives, one weighted. To see this, pack the first
two derivatives, weighting the second, and apply the Lipschitz
lemma in ordinary jets to the lifted map. The latter is regular in
the weight even at zero.
-/

section

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α : ℝ} {z : V 4} {f g : V 4 → E}

theorem bnorm_prodMk {g : V 4 → F} (hz : x z < 2)
    (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) :
    bnorm k (fun y => (f y, g y)) z = max (bnorm k f z) (bnorm k g z) :=
  jnorm_prodMk (contDiffAt_comp_recenter hz hf) (contDiffAt_comp_recenter hz hg)

theorem bnorm_comp_sub [CompleteSpace F] {s : Set E} {G : E → F}
    (hs : IsCompact s) (hG : ∀ y ∈ s, ContDiffAt ℝ (k+1) G y) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z} {f g : V 4 → E}, x z < 2 →
      ContDiffAt ℝ k f z → ContDiffAt ℝ k g z → f z ∈ s → g z ∈ s →
      bnorm k f z ≤ B → bnorm k g z ≤ B →
      bnorm k (G ∘ f - G ∘ g) z ≤ C * bnorm k (f - g) z := by
  obtain ⟨C, hC, h⟩ := jnorm_comp_sub (E := BCoord) hs hG B
  exact ⟨C, hC, fun hz hf hg hfs hgs =>
    h (contDiffAt_comp_recenter hz hf) (contDiffAt_comp_recenter hz hg)
      (by simpa [recenter_zero] using hfs) (by simpa [recenter_zero] using hgs)⟩

namespace Pack

abbrev Data (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × (V 4 →L[ℝ] E) × (V 4 →L[ℝ] V 4 →L[ℝ] E)

def data (r : ℝ) (f : V 4 → E) (y : V 4) : Data E :=
  (f y, fderiv ℝ f y, r • fderiv ℝ (fderiv ℝ f) y)

variable {r : ℝ}

theorem data_cd (hf : ContDiffAt ℝ (k+2) f z) :
    ContDiffAt ℝ k (data r f) z := by
  have hd := hf.fderiv_right (m := k+1) (by rw [add_assoc]; rfl)
  have hdd := hd.fderiv_right le_rfl
  have hm := (contDiffAt_const (c := r)).fun_smul hdd
  exact (hf.of_le le_self_add).prodMk ((hd.of_le le_self_add).prodMk hm)

theorem bnorm_data (hz : x z ∈ Ioo 0 2) (hf : ContDiffAt ℝ (k+2) f z) :
    bnorm k (data ((x z)^α) f) z = bnorm2 k α f z := by
  have hd := hf.fderiv_right (m := k+1) (by rw [add_assoc]; rfl)
  have hdd := hd.fderiv_right le_rfl
  have hp := contDiffAt_comp_recenter hz.2 hdd
  unfold data
  rw [bnorm_prodMk hz.2 (hf.of_le le_self_add)
        ((hd.of_le le_self_add).prodMk (contDiffAt_const.fun_smul hdd)),
    bnorm_prodMk hz.2 (hd.of_le le_self_add) (contDiffAt_const.fun_smul hdd)]
  have he := jnorm_const_smul ((x z)^α) hp
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)] at he
  exact congrArg (fun t => max (bnorm k f z) (max (bnorm k (fderiv ℝ f) z) t)) he

theorem data_sub (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    data r (f-g) =ᶠ[𝓝 z] data r f - data r g := by
  have hd : fderiv ℝ (f-g) =ᶠ[𝓝 z] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hf hg
    exact fderiv_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))
  have hf' := hf.fderiv_right (m := 1) le_rfl
  have hg' := hg.fderiv_right (m := 1) le_rfl
  filter_upwards [hd, hd.fderiv (𝕜 := ℝ), hf'.eventually (by simp), hg'.eventually (by simp)]
    with y h1 h2 hf hg
  rw [data, h1, h2, fderiv_sub (hf.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero), smul_sub]
  rfl

def lift (G : E → F) (d : ℝ × Data E) : Data F :=
  let u := d.2.1
  let du := d.2.2.1
  let c := ContinuousLinearMap.compL ℝ (V 4) E F
  (G u,
   (fderiv ℝ G u).comp du,
   (c (fderiv ℝ G u)).comp d.2.2.2 +
     d.1 • (c.flip du).comp ((fderiv ℝ (fderiv ℝ G) u).comp du))

variable {G : E → F} {n : ℕ∞ω}

theorem lift_cd {d : ℝ × Data E} (hG : ContDiffAt ℝ (n+2) G d.2.1) :
    ContDiffAt ℝ n (lift G) d := by
  let c := ContinuousLinearMap.compL ℝ (V 4) E F
  have hs : ContDiffAt ℝ n Prod.snd d := contDiffAt_snd
  have hd := hG.fderiv_right (m := n+1) (by rw [add_assoc]; rfl)
  have h1 := (hd.of_le le_self_add).comp d hs.fst
  have h2 := ((hd.fderiv_right le_rfl).comp d hs.fst).clm_comp hs.snd.fst
  have ha := (c.contDiff.comp_contDiffAt d h1).clm_comp hs.snd.snd
  have hb := (c.flip.contDiff.comp_contDiffAt d hs.snd.fst).clm_comp h2
  exact ((hG.of_le le_self_add).comp d hs.fst).prodMk ((h1.clm_comp hs.snd.fst).prodMk
    (ha.add (contDiffAt_fst.fun_smul hb)))

theorem data_comp (hf : ContDiffAt ℝ 2 f z) (hG : ContDiffAt ℝ 2 G (f z)) :
    data r (G ∘ f) =ᶠ[𝓝 z] fun y => lift G (r, data r f y) := by
  have hc := (hf.eventually (by simp)).and
    (hf.continuousAt.eventually (hG.eventually (by simp)))
  have hd : fderiv ℝ (G ∘ f) =ᶠ[𝓝 z] fun y =>
      (fderiv ℝ G (f y)).comp (fderiv ℝ f y) :=
    hc.mono fun y hy => fderiv_comp y (hy.2.differentiableAt (by decide))
      (hy.1.differentiableAt (by decide))
  filter_upwards [hc, hd, hd.fderiv (𝕜 := ℝ)] with y hy h1 h2
  have hdf := (hy.1.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hdG := (hy.2.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hdd := ((hdG.hasFDerivAt.comp y (hy.1.differentiableAt
    (by decide)).hasFDerivAt).clm_comp hdf.hasFDerivAt).fderiv
  rw [data, h1, h2.trans hdd, smul_add, ← ContinuousLinearMap.comp_smul]
  rfl

def prep (r : ℝ) (f : V 4 → E) (y : V 4) := (r, data r f y)

theorem bnorm_prep_sub (hz : x z ∈ Ioo 0 2) (hf : ContDiffAt ℝ (k+2) f z)
    (hg : ContDiffAt ℝ (k+2) g z) :
    bnorm k (prep ((x z)^α) f - prep ((x z)^α) g) z = bnorm2 k α (f-g) z := by
  let r := (x z)^α
  have he : prep r f - prep r g =ᶠ[𝓝 z] fun y => ((0:ℝ), data r (f-g) y) :=
    (data_sub (r := r) (hf.of_le le_add_self) (hg.of_le le_add_self)).mono fun y hy =>
      Prod.ext (sub_self _) hy.symm
  rw [bnorm_congr he, bnorm_prodMk hz.2 contDiffAt_const (data_cd (f := f-g) (hf.sub hg)),
    bnorm_const, norm_zero, max_eq_right (bnorm_nonneg ..)]
  exact bnorm_data hz (hf.sub hg)

end Pack

open Pack

theorem bnorm2_comp_sub [FiniteDimensional ℝ E] [CompleteSpace F]
    {s : Set E} {G : E → F} (hs : IsCompact s)
    (hG : ∀ y ∈ s, ContDiffAt ℝ (k+3) G y) (ha : 0 ≤ α) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z} {f g : V 4 → E}, x z ∈ Ioc 0 1 →
      ContDiffAt ℝ (k+2) f z → ContDiffAt ℝ (k+2) g z → f z ∈ s → g z ∈ s →
      bnorm2 k α f z ≤ B → bnorm2 k α g z ≤ B →
      bnorm2 k α (G ∘ f - G ∘ g) z ≤ C * bnorm2 k α (f-g) z := by
  let : ProperSpace (ℝ × Data E) := FiniteDimensional.proper_real (ℝ × Data E)
  let M := max 1 B
  let t := Metric.closedBall (0 : ℝ × Data E) M ∩ {d | d.2.1 ∈ s}
  have ht : IsCompact t := (isCompact_closedBall _ _).inter_right
    (hs.isClosed.preimage continuous_snd.fst)
  obtain ⟨C, hC, h⟩ := bnorm_comp_sub (k := k) (G := lift G) ht
    (fun d hd => lift_cd (by rw [add_assoc]; exact hG _ hd.2)) M
  refine ⟨C, hC, ?_⟩
  intro z f g hz hf hg hfs hgs hfb hgb
  have hz' : x z ∈ Ioo 0 2 := ⟨hz.1, hz.2.trans_lt (by norm_num)⟩
  let r := (x z)^α
  have hr : ‖r‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)]
    exact Real.rpow_le_one hz.1.le hz.2 ha
  have aux {f : V 4 → E} (hf : ContDiffAt ℝ (k+2) f z) (hfs : f z ∈ s)
      (hfb : bnorm2 k α f z ≤ B) :
      ContDiffAt ℝ k (prep r f) z ∧ prep r f z ∈ t ∧ bnorm k (prep r f) z ≤ M := by
    have h : bnorm k (prep r f) z ≤ M := by
      unfold prep
      rw [bnorm_prodMk hz'.2 contDiffAt_const (data_cd hf), bnorm_data hz' hf, bnorm_const]
      exact max_le_max hr hfb
    exact ⟨contDiffAt_const.prodMk (data_cd hf),
      ⟨Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans ((norm_le_bnorm ..).trans h)),
        hfs⟩, h⟩
  obtain ⟨hfc, hft, hfM⟩ := aux hf hfs hfb
  obtain ⟨hgc, hgt, hgM⟩ := aux hg hgs hgb
  have hh := h hz'.2 hfc hgc hft hgt hfM hgM
  have hle : (k:ℕ∞ω)+2 ≤ k+3 := add_le_add le_rfl (by decide)
  have hGf := (hG _ hfs).of_le hle
  have hGg := (hG _ hgs).of_le hle
  have hc : ContDiffAt ℝ (k+2) (G ∘ f - G ∘ g) z :=
    (hGf.comp z hf).sub (hGg.comp z hg)
  have he : data r (G ∘ f - G ∘ g) =ᶠ[𝓝 z] lift G ∘ prep r f - lift G ∘ prep r g :=
    (data_sub ((hGf.comp z hf).of_le le_add_self) ((hGg.comp z hg).of_le le_add_self)).trans
      ((data_comp (hf.of_le le_add_self) (hGf.of_le le_add_self)).sub
        (data_comp (hg.of_le le_add_self) (hGg.of_le le_add_self)))
  rw [← bnorm_data hz' hc, bnorm_congr he, ← bnorm_prep_sub hz' hf hg]
  exact hh

theorem bnorm2_le_jnorm (k : ℕ) (ha : 0 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z} {f : V 4 → E}, x z ∈ Ioc 0 1 →
      ContDiffAt ℝ (k+2) f z → bnorm2 k α f z ≤ C * jnorm (k+2) f z := by
  have hb : (1:ℝ) < 2 := by norm_num
  obtain ⟨C, hC, h⟩ := exists_bnorm_le_jnorm (E := E) k hb
  obtain ⟨D, hD, h'⟩ := exists_bnorm_le_jnorm (E := V 4 →L[ℝ] E) k hb
  obtain ⟨A, hA, h''⟩ := exists_bnorm_le_jnorm (E := V 4 →L[ℝ] V 4 →L[ℝ] E) k hb
  let M := max C (max D A)
  have hM : 0 < M := hC.trans_le (le_max_left ..)
  refine ⟨M, hM, ?_⟩
  intro z f hz hf
  have hz' := Ioc_subset_Icc_self hz
  have hd := hf.fderiv_right (m := k+1) (by rw [add_assoc]; rfl)
  refine max_le ((h hz' (hf.of_le le_self_add)).trans ?_) (max_le
    ((h' hz' (hd.of_le le_self_add)).trans ?_) ?_)
  · exact mul_le_mul (le_max_left ..) (jnorm_mono (by omega)) (jnorm_nonneg ..) hM.le
  · exact mul_le_mul (le_max_of_le_right (le_max_left ..))
      ((jnorm_mono k.le_succ).trans jnorm_fderiv_le) (jnorm_nonneg ..) hM.le
  · exact (mul_le_of_le_one_left (bnorm_nonneg ..)
      (Real.rpow_le_one hz.1.le hz.2 ha)).trans
      ((h'' hz' (hd.fderiv_right le_rfl)).trans
        (mul_le_mul (le_max_of_le_right (le_max_right ..))
          (jnorm_fderiv_le.trans jnorm_fderiv_le) (jnorm_nonneg ..) hM.le))

end

/-!
## Reading a compactified metric from raw data

Uniform Lipschitz estimates, relative to the error in connection legs
(after subtracting a time-dependent model), in both norms. Also applies
when one field is a frozen model. This is all pointwise in the jet,
independent of the equations.
-/

section
namespace Stabilize

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff

open SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances.Elementwise

def rangeP := Metric.closedBall (0 : V 4) (1/200)
def rangeZ := {z : V 4 | z 0 ∈ Icc (-1) 1 ∧ x z ∈ Icc 0 0.6}

theorem compact_rangeP : IsCompact rangeP := isCompact_closedBall ..

theorem compact_rangeZ : IsCompact rangeZ := isCompact_time_x isCompact_Icc isCompact_Icc

variable {p z : V 4}

theorem mem_rangeP : p ∈ rangeP ↔ ‖p‖ ≤ 1/200 :=
  Metric.mem_closedBall.trans (by rw [dist_zero_right])

theorem small (hp : p ∈ rangeP) : ‖p‖ < 1/100 :=
  (mem_rangeP.mp hp).trans_lt (by norm_num)

theorem band (hz : x z ∈ Icc 0 0.6) : x z ∈ Model.band :=
  ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩

/-- Frame leg arrays, indexed first by coordinate then internal index. -/
abbrev Leg := Frm (V 4)

def leg : Raw →L[ℝ] Leg :=
  LinearMap.toContinuousLinearMap ⟨⟨fun u => legs u.A, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def gram (l : Leg) : Mat 4 4 := pull (eta 4) (legsMat l)

variable {n : ℕ∞ω} {k : ℕ}

theorem cd_legsMat : ContDiff ℝ n legsMat :=
  (LinearMap.toContinuousLinearMap
    (⟨⟨legsMat, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Leg →ₗ[ℝ] Mat 4 4)).contDiff

theorem cd_gram : ContDiff ℝ n gram :=
  (cd_legsMat.matrix_transpose.matrix_mul contDiff_const).matrix_mul cd_legsMat

/-- Conditions at the point on the parameter curve. -/
structure PathJet (k : ℕ) (z : V 4) (q : ℝ → V 4) : Prop where
  xz : x z ∈ Ioc 0 0.6
  p : q (z 0) ∈ rangeP
  cd : ContDiffAt ℝ (k+2) q (z 0)
  bound : jnorm (k+2) q (z 0) ≤ 1

def refLeg (q : ℝ → V 4) (y : V 4) := leg (Model.raw (q (y 0)) y)

/-- A leg field near the moving-model leg field. -/
structure LegJet (k : ℕ) (z : V 4) (q : ℝ → V 4) (l : V 4 → Leg) : Prop where
  path : PathJet k z q
  cd : ContDiffAt ℝ (k+2) l z
  err : bnorm2 k 0.875 (l - refLeg q) z ≤ 1

variable {q q' : ℝ → V 4} {l l' : V 4 → Leg}

namespace PathJet

theorem region (h : PathJet k z q) : x z ∈ Model.band :=
  band (Ioc_subset_Icc_self h.xz)

theorem x_one (h : PathJet k z q) : x z ∈ Ioc 0 1 :=
  ⟨h.xz.1, h.xz.2.trans (by norm_num)⟩

theorem cd_ref (h : PathJet k z q) : ContDiffAt ℝ (k+2) (refLeg q) z := by
  have hn : (k:ℕ∞ω)+2 ≤ ∞ := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add]
    exact WithTop.coe_le_coe.mpr le_top
  have hr := (Model.contDiffAt_raw_joint (small h.p) h.region).of_le hn
  exact leg.contDiff.comp_contDiffAt z (hr.comp z (f := fun y => (q (y 0), y))
    ((h.cd.comp z (contDiffAt_apply ℝ ℝ 0 z)).prodMk contDiffAt_id))

private def pair (z : V 4) (q : ℝ → V 4) (y : V 4) :=
  (q (y 0), y + tx (-z 0) 0)

private theorem pair_mem (h : PathJet k z q) : pair z q z ∈ rangeP ×ˢ rangeZ :=
  ⟨h.p, by simp [pair], by simpa [pair, x_add_time] using Ioc_subset_Icc_self h.xz⟩

private theorem cd_pair (h : PathJet k z q) :
    ContDiffAt ℝ (k+2) (pair z q) z :=
  (h.cd.comp z (contDiffAt_apply ℝ ℝ 0 z)).prodMk (contDiffAt_id.add contDiffAt_const)

private theorem time_bound {k : ℕ} (hc : ContDiffAt ℝ k q (z 0)) :
    jnorm k (fun y : V 4 => q (y 0)) z ≤ jnorm k q (z 0) := by
  let T : V 4 →L[ℝ] ℝ := .proj 0
  have h := jnorm_comp_clm (y := z) T hc
  have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun y =>
    (norm_le_pi_norm y 0).trans (one_mul _).ge
  rw [max_eq_left hT, one_pow, one_mul] at h
  exact h

private theorem cd_nat (h : PathJet k z q) :
    ContDiffAt ℝ ((k+2:ℕ):ℕ∞ω) q (z 0) := by simpa using h.cd

private theorem pair_sub (h : PathJet k z q) (h' : PathJet k z q') :
    jnorm (k+2) (pair z q - pair z q') z ≤ jnorm (k+2) (q-q') (z 0) := by
  have he : pair z q - pair z q' = fun y => ((q-q') (y 0), 0) :=
    funext fun _ => Prod.ext rfl (sub_self _)
  have hc : ContDiffAt ℝ ((k+2:ℕ):ℕ∞ω) (q-q') (z 0) := h.cd_nat.sub h'.cd_nat
  have ht : ContDiffAt ℝ ((k+2:ℕ):ℕ∞ω) (fun y => (q-q') (y 0)) z :=
    hc.comp z (contDiffAt_apply ℝ ℝ 0 z)
  rw [he, jnorm_prodMk ht contDiffAt_const, jnorm_const, norm_zero]
  exact max_le (time_bound hc) (jnorm_nonneg ..)

private theorem pair_bound (k : ℕ) : ∃ B : ℝ, ∀ {z q}, PathJet k z q →
    jnorm (k+2) (pair z q) z ≤ B := by
  obtain ⟨C, _, hc⟩ := jnorm_bound (k := k+2) compact_rangeZ (fun _ _ => contDiffAt_id)
  refine ⟨max 1 C, fun {z q} h => ?_⟩
  have ht : ContDiffAt ℝ ((k+2:ℕ):ℕ∞ω) (fun y => q (y 0)) z :=
    h.cd_nat.comp z (contDiffAt_apply ℝ ℝ 0 z)
  have hs : ContDiffAt ℝ ((k+2:ℕ):ℕ∞ω) (fun y => y + tx (-z 0) 0) z :=
    contDiffAt_id.add contDiffAt_const
  unfold pair
  rw [jnorm_prodMk ht hs]
  exact max_le_max ((time_bound h.cd_nat).trans h.bound)
    ((jnorm_comp_add_right (k+2) id _ z).le.trans (hc _ h.pair_mem.2))

private def modelLeg (r : V 4 × V 4) := leg (Model.raw r.1 r.2)

private theorem cd_modelLeg (r) (hr : r ∈ rangeP ×ˢ rangeZ) :
    ContDiffAt ℝ ∞ modelLeg r :=
  leg.contDiff.comp_contDiffAt r (Model.contDiffAt_raw_joint (small hr.1) (band hr.2.2))

private theorem ref_eq (q : ℝ → V 4) (z) : refLeg q = modelLeg ∘ pair z q := by
  funext y
  simp only [refLeg, modelLeg, pair, Function.comp_apply]
  exact congrArg leg (Model.raw_eq_of_sp_eq _ (by rw [sp_add, sp_tx, add_zero]))

theorem ref_bound (k : ℕ) : ∃ C : ℝ, ∀ {z q}, PathJet k z q →
    bnorm2 k 0.875 (refLeg q) z ≤ C := by
  obtain ⟨B, hB⟩ := pair_bound k
  obtain ⟨C, _, hb⟩ := jnorm_comp_compact (E := V 4) (k := k+2)
    (compact_rangeP.prod compact_rangeZ)
    (fun r hr => (cd_modelLeg r hr).of_le (WithTop.coe_le_coe.mpr le_top)) B
  obtain ⟨D, hD, hd⟩ := bnorm2_le_jnorm (E := Leg) k (α := 0.875) (by norm_num)
  refine ⟨D*C, fun {z q} h => (hd h.x_one h.cd_ref).trans
    (mul_le_mul_of_nonneg_left ?_ hD.le)⟩
  rw [ref_eq q z]
  exact hb (by simpa using h.cd_pair) h.pair_mem (hB h)

theorem ref_lip (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {z q q'}, PathJet k z q →
    PathJet k z q' →
    bnorm2 k 0.875 (refLeg q - refLeg q') z ≤ C * jnorm (k+2) (q-q') (z 0) := by
  have hn : ((k+2:ℕ):ℕ∞ω) + 1 ≤ ∞ := by
    rw [← Nat.cast_add_one]
    exact WithTop.coe_le_coe.mpr le_top
  obtain ⟨B, hB⟩ := pair_bound k
  obtain ⟨C, hC, hb⟩ := jnorm_comp_sub (E := V 4)
    (compact_rangeP.prod compact_rangeZ)
    (fun r hr => (cd_modelLeg r hr).of_le hn) B
  obtain ⟨D, hD, hd⟩ := bnorm2_le_jnorm (E := Leg) k (α := 0.875) (by norm_num)
  refine ⟨D*C, mul_pos hD hC, ?_⟩
  intro z q q' h h'
  rw [mul_assoc]
  have hc : ContDiffAt ℝ (k+2) (refLeg q - refLeg q') z := h.cd_ref.sub h'.cd_ref
  refine (hd h.x_one hc).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  rw [ref_eq q z, ref_eq q' z]
  exact (hb (by simpa using h.cd_pair) (by simpa using h'.cd_pair)
    h.pair_mem h'.pair_mem (hB h) (hB h')).trans
      (mul_le_mul_of_nonneg_left (h.pair_sub h') hC.le)

end PathJet

theorem PathJet.two (h : PathJet k z q) : x z < 2 :=
  h.x_one.2.trans_lt (by norm_num)

namespace LegJet

theorem cd_err (h : LegJet k z q l) : ContDiffAt ℝ (k+2) (l-refLeg q) z :=
  h.cd.sub h.path.cd_ref

theorem frozen (hz : x z ∈ Ioc 0 0.6) (hp : p ∈ rangeP) :
    LegJet k z (fun _ => p) (refLeg fun _ => p) := by
  have h : PathJet k z (fun _ => p) :=
    ⟨hz, hp, contDiffAt_const, (jnorm_const ..).le.trans
      ((mem_rangeP.mp hp).trans (by norm_num))⟩
  exact ⟨h, h.cd_ref, by rw [sub_self, bnorm2_zero]; exact zero_le_one⟩

theorem bound (k : ℕ) : ∃ B : ℝ, ∀ {z q l}, LegJet k z q l →
    bnorm2 k 0.875 l z ≤ B := by
  obtain ⟨B, hB⟩ := PathJet.ref_bound k
  refine ⟨1+B, fun {z q l} h => ?_⟩
  have ha := bnorm2_add (α := 0.875) h.path.two h.cd_err h.path.cd_ref
  rw [sub_add_cancel] at ha
  exact ha.trans (add_le_add h.err (hB h.path))

end LegJet

structure MetricLip (k : ℕ) (C : ℝ) : Prop where
  two : ∀ {z q q' l l'} {δ : ℝ}, LegJet k z q l → LegJet k z q' l' →
    jnorm (k+2) (q-q') (z 0) ≤ δ → bnorm2 k 0.875 ((l-refLeg q)-(l'-refLeg q')) z ≤ δ →
    bnorm2 k 0.875 (gram ∘ l - gram ∘ l') z ≤ C*δ
  conormal : ∀ {z q q' l l'} {δ : ℝ}, LegJet k z q l → LegJet k z q' l' →
    jnorm (k+2) (q-q') (z 0) ≤ δ → bnorm k ((l-refLeg q)-(l'-refLeg q')) z ≤ δ →
    bnorm k (gram ∘ l - gram ∘ l') z ≤ C*δ

theorem metricLip (k : ℕ) : ∃ C : ℝ, 0 < C ∧ MetricLip k C := by
  obtain ⟨B, hB⟩ := LegJet.bound k
  obtain ⟨A, hA, ha⟩ := PathJet.ref_lip k
  have hs := isCompact_closedBall (0 : Leg) B
  have hs' {z q l} (h : LegJet k z q l) : l z ∈ Metric.closedBall 0 B :=
    Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans
      ((norm_le_bnorm k l z).trans (bnorm_le_bnorm2.trans (hB h))))
  obtain ⟨M, hM, hm⟩ := bnorm2_comp_sub (k := k) (α := 0.875) hs
    (fun _ _ => cd_gram.contDiffAt) (by norm_num) B
  obtain ⟨N, hN, hn⟩ := bnorm_comp_sub (k := k) hs (fun _ _ => cd_gram.contDiffAt) B
  let K := max M N
  have hK : 0 < K := hM.trans_le (le_max_left ..)
  refine ⟨K*(1+A), mul_pos hK (add_pos one_pos hA), ⟨?_, ?_⟩⟩
  all_goals
    intro z q q' l l' δ h h' hq hd
    have hr : ContDiffAt ℝ (k+2) (refLeg q - refLeg q') z :=
      h.path.cd_ref.sub h'.path.cd_ref
    have he : ContDiffAt ℝ (k+2) ((l-refLeg q)-(l'-refLeg q')) z :=
      h.cd_err.sub h'.cd_err
    have hl : l-l' = (l-refLeg q)-(l'-refLeg q') + (refLeg q - refLeg q') := by abel
    have hv := (ha h.path h'.path).trans (mul_le_mul_of_nonneg_left hq hA.le)
    rw [mul_assoc, add_mul, one_mul]
  · refine (hm h.path.x_one h.cd h'.cd (hs' h) (hs' h') (hB h) (hB h')).trans
      (mul_le_mul (le_max_left ..) ?_ (bnorm2_nonneg ..) hK.le)
    rw [hl]
    exact (bnorm2_add h.path.two he hr).trans (add_le_add hd hv)
  · refine (hn h.path.two (h.cd.of_le le_self_add) (h'.cd.of_le le_self_add) (hs' h) (hs' h')
      (bnorm_le_bnorm2.trans (hB h)) (bnorm_le_bnorm2.trans (hB h'))).trans
        (mul_le_mul (le_max_right ..) ?_ (bnorm_nonneg ..) hK.le)
    rw [hl]
    exact (bnorm_add h.path.two (he.of_le le_self_add) (hr.of_le le_self_add)).trans
      (add_le_add hd (bnorm_le_bnorm2.trans hv))

theorem model_eq_gram (hp : p ∈ rangeP) (hz : x z ∈ Model.band) :
    Model.g p =ᶠ[𝓝 z] gram ∘ refLeg (fun _ => p) :=
  (continuous_x.continuousAt.eventually
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hz))).mono fun _ h =>
      (Model.metric_raw (small hp) h).symm

namespace MetricLip

variable {C δ : ℝ}

theorem two_model (hm : MetricLip k C) (h : LegJet k z q l)
    (hp : p ∈ rangeP) (hq : jnorm (k+2) (q - fun _ => p) (z 0) ≤ δ)
    (hd : bnorm2 k 0.875 (l-refLeg q) z ≤ δ) :
    bnorm2 k 0.875 (gram ∘ l - Model.g p) z ≤ C*δ := by
  have he : gram ∘ l - Model.g p =ᶠ[𝓝 z] gram ∘ l - gram ∘ refLeg (fun _ => p) :=
    EventuallyEq.rfl.sub (model_eq_gram hp h.path.region)
  rw [bnorm2_congr he]
  exact hm.two h (.frozen h.path.xz hp) hq (by rwa [sub_self, sub_zero])

theorem conormal_model (hm : MetricLip k C) (h : LegJet k z q l)
    (hp : p ∈ rangeP) (hq : jnorm (k+2) (q - fun _ => p) (z 0) ≤ δ)
    (hd : bnorm k (l-refLeg q) z ≤ δ) :
    bnorm k (gram ∘ l - Model.g p) z ≤ C*δ := by
  have he : gram ∘ l - Model.g p =ᶠ[𝓝 z] gram ∘ l - gram ∘ refLeg (fun _ => p) :=
    EventuallyEq.rfl.sub (model_eq_gram hp h.path.region)
  rw [bnorm_congr he]
  exact hm.conormal h (.frozen h.path.xz hp) hq (by rwa [sub_self, sub_zero])

end MetricLip
end Stabilize
end

/-!
## Vacuum and normal speed estimates

We assemble two estimates for the normal speed difference, both
gaining a factor of x:

* before the gauge handoff, use the conformal Ricci identity and
  the regular formula in terms of a weighted second order jet;
* after the handoff, use the parallel-tractor identity of
  `Outer.ReadAPI` to use only fast-decaying data: the Leg and λ
  slots of the connection, not differentiated.

Also some pointwise helpers for vacuum under translation and gluing,
and for the stationary model.
-/

namespace Stabilize

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff

open SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances.Elementwise

abbrev Field := V 4 → Mat 4 4

structure VacuumAt (n : ℕ∞ω) (g : Field) (z : V 4) : Prop where
  cd : ContDiffAt ℝ n g z
  symm : (g z).IsSymm
  ricci : Coord.ricci (physical g) z = 0

variable {n : ℕ∞ω} {g g' : Field} {z p : V 4}

theorem vacuum_iff {s : Set (V 4)} :
    VacuumOn n s g ↔ ∀ z ∈ s, VacuumAt n g z :=
  ⟨fun h z hz => ⟨h.smooth z hz, h.symm z hz, h.ricci z hz⟩,
   fun h => ⟨fun z hz => (h z hz).cd, fun z hz => (h z hz).symm, fun z hz => (h z hz).ricci⟩⟩

theorem VacuumAt.congr (h : VacuumAt n g z) (he : g' =ᶠ[𝓝 z] g) :
    VacuumAt n g' z :=
  ⟨h.cd.congr_of_eventuallyEq he, he.self_of_nhds.symm ▸ h.symm,
    (Coord.ricci_congr (he.mono fun y hy => congrArg ((x y ^ 2)⁻¹ • ·) hy)).trans h.ricci⟩

theorem VacuumAt.shift {t : ℝ} (h : VacuumAt n g (z + tx t 0)) :
    VacuumAt n (fun y => g (y + tx t 0)) z := by
  refine ⟨h.cd.comp z (contDiffAt_id.add contDiffAt_const), h.symm, ?_⟩
  have he : physical (fun y => g (y + tx t 0)) = fun y => physical g (y + tx t 0) := by
    funext y
    simp only [physical, x_add_time]
  rw [he, Coord.ricci_comp_add_right]
  exact h.ricci

theorem speed_covX (g : Field) (z : V 4) :
    speedX g z = covX z ⬝ᵥ ((g z)⁻¹ *ᵥ covX z) :=
  (covX_dot z (Coord.gradUp g x z)).symm

theorem speed_congr (h : g z = g' z) : speedX g z = speedX g' z := by
  rw [speed_covX, speed_covX, h]

theorem covX_shift (hz : x z < 2) (t : ℝ) : covX (z + tx t 0) = covX z := by
  rw [covX_eq (by rwa [x_add_time]), covX_eq hz, ang_add_time]

theorem speed_shift (hz : x z < 2) (t : ℝ) :
    speedX (fun y => g (y + tx t 0)) z = speedX g (z + tx t 0) := by
  rw [speed_covX, speed_covX, covX_shift hz]

theorem g_shift (p z : V 4) (t : ℝ) : Model.g p (z + tx t 0) = Model.g p z :=
  Model.g_eq_of_sp_eq p (by rw [sp_add, sp_tx, add_zero])

theorem raw_shift (p z : V 4) (t : ℝ) : Model.raw p (z + tx t 0) = Model.raw p z :=
  Model.raw_eq_of_sp_eq p (by rw [sp_add, sp_tx, add_zero])

theorem det_pull {e : Mat 4 4} (he : e.det ≠ 0) : (pull (eta 4) e).det ≠ 0 := by
  have hη : (eta 4).det ≠ 0 := by simp [eta]
  rw [pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero he hη) he

theorem model_det (hp : p ∈ rangeP) (hz : x z ∈ Model.band) :
    (Model.g p z).det ≠ 0 := by
  rw [← Model.metric_raw (small hp) hz]
  exact det_pull (Model.det_raw (small hp) hz)

theorem model_vac [Outer.ReadAPI] [Model.Solution]
    (hp : p ∈ rangeP) (hz : x z ∈ Ioc 0 0.6) : VacuumAt ∞ (Model.g p) z := by
  have hb := band (Ioc_subset_Icc_self hz)
  have hv : VacuumAt ∞ (Raw.metric ∘ Model.raw p) z := by
    refine vacuum_iff.mp (Outer.ReadAPI.metric (D := {z}) ?_ ?_).1 z (mem_singleton _)
    · rintro _ rfl
      exact ⟨hz.1, hb.2⟩
    · rintro _ rfl
      filter_upwards [continuous_x.continuousAt.eventually
        (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hb))] with y hy
      exact ⟨Model.contDiffAt_raw (small hp) hy, Model.Solution.unsplit (small hp) hy,
        Model.raw_I .., Model.det_raw (small hp) hy⟩
  exact hv.congr (model_eq_gram hp hb)

theorem time_zero_mem (hz : x z ∈ Icc 0 0.6) :
    z + tx (-z 0) 0 ∈ rangeZ := ⟨by simp, by rwa [x_add_time]⟩

theorem robust_det :
    ∃ r : ℝ, 0 < r ∧ ∀ {p z}, p ∈ rangeP → x z ∈ Icc 0 0.6 →
      ∀ {m : Mat 4 4}, ‖m - Model.g p z‖ ≤ r → m.det ≠ 0 := by
  let s := rangeP ×ˢ rangeZ
  have hc : ContinuousOn (Function.uncurry Model.g) s := fun a ha =>
    (Model.contDiffAt_g_joint (small ha.1) (band ha.2.2)).continuousAt.continuousWithinAt
  have ho : IsOpen {m : Mat 4 4 | m.det ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  have hs := (compact_rangeP.prod compact_rangeZ).image_of_continuousOn hc
  obtain ⟨r, hr, h⟩ := hs.exists_cthickening_subset_open ho (by
    rintro _ ⟨a, ha, rfl⟩
    exact model_det ha.1 (band ha.2.2))
  refine ⟨r, hr, fun {p z} hp hz {m} hm => h
    (Metric.mem_cthickening_of_dist_le m (Model.g p z) r _ ?_
      ((dist_eq_norm_sub ..).le.trans hm))⟩
  exact ⟨(p, z + tx (-z 0) 0), ⟨hp, time_zero_mem hz⟩, g_shift ..⟩

theorem lip_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} (hs : IsCompact s) (hc : ∀ y ∈ s, ContDiffAt ℝ 1 f y) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ {x y}, y ∈ s → ‖x-y‖ ≤ r →
      ‖f x - f y‖ ≤ C * ‖x-y‖ := by
  have h : ∀ᶠ w in atTop ×ˢ (𝓝 (0:E)), ∀ y ∈ s,
      ‖f (y+w.2) - f y‖ ≤ (w.1 : ℝ) * ‖w.2‖ := by
    apply hs.eventually_all
    intro z hz
    obtain ⟨K, t, ht, h⟩ := (hc z hz).exists_lipschitzOnWith
    have hy := tendsto_snd (f := atTop (α := ℝ) ×ˢ 𝓝 (0:E)) (g := 𝓝 z)
    have hx := hy.add (tendsto_snd.comp tendsto_fst)
    rw [add_zero] at hx
    filter_upwards [hx ht, hy ht, (tendsto_fst.comp tendsto_fst).eventually
      (eventually_ge_atTop (K:ℝ))] with _ hx hy hk
    refine (h.norm_sub_le hx hy).trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  obtain ⟨C, hC, h⟩ := ((eventually_gt_atTop 0).and h.curry).exists
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨C, r/2, hC, half_pos hr, fun {x y} hy hxy => ?_⟩
  simpa using h (show x-y ∈ Metric.ball 0 r by
    rw [Metric.mem_ball, dist_zero_right]
    exact hxy.trans_lt (half_lt_self hr)) y hy

/-! ## Fast variables in solver gauge -/

def lam : Raw →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap ⟨⟨fun a i => (a.A i).lam, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def ratio (d : (ℝ × V 4) × Leg × V 4) :=
  Outer.ratio d.1.1 d.1.2 (gram d.2.1) d.2.2

private def args (z : V 4) (a : Raw) := ((x z, covX z), leg a, lam a)

private theorem ratio_cd {d} (h : (gram d.2.1).det ≠ 0) : ContDiffAt ℝ 1 ratio d := by
  have hi : ContDiffAt ℝ 1 id d := contDiffAt_id
  have hv := ((cd_gram.comp_contDiffAt d hi.snd.fst).matrix_inv h).matrix_mulVec hi.snd.snd
  exact (hi.fst.fst.sub (contDiffAt_const.mul (hi.fst.snd.dotProduct hv))).sub
    (hi.fst.fst.mul (hi.snd.snd.dotProduct hv))

theorem raw_speed_lip [Outer.ReadAPI] :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ {z p}, x z ∈ Ioc 0 0.6 → p ∈ rangeP →
      ∀ {a : Raw} {b : ℝ}, b ≤ r → ‖leg (a - Model.raw p z)‖ ≤ b →
      ‖lam (a - Model.raw p z)‖ ≤ b →
      |x z * Outer.ratio (x z) (covX z) a.metric (lam a)
        - speedX (Model.g p) z| ≤ x z * (C*b) := by
  let s := rangeP ×ˢ rangeZ
  let v (a : V 4 × V 4) := args a.2 (Model.raw a.1 a.2)
  have hv : ContinuousOn v s := by
    intro a ha
    have hb := band ha.2.2
    have hr := (Model.contDiffAt_raw_joint (small ha.1) hb).continuousAt
    have hx := (contDiffAt_covX (k := 0) (Model.band_lt hb)).comp a contDiffAt_snd
    exact (((continuous_x.comp continuous_snd).continuousAt.prodMk hx.continuousAt).prodMk
      ((leg.continuous.continuousAt.comp hr).prodMk
        (lam.continuous.continuousAt.comp hr))).continuousWithinAt
  have hc : ∀ y ∈ v '' s, ContDiffAt ℝ 1 ratio y := by
    rintro _ ⟨⟨p, z⟩, ⟨hp, hz⟩, rfl⟩
    exact ratio_cd (det_pull (Model.det_raw (small hp) (band hz.2)))
  have hs := (compact_rangeP.prod compact_rangeZ).image_of_continuousOn hv
  obtain ⟨C, r, hC, hr, hl⟩ := lip_near hs hc
  refine ⟨C, r, hC, hr, ?_⟩
  intro z p hz hp a b hb he ha
  have hz' := Ioc_subset_Icc_self hz
  have hbnd := band hz'
  have hy : args z (Model.raw p z) ∈ v '' s := by
    refine ⟨(p, z + tx (-z 0) 0), ⟨hp, time_zero_mem hz'⟩, ?_⟩
    simp only [v, args, x_add_time, covX_shift (Model.band_lt hbnd), raw_shift]
  have hd : ‖args z a - args z (Model.raw p z)‖ ≤ b := by
    rw [map_sub] at he ha
    refine max_le ?_ (max_le he ha)
    change ‖(x z, covX z) - (x z, covX z)‖ ≤ b
    rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans he
  have h := (hl hy (hd.trans hb)).trans (mul_le_mul_of_nonneg_left hd hC.le)
  rw [Outer.ReadAPI.model_speed (small hp) hbnd, ← Model.metric_raw (small hp) hbnd,
    ← mul_sub, abs_mul, abs_of_pos hz.1]
  exact mul_le_mul_of_nonneg_left h hz.1.le

/-! ## Early gauge -/

private theorem early_speed_eq [ConformalAPI] (h : VacuumAt ∞ g z)
    (hs : ∀ᶠ y in 𝓝 z, (g y).IsSymm) (hd : (g z).det ≠ 0) (hz : x z ∈ Ioo 0 2) :
    speedX g z = x z * SpeedJet.speed (SpeedJet.jet g x z) := by
  have hx := contDiffAt_x (k := 2) hz.2
  have hn := hz.1.ne'
  have hg : Coord.IsMetricAt 2 g z := ⟨h.cd.of_le (by decide), hs, hd⟩
  have hp : Coord.IsMetricAt 2 (physical g) z :=
    ⟨((hx.pow 2).inv (pow_ne_zero _ hn)).smul hg.contDiffAt,
      hs.mono fun _ hy => hy.smul _, det_physical hz.1 hd⟩
  have he : ∀ᶠ y in 𝓝 z, g y = x y ^ 2 • physical g y :=
    (hx.continuousAt.eventually_ne hn).mono fun _ hy =>
      (smul_inv_smul₀ (pow_ne_zero _ hy) _).symm
  rw [SpeedJet.speed_jet hg hp hx hn he h.ricci, mul_div_cancel₀ _ hn]
  rfl

private theorem jet_sub_le (hg : ContDiffAt ℝ 2 g z) (hg' : ContDiffAt ℝ 2 g' z)
    (hz : x z ∈ Ioc 0 1) :
    ‖SpeedJet.jet g x z - SpeedJet.jet g' x z‖ ≤ bnorm2 0 0.5 (g-g') z := by
  let r := (x z) ^ (1:ℝ)
  let u := Pack.data r g z - Pack.data r g' z
  have hu : ‖u‖ ≤ bnorm2 0 0.5 (g-g') z := by
    have he : Pack.data r (g-g') z = u := (Pack.data_sub hg hg').self_of_nhds
    refine le_trans ?_ (bnorm2_antitone hz (show (0.5:ℝ) ≤ 1 by norm_num))
    rw [← Pack.bnorm_data ⟨hz.1, hz.2.trans_lt (by norm_num)⟩, bnorm_zero, ← he]
    rw [Nat.cast_zero, zero_add]
    exact hg.sub hg'
  simp only [SpeedJet.jet, Prod.mk_sub_mk]
  refine max_le ?_ ?_
  · simpa only [Prod.norm_def, u, r, Pack.data, Prod.mk_sub_mk, Real.rpow_one,
      max_assoc] using hu
  · simpa using bnorm2_nonneg 0 0.5 (g-g') z

private theorem cd_partial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → V 4 → F} {w} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) w) :
    ContDiffAt ℝ ∞ (fun a => fderiv ℝ (f a.1) a.2) w := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun a => f a.1)) (w, w.2) :=
    hf.comp (w, w.2) (f := fun a => (a.1.1, a.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact h.fderiv contDiffAt_snd (by simp)

private theorem continuous_model_jet :
    ContinuousOn (fun a => SpeedJet.jet (Model.g a.1) x a.2) (rangeP ×ˢ rangeZ) := by
  intro a ha
  have hg := Model.contDiffAt_g_joint (small ha.1) (band ha.2.2)
  have hd : ContDiffAt ℝ ∞ (Function.uncurry (fun p => fderiv ℝ (Model.g p))) a :=
    cd_partial hg
  have hdd := cd_partial hd
  have hx := contDiffAt_x (k := ∞) (Model.band_lt (band ha.2.2))
  have hdx := hx.fderiv_right (m := ∞) (by simp)
  have hxx := hdx.fderiv_right (m := ∞) (by simp)
  have hj := (((hg.prodMk hd).prodMk
    ((hx.comp a contDiffAt_snd).smul hdd)).prodMk
    (((hx.prodMk hdx).prodMk hxx).comp a contDiffAt_snd))
  exact hj.continuousAt.continuousWithinAt

theorem early_speed_lip [ConformalAPI] [Outer.ReadAPI] [Model.Solution] :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ {p z g b}, p ∈ rangeP → z 0 ∈ Icc (-1) 1 →
      x z ∈ Ioc 0 0.6 → VacuumAt ∞ g z → (∀ᶠ y in 𝓝 z, (g y).IsSymm) →
      bnorm2 0 0.5 (g - Model.g p) z ≤ b → b ≤ r →
      |speedX g z - speedX (Model.g p) z| ≤ x z * (C*b) := by
  have hs := (compact_rangeP.prod compact_rangeZ).image_of_continuousOn continuous_model_jet
  obtain ⟨C, r, hC, hr, hl⟩ := lip_near (f := SpeedJet.speed) hs (by
    rintro _ ⟨⟨p, z⟩, ⟨hp, hz⟩, rfl⟩
    apply ContDiffAt.of_le _ (show 1 ≤ ∞ by simp)
    apply SpeedJet.cd_speed
    exact model_det hp (band hz.2))
  obtain ⟨r', hr', hd⟩ := robust_det
  refine ⟨C, min r r', hC, lt_min hr hr', ?_⟩
  intro p z g b hp ht hz hg hs he hb
  have hz' := Ioc_subset_Icc_self hz
  have hz1 : x z ∈ Ioc 0 1 := ⟨hz.1, hz.2.trans (by norm_num)⟩
  have hz2 : x z ∈ Ioo 0 2 := ⟨hz.1, Model.band_lt (band hz')⟩
  have hdg := hd hp hz' ((norm_le_bnorm 0 (g - Model.g p) z).trans
    (bnorm_le_bnorm2.trans (he.trans (hb.trans (min_le_right ..)))))
  have hm := model_vac hp hz
  have hj := (jet_sub_le (hg.cd.of_le (by decide))
    (hm.cd.of_le (by decide)) hz1).trans he
  have ha := hl (mem_image_of_mem _ (show (p, z) ∈ rangeP ×ˢ rangeZ from ⟨hp, ht, hz'⟩))
    (hj.trans (hb.trans (min_le_left ..)))
  rw [early_speed_eq hg hs hdg hz2,
    early_speed_eq hm (Eventually.of_forall fun _ => Model.symm_g ..)
      (model_det hp (band hz')) hz2,
    ← mul_sub, abs_mul, abs_of_pos hz.1]
  exact mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hj hC.le)) hz.1.le

end Stabilize

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
