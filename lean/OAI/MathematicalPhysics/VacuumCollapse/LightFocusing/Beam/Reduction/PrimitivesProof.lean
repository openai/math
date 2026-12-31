module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.PrimitivesAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.FreeWaves
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn.TurnWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs

/-!
# Proof of the pointwise symbol API

The spin feedback follows the CEFE Maxwell block; we fill in the
analogous, simpler leg feedback. After constructing the real feedback
vector, we extend to matrix symbols. `Response` packages the common
properties: these include degree zero on scaling the spatial frequency and
damping parameter together (even negative scaling), and invariance under
switching wave branch at fixed spatial frequency. These and a midpoint
identity yield reality after substituting an imaginary damping parameter
(see `Response.neg` and `Response.well`).

The damping identities at the end are for propagating the constraints;
related damping on the evolution system itself is analyzed separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily SmoothBranching.VRing

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro SmoothBranching.Stat.Rf
local notation "ii" => Complex.I

/-! ## The leg feedback vector

For fixed spatial frequency ξ in auxiliary components, we want a spatial
vector u affine in a parameter s, such that

* u · ξ = s, and
* contracting the leg polarization one-form with (1, -u) gives zero, for
  either wave branch.

We choose u so (1, -u) in internal components is in the plane of internal
time and the wave normal. The algebra below verifies these properties.
-/

section

open SmoothBranching.Stat.Rf.F (size normal)

/-! ### Dependence -/

lemma legVector_scale (m : Mat 4 4) {c : ℝ} (hc : c ≠ 0) (t n s) :
    legVector m (c*t) n (c*s) = legVector m t n s := by
  simp only [legVector, mul_div_mul_left _ _ hc]

lemma legVector_flip (m : Mat 4 4) (t n s) :
    legVector m (-t) (-n) s = legVector m t n s := by
  have e : pull₁ m (join 0 (-n)) = -pull₁ m (join 0 n) := by vring
  simp only [legVector, e, Pi.neg_apply, div_neg, ← neg_sub', neg_smul_neg]

lemma legVector_midpoint (m : Mat 4 4) (t n s) :
    legVector m t n (-s) - legVector m t n 0 =
    -(legVector m t n s - legVector m t n 0) := by
  unfold legVector
  generalize pull₁ m (join 0 n) 0 = p
  generalize (m⁻¹ 0 0)⁻¹ = c
  generalize m⁻¹ = A
  vring

lemma IsTurn.rotate_legVector {R} (h : IsTurn R) (m : Mat 4 4) (t n s) :
    rotate R (legVector m t n s) = legVector (rotate R m) t (rotate R n) s := by
  have ep : pull₁ (rotate R m) (join 0 (rotate R n)) 0 =
      pull₁ m (join 0 n) 0 := by
    simpa only [h.rotate_pull₁, rotate_join, map_zero, rotate_real] using
      rotate_four_zero R (pull₁ m (join 0 n))
  have ec : (rotate R m)⁻¹ 0 0 = m⁻¹ 0 0 := by rw [← h.rotate_row_inv, rotate_four_zero]; rfl
  unfold legVector
  simp only [map_neg, ← tail_rotate, h.rotate_push_eq, rotate_join, map_smul, rotate_real,
    h.rotate_mat4_inv, ep, ec]

lemma cd_legVector {x : Mat 4 4 × ℝ × V 3 × ℝ} (hm : TimeFrame x.1) (ht : x.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => legVector z.1 z.2.1 z.2.2.1 z.2.2.2) x := by
  poly_fam <;> first | exact hm.det | exact hm.dt.1.ne' | exact ht

/-! ### Plane construction -/

private lemma contract_pull {E : Type} [AddCommGroup E] [Module ℝ E]
    (m : Mat 4 4) (v : V 4) (e : Frm E) :
    contract4 v (pull₁ m e) = contract4 (push m v) e := by
  simp only [contract4, pull₁, push, sum4_eq, Finset.smul_sum, Finset.sum_smul,
    Matrix.transpose_apply, smul_smul, smul_eq_mul, mul_comm]
  rw [Finset.sum_comm]

variable [FeedbackAPI] {m : Mat 4 4} (hm : Adapt m)
include hm

private lemma plane (t n s) :
    push m (join 1 (-legVector m t n s)) =
      join ((m⁻¹ 0 0)⁻¹) ((pull₁ m (join 0 n) 0 - s/t) • n) := by
  have h (x : V 3) : push m⁻¹ (join ((m⁻¹ 0 0)⁻¹) x) 0 = 1 := by
    have aux (c : ℝ) (A : Mat 4 4) :
        push A (join c x) 0 = A 0 0 * c + dot (tail (A 0)) x := by vring
    rw [aux, FeedbackAPI.tail_inv hm, mul_inv_cancel₀ hm.dt.1.ne']
    simp [dot, sum3]
  let v := join ((m⁻¹ 0 0)⁻¹) ((pull₁ m (join 0 n) 0 - s/t) • n)
  change push m (join 1 (- -tail (push m⁻¹ v))) = v
  rw [show (1 : ℝ) = push m⁻¹ v 0 from (h _).symm, neg_neg, join_tail, ← push_mul,
    hm.toTimeFrame.mul_inv, push_one]

lemma legVector_dot {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1) (s : ℝ) :
    dot (legVector m t n s) (tail (freq m t n)) = s := by
  let f := pull₁ m (join 0 n)
  let u := legVector m t n s
  have e : f 0 - dot u (tail f) = f 0 - s/t := by
    calc
      _ = contract4 (join 1 (-u)) f := by generalize u = U; generalize f = F; vring
      _ = _ := by
        change contract4 (join 1 (-legVector m t n s)) (pull₁ m (join 0 n)) = _
        have he (c d : ℝ) :
            contract4 (join c (d • n)) (join (0 : ℝ) n) = d * dot n n := by vring
        rw [contract_pull, plane hm, he, hn, mul_one]
  have hf : tail (freq m t n) = t • tail f := by
    calc
      _ = t • (tail (m 0) + tail f) := by dsimp only [f]; vring
      _ = _ := by rw [hm.hor, zero_add]
  have mul (u v) : dot u (t • v) = t * dot u v := by vring
  change dot u _ = _
  rw [hf, mul, sub_right_inj.mp e, mul_div_cancel₀ _ ht]

lemma legVector_pol [LiftAPI] (t : ℝ) {n : V 3} (hn : dot n n = 1) (s : ℝ) (v : Pol) :
    contract3 (legVector m t n s) (tail (polForm m n v)) = polForm m n v 0 := by
  have sub (u : V 3) (e : Leg) :
      contract4 (join 1 (-u)) e = e 0 - contract3 u (tail e) := by vring
  apply Eq.symm
  rw [← sub_eq_zero, ← sub, polForm, contract_pull, plane hm]
  have val (c d : ℝ) (w : Pol) :
      contract4 (join c (d • n)) (join (0 : V 4) fun i => (2:ℝ)⁻¹ • join 0 (w i)) =
      (d/2) • join 0 (contract3 n w) := by vring
  rw [val, (LiftAPI.isTT_tt hn v).transverse,
    show (join 0 0 : V 4) = 0 from by vring, smul_zero]

lemma legVec_dot {ξ} (hξ : ξ ≠ 0) (s : ℝ) :
    dot (legVec m ξ s) ξ = s := by
  have h := legVector_dot hm (F.size_ne (σ := true) hm.toTimeFrame hξ)
    (F.normal_unit (σ := true) hm.toTimeFrame hξ) s
  rw [F.freq_eq hm.toTimeFrame hξ, F.tail_root] at h
  exact h

end

/-! ## Affine responses for real damping and feedback -/

section

open SmoothBranching.Stat.Rf.F (size normal)

variable {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G]

lemma damp_enc {f : ℝ → E → G} (lin : ∀ s, IsLinearMap ℝ (f s)) (r v) :
    dampAt r f *ᵥ enc v = enc (f 0 v) + ii • enc (f r v - f 0 v) := by
  rw [dampAt, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    mtx_enc (lin 0), mtx_enc (lin _), map_sub]

lemma probe_damp {f : ℝ → E → G} (lin : ∀ s, IsLinearMap ℝ (f s)) (c r v) :
    probe c (dampAt r f *ᵥ v) = f 0 (probe c v) +
      (f r (probe (c*ii) v) - f 0 (probe (c*ii) v)) := by
  rw [dampAt, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, map_add,
    probe_csmul, map_sub, probe_mtx (lin _), probe_mtx (lin _), probe_mtx (lin _)]

variable [Turns E] [Turns G]

structure Response (R : Mat 4 4 → ℝ → V 3 → ℝ → E → G) : Prop where
  lin (m t n s) : IsLinearMap ℝ (R m t n s)
  cd {z : Mat 4 4 × ℝ × V 3 × ℝ × E} (hm : TimeFrame z.1) (ht : z.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => R y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) z
  scale (m) {c : ℝ} (hc : c ≠ 0) (t n s) :
    R m (c*t) n (c*s) = R m t n s
  flip (m t n s) : R m (-t) (-n) s = R m t n s
  midpoint (m t n s v) : R m t n (-s) v - R m t n 0 v = -(R m t n s v - R m t n 0 v)
  turn (m t n s v) {S} (h : IsTurn S) :
    rotate S (R m t n s v) = R (rotate S m) t (rotate S n) s (rotate S v)

namespace Response
variable {R : Mat 4 4 → ℝ → V 3 → ℝ → E → G} (h : Response R)
include h
variable [FeedbackAPI]

omit [Axis E] [Axis G] in
lemma branch {m ξ} (hm : Adapt m) (hξ : ξ ≠ 0) (σ) :
    R m (size m true ξ) (normal m true ξ) = R m (size m σ ξ) (normal m σ ξ) := by
  cases σ
  · change R m (size m (!false) ξ) (normal m (!false) ξ) = _
    rw [F.size_other hm hξ, F.normal_other hm hξ]
    exact funext (h.flip _ _ _)
  · rfl

omit [FeedbackAPI] in
private lemma neg (m t n r) :
    dampAt r (R m (-t) n) = (dampAt r (R m t n)).map (starRingEnd ℂ) := by
  have sc (s) : R m (-t) n s = R m t n (-s) := by
    simpa using h.scale m (c := -1) (by norm_num) t n (-s)
  have e : mtx (R m t n (-r)) - mtx (R m t n 0) =
      -(mtx (R m t n r) - mtx (R m t n 0)) := by
    refine enc_ext fun x => ?_
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, mtx_enc (h.lin ..),
      ← map_sub, h.midpoint, map_neg]
  rw [dampAt, sc, sc, neg_zero, e, dampAt]
  ext
  simp [mtx, ← mul_neg]

lemma well (d : ℝ) :
    WellGauged (fun m ξ => dampAt (d * eucl ξ) (R m (size m true ξ) (normal m true ξ))) where
  cd {m ξ} hm hξ := by
    have t := hm.toTimeFrame
    have cm := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := (m, ξ))
    have c₁ := F.cd_size true cm contDiffAt_snd t hξ
    have c₂ := F.cd_normal true cm contDiffAt_snd t hξ
    have cr {r : Mat 4 4 × V 3 → ℝ} (dr : ContDiffAt ℝ ∞ r (m, ξ)) :
        ContDiffAt ℝ ∞ (fun z => mtx (R z.1 (size z.1 true z.2) (normal z.1 true z.2) (r z)))
          (m, ξ) :=
      cd_mtx fun v => by
        have hh := h.cd (z := (m, size m true ξ, normal m true ξ, r (m, ξ), v)) t
          (F.size_ne t hξ)
        have hh' := hh.comp (m, ξ)
          (cm.prodMk (c₁.prodMk (c₂.prodMk (dr.prodMk (contDiffAt_const (c := v))))))
        exact hh'
    have c0 := cr (contDiffAt_const (c := 0))
    have cd := cr ((contDiffAt_const (c := d)).mul
      ((cd_eucl hξ).comp (m, ξ) contDiffAt_snd))
    exact c0.add ((cd.sub c0).const_smul ii)
  scale _ _ _ hs := by
    rw [F.size_scale _ _ _ hs.le, F.normal_scale _ _ _ hs, eucl_smul, abs_of_pos hs,
      mul_left_comm, dampAt, h.scale _ hs.ne']
    have h0 (m t n) := h.scale m hs.ne' t n 0
    simp only [mul_zero] at h0
    rw [h0]
    rfl
  neg hm hξ := by
    rw [h.branch hm (neg_ne_zero.mpr hξ) (!true), eucl_neg, F.size_reverse, F.normal_reverse]
    exact h.neg ..
  turn hm _ _ hS := by
    rw [hS.size_rotate hm.toTimeFrame, ← hS.rotate_normal hm.toTimeFrame, hS.eucl_rotate]
    refine probe_mat_ext fun v c => ?_
    simp only [← Matrix.mulVec_mulVec, probe_mtx (rotate _).isLinear,
      probe_damp (h.lin _ _ _), map_add, map_sub, h.turn _ _ _ _ _ hS]

end Response

open SmoothBranching.CEFE.Wave.FeedbackAPI

omit [Axis E] [Axis G] in
lemma response_leg (B : V 3 → E → G) (b : IsBilinearMap ℝ B)
    (cd : ContDiff ℝ ∞ (Function.uncurry B))
    (rot : ∀ ⦃S⦄, IsTurn S → ∀ n v, rotate S (B n v) = B (rotate S n) (rotate S v)) :
    Response (fun m t n s => B (legVector m t n s)) where
  lin _ _ _ _ := (b.toLinearMap _).isLinear
  cd {z} hm ht := by
    have h := (cd_legVector (x := (z.1, z.2.1, z.2.2.1, z.2.2.2.1)) hm ht).comp z
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
        (contDiffAt_snd.snd.fst.prodMk contDiffAt_snd.snd.snd.fst)))
    exact cd.comp_contDiffAt z (h.prodMk contDiffAt_snd.snd.snd.snd)
  scale _ _ hc _ _ _ := congrArg B (legVector_scale _ hc ..)
  flip _ _ _ _ := congrArg B (legVector_flip ..)
  midpoint m t n s v := by
    have h := congrArg (b.toLinearMap.flip v) (legVector_midpoint m t n s)
    rw [map_sub, map_neg, map_sub] at h
    exact h
  turn _ _ _ _ _ _ h := by rw [rot h, h.rotate_legVector]

lemma response_contract :
    Response (fun m t n s (v : LegSp) => contract3 (legVector m t n s) v) :=
  response_leg contract3 (by poly_fam) (by poly_fam) (fun _ h => h.rotate_contract3)

lemma response_twist :
    Response (fun m t n s (v : LegSp) => -cross3 (legVector m t n s) v) :=
  response_leg (fun n v => -cross3 n v) (by poly_fam) (by poly_fam)
    (fun _ h _ _ => by rw [map_neg, h.rotate_cross3])

lemma response_plug :
    Response (fun m t n s (v : V 4) => long3 (legVector m t n s) v) :=
  response_leg long3 (by poly_fam) (by poly_fam) (fun _ _ => rotate_long3 _)

omit [Axis G] [Turns G] in
private lemma midpoint_of_affine {g : ℝ → G} {x : G}
    (h : ∀ s : ℝ, g s = g 0 + s • x) (s) :
    g (-s) - g 0 = -(g s - g 0) := by
  rw [h (-s), h s, add_sub_cancel_left, add_sub_cancel_left, neg_smul]

variable [FeedbackAPI]

lemma response_Tfb : Response Tfb where
  lin := linear_Tfb
  cd hm ht := cd_Tfb _ _ hm.det ht
  scale m _ hc _ _ _ := funext (Tfb_scale m hc _ _ _)
  flip _ _ _ _ := funext (Tfb_flip _ _ _ _)
  midpoint m t n s v := midpoint_of_affine (g := fun s => Tfb m t n s v)
    (fun _ => Tfb_affine ..) s
  turn _ _ _ _ _ _ h := h.rotate_Tfb ..

lemma response_Afb : Response Afb where
  lin := linear_Afb
  cd hm ht := cd_Afb _ _ hm ht
  scale m _ hc _ _ _ := funext (Afb_scale m hc _ _ _)
  flip _ _ _ _ := funext (Afb_flip _ _ _ _)
  midpoint m t n s v := midpoint_of_affine (g := fun s => Afb m t n s v)
    (fun _ => Afb_affine ..) s
  turn _ _ _ _ _ _ h := h.rotate_Afb ..

variable {m : Mat 4 4} {ξ : V 3} (hm : Adapt m) (hξ : ξ ≠ 0)
include hm hξ

lemma timeLeg_damp (σ) :
    timeLeg m ξ = dampAt (2 * eucl ξ) (fun s =>
      contract3 (legVector m (size m σ ξ) (normal m σ ξ) s)) := by
  rw [timeLeg]
  exact congrArg _ (response_contract.branch hm hξ σ)

lemma timeSpin_damp (σ) :
    timeSpin m ξ = dampAt (eucl ξ) (Tfb m (size m σ ξ) (normal m σ ξ)) := by
  rw [timeSpin, response_Tfb.branch hm hξ σ]

lemma addition_damp (σ) :
    addition m ξ = dampAt (eucl ξ) (Afb m (size m σ ξ) (normal m σ ξ)) := by
  rw [addition, response_Afb.branch hm hξ σ]

end

/-! ## Damping and gauge identities -/

section

open SmoothBranching.Stat.Rf.F (size normal)
open SmoothBranching.CEFE.Wave.FeedbackAPI

lemma join_parts {E : Type} [AddCommGroup E] (x : E) (y : Sp3 E) :
    join x 0 + join 0 y = join x y := by
  funext i
  fin_cases i
  · exact add_zero x
  · exact zero_add (y 0)
  · exact zero_add (y 1)
  · exact zero_add (y 2)

variable [FeedbackAPI]
variable {m : Mat 4 4} {ξ : V 3} (hm : Adapt m) (hξ : ξ ≠ 0)
include hm hξ

lemma timeLeg_wave [LiftAPI] (σ v) :
    timeLeg m ξ *ᵥ enc (tail (pwLeg m σ ξ v)) =
    enc (pwLeg m σ ξ v 0) := by
  rw [timeLeg_damp hm hξ σ, damp_enc (response_contract.lin _ _ _)]
  simp only [pwLeg, legVector_pol hm _ (F.normal_unit hm.toTimeFrame hξ),
    sub_self, map_zero, smul_zero, add_zero]

lemma timeSpin_wave (σ v) :
    timeSpin m ξ *ᵥ enc (tail (pwSpin m σ ξ v)) =
    enc (pwSpin m σ ξ v 0) := by
  rw [timeSpin_damp hm hξ σ, damp_enc (response_Tfb.lin _ _ _)]
  simp only [pwSpin, Tfb_wave hm _ (F.normal_unit hm.toTimeFrame hξ),
    sub_self, map_zero, smul_zero, add_zero]

lemma topLeg_song [LiftAPI] (σ v) :
    topLeg m ξ *ᵥ song m σ ξ v = enc (pwLeg m σ ξ v) := by
  rw [topLeg, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, mFst_song, Matrix.mulVec_smul,
    inv_smul_smul₀ (eucl_pos hξ).ne', Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    timeLeg_wave hm hξ, temporal_enc, spatial_enc, ← map_add, join_parts, join_tail]

lemma topSpin_song (σ v) :
    topSpin m ξ *ᵥ song m σ ξ v = ii • enc (pwSpin m σ ξ v) := by
  rw [topSpin, ← Matrix.mulVec_mulVec, mSnd_song, Matrix.mulVec_smul,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, timeSpin_wave hm hξ, temporal_enc,
    spatial_enc, ← map_add, join_parts, join_tail]

lemma addition_tt (σ p c) :
    readTT m σ ξ (probe c (addition m ξ *ᵥ p)) = 0 := by
  have f (s y) : readTT m σ ξ (Afb m (size m σ ξ) (normal m σ ξ) s y) = 0 :=
    left_Afb hm (F.size_ne hm.toTimeFrame hξ) (F.normal_unit hm.toTimeFrame hξ) ..
  rw [addition_damp hm hξ σ, probe_damp (linear_Afb _ _ _),
    (lin_readTT ..).map_add, (lin_readTT ..).map_sub, f, f, f, sub_self, add_zero]

lemma listen_V₀ (σ c v) :
    probe c (listen m σ ξ *ᵥ (topV₀ m ξ *ᵥ v)) =
    readTT m σ ξ (probe (c*ii) v).1 := by
  rw [probe_listen, topV₀, ← Matrix.mulVec_mulVec, probe_inRight]
  dsimp only
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, map_sub, (lin_readTT ..).map_sub,
    addition_tt hm hξ, probe_mFst, zero_sub, neg_neg]

lemma damps_tors (b : CV LegSp) (c : ℂ) :
    cross3 ξ (probe c (twist m ξ *ᵥ b)) +
      probe c (plug m ξ *ᵥ (mtx (contract3 ξ) *ᵥ b)) =
    (2 * eucl ξ) • probe (c * ii) b := by
  have e (s) (x : LegSp) :
      cross3 ξ (-cross3 (legVec m ξ s) x) +
        long3 (legVec m ξ s) (contract3 ξ x) = s • x := by
    have idt (u : V 3) :
        cross3 ξ (-cross3 u x) + long3 u (contract3 ξ x) = dot u ξ • x := by vring
    rw [idt, legVec_dot hm hξ]
  have lin : IsLinearMap ℝ (cross3 ξ : LegSp → LegSp) := by poly_fam
  have ctr : IsLinearMap ℝ (contract3 ξ : LegSp → V 4) := by poly_fam
  rw [twist, plug, probe_damp, probe_damp, probe_mtx ctr, probe_mtx ctr,
    lin.map_add, lin.map_sub, add_add_add_comm, sub_add_sub_comm, e, e, e, zero_smul,
    zero_smul, zero_add, sub_zero]
  · exact response_plug.lin _ _ _
  · exact response_twist.lin _ _ _

lemma damps_charge (p : CV HP) (c : ℂ) :
    -contract3 ξ (tail (EAinv m (probe c (addition m ξ *ᵥ p)) (probe c p))) =
    eucl ξ • probe (c * ii) p := by
  let A := Afb m (size m true ξ) (normal m true ξ)
  let f := fun x : SpinSp × HP => -contract3 ξ (tail (EAinv m x.1 x.2))
  have lin : IsLinearMap ℝ f := by unfold f; poly_fam
  have k (s b) : f (A s b, b) = s • b := by
    have h := subsidiary hm (F.size_ne (σ := true) hm.toTimeFrame hξ)
      (F.normal_unit (σ := true) hm.toTimeFrame hξ) s b
    rw [F.freq_eq hm.toTimeFrame hξ, F.tail_root] at h
    exact h
  have e (r a b) : f (A 0 a + (A r b - A 0 b), a) = r • b := by
    rw [show (A 0 a + (A r b - A 0 b), a) = (A 0 a, a) + ((A r b, b) - (A 0 b, b))
        from Prod.ext rfl (by simp),
      lin.map_add, lin.map_sub, k, k, k, zero_smul, zero_smul, sub_zero, zero_add]
  rw [addition, probe_damp (linear_Afb _ _ _)]
  exact e ..

end

/-! ## Provider of the pointwise symbol API -/

section

private lemma of_eq {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E] [Turns E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G] [Turns G]
    {f g : Mat 4 4 → V 3 → MatC E G}
    (h : WellGauged f) (e : ∀ m ξ, g m ξ = f m ξ) : WellGauged g :=
  (show g = f from funext fun _ => funext fun _ => e ..) ▸ h

theorem primitives [FeedbackAPI] [LiftAPI] : PrimitivesAPI where
  well_timeLeg := of_eq (response_contract.well 2) (fun _ _ => by rw [timeLeg]; rfl)
  well_twist := of_eq (response_twist.well 2) (fun _ _ => by rw [twist]; rfl)
  well_plug := of_eq (response_plug.well 2) (fun _ _ => by rw [plug]; rfl)
  well_timeSpin := of_eq (response_Tfb.well 1) (fun _ _ => by rw [timeSpin, one_mul])
  well_addition := of_eq (response_Afb.well 1) (fun _ _ => by rw [addition, one_mul])
  lin_song := lin_song
  gauge {m ξ} hm hξ := {
    damps_tors := damps_tors hm hξ
    damps_charge := damps_charge hm hξ
    listen_V₀ := listen_V₀ hm hξ
    topSpin_song := topSpin_song hm hξ
    song_tt := song_tt hm.toTimeFrame hξ
    song_reverse := fun σ => song_reverse m σ ξ
    song_scale := fun σ => song_scale m σ ξ
    song_turn := fun hR σ v => song_turn hR hm.toTimeFrame σ v ξ
    listen_song := listen_song hm hξ
    cd_song := cd_song hm.toTimeFrame hξ
    cd_listen := cd_listen hm.toTimeFrame hξ }

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Reduction.primitives

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
