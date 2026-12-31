module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacModeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralWaveTT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API

/-!
# A signed TT blade and the free cylinder modes

A signed spatial basis profile is the symmetrization of what we call
a blade: a single spatial helicity from the graviton. We use the joint
spectral calculus throughout; in particular no decay assumptions are
needed on the spatial arrays to which the finite-frequency analysis
is applied.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open RM Micro Years Wave.WStable MeasureTheory TT.Theory
open scoped ContDiff ComplexConjugate Real Matrix InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean FastInstances.Elementwise

sb_fix_matrix

variable [JointAPI] [BaseAPI] [TT.Theory] [WaveTTAPI]

local notation "SF" => SField WaveIx

def Pure (s : Sense) (m n : ℕ) (x : SF) : Prop := jointProj s m n x = x

section Pure

variable {s : Sense} {m n : ℕ} {x : SF}

lemma proj_comm (f) :
    jointProj s m n ⊚ jointDegree f = jointDegree f ⊚ jointProj s m n := by
  joint_norm
  exact jointDegree_congr fun _ _ _ _ => mul_comm ..

lemma proj_act (s m n f) :
    jointDegree f ⊚ jointProj s m n = f s m n • jointProj s m n := by
  joint_norm
  apply jointDegree_congr
  intro _ _ _ _
  split
  · rename_i h; cases h; rfl
  simp

lemma row_proj (s m n) : (jointProj s m n).RowFin := rowFin_jointDegree _

lemma proj_degree (s m n f) (x : SF) :
    jointProj s m n (jointDegree f x) = f s m n • jointProj s m n x := by
  rw [← (row_proj _ _ _).mul_ap, proj_comm, proj_act, MatOp.smul_ap]

lemma proj_pure (s m n) (x : SF) : Pure s m n (jointProj s m n x) := by
  rw [Pure]
  nth_rw 2 [jointProj]
  rw [proj_degree]
  simp

lemma Pure.act (hx : Pure s m n x) (f) :
    jointDegree f x = f s m n • x := by
  unfold Pure at hx
  rw [← hx, ← (rowFin_jointDegree _).mul_ap, proj_act, MatOp.smul_ap]

lemma reflect_twice (r) (x : SF) : sreflectWave r (sreflectWave r x) = x := by
  rw [← (rowFin_sreflectWave _).mul_ap, sreflectWave_sq, MatOp.one_ap]

lemma project_reflect (r s m n) (x : SF) :
    sreflectWave r (jointProj s m n x) = jointProj s n m (sreflectWave r x) := by
  rw [← (rowFin_sreflectWave _).mul_ap, jointProj, sreflectWave_mul_jointDegree,
    (rowFin_jointDegree _).mul_ap, jointProj]
  simp only [Prod.mk.injEq, and_comm]

lemma Pure.reflect (hx : Pure s m n x) (r) : Pure s n m (sreflectWave r x) := by
  unfold Pure at *
  rw [← project_reflect, hx]

lemma Pure.finite (hx : Pure s m n x) : FinSupp x := by
  apply ((finite_deg_le m).prod (Set.finite_univ (α := WaveIx))).subset
  intro i hi
  have h := hx.act fun _ l _ => if l = m then 1 else 0
  rw [jointDegree_right (fun _ l => if l = m then 1 else 0), ite_eq_left rfl, one_smul] at h
  have g := congrFun h i
  rw [MatOp.diag_ap] at g
  refine ⟨?_, ⟨⟩⟩
  split at g
  · exact le_of_eq ‹S3.deg i.1 = m›
  · rw [zero_mul] at g; exact (hi g.symm).elim

lemma Pure.pair_proj (hx : Pure s m n x) (y) : pair x (jointProj s m n y) = pair x y := by
  have h := MatOp.pair_finSupp hx.finite (jointProj s m n) y
  have ha : (jointProj s m n)† = jointProj s m n := by
    joint_norm
    simp only [apply_ite (starRingEnd ℂ), map_zero, map_one]
  unfold Pure at hx
  rwa [hx, ha, eq_comm] at h

lemma Pure.orth (hx : Pure s m n x) {t k l y} (hy : Pure t k l y)
    (ne : (s, m, n) ≠ (t, k, l)) : pair x y = 0 := by
  rw [← hx.pair_proj y, jointProj, hy.act, ite_eq_right ne.symm, zero_smul, pair_zero_right]
end Pure

/-! ## Chiral blades -/

def blade (i : Tone) : S3 → CM 3 := reverseFor i.1 ∘ i.2.spatial

lemma blade_flip (i : Tone) : blade i.flip = TT.bar (blade i) := by
  rcases i with ⟨s, _⟩
  cases s <;> ext <;> simp [Tone.flip, blade, reverseFor, TT.bar]

lemma both_blade (i : Tone) : TT.Both i.2.1 (i.2.1+4) (blade i) := by
  rcases i with ⟨s, j⟩
  cases s
  · exact both_bar (both_spatial _)
  · exact both_spatial _

def wing (s : Sense) (i : Tone) : SF := lightCoeff s (blade i)

lemma pure_wing (s : Sense) (i : Tone) : Pure s i.2.1 (i.2.1+4) (wing s i) :=
  (jointProj_fixed ..).mpr ⟨_, both_blade i, rfl⟩

lemma continuous_light (s : Sense) {f : S3 → CM 3} (hf : Continuous f) : Continuous (lightIn s ∘ f) :=
  (lightIn s).continuous_of_finiteDimensional.comp hf

lemma rep_light (s : Sense) {f : S3 → CM 3} (hf : Continuous f) :
    SRep (lightCoeff s f) (lightIn s ∘ f) := SRep.of_continuous (continuous_light s hf)

lemma pair_light (s : Sense) {f g} (hf : Continuous f) (hg : Continuous g) :
    pair (lightCoeff s f) (lightCoeff s g) = TT.sliceIP f g := by
  rw [(rep_light s hf).pair_eq (rep_light s hg), TT.sliceIP]
  congr 1; ext
  simp [dotProduct, Fintype.sum_prod_type, lightIn_apply, Matrix.trace, Matrix.mul_apply]
  rw [Finset.sum_comm]

lemma ip_bar (f g : S3 → CM 3) :
    TT.sliceIP (TT.bar f) (TT.bar g) = conj (TT.sliceIP f g) := by
  rw [TT.sliceIP, TT.sliceIP, ← integral_conj]
  simp [TT.bar, Matrix.trace, Matrix.mul_apply]

lemma cube_pos (i : Tone) : 0 < (i.vol : ℝ)^3 - i.vol := by
  have h : 1 < (i.vol : ℝ) := by unfold Tone.vol GMode.freq; push_cast; linarith
  exact sub_pos.mpr (lt_self_pow₀ h (by decide))

lemma amp_pos (i : Tone) : 0 < elAmp i.vol := by
  have := cube_pos i
  unfold elAmp Action.electricScale
  positivity

lemma wing_same (s t : Sense) (k l : GMode) :
    pair (wing t (s,k)) (wing t (s,l)) =
      if k = l then 2 * (elAmp k.freq : ℂ)^2 else 0 := by
  have h : 512 * π^4 * ((k.freq : ℝ)^3 - k.freq) = 2 * (elAmp k.freq)^2 := by
    rw [elAmp, mul_pow, Real.sq_sqrt (show 0 ≤ (k.freq : ℝ)^3 - k.freq from (cube_pos (s,k)).le)]
    unfold Action.electricScale
    ring
  have z := spatial_IP k l
  replace h := congrArg Complex.ofReal h
  push_cast at h
  rw [h] at z
  rw [wing, wing, pair_light _ (both_cm (both_blade _)).continuous (both_cm (both_blade _)).continuous]
  cases s
  · rw [show blade (.pos,k) = TT.bar k.spatial from rfl,
      show blade (.pos,l) = TT.bar l.spatial from rfl, ip_bar, z]
    split <;> simp [map_ofNat]
  exact z

/-! ## Electric and magnetic -/

lemma beat_flip (i : Tone) (t : ℝ) : beat i.flip t = conj (beat i t) := by
  have e : i.flip.freq = -i.freq := by
    rcases i with ⟨s,_⟩; cases s
    · rfl
    exact (neg_neg _).symm
  simp [beat, ← Complex.exp_conj, e]

lemma e_flip (i : Tone) : eyeEl i.flip = TT.bar (eyeEl i) := by
  rcases i with ⟨s, _⟩
  cases s <;> ext <;> simp [Tone.flip, eyeEl, reverseFor, TT.bar]

lemma b_flip (i : Tone) : eyeMag i.flip = TT.bar (eyeMag i) := by
  rcases i with ⟨s, _⟩
  cases s <;> ext <;> simp [Tone.flip, eyeMag, reverseFor, TT.bar]

@[elab_as_elim] lemma byNeg {P : Tone → Prop}
    (negative : ∀ (k : GMode), P (.neg,k)) (flip : ∀ i, P i → P i.flip) (i : Tone) : P i := by
  rcases i with ⟨s,k⟩
  cases s
  · exact flip (.neg,k) (negative k)
  exact negative k

lemma eye_eq (i : Tone) (t : ℝ) (q : S3) :
    eyeEl i (t,q) = (beat i t/2) • (blade i q + TT.mirror (blade i) q) ∧
    eyeMag i (t,q) = (beat i t/2 * Complex.I * i.1.val) • (blade i q - TT.mirror (blade i) q) := by
  induction i using byNeg with
  | negative k =>
    let i : Tone := (.neg,k)
    have a : (fun p => graviton k.fock (-t,p)) = beat i t • blade i := by
      funext p
      simp [graviton_fock, beat, i, Tone.freq, Tone.vol, blade, reverseFor]
    have b : TT.flip (graviton k.fock) (-t,q) = beat i t • TT.mirror (blade i) q := by
      change TT.mirror (fun p => graviton k.fock (-t,p)) q = _
      rw [a, mirror_smul]; rfl
    simp only [eyeEl, eyeMag, reverseFor, id_eq, TT.electric, TT.magnetic, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, congrFun a q, b, Sense.val, i, Complex.ofReal_neg, Complex.ofReal_one]
    constructor <;> module
  | flip i ih =>
    rw [e_flip, b_flip, blade_flip, mirror_bar, beat_flip, show i.flip.1 = -i.1 from rfl, Sense.val_neg]
    constructor <;> ext <;> simp [TT.bar, ih.1, ih.2, map_ofNat, mul_add]

local notation "R" => sreflectWave Reflection.wall

def plume (i : Tone) : S3 → CM 3 :=
  (2 * (elAmp i.vol : ℂ))⁻¹ • (blade i + TT.mirror (blade i))

lemma basis_eq (i : Tone) : basis i = lightCoeff i.1 (plume i) := by
  rw [basis, lightCoeff_apply]
  congr 1
  ext q j
  simp [lightIn_apply, basisFn, eq_comm (a := j.1), (eye_eq ..).1, beat, plume]
  split
  · ring
  rfl

lemma basis_wing (i : Tone) :
    basis i = (2 * (elAmp i.vol : ℂ))⁻¹ • (wing i.1 i + R (wing i.1 i)) := by
  rw [basis_eq, plume, map_smul, map_add, wing, sreflectWave_lightCoeff _ (both_cm (both_blade _)).continuous]

lemma finite_basis (i : Tone) : FinSupp (basis i) := by
  rw [basis_wing]
  have p := pure_wing i.1 i
  exact (p.finite.add (p.reflect _).finite).smul _

lemma mirror_basis (i : Tone) : R (basis i) = basis i := by
  rw [basis_wing, map_smul, map_add, reflect_twice, add_comm]

lemma inversion_basis (i : Tone) :
    sreflectWave .inversion (basis i) = (i.parity : ℂ) • basis i := by
  have p := pure_wing i.1 i
  rw [basis_wing, map_smul, map_add, sreflectWave_inversion p,
    sreflectWave_inversion (p.reflect _), reflect_twice,
    pow_add, show (-1 : ℂ)^4 = 1 by norm_num, mul_one, ← smul_add, Tone.parity]
  push_cast
  rw [smul_comm, add_comm]

lemma freq_vol (i : Tone) : waveFreq i.2.1 (i.2.1+4) = i.vol := by
  unfold waveFreq Tone.vol GMode.freq
  omega

lemma joint_basis (f : Sense → ℕ → ℕ → ℂ) (i : Tone) {z : ℂ} (h : f i.1 i.2.1 (i.2.1+4) = z)
    (h' : f i.1 (i.2.1+4) i.2.1 = z) : jointDegree f (basis i) = z • basis i := by
  have p := pure_wing i.1 i
  rw [basis_wing, map_smul, map_add, p.act, (p.reflect _).act, h, h', ← smul_add, smul_comm]

lemma tt_basis (i : Tone) : sprojectTT (basis i) = basis i := by
  rw [sprojectTT, joint_basis _ _ (z := 1) (by simp) (by simp), one_smul]

lemma sp_basis (f) (i : Tone) : RM.sp f (basis i) = f i.1 i.vol • basis i := by
  rw [sp_eq]
  exact joint_basis _ _ (by rw [freq_vol]) (by rw [waveFreq_comm, freq_vol])

lemma wing_pair (i j : Tone) :
    pair (wing i.1 i) (wing j.1 j) = if i = j then 2 * (elAmp i.vol : ℂ)^2 else 0 := by
  by_cases h : i.1 = j.1
  · rcases i with ⟨_,_⟩; rcases j with ⟨_,_⟩; cases h
    simp only [Prod.mk.injEq, true_and]
    exact wing_same ..
  · rw [ite_eq_right (ne_of_apply_ne _ h)]
    exact (pure_wing ..).orth (pure_wing ..) (ne_of_apply_ne Prod.fst h)

lemma pair_mirror (r) {x : SF} (hx : FinSupp x) (y) :
    pair (sreflectWave r x) y = pair x (sreflectWave r y) := by
  rw [MatOp.pair_finSupp hx, dag_sreflectWave]

lemma basis_pair_left (i : Tone) {y} (hy : R y = y) :
    pair (basis i) y = (elAmp i.vol : ℂ)⁻¹ * pair (wing i.1 i) y := by
  rw [basis_wing, pair_smul_left, pair_add_left, pair_mirror _ (pure_wing ..).finite, hy]
  simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  ring

lemma orth_wing (s i t j) : pair (wing s i) (R (wing t j)) = 0 :=
  (pure_wing ..).orth ((pure_wing ..).reflect _) (by simp only [ne_eq, Prod.mk.injEq]; omega)

lemma pair_basis (i j : Tone) : pair (basis i) (basis j) = if i = j then 1 else 0 := by
  rw [basis_pair_left _ (mirror_basis j), basis_wing, pair_smul_right,
    pair_add_right, wing_pair, orth_wing, add_zero]
  split
  · subst j
    have : (elAmp i.vol : ℂ) ≠ 0 := by exact_mod_cast (amp_pos i).ne'
    field_simp
  simp

lemma plume_flip (i : Tone) : plume i.flip = TT.bar (plume i) := by
  rw [plume, plume, blade_flip, mirror_bar, show i.flip.vol = i.vol from rfl]
  ext
  simp [TT.bar, map_ofNat, mul_add]

lemma plume_cm (i : Tone) : Cm S3 ∞ (plume i) :=
  (cm_const (y := (2 * (elAmp i.vol : ℂ))⁻¹)).smul
    ((both_cm (both_blade i)).add (cm_mirror (both_cm (both_blade i))))

lemma scbar_basis (i : Tone) : scbar (basis i) = basis i.flip := by
  ext ⟨p, s, a, b⟩
  rw [basis_eq, basis_eq, lightCoeff_apply, lightCoeff_apply, scbar_apply, sbarOp_scoeff]
  rw [scoeff_apply, scoeff_apply]
  · congr 1
    ext
    have h : i.1 = -s ↔ -i.1 = s := by cases i.1 <;> cases s <;> decide
    simp [show Swap.rev (s, a, b) = (-s, a, b) from rfl, lightIn_apply, plume_flip,
      show i.flip.1 = -i.1 from rfl, TT.bar, h, apply_ite (starRingEnd ℂ)]
  · exact memLp_one_iff_integrable.mp (memLp_area3 (continuous_light _ (plume_cm _).continuous))
  · exact memLp_one_iff_integrable.mp (memLp_area3 (continuous_light _ (plume_cm _).continuous).star)

/-! ## Completeness -/

lemma span_blade {n} {f} (h : TT.Both n (n+4) f) (s : Sense) :
    ∃ c : Fin (n+5) × Fin (n+1) → ℂ, f = ∑ j, c j • blade (s,⟨n, j⟩) := by
  cases s
  · obtain ⟨c, hc⟩ := spatial_span (both_bar h)
    have e : f = TT.bar (TT.bar f) := by ext; simp [TT.bar]
    refine ⟨fun j => conj (c j), e.trans ?_⟩
    rw [hc]
    ext
    simp [TT.bar, blade, reverseFor, Matrix.sum_apply]
  exact spatial_span h

lemma wing_ext {s n x} (p : Pure s n (n+4) x)
    (h : ∀ j, pair (wing s (s,⟨n,j⟩)) x = 0) : x = 0 := by
  have d := p.finite.fits 1
  have e : pair x x = 0 := by
    obtain ⟨f,hf,l⟩ := (jointProj_fixed ..).mp p
    obtain ⟨c,rfl⟩ := span_blade hf s
    nth_rw 1 [← l]
    unfold wing at h
    simp only [map_sum, map_smul, pair_sum_left, pair_smul_left, h, mul_zero,
      Finset.sum_const_zero]

  rw [d.pair_self] at e
  simp at e
  exact (d.ball_iff.mpr e.le).eq_zero

lemma basis_complete {x} (tt : sprojectTT x = x) (r : R x = x)
    (h : ∀ i, pair (basis i) x = 0) : x = 0 := by
  apply jointProj_ext
  intro s m n _
  rw [map_zero]
  have pos (n) : jointProj s n (n+4) x = 0 := by
    refine wing_ext (proj_pure ..) fun j => ?_
    rw [(pure_wing ..).pair_proj]
    let i : Tone := (s,⟨n,j⟩)
    have z : (elAmp i.vol : ℂ) ≠ 0 := by exact_mod_cast (amp_pos i).ne'
    have := h i
    rw [basis_pair_left _ r] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero z)
  by_cases g : m+4=n ∨ n+4=m
  · rcases g with rfl | rfl
    · exact pos _
    rw [← r, ← project_reflect, pos, map_zero]
  rw [← tt, sprojectTT, proj_degree, ite_eq_right g, zero_smul]

/-! ## Spatial analysis -/

lemma scbar_oneAt (t i) : scbar (oneAt t i) = oneAt t i.flip := by
  rw [oneAt, oneAt, map_smulₛₗ, scbar_basis, beat_flip]

lemma finite_oneAt (t i) : FinSupp (oneAt t i) := (finite_basis i).smul _

lemma norm_beat (i t) : ‖beat i t‖ = 1 := by simp [beat, Complex.norm_exp]

lemma pair_oneAt (t) (i j : Tone) :
    pair (oneAt t i) (oneAt t j) = if i = j then 1 else 0 := by
  rw [oneAt, oneAt, pair_smul_left, pair_smul_right, pair_basis]
  split
  · subst j; rw [mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_beat]; simp
  simp

lemma wnorm_eq {I : Type} {x : Arr I} (hx : FinSupp x) {a : ℝ} (ha : 0 ≤ a)
    (h : pair x x = (a : ℂ)^2) : wnorm 1 x = a := by
  rw [(hx.fits 1).pair_self] at h
  exact (sq_eq_sq₀ (wnorm_nonneg ..) ha).mp (by exact_mod_cast h)

lemma wnorm_oneAt (t i) : wnorm 1 (oneAt t i) = 1 :=
  wnorm_eq (finite_oneAt ..) (by norm_num) (by simp [pair_oneAt])

lemma sp_oneAt (f t) (i : Tone) : RM.sp f (oneAt t i) = f i.1 i.vol • oneAt t i := by
  rw [oneAt, map_smul, sp_basis, smul_comm]

lemma triple_pow (s : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ≤ 3 * b) (k : b ≤ 3 * a) :
    a ^ s ≤ 3 ^ |s| * b ^ s := by
  rcases le_total 0 s with g|g
  · rw [abs_of_nonneg g, ← Real.mul_rpow (by norm_num) hb.le]
    exact Real.rpow_le_rpow ha.le h g
  have d := Real.rpow_le_rpow hb.le k (neg_nonneg.mpr g)
  rw [Real.mul_rpow (by norm_num) ha.le, Real.rpow_neg hb.le, Real.rpow_neg ha.le] at d
  rw [abs_of_nonpos g]
  field_simp at d
  linarith

def sPow (s : ℝ) : SOp WaveIx WaveIx :=
  RM.sp fun _ n => ((n : ℝ)^s : ℝ)

lemma sPow_mbd (s : ℝ) : MBd (spat s) 1 (sPow s) (3^|s|) := by
  rw [sPow, sp_eq]
  apply mbd_jointDegree _ (by positivity)
  intro q p k _ _ d
  rw [Wt.one_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    spat_apply, slam]
  have := one_le_waveFreq (S3.deg p.1) k
  have := degreeOK_waveFreq d
  apply triple_pow
  · norm_cast
  · positivity
  · norm_cast; omega
  · norm_cast; omega

lemma sPow_bound (s : ℝ) {x : SF} {a : ℝ} (h : Ball 1 (sPow s x) a) :
    wnorm (spat s) x ≤ 3^|s| * a := by
  have m := (sPow_mbd (-s)).dag
  rw [abs_neg, spat.neg, inv_inv, inv_one] at m
  have b := (m.ap h).wnorm_le
  have k : (sPow (-s))† ⊚ sPow s = 1 := by
    unfold sPow
    joint_norm
    apply jointDegree_congr
    intro _ n k _
    have hz : (0 : ℝ) < waveFreq n k := by
      have := one_le_waveFreq n k
      norm_cast
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add hz, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  have r : ((sPow (-s))†).RowFin := by
    rw [sPow, sp_eq, dag_jointDegree]
    exact rowFin_jointDegree _
  rwa [← r.mul_ap, k, MatOp.one_ap] at b

lemma bound_oneAt (s t : ℝ) (i : Tone) :
    wnorm (spat s) (oneAt t i) ≤ 3 ^ |s| * (i.vol : ℝ) ^ s := by
  apply sPow_bound
  rw [sPow, sp_oneAt]
  simpa [wnorm_oneAt, Real.norm_of_nonneg (show 0 ≤ (i.vol : ℝ)^s by positivity)] using
    ((finite_oneAt t i).fits 1).self.smul ((i.vol : ℝ)^s : ℝ)

lemma pair_right {x : SF} (hx : FinSupp x) (A : SOp WaveIx WaveIx) (y : SF) :
    pair x (A y) = pair (A† x) y := by rw [MatOp.pair_finSupp hx, MatOp.dag_dag]

lemma pair_basis_sp (i : Tone) (f y) :
    pair (basis i) (RM.sp f y) = f i.1 i.vol * pair (basis i) y := by
  have h : (RM.sp f)† = RM.sp (fun s n => conj (f s n)) := by joint_norm
  rw [pair_right (finite_basis _), h, sp_basis, pair_smul_left, starRingEnd_self_apply]

lemma pair_basis_tt (i y) : pair (basis i) (sprojectTT y) = pair (basis i) y := by
  have h : sprojectTT† = sprojectTT := by
    joint_norm
    simp only [apply_ite (starRingEnd ℂ), map_one, map_zero]
  rw [pair_right (finite_basis _), h, tt_basis]

variable [Request] [Design] [Moment]

lemma sum_flip {E : Type} [AddCommMonoid E] (f : Cal → E) :
    ∑ i : Cal, f i.flip = ∑ i, f i := Equiv.sum_comp (Function.Involutive.toPerm _ Cal.flip_flip) _

lemma finite_mixAt (t) (x : Tune) : FinSupp (mixAt t x) := by
  rw [mixAt_apply]
  exact .sum fun _ _ => (finite_oneAt ..).smul _

lemma tt_mixAt (t) (x : Tune) : sprojectTT (mixAt t x) = mixAt t x := by
  simp only [mixAt_apply, oneAt, map_sum, map_smul, tt_basis]

lemma mirror_mixAt (t) (x : Tune) : R (mixAt t x) = mixAt t x := by
  simp only [mixAt_apply, oneAt, map_sum, map_smul, mirror_basis]

lemma inversion_mixAt (t) (x : Tune) :
    sreflectWave .inversion (mixAt t x) = mixAt t (Tune.inv x) := by
  simp only [mixAt_apply, oneAt, map_sum, map_smul, inversion_basis, Tune.inv_apply, Cal.parity]
  simp only [← mul_smul]
  apply Finset.sum_congr rfl; intros; congr 1; ring

lemma sp_mixAt (f t) (x : Tune) :
    RM.sp f (mixAt t x) = mixAt t (Tune.diag (fun i => f i.sign i.vol) x) := by
  simp only [mixAt_apply, map_sum, map_smul, sp_oneAt, Tune.diag_apply, Cal.vol, Cal.sign,
    ← mul_smul, mul_comm]

lemma scbar_mixAt (t) (x : Tune) : scbar (mixAt t x) = mixAt t (Tune.rev x) := by
  rw [mixAt_apply, mixAt_apply, map_sum, eq_comm, ← sum_flip]
  simp only [map_smulₛₗ, scbar_oneAt, Tune.rev_apply, Cal.flip_flip]; rfl

lemma tone_inj (i j : Cal) : i.tone = j.tone ↔ i = j := ⟨Cal.ext, congrArg _⟩

lemma hear_mixAt (t) (x : Tune) : hear t (mixAt t x) = x := by
  ext
  simp [hear_apply, mixAt_apply, pair_oneAt, tone_inj]

lemma wnorm_mixAt (t) (x : Tune) : wnorm 1 (mixAt t x) = ‖x‖ := by
  apply wnorm_eq (finite_mixAt ..) (norm_nonneg _)
  rw [pair_mixAt, hear_mixAt, inner_self_eq_norm_sq_to_K]
  rfl

lemma ball_mixAt (t) (x : Tune) : Ball 1 (mixAt t x) ‖x‖ := by
  rw [← wnorm_mixAt t]
  exact ((finite_mixAt ..).fits 1).self

lemma bound_mixAt (s t) (x : Tune) :
    wnorm (spat s) (mixAt t x) ≤ 3 ^ |s| * ‖tunePow s x‖ := by
  apply sPow_bound
  rw [sPow, sp_mixAt]
  exact ball_mixAt t (tunePow s x)

lemma hear_sp (t f y) :
    hear t (RM.sp f y) = Tune.diag (fun i => f i.sign i.vol) (hear t y) := by
  ext
  rw [Tune.diag_apply, hear_apply, hear_apply, oneAt, pair_smul_left, pair_smul_left,
    pair_basis_sp, mul_left_comm]
  rfl

lemma hear_wall (t y) : hear t (R y) = hear t y := by
  ext
  rw [hear_apply, hear_apply, ← pair_mirror _ (finite_oneAt ..), oneAt, map_smul, mirror_basis]

lemma hear_tt (t y) : hear t (sprojectTT y) = hear t y := by
  ext
  rw [hear_apply, hear_apply, oneAt, pair_smul_left, pair_smul_left, pair_basis_tt]

lemma hear_inversion (t y) : hear t (sreflectWave .inversion y) = Tune.inv (hear t y) := by
  ext
  rw [Tune.inv_apply, hear_apply, hear_apply, ← pair_mirror _ (finite_oneAt ..),
    oneAt, map_smul, inversion_basis, smul_comm, pair_smul_left, Complex.conj_ofReal]
  rfl

lemma hear_scbar (t y) : hear t (scbar y) = Tune.rev (hear t y) := by
  ext i
  rw [Tune.rev_apply, hear_apply, hear_apply]
  have e : scbar (oneAt t i.flip.tone) = oneAt t i.tone := by
    rw [scbar_oneAt, show i.flip.tone.flip = i.flip.flip.tone from rfl, Cal.flip_flip]
  rw [← e, scbar]
  exact Signed.pair_bar _ ((finite_oneAt ..).hasSum_pair_left y).summable

lemma norm_hear_le (t) {y : SF} (hy : Fits 1 y) : ‖hear t y‖ ≤ wnorm 1 y := by
  have h := (ball_mixAt t (hear t y)).pair_le_one hy.self
  rw [pair_mixAt, inner_self_eq_norm_sq_to_K, norm_pow] at h
  change ‖(‖hear t y‖ : ℂ)‖^2 ≤ _ at h
  rw [Complex.norm_of_nonneg (norm_nonneg _)] at h
  nlinarith [norm_nonneg (hear t y), wnorm_nonneg 1 y]

lemma bound_hear (s t) {y : SF} (hy : Fits (spat s) y) :
    ‖tunePow s (hear t y)‖ ≤ 3 ^ |s| * wnorm (spat s) y := by
  have b := (sPow_mbd s).ap hy.self
  have h := (norm_hear_le t b.fits).trans b.wnorm_le
  rw [sPow, hear_sp] at h
  exact h

lemma continuous_pair {I : Type} {x : Arr I} (hx : FinSupp x) :
    Continuous (fun y => pair x y) := by
  have h (y : Arr I) : pair x y = ∑ i ∈ hx.finset, conj (x i) * y i :=
    (hx.hasSum_pair_left y).unique (hasSum_sum_of_ne_finset_zero (fun i hi => by
      simp [hx.zero_off i hi]))
  simp only [h]
  fun_prop

lemma continuous_hear : Continuous (fun z : ℝ × SF => hear z.1 z.2) := by
  change Continuous (fun z : ℝ × SF => WithLp.toLp 2 (fun i => hear z.1 z.2 i))
  apply (PiLp.continuous_toLp ..).comp
  apply continuous_pi
  intro i
  simp only [hear_apply, oneAt, pair_smul_left, beat]
  exact Continuous.mul (by fun_prop) ((continuous_pair (finite_basis _)).comp continuous_snd)

/-- Completeness on the mirror TT sector after the sharp medium cutoff. -/
lemma mixAt_hear (t : ℝ) (y : SF) :
    mixAt t (hear t y) = RM.sp (fun _ n => if n ≤ mid then 1 else 0)
      (sprojectTT ((2 : ℂ)⁻¹ • (y + sreflectWave .wall y))) := by
  let f : Sense → ℕ → ℂ := fun _ n => if n ≤ mid then 1 else 0
  let z := (2 : ℂ)⁻¹ • (y + R y)
  have hz : R z = z := by unfold z; rw [map_smul, map_add, reflect_twice, add_comm]

  rw [← sub_eq_zero]
  change mixAt t _ - RM.sp f (sprojectTT z) = 0
  rw [sp_eq, ← (rowFin_jointDegree _).mul_ap]
  apply basis_complete
  · rw [map_sub, tt_mixAt]
    unfold sprojectTT
    rw [← (rowFin_jointDegree _).mul_ap]
    joint_norm
    congr 3
    apply jointDegree_congr
    intro _ _ _ _
    split <;> simp
  · rw [map_sub, mirror_mixAt, ← (rowFin_sreflectWave _).mul_ap,
      sprojectTT, jointDegree_mul, sreflectWave_mul_jointDegree, (rowFin_jointDegree _).mul_ap, hz]
    congr 3
    apply jointDegree_congr
    intro _ _ _ _
    simp only [waveFreq_comm, or_comm]
  intro i
  rw [(rowFin_jointDegree _).mul_ap, ← sp_eq]
  have e : pair (oneAt t i) (mixAt t (hear t y)) = f i.1 i.vol * pair (oneAt t i) y := by
    unfold f
    split
    · rename_i h
      rw [one_mul]
      change hear t _ ⟨i, h⟩ = _
      rw [hear_mixAt]
      rfl
    · rename_i h
      have g (j : Cal) : i ≠ j.tone := by rintro rfl; exact h j.le
      simp [mixAt_apply, pair_sum_right, pair_smul_right, pair_oneAt, g]
  have n : conj (beat i t) ≠ 0 := by simp [beat]
  rw [oneAt, pair_smul_left, pair_smul_left, mul_left_comm (f i.1 i.vol), mul_right_inj' n] at e
  unfold z
  rw [pair_sub_right, pair_basis_sp, pair_basis_tt, e, pair_smul_right, pair_add_right,
    ← pair_mirror _ (finite_basis _), mirror_basis]
  ring

/-! ## Cylinder whistle (single Fourier mode, temporal index allowed to vary) -/

variable [TimeAPI]

def whistle (k : ℤ) (i : Tone) : Wave :=
  (Real.sqrt Yperiod : ℂ) • RM.inject k (basis i)

lemma finite_inject (k) {x : SF} (hx : FinSupp x) : FinSupp (RM.inject k x) := by
  apply (Set.Finite.image (fun p => ((k,p.1),p.2)) hx).subset
  rintro ⟨⟨l,p⟩,q⟩ h
  rw [Function.mem_support, inject_apply] at h
  dsimp at h
  split at h
  · subst l; exact ⟨(p,q), h, rfl⟩
  contradiction

lemma finite_whistle (k i) : FinSupp (whistle k i) :=
  (finite_inject _ (finite_basis i)).smul _

lemma at_whistle (k i t) : atTime (whistle k i) t = tchar k t • basis i := by
  have e : (Real.sqrt Yperiod : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Yperiod_pos).ne'
  rw [whistle, map_smul, Pi.smul_apply, atTime_inject, ← mul_smul, tmode, len_eq,
    mul_div_cancel₀ _ e]

lemma whistle_tt (k i) : projectTT (whistle k i) = whistle k i := by
  rw [whistle, projectTT, map_smul, fiberOp_inject (.of_finSupp (finite_basis i)), tt_basis]

lemma whistle_wall (k i) : reflectWave .wall (whistle k i) = whistle k i := by
  rw [whistle, reflectWave, map_smul, fiberOp_inject (.of_finSupp (finite_basis i)), mirror_basis]

lemma whistle_inv (k) (i : Tone) :
    reflectWave .inversion (whistle k i) = (i.parity : ℂ) • whistle k i := by
  rw [whistle, reflectWave, map_smul, fiberOp_inject (.of_finSupp (finite_basis i)), inversion_basis,
    map_smul, smul_comm]

lemma whistle_csp (f k) (i : Tone) :
    csp f (whistle k i) = f i.1 k i.vol • whistle k i := by
  rw [whistle, csp, map_smul, fiberOp_inject (.of_finSupp (finite_basis i)), sp_basis,
    map_smul, smul_comm]

lemma whistle_cbar (k i) : cbar (whistle k i) = whistle (-k) i.flip := by
  have h (x : SF) : cbar (RM.inject k x) = RM.inject (-k) (scbar x) := by
    ext
    simp only [cbar_apply, barOp_apply, inject_apply, scbar_apply, sbarOp_apply, neg_eq_iff_eq_neg]
    split
    · rfl
    simp
  rw [whistle, whistle, map_smulₛₗ, h, scbar_basis]
  rw [Complex.conj_ofReal]

lemma whistle_ball (k i) : Ball 1 (whistle k i) √Yperiod := by
  have b : Ball 1 (basis i) 1 :=
    ((finite_basis i).fits _).ball_iff.mpr
      (wnorm_eq (finite_basis i) zero_le_one (by simp [pair_basis])).le
  have e : Ball 1 (RM.inject k (basis i)) 1 := ball_inject.mpr b
  rw [whistle]
  simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using e.smul (Real.sqrt Yperiod : ℂ)

lemma vol_min (i : Tone) : 3 ≤ (i.vol : ℝ) := by
  unfold Tone.vol GMode.freq
  norm_cast
  omega

lemma whistle_bound (s k) (i : Tone) (h : |tau k| ≤ 2 * i.vol) :
    Ball (full s) (whistle k i) (3 ^ |s| * (i.vol : ℝ) ^ s * √Yperiod) := by
  let f : Sense → ℤ → ℕ → ℂ := fun _ l n => if l = k ∧ n = i.vol then 1 else 0
  suffices m : MBd 1 (full s) (csp f) (3 ^ |s| * (i.vol : ℝ) ^ s) by
    simpa [whistle_csp, f] using m.ap (whistle_ball k i)
  rw [csp_eq]
  have v := vol_min i
  apply mbd_cjoint _ (by positivity)
  intro q p m hq _ hd d
  rw [full_apply, Wt.one_apply, mul_one]
  unfold f
  split
  · rename_i e; obtain ⟨hk,he⟩ := e
    have a : (i.vol : ℝ) ≤ slam q.1.2 + 2 := by
      rw [slam, hd, ← he]; have := degreeOK_waveFreq d; norm_cast; omega
    have b : slam q.1.2 ≤ i.vol + 2 := by
      rw [slam, hd, ← he]; have := degreeOK_waveFreq d; norm_cast; omega
    have g := (pow_le_pow_left₀ (slam_pos _).le b 2)
    have l := lam_sq q.1
    have z := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, ← hk, ← hq] at z
    rw [norm_one, mul_one]
    have o := lam_pos q.1
    apply triple_pow s o (by linarith)
    · nlinarith
    · nlinarith
  rw [norm_zero, mul_zero]
  positivity

/-! ## Notes -/

attribute [irreducible] whistle

lemma note_eq (i) : note i = whistle (ringKey i) i := by rw [note, whistle]

lemma tau_ringKey (i : Tone) : tau (ringKey i) = i.freq := by
  have e : (⌊Yradius⌋ : ℝ) = Yradius := by simp [Yradius]
  have hr : 0 < Yradius := zero_lt_one.trans_le one_le_Yradius
  rw [ringKey, tau, rad_eq, Int.cast_mul, Int.cast_neg, e]
  field_simp

lemma signed_tau (i : Tone) : i.1.val * tau (ringKey i) = i.vol := by
  rw [tau_ringKey]
  rcases i with ⟨s,_⟩
  cases s <;> simp [Tone.freq, Sense.val]

lemma abs_ringKey (i : Tone) : |tau (ringKey i)| = i.vol := by
  simpa [abs_mul] using congrArg abs (signed_tau i)

lemma finite_note (i) : FinSupp (note i) := by rw [note_eq]; exact finite_whistle ..

lemma atTime_note (i t) : atTime (note i) t = oneAt t i := by
  rw [note_eq, at_whistle, oneAt, tchar, tau_ringKey, beat]
  push_cast
  rfl

lemma tt_note (i) : projectTT (note i) = note i := by rw [note_eq, whistle_tt]
lemma mirror_note (i) : reflectWave .wall (note i) = note i := by rw [note_eq, whistle_wall]
lemma inversion_note (i : Tone) :
    reflectWave .inversion (note i) = (i.parity : ℂ) • note i := by rw [note_eq, whistle_inv]

lemma csp_note (f) (i : Tone) :
    csp f (note i) = f i.1 (ringKey i) i.vol • note i := by rw [note_eq, whistle_csp]

lemma cbar_note (i) : cbar (note i) = note i.flip := by
  have e : i.flip.freq = -i.freq := by
    rcases i with ⟨s,_⟩; cases s
    · rfl
    exact (neg_neg _).symm
  rw [note_eq, whistle_cbar, note_eq, ringKey, ringKey, e, neg_mul, neg_neg, neg_neg]

lemma cone_note (i : Tone) {w : ℝ} (hw : 0 ≤ w) : InCone w (note i) := by
  have e : coneOK w i.1 (ringKey i) i.vol := by
    rw [coneOK, signed_tau, sub_self, abs_zero]; positivity
  rw [InCone, coneCut, spectralCut, csp_note, ite_eq_left e, one_smul]

lemma whistle_opD (k) (i : Tone) (h : |tau k| ≤ 2 * i.vol) :
    Action.opD (whistle k i) =
      ((i.1.val * tau k - i.vol : ℝ) : ℂ) • whistle k i := by
  have v : 0 < (i.vol : ℝ) := by linarith [vol_min i]
  have e : 1 ≤ 4 - |tau k| / i.vol := by linarith [(div_le_iff₀ v).mpr h]
  rw [Action.opD, whistle_csp, Action.freeDisp, ite_eq_left v, Real.smoothTransition.one_of_one_le e]
  simp

lemma ring_le (i : Tone) : |tau (ringKey i)| ≤ 2 * i.vol := by
  rw [abs_ringKey]; linarith [vol_min i]

lemma opD_note (i) : Action.opD (note i) = 0 := by
  rw [note_eq, whistle_opD _ _ (ring_le i), signed_tau]
  simp

lemma bound_note (s) (i : Tone) :
    wnorm (full s) (note i) ≤ 3 ^ |s| * (i.vol : ℝ) ^ s * √Yperiod := by
  rw [note_eq]; exact (whistle_bound _ _ _ (ring_le i)).wnorm_le

lemma finite_mix (x : Tune) : FinSupp (mix x) := by
  rw [mix_apply]; exact .sum fun _ _ => (finite_note _).smul _

lemma atTime_mix (x : Tune) (t : ℝ) : atTime (mix x) t = mixAt t x := by
  simp [mix_apply, mixAt_apply, atTime_note]

lemma tt_mix (x : Tune) : projectTT (mix x) = mix x := by
  simp [mix_apply, tt_note]

lemma mirror_mix (x : Tune) : reflectWave .wall (mix x) = mix x := by
  simp [mix_apply, mirror_note]

lemma inversion_mix (x : Tune) : reflectWave .inversion (mix x) = mix (Tune.inv x) := by
  simp only [mix_apply, map_sum, map_smul, inversion_note, Tune.inv_apply, Cal.parity,
    ← mul_smul, mul_comm]

lemma cbar_mix (x : Tune) : cbar (mix x) = mix (Tune.rev x) := by
  rw [mix_apply, mix_apply, map_sum, eq_comm, ← sum_flip]
  simp only [map_smulₛₗ, cbar_note, Tune.rev_apply, Cal.flip_flip]
  rfl

lemma cone_mix (x : Tune) {w : ℝ} (hw : 0 ≤ w) : InCone w (mix x) := by
  have h := fun i => cone_note i hw
  unfold InCone at *
  simp [mix_apply, h]

lemma csp_mix (f) (x : Tune) :
    csp f (mix x) = mix (Tune.diag (fun i => f i.sign (ringKey i.tone) i.vol) x) := by
  simp only [mix_apply, map_sum, map_smul, csp_note, Tune.diag_apply,
    Cal.sign, Cal.vol, ← mul_smul, mul_comm]

lemma opD_mix (x : Tune) : Action.opD (mix x) = 0 := by
  simp [mix_apply, opD_note]

lemma net_integral (y : Wave) (hy : Fits 1 y) : net y = ∫ t, audible t y ∂timeVol := by
  have h (t) : audible t y = ∑ i : Cal,
      pair (atTime (note i.tone) t) (atTime y t) • Tune.one i := by
    simpa only [audible_apply, hear_apply, atTime_note] using (Tune.sum_one (audible t y)).symm
  simp only [h]
  rw [integral_finsetSum, ← Tune.sum_one (net y)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [net_apply, pair_eq_atTime_one ((finite_note _).fits 1) hy, integral_smul_const]
  · intro i _
    exact ((tl2_atTime_one ((finite_note _).fits 1)).integrable_pair
      (by rw [inv_one]; exact tl2_atTime_one hy)).smul_const _

lemma net_mix (x : Tune) : net (mix x) = (Yperiod : ℂ) • x := by
  rw [net_integral _ ((finite_mix x).fits 1)]
  simp only [audible_apply, atTime_mix, hear_mixAt]
  simp [timeVol, len_eq, Measure.real, Yperiod_pos.le]

lemma wnorm_mix (x : Tune) : wnorm 1 (mix x) = √Yperiod * ‖x‖ := by
  apply wnorm_eq (finite_mix x) (by positivity)
  rw [pair_mix, net_mix, inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
    mul_pow, Real.sq_sqrt Yperiod_pos.le]
  push_cast
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
