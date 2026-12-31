module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDiamondBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBroad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinAlgebra

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge

/-!
# Motion of the wall field

We prove covariance on coherent states (beam formula), then use coherent
resolution against a smooth band-tester. The rotation Lie derivative of the trace
follows from the resulting finite transformations.

See ADS qpack and qpackwall: this is at positive solution level, before
applying the calculus to drives. In particular `resolve_inst` justifies
using coherent evaluations after installation (before reflection), even
without individual modes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Motion

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin Matrix TT
open scoped ComplexConjugate

variable [Zoom]

section Resolution
variable [RotateTheory] [PhaseTheory] {x : WallOsc}

theorem resolution_scalar {y : WallOsc} (hx : SoftZ x) (hy : SoftZ y) :
    kip2 y x = ((2*K.pi)^4)⁻¹ •
      ∫ᶻ Z, kip2 y (coherent Z) * kip2 (coherent Z) x := by
  have h := PhaseTheory.kip2_kwin softZ_kVac hy softZ_kVac hx
  rw [RotateTheory.kip2_kVac, one_mul] at h
  rw [show ((2*K.pi)^4)⁻¹ = fourierScale Sp ^ 2 by
    rw [fourierScale_sq, card_index_pi_k, inv_pow]; simp]
  nth_rw 1 [← smul_inv_smul₀ (pow_ne_zero 2 (fourierScale_pos Sp).ne') (kip2 y x)]
  rw [← h, kip2_kc]
  simp only [coherent_eq, kwin, kip2_conj_symm]

variable [ElemTheory] [TT.KTheory]

/-- Resolve oscillator x, then apply O and evaluate the graviton.
Only a uniform output band and an adjoint (also for soft states) are needed. -/
theorem resolve (O : WallOsc → WallOsc)
    (maps : ∀ p : ℝ, 0 ≤ p → ∃ q : ℝ, ∀ a, Band p a → Band q (O a))
    (adj : ∀ y, SoftZ y → ∃ z, SoftZ z ∧ ∀ a, SoftZ a → kip2 y (O a) = kip2 z a)
    (hx : SoftZ x) (s : KESU) :
    kGraviton (O x) s = ((2*K.pi)^4)⁻¹ •
      ∫ᶻ Z, kip2 (coherent Z) x • kGraviton (O (coherent Z)) s := by
  obtain ⟨p, bx, hp⟩ := (hx.bands.and (Filter.eventually_ge_atTop 0)).exists
  obtain ⟨q, hq⟩ := maps p hp
  apply Matrix.ext; intro i j
  obtain ⟨y, hy, e⟩ := KTheory.tester q s i j
  obtain ⟨z, hz, g⟩ := adj y hy
  change _ = ((2*K.pi)^4)⁻¹ • Matrix.entryLinearMap K KC i j (∫ᶻ _, _)
  rw [e _ (hq x bx), g _ hx, resolution_scalar hx hz, map_integralZ]
  congr 1
  apply integralZ_congr
  intro Z _
  change _ = kip2 _ _ * _
  rw [mul_comm]
  by_cases h : kip2 (coherent Z) x = 0
  · simp only [h, mul_zero]
  -- Only this band of Z matters: thus the tester y is still valid.
  rw [coherent_eq] at h
  have b : Band p (kVac : WallOsc) := RotateTheory.band_kVac.mono hp hp
  have pc : Band p (coherent Z) := by
    rw [coherent_eq]
    exact b.band_weylShift ((hx.band_iff_kwin b RotateTheory.kip2_kVac).mp bx Z h)
  rw [e _ (hq _ pc), g _ pc.softZ]

omit [ElemTheory] [RotateTheory] [PhaseTheory] [KTheory] in
theorem adj_of_motion {O : WallOsc → WallOsc} (ho : OscMotion O)
    (surj : ∀ y, SoftZ y → ∃ z, SoftZ z ∧ O z = y) (y : WallOsc) (hy : SoftZ y) :
    ∃ z, SoftZ z ∧ ∀ a, SoftZ a → kip2 y (O a) = kip2 z a := by
  obtain ⟨z, hz, rfl⟩ := surj y hy
  exact ⟨z, hz, fun _ => ho.kip hz⟩

theorem cov {O : WallOsc → WallOsc} (ho : OscTight O)
    (surj : ∀ y, SoftZ y → ∃ z, SoftZ z ∧ O z = y)
    {p q : KESU} (M : CMat 3 →ₗ[KC] CMat 3)
    (coh : ∀ Z, kGraviton (O (coherent Z)) p = M (kGraviton (coherent Z) q))
    (hx : SoftZ x) :
    kGraviton (O x) p = M (kGraviton x q) := by
  rw [resolve O (fun p h => ⟨p, fun _ => ho.band h⟩) (adj_of_motion ho.toOscMotion surj) hx]
  rw [resolve (fun a => a) (fun p _ => ⟨p, fun _ => id⟩)
    (fun y h => ⟨y, h, fun _ _ => rfl⟩) hx q]
  rw [M.map_smul_of_tower, map_integralZ_c]
  simp_rw [coh, map_smul]

theorem resolve_inst [InstallTheory] (hx : SoftZ x) (q : K) {u : K}
    (hu : 0 < u) (p : KESU) :
    kGraviton (winst q u x) p = ((2*K.pi)^4)⁻¹ •
      ∫ᶻ Z, kip2 (coherent Z) x • kGraviton (winst q u (coherent Z)) p := by
  have h := install q hu
  refine resolve _ ?_ (adj_of_motion h.pre ?_) hx p
  · obtain ⟨U, e⟩ := exists_exact hu.ne'
    exact fun _ hp => ⟨_, fun _ => h.pre_band hp e⟩
  · exact fun _ g => ⟨_, h.pre_rev.soft g, h.right_inv g⟩

end Resolution

theorem jump_coh [RotateTheory] {M : Zond → Zond} (h : KUnitary M) (Z : Zond) :
    kJump M (coherent Z) = coherent (M Z) := by
  rw [kJump_eq, coherent_eq, coherent_eq, kRotate_coherent h]

theorem energy_orth {M : Zond → Zond} (h : KOrth M) (Z : Zond) :
    twEnergy (M Z) = twEnergy Z := by
  have e (W : Zond) : twEnergy W = pairZ W W / 4 := by
    simp only [twEnergy, erg, pairZ_prod, pairZ_eq_dot, add_div]
  rw [e, e, h]

/-! ## Beam transformations -/

theorem beam_time (q : K) (Z : Zond) :
    beamV (twRot q Z) = KC.phase (q/2) • beamV Z ∧
    beamW (twRot q Z) = KC.phase (-(q/2)) • beamW Z := by
  unfold beamV beamW
  constructor <;>
  · rw [← Matrix.mulVec_smul, smul_comm (KC.phase _)]
    congr 2
    simp only [twRot, sub_eq_add_neg, asSpin_add, asSpin_smul, asSpin_neg]
    ext
    all_goals simp; ring

theorem coherent_time (q t : K) (Z : Zond) (r : KS3) :
    KC.phase q • coherentField (twRot q Z) (t, r) = coherentField Z (t-q, r) := by
  have h (b : KC) :
      KC.phase (-t) * (KC.phase (q/2) * (KC.phase (q/2) * b)) =
        KC.phase (-(t-q)) * b := by
    rw [← mul_assoc, ← mul_assoc, ← KC.phase_add, ← KC.phase_add]
    congr 2
    ring
  have p :
      KC.phase (-3 * (t-q)) =
        KC.phase q * KC.phase (-3*t) * KC.phase (q/2)^4 := by
    simp only [pow_succ, pow_zero, one_mul, ← KC.phase_add]
    congr 1
    ring
  simp only [coherentField, (beam_time q Z).1, (beam_time q Z).2, star_smul,
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    pol_smul, energy_orth (kUnitary_twRot q).orth, smul_smul]
  rw [show star (KC.phase (-(q/2))) = KC.phase (q/2) by
        rw [← starRingEnd_apply, KC.conj_phase, neg_neg],
    h, p]
  congr 1
  ring

abbrev R (s : KS3) := s.rotate.map KC.ofK

def turn (s : KS3) := twWall ∘ twSpin s ∘ twCenter

theorem unitary_turn (s : KS3) : KUnitary (turn s) :=
  KUnitary.comp ⟨kOrth_twWall, kSympl_twWall⟩
    ((kOrth_spin s).kUnitary.comp ⟨kOrth_twCenter, kSympl_twCenter⟩)

theorem beam_spin (s : KS3) (Z : Zond) :
    beamV (turn s Z) = qmat s.1 *ᵥ beamV Z ∧
    beamW (turn s Z) = qmat s.1 *ᵥ beamW Z := by
  obtain ⟨Z, rfl⟩ := kOrth_twWall.bijective.2 Z
  simp only [turn, Function.comp_apply, twCenter_twWall, beamV_twWall, beamW_twWall]
  simp only [Grav.kLabelV, Grav.kLabelW, twSpin, spin_eq, asSpin_spMat,
    mulVec_smul, mulVec_add, mulVec_sub, and_self]

theorem coherent_spin (s : KS3) (t : K) (Z : Zond) (r : KS3) :
    coherentField (turn s Z) (t, r) = R s * coherentField Z (t, s⁻¹*r*s) * (R s)ᵀ := by
  simp only [coherentField, (beam_spin s Z).1, (beam_spin s Z).2,
    qmat_mul, qmat_inv, conjTranspose_mul, conjTranspose_conjTranspose, star_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, pol_qmat, energy_orth (unitary_turn s).orth,
    R, Matrix.mul_smul, Matrix.smul_mul]

/-! ## Field -/

section Cov
variable [RotateTheory] [PhaseTheory] [ElemTheory] [KTheory] [InstallTheory]
  {x : WallOsc}

theorem field_time (hx : SoftZ x) (q t : K) (r : KS3) :
    kGraviton (wtime q x) (t, r) = kGraviton x (t-q, r) := by
  refine cov (osc_laws.time q) ?_ LinearMap.id ?_ hx
  · exact fun _ hy => ⟨_, hy.wtime (-q), by
      rw [← hy.wtime_add, add_neg_cancel, hy.wtime_zero]⟩
  · intro Z
    rw [wtime, jump_coh (kUnitary_twRot q),
      KTheory.graviton_smul _ (by rw [coherent_eq]; exact softZ_kVac.weylShift _),
      KTheory.graviton_coherent, KTheory.graviton_coherent]
    exact coherent_time q t Z r

theorem field_invert (hx : SoftZ x) (t : K) (r : KS3) :
    kGraviton (winvert x) (t, r) = kGraviton x (t, -r) := by
  have h := field_time hx K.pi t r
  rw [wtime, ← winvert, KC.phase_pi, KTheory.graviton_smul _ (osc_laws.inversion.soft hx)] at h
  have e := KTheory.projective (KTheory.free_graviton hx) (t-K.pi, r)
  simp only [KESU.shift, KESU.opposite, sub_add_cancel, ← h, neg_smul, one_smul,
    Pi.neg_apply, neg_neg] at e
  exact e.symm

theorem field_spin (hx : SoftZ x) (s : KS3) (t : K) (r : KS3) :
    kGraviton (wspin s x) (t, r) = R s * kGraviton x (t, s⁻¹*r*s) * (R s)ᵀ := by
  refine cov (osc_laws.spin s) ?_
    ((LinearMap.mulRight KC (R s)ᵀ).comp (LinearMap.mulLeft KC (R s))) ?_ hx
  · exact fun _ hy => ⟨_, (osc_laws.spin s⁻¹).soft hy, by
      rw [← osc_laws.wspin_mul hy, mul_inv_cancel, osc_laws.wspin_one hy]⟩
  · intro Z
    rw [wspin, ← turn, jump_coh (unitary_turn s),
      KTheory.graviton_coherent, KTheory.graviton_coherent]
    exact coherent_spin s t Z r

end Cov

/-! ## Trace -/

theorem eq_neg (v : KS2) : KS3.equator (-v) = -KS3.equator v := by
  apply KS3.ext_xyz_z <;> simp [KS3.xyz_neg, KS3.z_neg, KS3.xyz_equator, KS3.z_equator]
  rfl

theorem eq_spin (s : KS3) (v : KS2) :
    KS3.equator (KS2.rotate s v) = s * KS3.equator v * s⁻¹ := by
  simp_rw [← KS3.polar_pi_div_two, KS3.polar_exp]
  rw [← KS3.exp_rotate, mulVec_smul]
  rfl

theorem rotate_inv (s : KS3) : (s⁻¹).rotate = s.rotateᵀ := by
  have h := Reads.rep s
  exact Matrix.ext fun i j =>
    (h.ks3_inv.rotate_entry i j).eq (h.rotate_entry j i) (.of_forall (by intro; rw [S3.rotate_inv]; rfl))

theorem orth (s : KS3) : s.rotateᵀ * s.rotate = 1 := by
  ext i j
  have h := s.rotate_dot (Pi.single i 1) (Pi.single j 1)
  rw [single_dotProduct] at h
  simpa [Pi.single_apply, mulVec_single_one, mul_apply, dotProduct, Matrix.one_apply] using h

theorem orthC (s : KS3) : (R s)ᵀ * R s = 1 := by
  let F := (algebraMap K KC).mapMatrix (m := Fin 3)
  change F s.rotateᵀ * F s.rotate = _
  rw [← map_mul, orth, map_one]

theorem atf_neg (n : Fin 3 → K) (A : CMat 3) : atf (-n) A = atf n A := by
  have h : algebraMap K KC ∘ (-n) = -(algebraMap K KC ∘ n) :=
    funext fun _ => map_neg _ _
  simp only [atf, ATF.tang, h, neg_vecMulVec, vecMulVec_neg, neg_neg]

theorem atf_rot_aux (U : CMat 3) (hu : Uᵀ * U = 1)
    (m n : Fin 3 → K)
    (e : U *ᵥ (algebraMap K KC ∘ n) = algebraMap K KC ∘ m)
    (A : CMat 3) : atf m (U * A * Uᵀ) = U * atf n A * Uᵀ := by
  let F := (LinearMap.mulRight KC Uᵀ).comp (LinearMap.mulLeft KC U)
  have ff (B) : F B = U * B * Uᵀ := rfl
  have tang : F (ATF.tang (algebraMap K KC ∘ n)) = ATF.tang (algebraMap K KC ∘ m) := by
    rw [← e, ff]
    unfold ATF.tang
    rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.mp hu, mul_vecMulVec,
      vecMulVec_mul, vecMul_transpose]
  have pr (B C) : F (B*C) = F B * F C := by
    simp only [ff, mul_assoc, show ∀ X, Uᵀ * (U * X) = X from
      fun _ => by rw [← mul_assoc, hu, one_mul]]
  have tr (B) : F (Bᵀ) = (F B)ᵀ := by simp [ff, mul_assoc]
  have trace (B) : (F B).trace = B.trace := by
    rw [ff, trace_mul_cycle, hu, one_mul]
  change atf m (F A) = F _
  simp only [atf, ← tang, ← tr, ← map_add, ← map_smul, ← pr, trace, ← map_sub]

theorem atf_rot (s : KS3) (v : KS2) (A : CMat 3) :
    atf v.1 (R s * A * (R s)ᵀ) = R s * atf (KS2.rotate s⁻¹ v).1 A * (R s)ᵀ := by
  refine atf_rot_aux _ (orthC s) _ _ ?_ A
  have h : s.rotate *ᵥ (KS2.rotate s⁻¹ v).1 = v.1 := by
    change s.rotate *ᵥ (s⁻¹).rotate *ᵥ v.1 = _
    rw [mulVec_mulVec, rotate_inv, mul_eq_one_comm.mp (orth s), one_mulVec]
  exact (funext ((algebraMap K KC).map_mulVec _ _)).symm.trans
    (congrArg (fun w => algebraMap K KC ∘ w) h)

section
variable [RotateTheory] [PhaseTheory] [ElemTheory] [KTheory] [InstallTheory]
  {x : WallOsc}

theorem wall_time (hx : SoftZ x) (q t : K) (v : KS2) :
    Grav.kWall (wtime q x) (t, v) = Grav.kWall x (t-q, v) := by
  simp only [Grav.kWall, kTrace, field_time hx]

theorem wall_invert (hx : SoftZ x) (t : K) (v : KS2) :
    Grav.kWall (winvert x) (t, v) = Grav.kWall x (t, -v) := by
  simp only [Grav.kWall, kTrace, field_invert hx, eq_neg,
    show (-v).val = -v.val from rfl]
  rw [atf_neg]

theorem wall_spin (hx : SoftZ x) (s : KS3) (t : K) (v : KS2) :
    Grav.kWall (wspin s x) (t, v) =
      R s * Grav.kWall x (t, KS2.rotate s⁻¹ v) * (R s)ᵀ := by
  simp only [Grav.kWall, kTrace, field_spin hx, eq_spin, inv_inv, atf_rot,
    Matrix.mul_smul, Matrix.smul_mul]

end

/-! ## Time generator -/

def proj (v : KS2) : CMat 3 →ₗ[KC] CMat 3 :=
  (2/3 : KC) •
    { toFun := atf v.1
      map_add' := atf_add v.1
      map_smul' := atf_smul v.1 }

def twice : CMat 3 →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
  (2 : K) • KC.reₗ.mapMatrix

section
variable [ArcTheory] [KTheory] {x : WallOsc}

theorem dt (hx : SoftZ x) (t : K) (v : KS2) :
    HasDifZ (fun s => Grav.kWall x (s, v)) t 1
      (-KC.I • Grav.kWall (wEnergy x) (t, v)) := by
  obtain ⟨p, b, hp⟩ := (hx.bands.and (Filter.eventually_ge_atTop 0)).exists
  let r := KS3.equator v
  have h : HolAt (fun s => kGraviton x (s, r)) t := by
    refine ⟨20*p, ?_⟩
    rw [← kBall_eq_disc]
    exact ((KTheory.regular hp b).left (s := Set.univ) (by simp)).hol t trivial
  change HasDifZ _ _ _ (-KC.I • proj v (kGraviton (wEnergy x) (t, r)))
  rw [KTheory.graviton_energy hx, Pi.smul_apply, map_smul, smul_smul, neg_mul,
    KC.I_mul_I, neg_neg, one_smul, kEderiv_zero]
  exact (ArcTheory.hasDifZ h 1).linear ((proj v).restrictScalars K)

theorem energy (hx : SoftZ x) :
    Grav.kWall (wEnergy x) = KC.I • wdt (Grav.kWall x) := by
  funext p
  rw [Pi.smul_apply, wdt, (dt hx p.1 p.2).difZ, smul_smul,
    mul_neg, KC.I_mul_I, neg_neg, one_smul]

theorem energy_real [InstallTheory] (hx : SoftZ x) (p : KCyl) :
    Grav.kWallReal ((-KC.I) • wEnergy x) p =
      difZ (fun t => Grav.kWallReal x (t, p.2)) p.1 1 := by
  change twice (Grav.kWall _ p) = _
  rw [KTheory.wall_smul _ (osc_laws.energy.soft hx)]
  exact ((dt hx p.1 p.2).linear twice).difZ.symm

end

/-! ## Rotation derivative -/

def qmulL : Sp →ₗ[K] Sp →ₗ[K] Sp := by
  refine LinearMap.mk₂ K kmulQ ?_ ?_ ?_ ?_
  all_goals
    intro x y z
    have f := Reads.rep x
    have g := Reads.rep y
    have h := Reads.rep z
  · exact ((f.add g).mulQ h).eq ((f.mulQ h).add (g.mulQ h)) (.of_forall (add_mulQ ..))
  · exact ((f.smul g).mulQ h).eq (f.smul (g.mulQ h)) (.of_forall (smul_mulQ ..))
  · exact (f.mulQ (g.add h)).eq ((f.mulQ g).add (f.mulQ h)) (.of_forall (mulQ_add ..))
  · exact (g.mulQ (f.smul h)).eq (f.smul (g.mulQ h)) (.of_forall (mulQ_smul ..))

variable (b : Fin 3 → K)

def path (t : K) := KS3.exp ((t/2) • b)

theorem path_zero : path b 0 = 1 := by simp [path, KS3.exp_zero]

theorem path_neg (t : K) : path b (-t) = (path b t)⁻¹ := by
  rw [path, neg_div, neg_smul, KS3.exp_neg, path]

theorem rot_one : (1 : KS3).rotate = 1 := by
  ext i j
  simp [KS3.rotate, KS3.adj, KS3.val_one, kone_mulQ, kmulQ_one,
    Matrix.one_apply, Pi.single_apply]

theorem deriv_adj [KPolarAPI] (v : Fin 3 → K) :
    HasDifZ (fun t => imQ ((path b t).adj (packQ v 0))) 0 1 (cross3 b v) := by
  let u := (1/2 : K) • b
  let P := packQ u 0
  let V := packQ v (0 : K)
  have h : HasDifZ (fun t => (path b t).1) 0 1 P :=
    (KPolarAPI.hasDifZ_exp_zero u).congr_line (.of_forall fun t => by
      simp only [path, zero_add, smul_eq_mul, mul_one, u, smul_smul, mul_one_div])
  have k : HasDifZ (fun t => (path b t)⁻¹.val) 0 1 (-P) := by
    have g := h.dir_smul (-1)
    rw [neg_one_smul, neg_one_smul] at g
    exact g.congr_line (.of_forall fun t => by simp [path_neg])
  let L : Sp →ₗ[K] (Fin 3 → K) :=
    ⟨⟨imQ, kimQ_add⟩, fun _ _ => kimQ_smul ..⟩
  refine (((h.linear (qmulL.flip V)).bilinear k qmulL).linear L).congr_value ?_
  change imQ (kmulQ (kmulQ P V) _ + kmulQ (kmulQ (path b 0).1 V) (-P)) = _
  rw [path_zero, inv_one, KS3.val_one, kone_mulQ, kmulQ_one,
      kimQ_add, show kmulQ V (-P) = - kmulQ V P from map_neg (qmulL V) P]
  simp [kimQ_neg, kmulQ, P, V]
  rw [kcross3_swap v u, neg_neg, show u = (1/2:K) • b from rfl,
    smul_kcross3, ← add_smul, add_halves, one_smul]

def A := Matrix.of fun i j => cross3 b (Pi.single j 1) i

theorem deriv_rot [KPolarAPI] :
    HasDifZ (fun t => (path b t).rotate) 0 1 (A b) := by
  exact hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun j =>
    (deriv_adj b (Pi.single j 1)).apply i

theorem deriv_vec [KPolarAPI] (v : KS2) :
    HasDifZ (fun t => (KS2.rotate (path b t) v).1) 0 1 (cross3 b v.1) := by
  apply (deriv_adj b v.1).congr
  refine .of_forall fun t => ?_
  change ((path b t) * KS3.equator v * (path b t)⁻¹).xyz = _
  rw [← eq_spin, KS3.xyz_equator]

/-! ## Rotation generator -/

theorem transpose_diff {F : K → CMat 3} {D}
    (h : HasDifZ F 0 1 D) :
    HasDifZ (fun t => (F t)ᵀ) 0 1 Dᵀ :=
  h.linear (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K KC).toLinearMap

variable [KTheory]

theorem wall_diff {p : ℝ} (hp : 0 ≤ p)
    {x : K → WallOsc} {v : WallOsc} (dx : HasDifZ x 0 1 v)
    (hx : ∀ t, Band p (x t)) (hv : Band p v)
    (s : KCyl) :
    HasDifZ (fun t => Grav.kWall (x t) s) 0 1 (Grav.kWall v s) := by
  have L : CLinOn SoftZ Grav.kWall := by
    refine ⟨KTheory.wall_zero, fun hx hy c d => ?_⟩
    rw [← KTheory.wall_smul c hx, ← KTheory.wall_smul d hy]
    exact KTheory.wall_add (hx.const_smul c) (hy.const_smul d)
  intro q
  obtain ⟨r, h⟩ := dx (q+2000*p)
  refine ⟨r, fun t ht hn => ?_⟩
  have a : Band p (x (0 + t • 1) - x 0) := (hx _).sub (hx _)
  have b' : Band p (t⁻¹ • (x (0 + t • 1) - x 0)) := a.const_smul t⁻¹
  have g := KTheory.price_wall hp
    (show Band p (_ - v) from b'.sub hv) (h t ht hn)
  rw [add_sub_cancel_right, L.sub b'.softZ hv.softZ, L.smulK a.softZ,
    L.sub (hx _).softZ (hx _).softZ] at g
  exact g.apply s

variable {x : WallOsc}

theorem diff_lhs [InstallTheory] (hx : SoftZ x) (s : KCyl) :
    HasDifZ (fun t => Grav.kWall (wspin (path b (-t)) x) s) 0 1
      (Grav.kWall (KC.I • wAng b x) s) := by
  obtain ⟨p, bx, hp⟩ := (hx.bands.and (Filter.eventually_ge_atTop 0)).exists
  refine wall_diff hp ?_ (fun t => (osc_laws.spin _).band hp bx)
    (((osc_laws.ang b).band hp bx).const_smul KC.I) s
  have h := (osc_laws.hasDifZ_wspin hx b).dir_smul (-1)
  rw [neg_one_smul, neg_one_smul, neg_smul, neg_neg] at h
  exact h.congr_line (.of_forall fun t => by simp [path])

variable [KGeom]

theorem wall_hol (hx : SoftZ x) (s : KCyl) :
    HolAt (fun v => Grav.kWall x (s.1, KSph.toSph v)) s.2.1 := by
  obtain ⟨p, bx, hp⟩ := (hx.bands.and (Filter.eventually_ge_atTop 0)).exists
  exact (((KTheory.regular_wall hp bx).right (a := s.1) (t := Set.univ)
    (by simp)).hol s.2 trivial).pull_ksph_at

variable [ArcTheory] [KPolarAPI]

theorem diff_rhs (hx : SoftZ x) (s : KCyl) :
    let U := fun t => R (path b t)
    let f := Grav.kWall x
    let M := (A b).map KC.ofK
    HasDifZ (fun t => (U t)ᵀ * f (s.1, KS2.rotate (path b t) s.2) * U t) 0 1
      (difZ (fun v => f (s.1, KSph.toSph v)) s.2.1 (cross3 b s.2.1) +
        (Mᵀ * f s + f s * M)) := by
  intro U f M
  have p : KS2.rotate (path b 0) s.2 = s.2 := by
    apply Subtype.ext
    change (path b 0).rotate *ᵥ _ = _
    rw [path_zero, rot_one, one_mulVec]
  have hf := (deriv_vec b s.2).comp
    (g := fun v => f (s.1, KSph.toSph v)) (by dsimp; rw [p]; exact wall_hol hx s)
  simp only [KSph.toSph_val_self, p] at hf
  have hU : HasDifZ U 0 1 M :=
    (deriv_rot b).linear (Algebra.linearMap K KC).mapMatrix
  have hT := transpose_diff hU
  have e : U 0 = 1 := by
    simp [U, R, path_zero, rot_one, Matrix.map_one]
  refine ((hT.mul hf).mul hU).congr_value ?_
  rw [p, e, transpose_one, mul_one, one_mul, one_mul, Prod.mk.eta]
  abel

variable [RotateTheory] [PhaseTheory] [ElemTheory] [InstallTheory]

/-- Derivative in oscillator rotation vs differentiation of finite rotations
on the trace (path at -t so the argument v moves by path at t). -/
theorem angular_aux (hx : SoftZ x) (s : KCyl) :
    let f := Grav.kWall x
    let M := (A b).map KC.ofK
    Grav.kWall (KC.I • wAng b x) s =
      difZ (fun v => f (s.1, KSph.toSph v)) s.2.1 (cross3 b s.2.1) +
        (Mᵀ * f s + f s * M) := by
  refine (diff_lhs b hx s).uniq ((diff_rhs b hx s).congr ?_)
  obtain ⟨t, v⟩ := s
  refine .of_forall fun u => ?_
  dsimp
  rw [wall_spin hx, path_neg, inv_inv, show R ((path b u)⁻¹) = (R (path b u))ᵀ by
    unfold R; rw [rotate_inv]; rfl, transpose_transpose]

theorem angular (hx : SoftZ x) (s : KCyl) :
    let f := Grav.kWall x
    let M := (A b).map KC.ofK
    Grav.kWall (wAng b x) s =
      (-KC.I) •
        (difZ (fun v => f (s.1, KSph.toSph v)) s.2.1 (cross3 b s.2.1) +
          (Mᵀ * f s + f s * M)) := by
  dsimp only
  rw [← angular_aux b hx s, KTheory.wall_smul _ ((osc_laws.ang b).soft hx),
    Pi.smul_apply, smul_smul, neg_mul, KC.I_mul_I, neg_neg, one_smul]

theorem angular_real (hx : SoftZ x) (s : KCyl) :
    let f := Grav.kWallReal x
    Grav.kWallReal (KC.I • wAng b x) s =
      difZ (fun v => f (s.1, KSph.toSph v)) s.2.1 (cross3 b s.2.1) +
        ((A b)ᵀ * f s + f s * A b) := by
  have d : difZ (fun v => Grav.kWallReal x (s.1, KSph.toSph v)) s.2.1 (cross3 b s.2.1) =
      twice (difZ (fun v => Grav.kWall x (s.1, KSph.toSph v)) s.2.1 (cross3 b s.2.1)) :=
    ((ArcTheory.hasDifZ (wall_hol hx s) _).linear twice).difZ
  dsimp only
  change twice (Grav.kWall _ s) = _
  rw [d, angular_aux b hx s, map_add, add_right_inj, map_add]
  change (2 : K) • (Matrix.map _ KC.re) + (2 : K) • Matrix.map _ KC.re = _
  rw [Grav.kWallReal, Matrix.mul_smul, Matrix.smul_mul]
  congr 2 <;> ext <;> simp [Matrix.mul_apply]

omit [Zoom] in
theorem provider : WallMotionTheory where
  kGraviton_wtime := field_time
  kGraviton_winvert := field_invert
  kGraviton_wspin := field_spin
  kWall_wtime := wall_time
  kWall_winvert := wall_invert
  kWall_wspin := wall_spin
  kWall_wEnergy := energy
  kWall_wAng hx b := angular b hx
  kWallReal_energy := energy_real
  kWallReal_ang hx b := angular_real b hx
  kGraviton_winst_stft := resolve_inst

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Motion.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Motion
