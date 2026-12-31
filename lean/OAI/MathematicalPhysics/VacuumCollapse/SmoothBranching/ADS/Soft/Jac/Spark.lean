module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIResonance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIEuler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomExtOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm

/-!
# Reading out a resonant state

A regular null vector of the empty Hessian admits a unique wave amplitude,
and hence is smooth. By electric resonance we can identify this amplitude
just by looking at curvature on the open hemisphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open CEFE Action RM Micro Filter Matrix MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable [Period]

/-! ## Smoothness -/

variable {I J : Type} [Fintype I] [Fintype J]

def Rapid (x : CField I) : Prop := ∀ s, Fits (full s) x

section
variable [StationAPI] {m : ℝ} {T : PerOp I J}

lemma Rapid.map {x : CField I} (hx : Rapid x) (ht : Station m T) : Rapid (T x) :=
  fun _ => (ht.maps _).ap (hx _)

lemma st_maps (ht : Station 0 T) : MMaps 1 1 T := by simpa using ht.maps 0

lemma st_temp (ht : Station 0 T) (s : ℝ) : MMaps (temp s) (temp s) T := by
  apply MBd.maps ((st_maps ht).self.change (d := 1) zero_le_one ?_)
  intro q p hp
  obtain ⟨_, _, hg⟩ := ht.coherent
  have e : q.1.1 = p.1.1 := by
    by_contra h
    dsimp only at hg
    rw [hg, fiberOp_get, ite_eq_right h] at hp
    contradiction
  simp only [temp_apply, e, Wt.one_apply, one_mul, le_refl]
end

section
variable [JointAPI] [RawKit] [Vac] [VacBasic]

lemma free_test_cone (v : StateField) : InCone 0.001 (freeV† v) := by
  rw [InCone, ← (rowFin_coneCut _).mul_ap, ← dag_coneCut, ← MatOp.dag_mul, VacBasic.v_cone]

lemma free_test_tt (v : StateField) : IsTT (freeV† v) := by
  rw [IsTT, ← rowFin_projectTT.mul_ap, ← dag_projectTT, ← MatOp.dag_mul, VacBasic.v_tt]

variable [StationAPI] [VacStation] {v : StateField}

lemma free_test_rapid (hv : ∀ s, Fits (temp s) v) : Rapid (freeV† v) :=
  fun s => (free_test_cone v).fits_full (by norm_num)
    ((st_temp (VacStation.v.dag.mono (by norm_num)) s).ap (hv s))

omit [JointAPI] in
lemma free_test_mirror [MirrorOK] (hv : Fits 1 v) (he : reflectState .wall v = v) :
    reflectWave .wall (freeV† v) = freeV† v := by
  rw [← (MirrorOK.wave.rowFin _).mul_ap, ← MirrorOK.wave.dag, ← MatOp.dag_mul,
    VacBasic.v_reflect, MatOp.dag_mul, MirrorOK.state.dag,
    (st_maps (VacStation.v.dag.mono (by norm_num))).mul_ap (MirrorOK.state.mbd _).maps hv, he]

variable [RawStation]

omit [JointAPI] in
lemma free_test_inv (hv : Fits 1 v) (hz : opEmpty v = 0) : freeU (freeV† v) = v := by
  have mu : MMaps (full 0.5) 1 freeU := by simpa using VacStation.u.maps 0
  have mv : MMaps 1 (full 0.5) freeV† := by simpa using VacStation.v.dag.maps 0.5
  have eq : (freeU ⊚ freeV† + freeE ⊚ opEmpty) v = v := by
    rw [VacBasic.reconstruction, MatOp.one_ap]
  rwa [MatOp.add_ap, mu.mul_ap mv hv,
    (st_maps VacStation.e).mul_ap (st_maps RawStation.k) hv, hz, map_zero, add_zero] at eq

lemma free_test_D [RawBasic] (hv : Fits 1 v) (hz : opEmpty v = 0) :
    opD (freeV† v) = 0 := by
  have mu : MMaps 1 (full (-0.5)) freeU† := by simpa using VacStation.u.dag.maps (-0.5)
  have d : opD† = opD := by
    rw [opD, csp_eq, dag_cjoint]
    exact cjoint_congr fun _ _ _ _ _ => Complex.conj_ofReal _
  have r : opD.RowFin := by rw [opD, csp_eq]; exact rowFin_cjoint _
  rw [← r.mul_ap, ← d, ← MatOp.dag_mul, ← VacBasic.reduction, MatOp.dag_mul, RawBasic.k_dag,
      mu.mul_ap (st_maps RawStation.k) hv, hz, map_zero]
end

/-! ## Electric phase readout -/

section
variable [BaseAPI]

omit [Period] [BaseAPI] in
lemma north_open : IsOpen ESU.phys :=
  isOpen_lt continuous_const SlabLaw.continuous_z

lemma smooth_phase {a : CField Ix.Phase} (ha : Rapid a) {u}
    (hu : Cm ESU ∞ u) (he : CRep a (entryZ u)) :
    ∃ v, Cm ESU ∞ v ∧ Per v ∧ Pack.cf Pack.phase v = a ∧ Set.EqOn v u ESU.phys := by
  have hv := CRep.to_fn he.fits
  have hb : barOp a = a := by
    have e : Pack.cf Pack.phase (doublePhase u) = a := by
      rw [Pack.cf_def]; exact he.coeff_eq
    rw [← e, Pack.bar_cf]
  refine ⟨_, (cm_toFn_infty ha).postcomp (Pack.contDiff_re Pack.phase), hv.per.map _,
    Pack.cf_toFn _ he.fits hb, fun q hq => ?_⟩
  have g : (Pack.enc Pack.phase ∘ u) =ᶠ[𝓝 q] entryZ u := by
    filter_upwards [north_open.mem_nhds hq] with r hr
    change 0 < ESU.z r at hr
    simp only [entryZ, Function.comp_apply, doublePhase, Reflection.doubled, ite_eq_left (le_of_lt hr)]
  change Pack.re _ (toFn a q) = _
  rw [he.toFn_at (((hu.postcomp (Pack.contDiff_enc Pack.phase)).continuous.continuousAt).congr g),
      ← g.eq_of_nhds]
  exact Pack.re_enc _ _

lemma rep_const {x : CField I} {f} (hf : CRep x f) (M : Matrix J I ℂ) :
    CRep (MatOp.mmul (fun _ => M) x) (fun p => M *ᵥ f p) := by
  rw [← matrixOp_const]
  exact hf.mat (fun _ => rfl) (memLp_const _)

variable [StationAPI] [ExtOpAPI]

lemma phase_high_cf {u} (hu : Cm ESU ∞ u) (hp : Per u) :
    phaseHigh (Pack.cf Pack.phase u) = Pack.cf (Pack.two Pack.lor) (high u) := by
  have hd := first_highDiff
  have hc : Station 0 (fun [Period] => phaseC) := StationAPI.congr
    (station_matrixOp (f := fun _ => Pencil.rowC) (fun _ _ => cm_const)) (matrixOp_const _)
  have m : MMaps 1 (full (-1)) highDiffOp := by simpa using hd.station.maps (-1)
  rw [phaseHigh, MatOp.add_ap, m.mul_ap (st_maps hc) (Pack.fits_cf _ (memLp_cylVol hu.continuous)),
      phaseF, phaseC, ← matrixOp_const, ← matrixOp_const, Pencil.rowC, Pencil.rowF]
  have hfc : IsLinearMap ℝ Phase.c := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hff : IsLinearMap ℝ Phase.F := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [Pack.constOp_cf _ _ hfc (memLp_cylVol hu.continuous),
      Pack.constOp_cf _ _ hff (memLp_cylVol hu.continuous),
      hd.cf_smooth (hp.map Phase.c) hu.snd.snd.fst, ← map_add]
  rfl

abbrev Label := Fin 3 × Fin 3

def sensor : Matrix Label Ix.F ℂ := Matrix.of fun i j =>
  if j = .inl (i.1, Sum.inl i.2) then -1 else 0

def reading (f : Two LorAlg) := sensor *ᵥ Pack.enc (Pack.two Pack.lor) f

lemma phase_spark {a : CField Ix.Phase} (ha : Rapid a) {u}
    (hu : Cm ESU ∞ u) (he : CRep a (entryZ u)) {p} (hp : p ∈ ESU.phys) :
    toFn (electricRead (phaseHigh a)) p = reading (high u p) := by
  obtain ⟨v,hv,vp,rfl,h⟩ := smooth_phase ha hu he
  have hd := first_highDiff
  have hdv : Cm ESU ∞ (high v) :=
    (hd.smooth hv.snd.snd.fst).add hv.snd.snd.snd
  have vp' : Per (high v) :=
    fun q => congrArg₂ (· + ·) (hd.per (vp.map Phase.c) q) (congrArg Phase.F (vp q))
  rw [phase_high_cf hv vp]
  have w := rep_const (Pack.crep_cf (Pack.two Pack.lor) vp' (memLp_cylVol hdv.continuous)) sensor
  have g : v =ᶠ[𝓝 p] u := h.eventuallyEq_of_mem (north_open.mem_nhds hp)
  have j : high v p = high u p :=
    congrArg₂ (· + ·) (hd.congr (g.fun_comp Phase.c)) (congrArg Phase.F g.eq_of_nhds)
  rw [← j]
  exact w.toFn_at (sensor.mulVecLin.continuous_of_finiteDimensional.continuousAt.comp ((Pack.continuous_enc _).continuousAt.comp
    hdv.continuous.continuousAt))
end

/-! ## Detecting waves -/

abbrev bright : COp WaveIx WaveIx :=
  csp (fun _ _ n => electricFactor n)

omit [Period] in
lemma factor_upper (n : ℕ) (hn : 1 ≤ (n : ℝ)) :
    ‖(electricFactor n : ℂ)‖ ≤ electricScale * (n : ℝ)^2 := by
  rw [Complex.norm_real, electricFactor, Real.norm_of_nonneg
    (mul_nonneg electricScale_pos.le (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ electricScale_pos.le
  rw [Real.sqrt_le_iff]
  refine ⟨sq_nonneg _, (sub_le_self _ (by positivity)).trans ?_⟩
  rw [← pow_mul]
  exact pow_le_pow_right₀ hn (by decide)

omit [Period] in
lemma factor_ne (n : ℕ) (hn : 1 < n) : electricFactor n ≠ 0 := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  refine (mul_pos electricScale_pos (Real.sqrt_pos.mpr (sub_pos.mpr ?_))).ne'
  exact lt_self_pow₀ h (by decide)

section
variable [JointAPI] {x : Wave}

omit [Period] in
lemma bright_injective (ht : IsTT x) (hz : bright x = 0) : x = 0 := by
  let f : Sense → ℤ → ℕ → ℕ → ℂ := fun _ _ m k =>
    if m + 4 = k ∨ k + 4 = m then (electricFactor (waveFreq m k) : ℂ)⁻¹ else 0
  have e : cjoint f ⊚ bright = projectTT := by
    rw [bright, projectTT_eq, csp_eq, cjoint_mul]
    apply cjoint_congr
    intro _ _ m k hk
    dsimp only [f]
    split
    · exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (factor_ne _ (by unfold waveFreq; omega)))
    · exact zero_mul _
  rw [← ht.fixed, ← e, (rowFin_cjoint f).mul_ap, hz, map_zero]

lemma Rapid.bright (hx : Rapid x) : Rapid (bright x) := by
  intro s
  have c := electricScale_pos
  have h : MBd (full (s+2)) (full s) Jac.bright (electricScale * 9) := by
    rw [Jac.bright, csp_eq]
    apply mbd_cjoint _ (by positivity)
    intro q p k ht _ hd hk
    rw [full_apply, full_apply, lam_congr ht hd]
    let n := waveFreq (S3.deg p.1.2) k
    have hn : (1:ℝ) ≤ n := by exact_mod_cast one_le_waveFreq _ _
    have hk' : (n:ℝ) ≤ S3.deg p.1.2 + 3 := by exact_mod_cast (degreeOK_waveFreq hk).2.1
    have hl := lam_pos p.1
    have hn' : (n:ℝ) ≤ 3 * lam p.1 := by
      have i := slam_le_lam p.1
      have j := one_le_lam p.1
      unfold slam at i
      linarith only [hk', i, j]
    rw [Real.rpow_add hl, Real.rpow_two]
    calc
      _ ≤ lam p.1 ^ s * (electricScale * (n:ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (factor_upper n hn) (by positivity)
      _ ≤ lam p.1 ^ s * (electricScale * (3 * lam p.1)^2) := by gcongr
      _ = _ := by ring
  exact h.maps.ap (hx _)

lemma cone_sense (hx : InCone 0.001 x) (q : CIdx × WaveIx)
    (hs : q.2.1.val * tau q.1.1 ≤ 0) : x q = 0 := by
  let b : Sense → ℤ → ℕ → ℂ := fun s k _ => if 0 < s.val * tau k then 1 else 0
  let T := cjoint fun s k m _ => b s k m
  have e : T ⊚ coneCut 0.001 = coneCut 0.001 := by
    unfold T
    joint_norm
    apply cjoint_congr
    intro s k m n _
    split
    · rename_i h
      have st : 0 < s.val * tau k := by linarith only [(abs_le.mp h).1, waveFreq_pos m n]
      rw [show b s k m = 1 from ite_eq_left st, one_mul]
    · exact mul_zero _
  have w : T x = x := by
    rw [← hx.fixed, ← (show T.RowFin from rowFin_cjoint _).mul_ap, e]
  rw [← w, show T = _ from cjoint_right b, MatOp.diag_ap,
      show b q.2.1 q.1.1 (S3.deg q.1.2) = 0 from ite_eq_right (not_lt_of_ge hs), zero_mul]

omit [JointAPI] [Period] in
lemma listen (x : Wave) (k) (l : Label) :
    sumSigns x (k,l) = ∑ s : Sense, x (k, s, l) := by
  simp [sumSigns, MatOp.mmul_ap, Fintype.sum_prod_type]

lemma listen_unique (hx : InCone 0.001 x) (hz : sumSigns x = 0) : x = 0 := by
  funext ⟨k,s,l⟩
  by_cases h : s.val * tau k.1 ≤ 0
  · exact cone_sense hx _ h
  have h' := congrFun hz (k,l)
  rw [listen, Fintype.sum_eq_single s] at h'
  · exact h'
  · intro s' ne
    have e : s' = -s := by cases s <;> cases s' <;> first | rfl | contradiction
    apply cone_sense hx
    change s'.val * tau k.1 ≤ 0
    rw [e, Sense.val_neg, neg_mul]
    exact neg_nonpos_of_nonneg (le_of_not_ge h)
end

def whisper : Matrix Label WaveIx ℂ := .of fun i j => if i = j.2 then 1 else 0

def echoWall (q : S3) : Matrix Label Label ℂ :=
  .of fun i j => Reflection.rotT q i.1 j.1 * Reflection.rotT q i.2 j.2

omit [Period] in
lemma whisper_wall (q) : whisper * viaWave q = echoWall q * whisper := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, whisper, viaWave, echoWall]

omit [Fintype I] in
lemma Rapid.fits {x : CField I} (h : Rapid x) : Fits 1 x := by simpa using h 0

variable [BaseAPI]

def hearing (x : Wave) (p : ESU) := whisper *ᵥ toFn x p

lemma hear_rep {x : Wave} (h : Fits 1 x) :
    CRep (sumSigns x) (hearing x) :=
  rep_const (CRep.to_fn h) whisper

lemma clear {x : Wave} (h : Rapid x) : Continuous (hearing x) :=
  whisper.mulVecLin.continuous_of_finiteDimensional.comp (cm_toFn_infty h).continuous

lemma hear_zero [MirrorOK] {x : Wave} (h : Rapid x) (hm : reflectWave .wall x = x)
    (hz : Set.EqOn (hearing x) 0 ESU.phys) : sumSigns x = 0 := by
  have s := rep_const (MirrorOK.wave.rep .wall (CRep.to_fn h.fits)) whisper
  simp only [hm, mulVec_mulVec, whisper_wall] at s
  simp only [← mulVec_mulVec] at s
  change CRep (sumSigns x) (fun p => echoWall p.2 *ᵥ hearing x (ESU.mirror p)) at s
  have t := hear_rep h.fits
  have e : hearing x = 0 := by
    funext p
    rcases le_or_gt 0 (ESU.z p) with hp|hp
    · have a := hz.closure (clear h) continuous_const
      rw [SlabLaw.closure_phys] at a
      exact a hp
    rw [← t.toFn_eq (clear h)]
    have g : (fun p => echoWall p.2 *ᵥ hearing x (ESU.mirror p)) =ᶠ[𝓝 p] 0 := by
      filter_upwards [SlabLaw.continuous_z.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      rw [hz (show 0 < ESU.z (ESU.mirror q) by rw [ESU.z_mirror]; exact neg_pos.mpr hq)]
      exact mulVec_zero _
    exact (s.toFn_at (continuousAt_const.congr g.symm)).trans g.eq_of_nhds
  rw [← t.coeff_eq, e, map_zero]

/-- Class of amplitudes we distinguish by electric readout. -/
structure Audible (x : Wave) : Prop where
  rapid : Rapid x
  cone : InCone 0.001 x
  tt : IsTT x
  mirror : reflectWave .wall x = x

omit [BaseAPI] in
lemma Audible.sub {x y : Wave} (hx : Audible x) (hy : Audible y) : Audible (x-y) where
  rapid s := (hx.rapid s).sub (hy.rapid s)
  cone := hx.cone.sub hy.cone
  tt := hx.tt.sub hy.tt
  mirror := by rw [map_sub, hx.mirror, hy.mirror]

section
variable [JointAPI]

lemma electric_rep {x : Wave} (h : Rapid x) :
    CRep (electricSum x) (hearing (bright x)) := by
  have r : sumSigns.RowFin := .mmul _
  rw [electricSum, r.mul_ap]
  exact hear_rep h.bright.fits

def flash (x : Wave) := toFn (electricSum x)

lemma electric_flash {x : Wave} (h : Rapid x) :
    flash x = hearing (bright x) :=
  (electric_rep h).toFn_eq (clear h.bright)

variable [MirrorOK]

lemma Audible.null {x : Wave} (h : Audible x) (hz : Set.EqOn (flash x) 0 ESU.phys) : x = 0 := by
  have r : bright.RowFin := by rw [bright,csp_eq]; exact rowFin_cjoint _
  rw [electric_flash h.rapid] at hz
  have m : reflectWave .wall (bright x) = bright x := by
    have e : reflectWave .wall ⊚ bright = bright ⊚ reflectWave .wall :=
      reflectWave_mul_csp ..
    rw [← (rowFin_reflectWave _).mul_ap, e, r.mul_ap, h.mirror]
  exact bright_injective h.tt (listen_unique (h.cone.map_csp _) (hear_zero h.rapid.bright m hz))

lemma Audible.distinguish {x y : Wave} (hx : Audible x) (hy : Audible y)
    (he : Set.EqOn (flash x) (flash y) ESU.phys) : x = y := by
  apply sub_eq_zero.mp
  apply (hx.sub hy).null
  have t := (electric_rep hx.rapid).sub (electric_rep hy.rapid)
  rw [flash, map_sub, t.toFn_eq ((clear hx.rapid.bright).sub (clear hy.rapid.bright)),
      ← electric_flash hx.rapid, ← electric_flash hy.rapid]
  exact fun _ hp => sub_eq_zero.mpr (he hp)
end

/-! ## Resonance test -/

section
variable [RawKit] [RawBasic] [RawStation] [Vac] [VacBasic] [VacStation]
  [StationAPI] [JointAPI] [ExtOpAPI] [MirrorOK] [Resonance]

lemma spark {v : StateField} (hv : ∀ s, Fits (temp s) v)
    (he : reflectState .wall v = v) (hk : opEmpty v = 0)
    {u} (hu : Cm ESU ∞ u) (hr : CRep (projectPhase v) (entryZ u))
    {x} (hx : Audible x) (hf : ∀ p ∈ ESU.phys, flash x p = reading (high u p)) :
    freeV† v = x ∧ freeU x = v := by
  have tv : Fits 1 v := by simpa using hv 0
  have e := free_test_inv tv hk
  have ha : Audible (freeV† v) :=
    ⟨free_test_rapid hv, free_test_cone v, free_test_tt v, free_test_mirror tv he⟩
  have b : Rapid (projectPhase v) := by
    rw [← e]
    exact (ha.rapid.map VacStation.u).map RawStation.phase
  have s : freeV† v = x := by
    apply ha.distinguish hx
    intro p hp
    rw [hf p hp, flash, ← Resonance.electric ha.rapid ha.tt (free_test_D tv hk), e]
    exact phase_spark b hu hr hp
  exact ⟨s,s ▸ e⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
