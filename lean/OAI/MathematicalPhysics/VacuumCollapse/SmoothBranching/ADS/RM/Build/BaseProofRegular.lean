module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build.BaseProofFrame

/-!
# Regularity and assembly of BaseAPI

A tree of bounded commutators gives Sobolev energy bounds. For smooth
multipliers the commutators are the classical derivatives. For time
commutators we give a more general result under almost-everywhere (in space)
differentiability (in time), e.g. useful with piecewise smooth multipliers.

Then we finish synthesis: from spectral Sobolev to classical regularity
by uniform convergence. Scaled estimates for derivatives follow from
interpolation and scaled estimates of Embedding.

Finally: polynomial restrictions and finite frequency support, and assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build

set_option autoImplicit false

public section
noncomputable section
open scoped Extensions.Matrix

section
open Micro MeasureTheory Filter
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {X K L I J : Type} {n : ℕ} {A s : ℝ}

attribute [local instance] energyLemmas' periodic scalar cFrame sFrame sliceFrameTheory

/-! ## Bounded iterated commutators -/

def Tree (D : K → MatOp I I) (E : K → MatOp J J)
    (n : ℕ) (A : ℝ) (S : MatOp I J) : Prop :=
  ∃ T : List K → MatOp I J, T [] = S ∧
    (∀ i l, l.length < n → E i ⊚ T l - T l ⊚ D i = T (i :: l)) ∧
    (∀ l : List K, l.length ≤ n → MBd 1 1 (T l) A)

namespace Tree

variable {D : K → MatOp I I} {E : K → MatOp J J} {S : MatOp I J}

theorem bd [Fintype K] (h : Tree D E n A S)
    {w : SobWt I} {z : SobWt J}
    (hd : ∀ s, Energy (w (s+1)) (w s) D) (he : ∀ s, Energy (z (s+1)) (z s) E)
    (hdd : ∀ i, (D i)† = -D i) (hee : ∀ i, (E i)† = -E i)
    (hs : |s| ≤ n) {C} (hc : 1 + 2 * √(Fintype.card K) ≤ C) :
    MBd (w s) (z s) S (C^n * A) := by
  obtain ⟨T,rfl,ht,hb⟩ := h
  apply (mbd_energy_iter hd he hdd hee hs T ht hb).mono
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc n)
    (hb [] (by simp)).nonneg

theorem reindex (h : Tree D E n A S) (f : L → K) :
    Tree (fun i => D (f i)) (fun i => E (f i)) n A S := by
  obtain ⟨T,rfl,ht,hb⟩ := h
  exact ⟨fun l => T (l.map f), rfl,
    fun i l hl => ht _ _ (by simpa), fun l hl => hb _ (by simpa)⟩

private theorem five [Fintype K] (h : Fintype.card K ≤ 4) :
    1 + 2 * √(Fintype.card K) ≤ 5 := by
  have hle : √(Fintype.card K) ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num; exact_mod_cast h
  linarith

section
variable {S : SOp I J}

theorem sliced_tree (h : Tree sframeOp sframeOp n A S) (t) :
    Tree (sliceFrame t) (sliceFrame t) n A S := by
  obtain ⟨T,rfl,ht,hb⟩ := h
  let f : Fin 4 → Fin 3 := Fin.cases 0 id
  refine ⟨fun l => if 0 ∈ l then 0 else T (l.map f), by simp, ?_, ?_⟩
  · intro i l hl
    cases i using Fin.cases with
    | zero =>
      rw [sliceFrame_zero, sliceFrame_zero, MatOp.smul_mul, MatOp.mul_smul]
      simp
    | succ i =>
      have he : f i.succ = i := Fin.cases_succ ..
      simp only [List.mem_cons, Ne.symm (Fin.succ_ne_zero i), false_or,
        sliceFrame_succ, List.map_cons, he]
      split
      · simp
      · exact ht _ _ (by simpa)
  · intro l hl
    dsimp only; split
    · exact MBd.zero.mono (hb [] (by simp)).nonneg
    · exact hb _ (by simpa)

variable [PeterAPI]

theorem sliced_bd (h : Tree sframeOp sframeOp n A S) (t) (hs : |s| ≤ n) :
    MBd (slice t s) (slice t s) S (5^n * A) :=
  (h.sliced_tree t).bd (energy_slice t) (energy_slice t)
    (dag_sliceFrame t) (dag_sliceFrame t) hs (five (by decide))

theorem spatial_bd (h : Tree sframeOp sframeOp n A S) (hs : |s| ≤ n) :
    MBd (spat s) (spat s) S (5^n * A) := by simpa [slice_zero] using h.sliced_bd 0 hs

end

section
variable [PeterAPI] [Period] {S : COp I J}

theorem full_bd (h : Tree frameOp frameOp n A S) (hs : |s| ≤ n) :
    MBd (full s) (full s) S (5^n * A) :=
  h.bd energy_full energy_full dag_frameOp dag_frameOp hs (five (by decide))

theorem space_bd (h : Tree frameOp frameOp n A S) (hs : |s| ≤ n) :
    MBd (cspat s) (cspat s) S (5^n * A) :=
  (h.reindex Fin.succ).bd energy_cspat energy_cspat (dag_frameOp <| ·.succ)
    (dag_frameOp <| ·.succ) hs (five (by decide))

theorem temp_of_one (h : Tree (fun _ : Unit => frameOp 0) (fun _ => frameOp 0) n A S)
    (hs : |s| ≤ n) {C} (hc : 3 ≤ C) :
    MBd (temp s) (temp s) S (C^n * A) :=
  h.bd energy_temp energy_temp (fun _ => dag_frameOp 0)
    (fun _ => dag_frameOp 0) hs (le_trans (by norm_num) hc)

theorem temp_bd (h : Tree frameOp frameOp n A S) (hs : |s| ≤ n) :
    MBd (temp s) (temp s) S (5^n * A) :=
  (h.reindex _).temp_of_one hs (by norm_num)

end
end Tree

/-! ## Physical calculation on one wave -/

variable [Fintype I] [Fintype J]

private def mulVecL : Matrix J I ℂ →L[ℝ] Arr I →L[ℝ] Arr J :=
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.mulVecBilin ℝ ℝ).toContinuousLinearMap

private def scalarL : ℂ →L[ℝ] Matrix I I ℂ :=
  (scalarMat.restrictScalars ℝ).toContinuousLinearMap

omit [Fintype J] in
theorem comm_mop [MeasurableSpace X] (w : Modes X K) [w.Basis]
    (D : MatOp (K × I) (K × I)) (E : MatOp (K × J) (K × J))
    (hD : D.ColFin) (g : K × I → X → Arr I)
    (hg : ∀ p, MemLp (g p) 2 w.μ)
    (hd : ∀ p, D (w.cf (w.wave p)) = w.cf (g p)) {F G : X → Matrix J I ℂ}
    (he : ∀ p, E (w.cf (fun x => F x *ᵥ w.wave p x)) =
      w.cf (fun x => G x *ᵥ w.wave p x + F x *ᵥ g p x)) :
    E ⊚ w.mop F - w.mop F ⊚ D = w.mop G := by
  apply MatOp.ext; intro q p
  simp only [w.cf_wave, MatOp.ap_unit] at hd
  rw [MatOp.sub_get, MatOp.mul_get, MatOp.mul_get, w.mop_col_wave, he, hd,
    w.mop_fin F (hg p) (by rw [← hd]; exact hD p), sub_eq_iff_eq_add,
    ← MatOp.col_apply, w.mop_col_wave, ← Pi.add_apply, ← map_add]
  rfl

section
variable {m p : ℕ} {M : Mfd m} {fr : M → Mat m p}

theorem cm_mulVec {r} {F : M → Matrix J I ℂ} {v : M → Arr I}
    (hf : Cm M r F) (hv : Cm M r v) : Cm M r (fun x => F x *ᵥ v x) :=
  (hf.postcomp (mulVecL (I := I) (J := J)).contDiff).clm_apply hv

theorem der_mulVec {F : M → Matrix J I ℂ} {v : M → Arr I}
    (hf : Cm M 1 F) (hv : Cm M 1 v) (i) :
    frD M fr i (fun x => F x *ᵥ v x) =
      fun x => frD M fr i F x *ᵥ v x + F x *ᵥ frD M fr i v x :=
  funext fun x => frD_bilin (fr := fr) (hf x) (hv x) mulVecL i

theorem cm_scalar {r} {f : M → ℂ} (hf : Cm M r f) :
    Cm M r (fun x => scalarMat (I := I) (f x)) :=
  hf.postcomp (scalarL (I := I)).contDiff

theorem der_scalar {f : M → ℂ} (hf : Cm M 1 f) (i) :
    frD M fr i (fun x => scalarMat (I := I) (f x)) =
      fun x => scalarMat (frD M fr i f x) :=
  funext fun x => frD_clm fr (hf x) (scalarL (I := I)) i

end

section
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cBound [Period] {f : ESU → E} (hp : Per f) (hf : Cm ESU n f) :
    ∃ A, ∀ l : List (Fin 4), l.length ≤ n → ∀ x, ‖Ederivs l f x‖ ≤ A := by
  have hk : IsCompact (Icc 0 Period.len ×ˢ (univ : Set S3)) :=
    isCompact_Icc.prod isCompact_univ
  refine ⟨?_, fun l hl x => ?_⟩
  swap
  rw [← (hp.ederivs l (hf.of_le (by exact_mod_cast hl))).wrap x]
  exact frNorm_le_iff.mp (ESU.isDFrame.frNorm_le_frSup hk (fun y _ => hf y)
    (show cylWrap x ∈ _ from ⟨Ioc_subset_Icc_self (time_wrap x.1), trivial⟩)) l hl

theorem sBound {f : S3 → E} (hf : Cm S3 n f) :
    ∃ A, ∀ l : List (Fin 3), l.length ≤ n → ∀ x, ‖Qderivs l f x‖ ≤ A :=
  ⟨_, fun l hl x => frNorm_le_iff.mp (S3.isDFrame.frNorm_le_frSup isCompact_univ
    (fun y _ => hf y) (mem_univ x)) l hl⟩

omit [Fintype I] [Fintype J] in
theorem tree_der {m p : ℕ} {M : Mfd m} {fr : M → Mat m p} {co : M → Mat p m}
    (H : IsDFrame M fr co) {f : M → E} (hf : Cm M n f)
    (op : (M → E) → MatOp I J) {D : Fin p → MatOp I I} {C : Fin p → MatOp J J}
    (hc : ∀ (l : List (Fin p)), l.length < n → Cm M 1 (frDs M fr l f) → ∀ i,
      C i ⊚ op (frDs M fr l f) - op (frDs M fr l f) ⊚ D i =
        op (frD M fr i (frDs M fr l f)))
    (hb : ∀ (l : List (Fin p)), l.length ≤ n → Continuous (frDs M fr l f) →
      MBd 1 1 (op (frDs M fr l f)) A) :
    Tree D C n A (op f) := by
  refine ⟨fun l => op (frDs M fr l f), by simp only [frDs_nil], ?_, ?_⟩
  · intro i l hl
    simpa only [frDs_cons] using hc l hl
      (hf.frDs H l (by exact_mod_cast (by omega : 1 + l.length ≤ n))) i
  · intro l hl
    exact hb l hl (hf.frDs H l (r := 0) (by rw [zero_add]; exact_mod_cast hl)).continuous

end

omit [Fintype I] in
theorem wave_periodic [Period] (p : CIdx × I) : Per (cylWaves.wave p) :=
  fun x => congrArg (· • unit p.2) (cmode_per p.1 x)

/-! ## Regular multipliers -/

section
variable [PeterAPI]

section
variable [Period] {F : ESU → Matrix J I ℂ} {f : ESU → ℂ}

theorem cM (hp : Per F) (hf : Cm ESU 1 F) (i) :
    frameOp i ⊚ matrixOp F - matrixOp F ⊚ frameOp i = matrixOp (Ederiv i F) := by
  have hw (p : CIdx × I) := cm_wave cylWaves cmode_one p
  apply comm_mop cylWaves _ _ (colFin_frameOp i) (fun p => Ederiv i (cylWaves.wave p))
    (fun p => cyl_lp (cont_der ESU.isDFrame (hw p) i))
    (fun p => (cDer (wave_periodic p) (hw p) i).symm)
  intro p
  refine (cDer (hp.map₂ (wave_periodic p) _) (cm_mulVec hf (hw p)) i).symm.trans ?_
  exact congrArg coeff (der_mulVec hf (hw p) i)

theorem cS (hp : Per f) (hf : Cm ESU 1 f) (i) :
    frameOp (I := I) i ⊚ scalarOp f - scalarOp f ⊚ frameOp i = scalarOp (Ederiv i f) :=
  (cM (hp.map scalarMat) (cm_scalar hf) i).trans (congrArg matrixOp (der_scalar hf i))

theorem cMT (hp : Per F) (hf : Cm ESU n F)
    (hb : ∀ l : List (Fin 4), l.length ≤ n → ∀ x, ‖Ederivs l F x‖ ≤ A) :
    Tree frameOp frameOp n (dimCost I J * A) (matrixOp F) :=
  tree_der ESU.isDFrame hf matrixOp
    (fun l hl => cM (hp.ederivs l (hf.of_le (by exact_mod_cast hl.le))))
    (fun l hl hc => cylWaves.mop_bd hc.aestronglyMeasurable (.of_forall (hb l hl)))

theorem cST (hp : Per f) (hf : Cm ESU n f)
    (hb : ∀ l : List (Fin 4), l.length ≤ n → ∀ x, ‖Ederivs l f x‖ ≤ A) :
    Tree frameOp frameOp n A (scalarOp (I := I) f) :=
  tree_der ESU.isDFrame hf scalarOp
    (fun l hl => cS (hp.ederivs l (hf.of_le (by exact_mod_cast hl.le))))
    (fun l hl hc => cylWaves.sop_bd hc.aestronglyMeasurable (.of_forall (hb l hl)))

end

theorem cRegular : Base.CRegular where
  comm_frameOp_matrixOp := cM
  comm_frameOp_scalarOp := cS
  mbd_matrixOp_full hp _ hc _ hb _ hs := (cMT hp hc hb).full_bd hs
  mbd_scalarOp_full hp _ hc _ hb _ hs := (cST hp hc hb).full_bd hs
  mmaps_matrixOp_full hp _ hc _ hs := by
    obtain ⟨_,hb⟩ := cBound hp hc
    exact ((cMT hp hc hb).full_bd hs).maps
  mmaps_scalarOp_full hp _ hc _ hs := by
    obtain ⟨_,hb⟩ := cBound hp hc
    exact ((cST hp hc hb).full_bd hs).maps

section
variable {F : S3 → Matrix J I ℂ} {f : S3 → ℂ}

theorem sM (hf : Cm S3 1 F) (i) :
    sframeOp i ⊚ smatrixOp F - smatrixOp F ⊚ sframeOp i = smatrixOp (Qderiv i F) := by
  have hw (p : S3.Freq × I) := cm_wave spaceWaves psi_one p
  apply comm_mop spaceWaves _ _ (colFin_sframeOp i) (fun p => Qderiv i (spaceWaves.wave p))
    (fun p => space_lp (cont_der S3.isDFrame (hw p) i))
    (fun p => (sDer (hw p) i).symm)
  intro p
  refine (sDer (cm_mulVec hf (hw p)) i).symm.trans ?_
  exact congrArg scoeff (der_mulVec hf (hw p) i)

theorem sS (hf : Cm S3 1 f) (i) :
    sframeOp (I := I) i ⊚ sscalarOp f - sscalarOp f ⊚ sframeOp i = sscalarOp (Qderiv i f) :=
  (sM (cm_scalar hf) i).trans (congrArg smatrixOp (der_scalar hf i))

theorem sMT (hf : Cm S3 n F)
    (hb : ∀ l : List (Fin 3), l.length ≤ n → ∀ x, ‖Qderivs l F x‖ ≤ A) :
    Tree sframeOp sframeOp n (dimCost I J * A) (smatrixOp F) :=
  tree_der S3.isDFrame hf smatrixOp
    (fun _ _ => sM)
    (fun l hl hc => spaceWaves.mop_bd hc.aestronglyMeasurable (.of_forall (hb l hl)))

theorem sST (hf : Cm S3 n f)
    (hb : ∀ l : List (Fin 3), l.length ≤ n → ∀ x, ‖Qderivs l f x‖ ≤ A) :
    Tree sframeOp sframeOp n A (sscalarOp (I := I) f) :=
  tree_der S3.isDFrame hf sscalarOp
    (fun _ _ => sS)
    (fun l hl hc => spaceWaves.sop_bd hc.aestronglyMeasurable (.of_forall (hb l hl)))

end

theorem sRegular : Base.SRegular where
  comm_sframeOp_smatrixOp := sM
  comm_sframeOp_sscalarOp := sS
  mbd_smatrixOp_spat hc _ hb _ hs := (sMT hc hb).spatial_bd hs
  mbd_sscalarOp_spat hc _ hb _ hs := (sST hc hb).spatial_bd hs
  mmaps_smatrixOp_spat hc _ hs := by
    obtain ⟨_,hb⟩ := sBound hc
    exact ((sMT hc hb).spatial_bd hs).maps
  mmaps_sscalarOp_spat hc _ hs := by
    obtain ⟨_,hb⟩ := sBound hc
    exact ((sST hc hb).spatial_bd hs).maps

theorem sliceRegular : Base.SliceRegular where
  mbd_smatrixOp_slice hc _ hb t _ hs := (sMT hc hb).sliced_bd t hs
  mbd_sscalarOp_slice hc _ hb t _ hs := (sST hc hb).sliced_bd t hs
  mbd_matrixOp_cspat hp _ hc _ hb _ hs := (cMT hp hc hb).space_bd hs
  mbd_scalarOp_cspat hp _ hc _ hb _ hs := (cST hp hc hb).space_bd hs

end

/-! ## Temporal regularity -/

section
variable [Period]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def TDer (f g : ESU → E) : Prop :=
  ∀ᵐ q ∂area3, ∀ t, HasDerivAt (fun s => f (s,q)) (g (t,q)) t

theorem smoothJet {f : ESU → E} (hp : Per f) (hc : Cm ESU n f)
    (hb : ∀ j ≤ n, ∀ x, ‖Ederivs (List.replicate j 0) f x‖ ≤ A) :
    TempJet n (fun j => Ederivs (List.replicate j 0) f) A where
  per j hj := hp.ederivs _ (hc.of_le (by rw [List.length_replicate]; exact_mod_cast hj))
  meas j hj := (hc.frDs ESU.isDFrame _ (r := 0)
    (by rw [List.length_replicate, zero_add]; exact_mod_cast hj)).continuous.aestronglyMeasurable
  bound j hj := .of_forall (hb j hj)
  deriv j hj := .of_forall fun q t => by
    simp only [List.replicate_succ, Ederivs, frDs_cons]
    exact hasDerivAt_Ederiv (hc.frDs ESU.isDFrame _
      (by rw [List.length_replicate, add_comm]; exact_mod_cast hj) _)

theorem jet_int {F : ℕ → ESU → E} (h : TempJet n F A) {j} (hj : j ≤ n) :
    Integrable (F j) cylVol :=
  memLp_one_iff_integrable.mp (.of_bound (h.meas _ hj) A (h.bound _ hj))

private theorem tmul_int {F : ESU → Matrix J I ℂ} {g}
    (hf : Integrable F cylVol) (hg : Continuous g) :
    Integrable (fun x => F x *ᵥ g x) cylVol :=
  memLp_one_iff_integrable.mp (Modes.mulVec_mem
    (memLp_one_iff_integrable.mpr hf) (cyl_lp hg (p := ⊤)))

variable [PeterAPI]

theorem tCoeff {f g : ESU → Arr I} (hp : Per f)
    (hf : Integrable f cylVol) (hg : Integrable g cylVol) (hd : TDer f g) :
    frameOp 0 (coeff f) = coeff g := by
  apply fiber_ext; intro k
  rw [fiber_frameOp, sliceFrame_zero, MatOp.smul_ap, MatOp.one_ap,
    cf_fiber hf, cf_fiber hg, ← map_smul]
  apply spaceWaves.cf_congr
  change Integrable g (timeVol.prod area3) at hg
  filter_upwards [hd, hg.prod_left_ae] with q hq hi
  funext i
  exact (tcoeff_deriv (f := fun t => f (t,q) i)
    (fun t => congrFun (hp (t,q)) i) (fun t =>
      (ContinuousLinearMap.proj i : Arr I →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ (hq t))
    (hi.eval i) k).symm

theorem tM {F G : ESU → Matrix J I ℂ} (hp : Per F)
    (hf : Integrable F cylVol) (hg : Integrable G cylVol) (hd : TDer F G) :
    frameOp 0 ⊚ matrixOp F - matrixOp F ⊚ frameOp 0 = matrixOp G := by
  have hw (p : CIdx × I) := cm_wave cylWaves cmode_one p
  have hw' (p) := cont_der ESU.isDFrame (hw p) 0
  apply comm_mop cylWaves _ _ (colFin_frameOp 0) (fun p => Ederiv 0 (cylWaves.wave p))
    (fun p => cyl_lp (hw' p))
    (fun p => (cDer (wave_periodic p) (hw p) 0).symm)
  intro p
  exact tCoeff (hp.map₂ (wave_periodic p) _) (tmul_int hf (hw p).continuous)
    ((tmul_int hg (hw p).continuous).add (tmul_int hf (hw' p)))
    (hd.mono fun q hq t =>
      ((mulVecL (I := I) (J := J)).hasFDerivAt.comp_hasDerivAt t (hq t)).clm_apply
        (hasDerivAt_Ederiv (hw p (t,q))))

theorem tS {f g : ESU → ℂ} (hp : Per f)
    (hf : Integrable f cylVol) (hg : Integrable g cylVol) (hd : TDer f g) :
    frameOp (I := I) 0 ⊚ scalarOp f - scalarOp f ⊚ frameOp 0 = scalarOp g :=
  tM (hp.map scalarMat) (Modes.scalar_int hf) (Modes.scalar_int hg)
    (hd.mono fun _ h t => (scalarL (I := I)).hasFDerivAt.comp_hasDerivAt t (h t))

end

variable [PeterAPI]

theorem temporalRegular : Base.TemporalRegular where
  tempJet_cm hp _ hc := smoothJet hp hc
  comm_frameOp_zero_matrixOp := tM
  comm_frameOp_zero_scalarOp := tS
  frameOp_zero_coeff := tCoeff
  mbd_matrixOp_temp hp _ hc _ hb _ hs := (cMT hp hc hb).temp_bd hs
  mbd_scalarOp_temp hp _ hc _ hb _ hs := (cST hp hc hb).temp_bd hs
  mbd_matrix := by
    intro I J _ _ _ F n A h s hs
    refine Tree.temp_of_one ⟨fun l => matrixOp (F l.length), rfl, ?_, ?_⟩ hs le_rfl
    · exact fun _ _ hl => tM (h.per _ hl.le) (jet_int h hl.le) (jet_int h hl) (h.deriv _ hl)
    · exact fun _ hl => cylWaves.mop_bd (h.meas _ hl) (h.bound _ hl)
  mbd_scalar := by
    intro I _ _ f n A h s hs
    refine Tree.temp_of_one ⟨fun l => scalarOp (f l.length), rfl, ?_, ?_⟩ hs le_rfl
    · exact fun _ _ hl => tS (h.per _ hl.le) (jet_int h hl.le) (jet_int h hl) (h.deriv _ hl)
    · exact fun _ hl => cylWaves.sop_bd (h.meas _ hl) (h.bound _ hl)

end

section
open Micro MeasureTheory Set Filter
open scoped ContDiff

variable {I J K : Type}

/-! ## Converse regularity via finite projections -/

namespace PackN
variable {p : ℕ} {b : I → K} {W : SobWt I} {D : Fin p → MatOp I I}
    {s : Signed I} {P : List (Fin p) → MatOp I I} (h : PackN b W D s P)
include h

theorem shift {n : ℕ} {l : List (Fin p)} (hl : l.length ≤ n) {r u A}
    (hu : Ball (W (n + r)) u A) :
    Ball (W r) (P l u) A := by
  rw [add_comm] at hu
  simpa using (h.bdN l r).ap (hu.wmono (W.mono
    (add_le_add_right (by exact_mod_cast hl : (l.length : ℝ) ≤ n) _)))

theorem jet {m : ℕ} {M : Mfd m} {fr : M → Mat m p} {co : M → Mat p m}
    [Fintype J] (H : IsDFrame M fr co)
    (L : Arr I →ₗ[ℂ] M → Arr J) (r : ℝ)
    (hL : ∀ {A u}, Ball (W r) u A → ∀ x, ‖L u x‖ ≤ 16 * A)
    (hc : ∀ {v}, FinSupp v → Cm M ∞ (L v))
    (hd : ∀ {v}, FinSupp v → ∀ l, frDs M fr l (L v) = L (P l v))
    (n : ℕ) {u} (hu : Fits (W (n + r)) u) :
    Cm M n (L u) ∧ ∀ l : List (Fin p), l.length ≤ n →
      frDs M fr l (L u) = L (P l u) := by
  let f (t : Finset I) := projOp ↑t u
  have hf (t) : FinSupp (f t) := .proj_finset ..
  have ht (l : List (Fin p)) (hl : l.length ≤ n) :
      TendstoUniformly (fun t => frDs M fr l (L (f t))) (L (P l u)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hu.tendsto_proj (ε / 17) (by positivity)] with t ht x
    rw [dist_comm, hd (hf _), dist_eq_norm_sub, ← Pi.sub_apply, ← map_sub, ← map_sub]
    exact (hL (h.shift hl ht) x).trans_lt (by linarith)
  have res := H.cmAt_limit_jet (k := n) (f := fun t => L (f t))
    (w := fun l => L (P l u)) isOpen_univ
    (.of_forall fun t x _ => (hc (hf t)).of_le nat_le_infty x)
    (fun l hl => (ht l hl).tendstoUniformlyOn.tendstoLocallyUniformlyOn)
  simp only [h.nil, MatOp.one_ap, eqOn_univ] at res
  exact ⟨fun x => res.1 x trivial, res.2⟩

theorem scale {R A : ℝ} (hr : 1 ≤ R) (l : List (Fin p)) (n : ℕ)
    {u} (hu : Ball 1 u A)
    (hv : Ball (W (l.length + (n : ℝ))) u (R ^ (l.length+n) * A)) :
    Ball 1 (P l u) (R ^ l.length * A) ∧
      Ball (W n) (P l u) (R ^ n * (R ^ l.length * A)) := by
  constructor
  · have hm := Icc_subset_uIcc
      (show (l.length : ℝ) ∈ Icc 0 (l.length + (n : ℝ)) by constructor <;> simp)
    rw [← segment_eq_uIcc] at hm
    obtain ⟨a,b,ha,hb,hab,he⟩ := hm
    obtain rfl := eq_sub_of_add_eq hab
    have h₀ : Ball (W 0) u A := by simpa using hu
    have h₁ := h₀.interp hv ⟨hb, sub_nonneg.mp ha⟩
    have hr' : 0 ≤ R := zero_le_one.trans hr
    rw [mix W _ _ _ _ hab, he, Real.mul_rpow (by positivity) hu.nonneg,
      mul_left_comm, ← Real.rpow_add_of_nonneg hu.nonneg ha hb, hab, Real.rpow_one,
      ← Real.rpow_natCast_mul hr'] at h₁
    rw [smul_zero, zero_add, smul_eq_mul, mul_comm] at he
    rw [Nat.cast_add, he, Real.rpow_natCast] at h₁
    simpa using h.shift (l := l) le_rfl (r := 0) (by rwa [add_zero])
  · rw [pow_add, mul_comm _ (R ^ n), mul_assoc] at hv
    exact h.shift le_rfl hv

end PackN

theorem cm_fin {m} {M : Mfd m} [Fintype J]
    (L : Arr I →ₗ[ℂ] M → Arr J)
    (h : ∀ i, Cm M ∞ (L (unit i))) {v} (hv : FinSupp v) :
    Cm M ∞ (L v) :=
  FinSupp.induction (fun v => Cm M ∞ (L v))
    (by rw [map_zero]; exact cm_const) h
    (fun c _ hg => by rw [map_smul]; exact (show Cm M ∞ (fun _ => c) from cm_const).smul hg)
    (fun _ _ hf hg => by rw [map_add]; exact hf.add hg) hv

variable [PeterAPI] [Fintype I]

attribute [local instance] periodic cAnalysis sAnalysis

section
variable [Period] {u : CField I}

theorem cEval16 {A} (hu : Ball (full 3) u A) (x) : ‖toFn u x‖ ≤ 16 * A :=
  (cUnity.norm hu x).trans (mul_le_mul_of_nonneg_right (by norm_num) hu.nonneg)

theorem cFin (hu : FinSupp u) : Cm ESU ∞ (toFn u) := by
  apply cm_fin _ _ hu
  intro i; rw [toFn_unit]; exact cm_wave cylWaves cmode_smooth i

theorem cJet (n : ℕ) (hu : Fits (full (n+3)) u) :
    Cm ESU n (toFn u) ∧ ∀ l : List (Fin 4), l.length ≤ n →
      Ederivs l (toFn u) = toFn (framesOp l u) := by
  apply cyl.jet ESU.isDFrame toFn 3 cEval16 cFin _ n hu
  intro v hv l
  have hc := cFin hv
  have hd := cDers (toFn_per v) l (hc.of_le nat_le_infty)
  rw [coeff_toFn (hv.fits _)] at hd
  rw [← hd]
  exact (toFn_coeff ((toFn_per v).ederivs l (hc.of_le nat_le_infty))
    (hc.Ederivs l).continuous).symm

theorem cJet_top (l : List (Fin 4)) (hu : Fits (full (l.length+3)) u) :
    Ederivs l (toFn u) = toFn (framesOp l u) :=
  (cJet _ hu).2 l le_rfl

end

theorem cSynthesis : Base.CSynthesis where
  continuous_toFn := cUnity.continuous
  cm_toFn hu := (cJet _ hu).1
  Ederiv_toFn hu i := by
    simpa only [Ederivs, frDs_cons, frDs_nil, framesOp_cons, framesOp_nil, MatOp.mul_one]
      using cJet_top [i] (by norm_num; exact hu)
  Ederivs_toFn := cJet_top
  cm_toFn_infty hu := cm_infty.mpr (fun n => (cJet n (hu _)).1)
  cm_toFn_fin := cFin
  hasSum_toFn := cUnity.series_wave
  hasSum_toFn_apply := cUnity.series_fn
  norm_toFn_le hu := cEval16 hu.self
  norm_Ederivs_toFn_le l hu x := by
    rw [cJet_top l hu]
    exact cEval16 (cyl.shift le_rfl hu.self) x
  norm_toFn_scaled hp := cScaled hp
  norm_Ederivs_toFn_scaled hp l hu hv x := by
    rw [cJet_top l hv.fits, mul_assoc]
    have h := cyl.scale hp l 3 hu (by push_cast; exact hv)
    push_cast at h
    exact cScaled hp h.1 h.2 x

section
variable {u : SField I}

theorem sEval16 {A} (hu : Ball (spat 2) u A) (x) : ‖stoFn u x‖ ≤ 16 * A :=
  (sUnity.norm hu x).trans (mul_le_mul_of_nonneg_right (by norm_num) hu.nonneg)

theorem sFin (hu : FinSupp u) : Cm S3 ∞ (stoFn u) := by
  apply cm_fin _ _ hu
  intro i; rw [stoFn_unit]; exact cm_wave spaceWaves PeterAPI.psi_cm i

theorem sJet (n : ℕ) (hu : Fits (spat (n+2)) u) :
    Cm S3 n (stoFn u) ∧ ∀ l : List (Fin 3), l.length ≤ n →
      Qderivs l (stoFn u) = stoFn (sframesOp l u) := by
  apply spatial.jet S3.isDFrame stoFn 2 sEval16 sFin _ n hu
  intro v hv l
  have hc := sFin hv
  have hd := sDers l (hc.of_le nat_le_infty)
  rw [scoeff_stoFn (hv.fits _)] at hd
  rw [← hd]
  exact (stoFn_scoeff (hc.Qderivs l).continuous).symm

theorem sJet_top (l : List (Fin 3)) (hu : Fits (spat (l.length+2)) u) :
    Qderivs l (stoFn u) = stoFn (sframesOp l u) :=
  (sJet _ hu).2 l le_rfl

end

theorem sSynthesis : Base.SSynthesis where
  continuous_stoFn := sUnity.continuous
  cm_stoFn hu := (sJet _ hu).1
  Qderiv_stoFn hu i := by
    simpa only [Qderivs, frDs_cons, frDs_nil, sframesOp_cons, sframesOp_nil, MatOp.mul_one]
      using sJet_top [i] (by norm_num; exact hu)
  Qderivs_stoFn := sJet_top
  cm_stoFn_infty hu := cm_infty.mpr (fun n => (sJet n (hu _)).1)
  cm_stoFn_fin := sFin
  hasSum_stoFn := sUnity.series_wave
  hasSum_stoFn_apply := sUnity.series_fn
  norm_stoFn_le hu := sEval16 hu.self
  norm_Qderivs_stoFn_le l hu x := by
    rw [sJet_top l hu]
    exact sEval16 (spatial.shift le_rfl hu.self) x
  norm_stoFn_scaled hp := sScaled hp
  norm_Qderivs_stoFn_scaled hp l hu hv x := by
    rw [sJet_top l hv.fits, mul_assoc]
    have h := spatial.scale hp l 2 hu (by push_cast; exact hv)
    push_cast at h
    exact sScaled hp h.1 h.2 x

end

section
open Micro S3 PeterAPI MeasureTheory Set
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {I J : Type} {n m : ℕ} {f g : S3 → ℂ}

/-! ## Spherical polynomials

The explicit harmonics are polynomial restrictions; conversely, by the
coordinate band property every restriction has bounded harmonic degree.
-/

theorem poly_cm (hf : SPoly n f) : Cm S3 ∞ f := by
  induction hf with
  | const => exact cm_const
  | coord a =>
    exact sph.cm_incl.postcomp (p := fun v : V 4 => (v a : ℂ))
      (Complex.ofRealCLM.contDiff.comp (by fun_prop))
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | mono _ _ ih => exact ih

section
open Polynomial Spin

private theorem poly_q (i j) : SPoly 1 (fun x => qmat x.1 i j) := by
  simp only [qmat, psigma, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact ((SPoly.coord 3).mul_const _).sub
    ((SPoly.sum _ fun k _ => (SPoly.coord k.castSucc).mul_const _).smul _)

private theorem poly_prod {u v : S3 → Polynomial ℂ}
    (hu : ∀ k, SPoly n (fun x => (u x).coeff k))
    (hv : ∀ k, SPoly m (fun x => (v x).coeff k)) (k) :
    SPoly (n+m) (fun x => (u x * v x).coeff k) := by
  simp only [coeff_mul]; apply SPoly.sum
  exact fun i _ => (hu i.1).mul (hv i.2)

private theorem poly_pow (i) (n k : ℕ) :
    SPoly n (fun x =>
      ((C (qmat x.1 i 0) + C (qmat x.1 i 1) * X) ^ n).coeff k) := by
  induction n generalizing k with
  | zero => simpa only [pow_zero] using (SPoly.const _)
  | succ n ih =>
    simp only [pow_succ]
    refine poly_prod ih (fun j => ?_) k
    simp only [coeff_add, coeff_C, coeff_C_mul]
    apply SPoly.add _ ((poly_q _ _).mul_const _)
    split
    · exact poly_q ..
    · exact .zero

theorem poly_psi (l) : SPoly (deg l) (psi l) := by
  rcases l with ⟨n,i,j⟩
  exact (((poly_prod (poly_pow 0 (n-i.val)) (poly_pow 1 i.val) j.val).mono
    (show n-i.val+i.val ≤ n by omega)).smul _).smul _

end

variable [PeterAPI]

attribute [local instance] finiteness fiberAlgebra

/-- Cutoff on harmonic degree. -/
structure Low (n : ℕ) (f : S3 → ℂ) : Prop where
  cont : Continuous f
  off : ∀ l, n < deg l → spaceWaves.cf₀ f l = 0

theorem finite_deg_synthesis {u : Arr Freq} (s : Finset Freq) (hu : ∀ l ∉ s, u l = 0) (x) :
    spaceWaves.fn₀ u x = ∑ l ∈ s, psi l x * u l := by
  have hf : FinSupp u := s.finite_toSet.subset (fun i h => by by_contra hn; exact h (hu i hn))
  exact (sUnity.series (hf.fits _) x).unique
    (hasSum_sum_of_ne_finset_zero (fun i hi => by rw [hu i hi, mul_zero]))

theorem low_psi (l) : Low (deg l) (psi l) where
  cont := (psi_cm l).continuous
  off j h := by
    rw [show spaceWaves.cf₀ (psi l) = unit l from spaceWaves.cf₀_mode _]
    simp [ne_of_apply_ne _ h.ne']

theorem off_coord (a : Fin 4) {l j} (h₁ : deg l ≠ deg j + 1) (h₂ : deg j ≠ deg l + 1) :
    spaceWaves.cf₀ (fun x => (x.1 a : ℂ) * psi j x) l = 0 := by
  rw [scf_int, psi_coord_off a h₁ h₂]
  exact (poly_cm ((SPoly.coord a).mul (poly_psi j))).continuous

theorem poly_fn₀ {u : Arr Freq} (hu : ∀ l, n < deg l → u l = 0) :
    SPoly n (spaceWaves.fn₀ u) := by
  rw [funext (finite_deg_synthesis (u := u) (finite_deg_le n).toFinset (fun l h =>
    hu l (lt_of_not_ge (fun he => h ((finite_deg_le n).mem_toFinset.mpr he)))))]
  exact SPoly.sum _ fun l h =>
    ((poly_psi l).mul_const _).mono ((finite_deg_le n).mem_toFinset.mp h)

theorem s_inv₀ (hf : Continuous f) : spaceWaves.fn₀ (spaceWaves.cf₀ f) = f :=
  funext fun _ => spaceWaves.fn₀_cf₀_at (space_lp hf) hf.continuousAt

namespace Low

theorem expand (h : Low n f) (x) :
    f x = ∑ l ∈ (finite_deg_le n).toFinset, psi l x * spaceWaves.cf₀ f l :=
  (congrFun (s_inv₀ h.cont) x).symm.trans (finite_deg_synthesis _
    (fun l hn => h.off l (by simpa using hn)) x)

theorem poly (h : Low n f) : SPoly n f := by
  rw [← s_inv₀ h.cont]
  exact poly_fn₀ h.off

omit [PeterAPI] in
theorem mono (h : Low n f) (hle : n ≤ m) : Low m f :=
  ⟨h.cont, fun _ hl => h.off _ (hle.trans_lt hl)⟩

omit [PeterAPI] in
theorem scale (h : Low n f) (c : ℂ) : Low n (c • f) :=
  ⟨h.cont.const_smul _, fun l hl => by rw [map_smul, Pi.smul_apply, h.off l hl, smul_zero]⟩

omit [PeterAPI] in
theorem add (h : Low n f) (h' : Low n g) : Low n (f + g) :=
  ⟨h.cont.add h'.cont, fun l hl => by
    rw [map_add, Pi.add_apply, h.off l hl, h'.off l hl, add_zero]⟩

theorem coord (h : Low n f) (a : Fin 4) : Low (n+1) (fun x => x.1 a * f x) where
  cont := (poly_cm (SPoly.coord a)).continuous.mul h.cont
  off l hl := by
    have e : (fun x : S3 => (x.1 a : ℂ) * f x) =
        ∑ j ∈ (finite_deg_le n).toFinset, spaceWaves.cf₀ f j •
          (fun x : S3 => (x.1 a : ℂ) * psi j x) := by
      funext x
      rw [h.expand x, Finset.mul_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => by rw [← mul_assoc, mul_comm]; rfl
    rw [e, map_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero; intro j hj
    have : deg j ≤ n := (finite_deg_le n).mem_toFinset.mp hj
    rw [map_smul, Pi.smul_apply, off_coord a (by omega) (by omega), smul_zero]

theorem poly_mul (hf : SPoly n f) (hg : Low m g) : Low (m+n) (f * g) := by
  induction hf generalizing m g with
  | const c => exact (hg.scale c).mono (by omega)
  | coord a => exact hg.coord a
  | add _ _ hx hy =>
    change Low _ ((_ + _) * g)
    rw [add_mul]
    exact (hx hg).add (hy hg)
  | mul _ _ hx hy =>
    change Low _ (_ * _ * g)
    rw [mul_assoc]
    exact (hx (hy hg)).mono (by omega)
  | mono _ h ih => exact (ih hg).mono (by omega)

theorem one : Low 0 1 := by
  let l : Freq := ⟨0,0,0⟩
  let c : ℂ := Real.sqrt (1 / (2 * Real.pi^2))
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he : c⁻¹ • psi l = 1 := by
    funext x
    have : psi l x = c := by
      simp [psi, spin, Spin.sym, Spin.bin, l, c]
    simp [this, hc]
  rw [← he]
  exact (low_psi l).scale _

theorem of_poly (hf : SPoly n f) : Low n f := by simpa using poly_mul hf one

end Low

theorem poly_der (hf : SPoly n f) (i) : SPoly n (Qderiv i f) := by
  have hg := Low.of_poly hf
  refine Low.poly ⟨((poly_cm hf).Qderiv i).continuous, fun l hl => ?_⟩
  have he := spaceWaves.pair_cf₀ (psi_der_lp i l) (space_lp hg.cont)
  rw [s_ibp ((poly_cm hf).of_le (by simp)), neg_eq_zero]
  apply he.symm.trans
  rw [pair_def, show (fun j => conj (spaceWaves.cf₀ (Qderiv i (psi l)) j) *
      spaceWaves.cf₀ f j) = 0 from ?_, map_zero]
  funext j; rw [Pi.zero_apply, mul_eq_zero, map_eq_zero_iff _ (starRingEnd ℂ).injective]
  exact or_iff_not_imp_left.mpr fun h => hg.off j ((s_support _ _ _ h).symm ▸ hl)

theorem poly_band (hf : SPoly n f) {l j}
    (h : spaceWaves.cf₀ (fun x => f x * psi j x) l ≠ 0) :
    deg l ≤ deg j + n ∧ deg j ≤ deg l + n := by
  refine ⟨le_of_not_gt fun a => h ((Low.poly_mul hf (low_psi j)).off _ a),
    le_of_not_gt fun a => h ?_⟩
  have e := Low.poly_mul hf.conj (low_psi l)
  calc
    _ = conj (spaceWaves.cf₀ ((fun x => conj (f x)) * psi l) j) := by
      rw [Modes.cf₀_def, Modes.cf₀_def, ← Complex.star_def, ← hintegral_star]
      congr 1
      funext x
      simp [spaceWaves, mul_assoc, mul_comm, mul_left_comm]
    _ = 0 := by rw [e.off _ a, map_zero]

omit [PeterAPI] in
private theorem s_entry {p q : Freq × I} (h : (sscalarOp f).get q p ≠ 0) :
    spaceWaves.cf₀ (fun x => f x * psi p.1 x) q.1 ≠ 0 ∧ q.2 = p.2 := by
  rw [sscalarOp_eq, smatrixOp, Modes.mop_get] at h
  by_cases he : q.2 = p.2
  · simp only [scalarMat_apply, he, unit_self, mul_one] at h
    exact ⟨h,he⟩
  · simp [scalarMat_apply, he, show (fun _ : S3 => (0:ℂ)) = 0 from rfl] at h

theorem s_coord (a : Fin 4) {p q : Freq × I}
    (h : (sscalarOp (fun x => x.1 a)).get q p ≠ 0) :
    (deg q.1 = deg p.1 + 1 ∨ deg p.1 = deg q.1 + 1) ∧ q.2 = p.2 := by
  obtain ⟨h',he⟩ := s_entry h
  refine ⟨?_,he⟩
  by_contra! hn; exact h' (off_coord a hn.1 hn.2)

theorem s_band (hf : SPoly n f) {p q : Freq × I} (h : (sscalarOp f).get q p ≠ 0) :
    deg q.1 ≤ deg p.1 + n ∧ deg p.1 ≤ deg q.1 + n ∧ q.2 = p.2 :=
  and_assoc.mp ⟨poly_band hf (s_entry h).1,(s_entry h).2⟩

theorem s_col (hf : SPoly n f) : (sscalarOp (I := I) f).ColFin := fun p =>
  ((finite_deg_le (deg p.1 + n)).prod (finite_singleton _)).subset fun q h =>
    let he := s_band hf (p := p) (q := q) h
    ⟨he.1,he.2.2⟩

theorem s_row (hf : SPoly n f) : (sscalarOp (I := I) f).RowFin := by
  change (sscalarOp (I := I) f)†.ColFin
  rw [dag_sscalarOp]
  exact s_col hf.conj

theorem lift_matrix [Period] {F : S3 → Matrix J I ℂ}
    (hf : ∀ j i, Continuous (fun x => F x j i)) :
    matrixOp (fun x => F x.2) = fiberOp (fun _ => smatrixOp F) := by
  classical
  apply MatOp.ext; intro q p
  rw [matrixOp, Modes.mop_get, fiberOp_get, smatrixOp, Modes.mop_get]
  have h : Continuous (fun x => F x q.2 p.2 * psi p.1.2 x) :=
    (hf q.2 p.2).mul (psi_cm _).continuous
  rw [show (fun x => F x.2 q.2 p.2 * cylWaves.mode p.1 x) =
      (fun x => tmode p.1.1 x.1 * (F x.2 q.2 p.2 * psi p.1.2 x.2))
        from funext fun _ => mul_left_comm .., ccf_prod h, unit_apply,
    ite_mul, one_mul, zero_mul]
  rfl

theorem lift_scalar [Period] (hf : Continuous f) :
    scalarOp (I := I) (fun x => f x.2) = fiberOp (fun _ => sscalarOp f) :=
  lift_matrix (F := fun x => scalarMat (f x)) (fun _ _ => hf.mul continuous_const)

theorem polynomial : Base.Polynomial where
  cm := poly_cm
  spoly_psi := poly_psi
  diff := poly_der
  sscalarOp_coord := s_coord
  scalarOp_coord a p q h := by
    rw [lift_scalar (poly_cm (SPoly.coord a)).continuous, fiberOp_get] at h
    split at h
    · next e => exact ⟨e, s_coord a h⟩
    · exact (h rfl).elim
  sband := s_band
  srowFin := s_row
  scolFin := s_col
  band hf _ p q h := by
    rw [lift_scalar (poly_cm hf).continuous, fiberOp_get] at h
    split at h
    · next e => exact ⟨e, s_band hf h⟩
    · exact (h rfl).elim
  rowFin hf _ := by
    rw [lift_scalar (poly_cm hf).continuous, rowFin_fiberOp]
    exact fun _ => s_row hf
  colFin hf _ := by
    rw [lift_scalar (poly_cm hf).continuous, colFin_fiberOp]
    exact fun _ => s_col hf
  smatrixOp_band hf q p h := by
    rw [smatrixOp, Modes.mop_get] at h
    exact poly_band (hf _ _) h
  matrixOp_band hf q p h := by
    rw [lift_matrix (fun j i => (poly_cm (hf j i)).continuous), fiberOp_get,
      smatrixOp, Modes.mop_get] at h
    split at h
    · next e => exact ⟨e, poly_band (hf _ _) h⟩
    · exact (h rfl).elim
  spoly_iff n f := by
    simp only [scoeff, Modes.cf_def, continuous_pi_iff]
    constructor
    · intro h
      exact ⟨fun i => (poly_cm (h i)).continuous, fun p hp =>
        le_of_not_gt fun hl => hp ((Low.of_poly (h _)).off _ hl)⟩
    · rintro ⟨hc,h⟩ i
      exact Low.poly ⟨hc i, fun l hl => by by_contra he; exact hl.not_ge (h (l,i) he)⟩
  spoly_stoFn h i := by
    simp only [stoFn, Modes.fn_def]
    exact poly_fn₀ (fun l hl => by by_contra he; exact hl.not_ge (h (l,i) he))

/-! ## Assembly -/

attribute [local instance] periodic

theorem buildBase : BaseAPI where
  periodic := periodic
  cAnalysis := cAnalysis
  sAnalysis := sAnalysis
  energyLemmas := energyLemmas'
  cFrame := cFrame
  sFrame := sFrame
  sliceFrame := sliceFrameTheory
  finiteness := finiteness
  cDifferential := cDifferential
  cSynthesis := cSynthesis
  sDifferential := sDifferential
  sSynthesis := sSynthesis
  cMatrix := cMatrix
  cScalar := cScalar
  sMatrix := sMatrix
  sScalar := sScalar
  cRegular := cRegular
  sRegular := sRegular
  sliceRegular := sliceRegular
  temporalRegular := temporalRegular
  cSymmetry := cSymmetry
  sSymmetry := sSymmetry
  shiftTheory := shiftTheory
  absoluteApp := absoluteApp
  absoluteComp := absoluteComp
  signedTheory := signedTheory
  cBar := cBar
  sBar := sBar
  fiberSpace := fiberSpace
  fiberAlgebra := fiberAlgebra
  fiberStationary := fiberStationary
  fiberMultiplication := fiberMultiplication
  polynomial := polynomial

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Build.buildBase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build
