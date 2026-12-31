module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Core

/-!
# Flow on the sky

The null rays live naturally on (time and) `Phase`; `Sky` is a repacking
including time. Mirror some of the `Bichar` API, for convenience in the
port arguments (e.g. Hi–j).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Topology
open Bichar Distr
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped ContDiff

sb_fix_matrix

/-! ## Time and phase -/

@[simp]
lemma t_ofPhase (s : ℝ) (e : Phase) : (ofPhase s e).t = s := rfl

@[simp]
lemma phase_ofPhase (s : ℝ) (e : Phase) : (ofPhase s e).phase = e := by
  simp [ofPhase, phase]

@[simp]
lemma ofPhase_phase (z : Sky) : ofPhase z.t z.phase = z := by
  simp [ofPhase, phase, t]

@[simp]
lemma tx_phase (z : Sky) : tx z.t z.phase.1 = z.1 := by
  simp [phase, t]

lemma snd_phase (z : Sky) : z.phase.2 = z.2 := rfl

lemma ext_t {z z' : Sky} (ht : z.t = z'.t) (hp : z.phase = z'.phase) : z = z' := by
  rw [← ofPhase_phase z, ht, hp, ofPhase_phase]

section
variable (r : ℝ) (z : Sky)

@[simp]
lemma t_shift : (z.shift r).t = z.t + r := rfl

@[simp]
lemma phase_shift : (z.shift r).phase = z.phase := by
  simp [phase, shift, sp_add]

@[simp]
lemma t_dilate : (z.dilate r).t = z.t := rfl

@[simp]
lemma phase_dilate : (z.dilate r).phase = rescale r z.phase := rfl
end

/-- Linear identification of time and phase. -/
def phaseCLE : Sky ≃L[ℝ] ℝ × Phase :=
  ((txCLE 3).symm.prodCongr (.refl ..)).trans (.prodAssoc ..)

lemma phaseCLE_apply (z : Sky) : phaseCLE z = (z.t, z.phase) := rfl

lemma phaseCLE_symm (u : ℝ × Phase) : phaseCLE.symm u = ofPhase u.1 u.2 := rfl

variable {k : WithTop ℕ∞}

@[fun_prop] lemma cd_t : ContDiff ℝ k t := phaseCLE.contDiff.fst
@[fun_prop] lemma cd_phase : ContDiff ℝ k phase := phaseCLE.contDiff.snd
lemma cd_ofPhase : ContDiff ℝ k (fun u : ℝ × Phase => ofPhase u.1 u.2) :=
  phaseCLE.symm.contDiff

@[fun_prop] lemma continuous_t : Continuous t := cd_t (k := 0) |>.continuous
@[fun_prop] lemma continuous_phase : Continuous phase := cd_phase (k := 0) |>.continuous

/-! ## Rays -/

variable {g : Met} {z : Sky} {s r : ℝ}

/-- Time and ray existence. -/
abbrev LivesTo (g : Met) (z : Sky) (s : ℝ) : Prop :=
  Lives g z.t z.phase s

@[simp]
lemma t_atTime (g : Met) (z : Sky) (s : ℝ) : (z.atTime g s).t = s := rfl

@[simp]
lemma phase_atTime (g : Met) (z : Sky) (s : ℝ) :
    (z.atTime g s).phase = ray g z.t z.phase s :=
  phase_ofPhase ..

@[simp]
lemma atTime_self (g : Met) (z : Sky) : z.atTime g z.t = z := by simp [atTime]

lemma livesTo_self (h : Regular g z.1) (hn : z.2 ≠ 0) : z.LivesTo g z.t :=
  lives_refl ⟨by rwa [tx_phase], hn⟩

private lemma cd_pack :
    ContDiffAt ℝ k (fun q : Sky × ℝ => (q.1.t, q.1.phase, q.2)) (z,s) :=
  ((cd_t.comp contDiff_fst).prodMk ((cd_phase.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt

private lemma c_pack :
    Tendsto (fun q : Sky × ℝ => (q.1.t, q.1.phase, q.2)) (𝓝 (z,s)) (𝓝 (z.t, z.phase, s)) :=
  (cd_pack (k := 0)).continuousAt

namespace LivesTo
variable (h : z.LivesTo g s)
include h

lemma raw : Lives g z.t z.phase s := h

lemma start : Regular g z.1 ∧ z.2 ≠ 0 :=
  ⟨tx_phase z ▸ h.raw.start.1, h.raw.start.2⟩

lemma finish : Regular g (z.atTime g s).1 ∧ (z.atTime g s).2 ≠ 0 := h.raw.finish

lemma eventually : ∀ᶠ q : Sky × ℝ in 𝓝 (z,s), q.1.LivesTo g q.2 :=
  (c_pack (z := z) (s := s)).eventually h.raw.eventually

lemma sub (hr : r ∈ uIcc z.t s) : z.LivesTo g r := h.raw.sub hr

lemma rev : (z.atTime g s).LivesTo g z.t := by
  rw [LivesTo, phase_atTime]
  exact h.raw.rev

lemma trans (hr : (z.atTime g s).LivesTo g r) : z.LivesTo g r := by
  rw [LivesTo, phase_atTime] at hr
  exact h.raw.trans hr

lemma changeStart (hr : z.LivesTo g r) : (z.atTime g s).LivesTo g r := by
  rw [LivesTo, phase_atTime]
  exact h.raw.changeStart hr

lemma iff : (z.atTime g s).LivesTo g r ↔ z.LivesTo g r := ⟨h.trans, h.changeStart⟩

lemma comp (hr : z.LivesTo g r) : (z.atTime g s).atTime g r = z.atTime g r :=
  ext_t rfl (by simpa using h.raw.comp hr)

lemma back : (z.atTime g s).atTime g z.t = z := by
  rw [h.comp (h.sub left_mem_uIcc), atTime_self]

lemma deriv : HasDerivAt (z.atTime g) ((z.atTime g s).rayGen g) s := by
  rw [rayGen, t_atTime, phase_atTime]
  exact phaseCLE.symm.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id s).prodMk h.raw.deriv)

lemma cd (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hc : ∀ u ∈ uIcc z.t s, ContDiffAt ℝ (k + 1) g (z.atTime g u).1) :
    ContDiffAt ℝ k (fun q : Sky × ℝ => q.1.atTime g q.2) (z,s) :=
  cd_ofPhase.contDiffAt.comp _ <|
    contDiffAt_snd.prodMk <|
      (h.raw.cd hk hk' hc).comp (z,s) cd_pack

lemma cd1 : ContDiffAt ℝ 1 (fun q : Sky × ℝ => q.1.atTime g q.2) (z,s) :=
  h.cd le_rfl (by simp) (fun _ hu => (h.sub hu).finish.1.cd)

lemma continuousAt : ContinuousAt (fun q : Sky × ℝ => q.1.atTime g q.2) (z,s) :=
  h.cd1.continuousAt

end LivesTo

/-- The ray is through a region. -/
abbrev ThroughTo (g : Met) (U : Set (V 4)) (z : Sky) (s : ℝ) : Prop :=
  Through g U z.t z.phase s

variable {U W : Set (V 4)}

lemma throughTo_iff : z.ThroughTo g U s ↔
    z.LivesTo g s ∧ ∀ r ∈ uIcc z.t s, (z.atTime g r).1 ∈ U :=
  ⟨fun h => ⟨h.lives, h.mem⟩, fun ⟨l,m⟩ => ⟨l,m⟩⟩

lemma throughTo_self (h : Regular g z.1) (hn : z.2 ≠ 0) (hm : z.1 ∈ U) :
    z.ThroughTo g U z.t :=
  through_refl (livesTo_self h hn).raw.start (by rwa [tx_phase])

namespace ThroughTo
variable (h : z.ThroughTo g U s)
include h

lemma raw : Through g U z.t z.phase s := h

lemma livesTo : z.LivesTo g s := h.raw.lives

lemma start : z.1 ∈ U := tx_phase z ▸ h.raw.start

lemma finish : (z.atTime g s).1 ∈ U := h.raw.finish

lemma mono (hs : U ⊆ W) : z.ThroughTo g W s := h.raw.mono hs

lemma sub (hr : r ∈ uIcc z.t s) : z.ThroughTo g U r := h.raw.sub hr

lemma rev : (z.atTime g s).ThroughTo g U z.t := by
  rw [ThroughTo, phase_atTime]
  exact h.raw.rev

lemma trans (hr : (z.atTime g s).ThroughTo g U r) : z.ThroughTo g U r := by
  rw [ThroughTo, phase_atTime] at hr
  exact h.raw.trans hr

lemma changeStart (hr : z.ThroughTo g U r) : (z.atTime g s).ThroughTo g U r := by
  rw [ThroughTo, phase_atTime]
  exact h.raw.changeStart hr

lemma iff : (z.atTime g s).ThroughTo g U r ↔ z.ThroughTo g U r := ⟨h.trans, h.changeStart⟩

lemma eventually (ho : IsOpen U) :
    ∀ᶠ q : Sky × ℝ in 𝓝 (z,s), q.1.ThroughTo g U q.2 :=
  (c_pack (z := z) (s := s)).eventually (h.raw.eventually ho)

end ThroughTo

lemma LivesTo.sm (h : z.LivesTo g s) (hc : ∀ u ∈ uIcc z.t s, Sm g (z.atTime g u).1) :
    Sm (fun q : Sky × ℝ => q.1.atTime g q.2) (z,s) := by
  let D := interior {x | ContDiffAt ℝ ∞ g x}
  have hD : z.ThroughTo g D s := throughTo_iff.mpr
    ⟨h, fun u hu => mem_interior_iff_mem_nhds.mpr (hc u hu)⟩
  refine (hD.eventually isOpen_interior).mono fun ⟨w,r⟩ hw => ?_
  exact hw.livesTo.cd (by simp) (by simp) (fun u hu => by
    rw [show (∞ : WithTop ℕ∞) + 1 = ∞ by simp]
    exact interior_subset (hw.sub hu).finish)

/-! ## Translation and scaling -/

lemma livesTo_shift (a : ℝ) :
    (z.shift a).LivesTo g (s + a) ↔ z.LivesTo (Bichar.shift a g) s := by
  simp only [LivesTo, t_shift, phase_shift, lives_shift]

lemma throughTo_shift (a : ℝ) (hUW : ∀ x, x ∈ U ↔ x + tx a 0 ∈ W) :
    (z.shift a).ThroughTo g W (s + a) ↔ z.ThroughTo (Bichar.shift a g) U s := by
  simp only [ThroughTo, t_shift, phase_shift, through_shift a hUW]

lemma atTime_shift (g : Met) (z : Sky) (a s : ℝ) :
    (z.shift a).atTime g (s + a) = (z.atTime (Bichar.shift a g) s).shift a :=
  ext_t rfl (by simp [ray_shift])

lemma livesTo_dilate (hr : 0 < r) :
    (z.dilate r).LivesTo g s ↔ z.LivesTo g s := by
  simp only [LivesTo, t_dilate, phase_dilate, lives_rescale hr]

lemma throughTo_dilate (hr : 0 < r) :
    (z.dilate r).ThroughTo g U s ↔ z.ThroughTo g U s := by
  simp only [ThroughTo, t_dilate, phase_dilate, through_rescale hr]

lemma atTime_dilate (hr : 0 < r) :
    (z.dilate r).atTime g s = (z.atTime g s).dilate r :=
  ext_t rfl (by simp [ray_rescale hr])

/-! ## Covector and generator -/

lemma cov_dilate (hr : 0 ≤ r) : (z.dilate r).cov g = r • z.cov g := wav_smul _ _ hr

lemma cov_shift (a : ℝ) : (z.shift a).cov g = z.cov (Bichar.shift a g) := rfl

lemma cov_wav (hs : Sliced (g z.1)) (hn : z.2 ≠ 0) : Wav (g z.1) (z.cov g) :=
  wav_spec hs hn

@[simp]
lemma sp_cov (g : Met) (z : Sky) : sp (z.cov g) = z.2 := sp_wav ..

lemma fst_rayGen (g : Met) (z : Sky) : (z.rayGen g).1 = tang (g z.1) z.2 := by
  change tang (g (tx z.t z.phase.1)) z.2 = _
  rw [tx_phase]

lemma snd_rayGen (g : Met) (z : Sky) : (z.rayGen g).2 = force g z.1 z.2 := by
  change force g (tx z.t z.phase.1) z.2 = _
  rw [tx_phase]

lemma nullVec_dilate (hr : 0 ≤ r) : (z.dilate r).nullVec g = r • z.nullVec g := by
  rw [nullVec, nullVec, cov_dilate hr, Matrix.mulVec_smul, smul_neg]
  rfl

lemma nullVec_shift (a : ℝ) :
    (z.shift a).nullVec g = z.nullVec (Bichar.shift a g) := rfl

lemma nullVec_pos (hs : Sliced (g z.1)) (hn : z.2 ≠ 0) : 0 < z.nullVec g 0 :=
  neg_pos.mpr (cov_wav hs hn).neg

lemma nullVec_eq (hs : Sliced (g z.1)) (hn : z.2 ≠ 0) :
    z.nullVec g = z.nullVec g 0 • (z.rayGen g).1 := by
  rw [fst_rayGen]
  change -( _ *ᵥ wav (g z.1) z.2 ) = -aff (g z.1) z.2 • _
  rw [raise_wav hs hn, neg_smul]

lemma cov_dot_gen (hs : Sliced (g z.1)) (hn : z.2 ≠ 0) :
    z.cov g ⬝ᵥ (z.rayGen g).1 = 0 := by
  rw [fst_rayGen]; exact wav_tang hs hn

lemma src_shift (a : ℝ) :
    (z.shift a).src g = z.src (Bichar.shift a g) := rfl

lemma src_dilate (hr : 0 < r) : (z.dilate r).src g = r • z.src g := by
  unfold src
  rw [nullVec_dilate hr.le]
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_inv, Matrix.vecMulVec_smul,
      Matrix.smul_vecMulVec, map_smul, map_smul]
  simp only [smul_smul]
  congr 1
  rw [← mul_assoc, mul_right_comm (r⁻¹) _ r, inv_mul_cancel₀ hr.ne']
  ring

lemma src_dot (g : Met) (z : Sky) (w : EAlg.Ten ℝ) :
    z.src g ⬝ᵥ w = (2 * z.nullVec g 0)⁻¹ * bil (EAlg.mat w) (z.nullVec g) (z.nullVec g) := by
  unfold src
  dsimp only
  rw [smul_dotProduct, smul_eq_mul, EAlg.dualTen_dot]
  congr 1
  simp only [bil, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ * _ * EAlg.mat w i j = _
  rw [mul_assoc, mul_comm _ (EAlg.mat w i j)]

section
open SmoothBranching.Extensions
variable (hs : Sliced (g z.1)) (hn : z.2 ≠ 0)
include hs hn

lemma cd_cov (hc : ContDiffAt ℝ k g z.1) : ContDiffAt ℝ k (cov g) z := by
  have A : ContDiffAt ℝ k (fun t : Sky => (g t.1, t.2)) z :=
    (hc.comp z contDiffAt_fst).prodMk contDiffAt_snd
  exact (cd_wav (n := k) hs hn).comp (f := fun t : Sky => (g t.1, t.2)) z A

lemma cd_nullVec (hc : ContDiffAt ℝ k g z.1) : ContDiffAt ℝ k (nullVec g) z :=
  (((hc.comp z contDiffAt_fst).matrix_inv hs.det_ne).matrix_mulVec (cd_cov hs hn hc)).neg

lemma cd_src (hc : ContDiffAt ℝ k g z.1) : ContDiffAt ℝ k (src g) z := by
  have hv := contDiffAt_pi.mp (cd_nullVec hs hn hc)
  exact ((contDiffAt_const.mul (hv 0)).inv (mul_ne_zero two_ne_zero (nullVec_pos hs hn).ne')).smul
    (EAlg.dualTen.contDiff.comp_contDiffAt z (contDiffAt_matrix.mpr fun i j => (hv i).mul (hv j)))

lemma cd_rayGen (hc : ContDiffAt ℝ (k + 1) g z.1) : ContDiffAt ℝ k (rayGen g) z := by
  have hf : ContDiffAt ℝ k (field g) (z.t, z.phase) :=
    cd_field (by rwa [tx_phase]) (by rwa [tx_phase]) hn
  exact cd_ofPhase.contDiffAt.comp z (contDiffAt_const.prodMk (hf.comp z phaseCLE.contDiff.contDiffAt))

end

section
variable (hg : Sm g z.1) (hs : ∀ᶠ x in 𝓝 z.1, Sliced (g x)) (hn : z.2 ≠ 0)
include hg hs hn

private lemma ev_good :
    ∀ᶠ w in 𝓝 z, Sliced (g w.1) ∧ w.2 ≠ 0 ∧ ContDiffAt ℝ ∞ g w.1 :=
  (continuousAt_fst.eventually hs).and
    ((continuousAt_snd.eventually (eventually_ne_nhds hn)).and (continuousAt_fst.eventually hg))

lemma sm_cov : Sm (cov g) z :=
  (ev_good hg hs hn).mono fun _ h => cd_cov h.1 h.2.1 h.2.2

lemma sm_nullVec : Sm (nullVec g) z :=
  (ev_good hg hs hn).mono fun _ h => cd_nullVec h.1 h.2.1 h.2.2

lemma sm_src : Sm (src g) z :=
  (ev_good hg hs hn).mono fun _ h => cd_src h.1 h.2.1 h.2.2

lemma sm_rayGen : Sm (rayGen g) z :=
  (ev_good hg hs hn).mono fun _ h => cd_rayGen h.1 h.2.1 (by simpa using h.2.2)
end

/-! ## Elapsed time flow -/

/-- `atTime` at a given elapsed time. -/
def advance (g : Met) (z : Sky) (r : ℝ) := z.atTime g (z.t + r)

abbrev LivesFor (g : Met) (z : Sky) (r : ℝ) := z.LivesTo g (z.t + r)

@[simp] lemma advance_zero : z.advance g 0 = z := by simp [advance]

@[simp] lemma t_advance : (z.advance g s).t = z.t + s := rfl

namespace LivesFor
variable (h : z.LivesFor g s)
include h

lemma livesTo : z.LivesTo g (z.t + s) := h

lemma iff : (z.advance g s).LivesFor g r ↔ z.LivesFor g (s+r) := by
  unfold LivesFor advance
  rw [h.livesTo.iff, t_atTime, add_assoc]

lemma rev : (z.advance g s).LivesFor g (-s) := by
  simpa [LivesFor, advance] using h.livesTo.rev

lemma comp (hr : z.LivesFor g (s+r)) :
    (z.advance g s).advance g r = z.advance g (s+r) := by
  rw [advance, t_advance, add_assoc]
  exact h.livesTo.comp hr

lemma back : (z.advance g s).advance g (-s) = z := by
  rw [advance, t_advance, add_assoc, add_neg_cancel, add_zero]
  exact h.livesTo.back

omit h in
lemma elapsed_mem : z.t + r ∈ uIcc z.t (z.t + s) ↔ r ∈ uIcc 0 s := by
  simp [mem_uIcc]

lemma sub (hr : r ∈ uIcc 0 s) : z.LivesFor g r :=
  h.livesTo.sub (elapsed_mem.mpr hr)

lemma deriv : HasDerivAt (z.advance g) ((z.advance g s).rayGen g) s := by
  simpa using! h.livesTo.deriv.scomp s ((hasDerivAt_id' s).const_add z.t)

omit h in
private lemma pack : ContDiffAt ℝ k (fun q : Sky × ℝ => (q.1, q.1.t + q.2)) (z,s) :=
  contDiffAt_fst.prodMk (((cd_t.comp contDiff_fst).contDiffAt).add contDiffAt_snd)

lemma eventually : ∀ᶠ q : Sky × ℝ in 𝓝 (z,s), q.1.LivesFor g q.2 :=
  ((pack (k := 0) (z := z) (s := s)).continuousAt.eventually h.livesTo.eventually)

lemma cd1 : ContDiffAt ℝ 1 (fun q : Sky × ℝ => q.1.advance g q.2) (z,s) :=
  h.livesTo.cd1.comp (z,s) pack

lemma sm (hc : ∀ u ∈ uIcc 0 s, Sm g (z.advance g u).1) :
    Sm (fun q : Sky × ℝ => q.1.advance g q.2) (z,s) := by
  have hc' : ∀ v ∈ uIcc z.t (z.t+s), Sm g (z.atTime g v).1 := by
    intro v hv
    rw [← add_sub_cancel z.t v] at hv ⊢
    exact hc _ (elapsed_mem.mp hv)
  exact ((pack (k := 0) (z := z) (s := s)).continuousAt.eventually
    (h.livesTo.sm hc')).mono fun ⟨w,r⟩ hr => hr.comp (w,r) pack

lemma diff : DifferentiableAt ℝ (fun w => advance g w s) z :=
  (h.cd1.comp z (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero

lemma eventually_fixed : ∀ᶠ w in 𝓝 z, w.LivesFor g s :=
  (continuousAt_id.prodMk continuousAt_const).eventually h.eventually

lemma leftInverse :
    Function.LeftInverse (fderiv ℝ (fun w => advance g w (-s)) (z.advance g s))
      (fderiv ℝ (fun w => advance g w s) z) := by
  have hcomp : (fun w => advance g w (-s)) ∘ (fun w => advance g w s) =ᶠ[𝓝 z] id :=
    h.eventually_fixed.mono fun _ hw => hw.back
  have d := hcomp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (f := fun w => advance g w s) z h.rev.diff h.diff, fderiv_id] at d
  exact fun v => DFunLike.congr_fun d v

lemma surjective : Function.Surjective (fderiv ℝ (fun w => advance g w s) z) := by
  have hi := h.rev.leftInverse
  rw [neg_neg, h.back] at hi
  exact fun v => ⟨_, hi v⟩

lemma fderiv_spatial (d : Phase) :
    fderiv ℝ (fun w => advance g w s) z (ofPhase 0 d) =
      ofPhase 0 (phaseD (ray g) z.t z.phase (z.t+s) d) := by
  let L : Phase →L[ℝ] Sky := phaseCLE.symm.toContinuousLinearMap.comp (.prod 0 (.id ..))
  have he (t : ℝ) (p : Phase) : HasFDerivAt (ofPhase t) L p :=
    phaseCLE.symm.hasFDerivAt.comp p ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
  have left : HasFDerivAt (fun w => advance g w s) (fderiv ℝ (fun w => advance g w s) z)
      (ofPhase z.t z.phase) := by simpa using h.diff.hasFDerivAt
  have lhs := left.comp _ (he z.t z.phase)
  have cd : ContDiffAt ℝ 1 (fun e => ray g z.t e (z.t+s)) z.phase :=
    h.livesTo.raw.cd1.comp z.phase (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have rhs := (he (z.t+s) _).comp _ (cd.differentiableAt one_ne_zero).hasFDerivAt
  have eq : (fun w => advance g w s) ∘ ofPhase z.t =
      ofPhase (z.t+s) ∘ fun e => ray g z.t e (z.t+s) := by
    funext e
    simp only [Function.comp_apply, advance, atTime, t_ofPhase, phase_ofPhase]
  rw [eq] at lhs
  exact DFunLike.congr_fun (lhs.unique rhs) d

lemma fderiv_vertical (v : V 3) :
    fderiv ℝ (fun w => advance g w s) z (0,v) =
      ofPhase 0 (phaseD (ray g) z.t z.phase (z.t+s) (0,v)) := by
  rw [← h.fderiv_spatial]
  simp [ofPhase]

lemma fderiv_generator :
    fderiv ℝ (fun w => advance g w s) z (z.rayGen g) = (z.advance g s).rayGen g := by
  have h0 := h.sub left_mem_uIcc
  have he : (fun w => advance g w s) ∘ (z.advance g) =ᶠ[𝓝 0]
      (z.advance g s).advance g := by
    have he0 : ∀ᶠ r in 𝓝 (0:ℝ), z.LivesFor g r :=
      (continuousAt_const.prodMk continuousAt_id).eventually h0.eventually
    have hes : ∀ᶠ r in 𝓝 (0:ℝ), z.LivesFor g (r+s) :=
      (continuousAt_const.prodMk (continuousAt_id.add continuousAt_const)).eventually
        (show z.LivesFor g (0+s) by rwa [zero_add]).eventually
    filter_upwards [he0, hes] with r hr hrs
    rw [Function.comp_apply, hr.comp hrs, add_comm]
    exact (h.comp (by rwa [add_comm])).symm
  have lhs : HasFDerivAt (fun w => advance g w s) (fderiv ℝ (fun w => advance g w s) z)
      (z.advance g 0) := by rw [advance_zero]; exact h.diff.hasFDerivAt
  have lh := lhs.comp_hasDerivAt 0 h0.deriv
  have rh := (h.rev.sub left_mem_uIcc).deriv
  simpa only [advance_zero] using lh.unique (rh.congr_of_eventuallyEq he)

end LivesFor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky
