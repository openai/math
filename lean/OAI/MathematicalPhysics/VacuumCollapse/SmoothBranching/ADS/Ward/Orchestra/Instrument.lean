module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.MetricAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.GreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.Disk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseState
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.WaveWBaseActionMap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Angular

/-!
# Canonical representatives, symmetries and reality

## Canonical representatives for free waves

We put the TT and secular primitive theories together.
The secular slope space identifies with the oscillator-pair state space;
the canonical slope `H` of a state pair has prescribed Weyl curvature.
The physical angular signal is also given by the ATF cubic corner,
even for loose metrics giving the same Weyl curvature.
Time translation, projective inversion and tame estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Orchestra

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open MeasureTheory Filter
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

/-- Weyl filling, no equation or wall drive assumed here. -/
def Fills (h : TDisk) (a : GravPair) : Prop :=
  ∀ x, 0 < defZ x →
    EE.Spot.linWeyl baseB h x = defZ x • four a.weyl x

variable {a b : GravPair}
section Corner
open WCart Cal FG

lemma z_wall (t : ℝ) (w : S2) : z (put t w.1) = 0 := by
  rw [z_eq_zero, Collar.tail_put]; exact w.2

lemma tube_wall (t : ℝ) (w : S2) : put t w.1 ∈ tube :=
  defZ_nonneg.mp (z_wall t w).ge

lemma equator [Hyp.RealAPI] (t : ℝ) (w : S2) :
    ESU.stereo.symm (put t w.1) = (t, S3.equator w) := by
  refine Prod.ext (by rw [ESU.stereo_symm]; rfl) (Subtype.ext ?_)
  rw [Hyp.val_unstereo, z_wall, Hyp.spatial, Collar.factor, Collar.tail_put]
  norm_num [w.2]
  rfl

variable [TT.Theory]

lemma cd_weyl (s : a.State) :
    ContDiff ℝ ∞ (asDisk a.weyl) :=
  contDiff_iff_contDiffAt.mpr fun _ => TT.cmAt_unstereo.mp (TT.cm_weyl s _)

lemma nice_weyl (s : a.State) (x) : niceR (asDisk a.weyl) x := fun i j k l =>
  nice_real.mpr (.of_forall fun _ =>
    (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
      (contDiff_pi.mp (cd_weyl s) i) j) k) l).contDiffAt)

omit [TT.Theory] in
lemma left_chiral (a : GravPair) (x) : chiral Complex.I (a.weyl x) = a.field x :=
  chiral_both Complex.I_sq _ _

variable {h : TDisk} [Hyp.RealAPI] [Hyp.API] [Collar.Theory] [FluxTheory]

lemma Fills.law (f : Fills h a) (n : Normal h) (s : a.State) (t) (w : S2) :
    CornerLaw h (a.weyl (t, S3.equator w)) t w.1 := by
  have g := n.nice _ (tube_wall t w)
  have o : OrderM 3 h (put t w.1) :=
    .of_vanish g (.of_forall fun x hx =>
      let u : S2 := ⟨_, z_eq_zero.mp hx⟩
      (n.quiet (_, u)).vanish u.2 (n.nice _ (tube_wall _ u)))
  have e := extract_eq (z_wall t w).ge o (nice_weyl s _) (side_pos.mono f)
  rw [← equator]
  change CornerLaw h (asDisk a.weyl _) _ _
  rw [← e]
  exact corner_law w.2 o ⟨g, side_pos.mono fun x hx => n.symm _ (defZ_nonneg.mp hx.le)⟩
    (n.quiet (t, w)) (n.tf (t, w))

lemma Fills.wall (f : Fills h a) (n : Normal h) (s : a.State) (p : cyl) :
    atf p.2.1 (RSec.corner h p) = a.wall p := by
  rw [RSec.corner, (f.law n s _ p.2).angular Complex.I, left_chiral]; rfl

end Corner

section Time

/-- The half-cylinder shift relation. -/
def Kick (s : ℝ) (a b : GravPair) : Prop :=
  ∀ x ∈ ESU.half, a.weyl (ESU.shift s x) = b.weyl x

def phase (t : ℝ) (k : GMode) := Complex.exp (-Complex.I * k.freq * t)

lemma norm_phase (t) (k : GMode) : ‖phase t k‖ = 1 := by simp [phase, Complex.norm_exp]

lemma phase_pi (k : GMode) : phase π k = -((-1) ^ k.1) := by
  rw [phase, show (-Complex.I * k.freq * π) = k.freq * -(π * Complex.I) by ring,
    Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
    inv_neg, inv_one, GMode.freq, pow_add]
  ring

lemma phase_cycle (k : GMode) : phase (2*π) k = 1 := by
  unfold phase
  push_cast
  rw [show (-Complex.I * k.freq * (2*π)) = k.freq * -(2*π*Complex.I) by ring,
    Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_pow]

lemma wall_half (t : ℝ) (w : S2) : (t, S3.equator w) ∈ ESU.half := by
  change 0 ≤ reQ (packQ w.1 0)
  rw [reQ_packQ]

lemma Kick.step {s} (k : Kick s a b) : StepT s a b := by
  funext p
  simp only [wallShift, GravPair.wall, TT.trace, ← left_chiral]
  rw [← k _ (wall_half _ _)]
  rfl

variable [TT.Theory]

lemma free_data (s : a.State) : RSec.Free a.weyl :=
  ⟨TT.Theory.weak_pack (TT.Theory.free_field s),
   (TT.Theory.weyl_shift_iff s s _).mpr fun k => by
     rw [← phase, phase_cycle, one_mul, one_mul]; exact ⟨rfl, rfl⟩⟩

variable [OscAPI] [SchAPI]

lemma exists_kick (h : a.State) (s) : ∃ b, GravPair.State b ∧ Kick s a b := by
  have play {x} (i : Grav.State x) : ∃ y, Grav.State y ∧
      ∀ k, phase s k * GMode.coeff x k = GMode.coeff y k := by
    have r := GMode.rapid_coeff i.rapid
    have q : RapidSeq GMode.weight (fun k => phase s k * GMode.coeff x k) :=
      ⟨r.one_le, fun l => by simpa only [norm_mul, norm_phase, one_mul] using r.bound l⟩
    exact ⟨_, GMode.state_synth q, fun k => congrFun (GMode.coeff_synth q).symm k⟩
  obtain ⟨u, i, e⟩ := play h.pos
  obtain ⟨v, j, f⟩ := play h.neg
  have st : GravPair.State (u, star v) := ⟨i, by simpa using j⟩
  exact ⟨_, st, (TT.Theory.weyl_shift_iff h st s).mpr fun k =>
    ⟨e k, by rw [star_star]; exact f k⟩⟩

lemma kick_of_step (i : a.State) (j : b.State) {s} (h : StepT s a b) : Kick s a b :=
  let ⟨_, l, k⟩ := exists_kick i s
  TT.Theory.wall_inj l j (Eq.trans (Eq.symm k.step) h) ▸ k

def parity (a : GravPair) : GravPair :=
  (SFT a.1, star (SFT (star a.2)))

omit [TT.Theory] [OscAPI] in
lemma parity_state (i : a.State) : (parity a).State :=
  ⟨i.pos.sft, by simpa [parity] using i.neg.sft⟩

lemma parity_kick (i : a.State) : Kick π a ((-1:ℂ) • parity a) := by
  refine (TT.Theory.weyl_shift_iff i ((parity_state i).smul _) π).mpr fun k => ?_
  have e {x} (j : Grav.State x) :
      phase π k * ip2 k.fock x = ip2 k.fock ((-1:ℂ) • SFT x) := by
    rw [phase_pi, ip2_smul_right, ← GMode.coeff_apply (SFT x), GMode.coeff_SFT j.rapid,
        GMode.coeff_apply]
    ring
  refine ⟨e i.pos, ?_⟩
  rw [Prod.smul_snd, star_smul, star_neg, star_one]
  simpa only [parity, phase, star_star] using e i.neg

end Time

lemma transform_border (R : Mat 3 3) (x : V 4) :
    Collar.border R *ᵥ x = Hyp.transform 0 R x := by
  conv_lhs => rw [← Collar.put_tail x]
  simp [Collar.border, Collar.block_mulVec, Hyp.transform]

lemma rotate_comp (R S : Mat 3 3) (h : TDisk) :
    rotate S (rotate R h) = rotate (R*S) h := by
  funext x
  simp only [rotate, Matrix.mulVec_mulVec, ← Collar.border_mul]
  rw [show Complex.ofReal = (algebraMap ℝ ℂ : ℝ → ℂ) from rfl, Matrix.map_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

lemma invert_inv (h : TDisk) : invert (invert h) = h := by
  unfold invert
  rw [rotate_comp]
  funext x; simp [rotate, Collar.border_one]

lemma dagger {h : TDisk} (symm : ∀ x, (h x).IsSymm) : dag h = star h := by
  funext x
  ext i j : 1
  exact congrArg star ((symm x).apply i j).symm

section
variable [RealOps]

def H (a : GravPair) := realFree a.weyl

section
variable [TT.Theory]

lemma slopeH (i : a.State) : Slope (H a) := ⟨_, free_data i, rfl⟩

variable [RealTheory]

lemma exactH (i : a.State) : Exact (H a) := (slopeH i).exactDisk

lemma addH (i : a.State) (j : b.State) : H (a+b) = H a + H b :=
  (congrArg realFree (TT.Theory.weyl_add i j)).trans (RealTheory.free_add (free_data i) (free_data j))

lemma smulH (i : a.State) (z : ℂ) : H (z • a) = z • H a :=
  (congrArg realFree (TT.Theory.weyl_smul z i)).trans (RealTheory.free_smul (free_data i) _)

lemma zeroH : H 0 = 0 := by simpa using smulH (.zero) 0

lemma starH (i : a.State) : H a.flip = star (H a) :=
  (congrArg realFree (TT.Theory.weyl_flip i)).trans (RealTheory.free_star (free_data i))

lemma flipH (i : a.State) : H a.flip = dag (H a) := by rw [starH i, dagger (exactH i).symm]

lemma Kick.shift {s} (k : Kick s a b) (i : a.State) : shiftT s (H a) = H b :=
  (RealTheory.free_time (free_data i) s).symm.trans (RealTheory.free_congr (fun _ hx => k _ hx))

lemma curvatureH (i : a.State) {x} (hx : x ∈ tube) :
    EE.Spot.linWeyl baseB (H a) x = defZ x • four a.weyl x :=
  RealTheory.free_four (free_data i) _ hx

lemma fillsH (i : a.State) : Fills (H a) a := fun _ hx =>
  curvatureH i (defZ_nonneg.mp hx.le)

lemma fromFree {w} (f : RSec.Free w) :
    H (GravPair.ofWeyl w) = realFree w := RealTheory.free_congr (TT.Theory.weyl_ofWeyl f.toWeakFree)

lemma slope_case {h} (s : Slope h) : ∃ a : GravPair, a.State ∧ H a = h :=
  let ⟨_, f, e⟩ := s
  ⟨_, TT.Theory.state_ofWeyl f.toWeakFree, (fromFree f).trans e⟩

variable [OscAPI] [SchAPI]

lemma timeH (i : a.State) (j : b.State) {s} (t : StepT s a b) : shiftT s (H a) = H b :=
  (kick_of_step i j t).shift i

lemma shiftPiH (i : a.State) : shiftT π (H a) = -H (parity a) := by
  rw [(parity_kick i).shift i, smulH (parity_state i), neg_one_smul]

variable [WCart.FluxTheory] [Hyp.RealAPI] [Hyp.API]

lemma invertParityH (i : a.State) : H a = invert (H (parity a)) := by
  refine RealTheory.free_rotate (free_data (parity_state i)) (free_data i) (by simp)
    (fun x hx => ?_)
  let p := ESU.stereo.symm x
  have hp : p ∈ ESU.half := (TT.mem_half_unstereo x).mpr (defZ_nonneg.mpr hx)
  have hi : ESU.inversion p ∈ ESU.half := by
    change 0 ≤ ESU.z _
    rw [ESU.z_inversion]; exact hp
  have m := (free_data i).toWeakFree.projective hp
  rw [parity_kick i _ hi, TT.Theory.weyl_smul _ (parity_state i), Pi.smul_apply,
      WCart.pull_smul, neg_one_smul, neg_inj] at m
  rw [transform_border, four, four,
      show Complex.ofReal = (algebraMap ℝ ℂ : ℝ → ℂ) from rfl,
      TT.pull_disk, Hyp.frameRot_inv, asDisk, asDisk, Hyp.unstereo_inversion]
  exact congrArg _ m.symm

lemma invertH (i : a.State) : invert (H a) = H (parity a) :=
  (congrArg invert (invertParityH i)).trans (invert_inv _)

lemma oddH (i : a.State) : POdd (H a) := by
  unfold POdd
  rw [shiftPiH i]
  intro x _
  rw [invertParityH i]
  simp [invert, rotate]

lemma quench : Quench := by
  intro h s e
  obtain ⟨a, i, rfl⟩ := slope_case s
  intro x hx
  ext k l : 1
  exact neg_eq_self.mp (congrArg (fun m => m k l) ((oddH i hx).symm.trans (e hx)))

variable [VertexTheory]

lemma laws : VertexLaws := VertexTheory.laws quench

lemma openH (i : a.State) : OpenLeg (H a) :=
  ⟨VertexTheory.exact_normal (exactH i), oddH i,
    fun x hx => (slopeH i).L_zero x (defZ_nonneg.mp hx.le)⟩

lemma slopeOpen {h} (s : Slope h) : OpenLeg h := by
  obtain ⟨a, i, rfl⟩ := slope_case s
  exact openH i

variable [Collar.Theory]

lemma wallH (i : a.State) (p : cyl) :
    atf p.2.1 (corner (H a) p) = a.wall p :=
  (fillsH i).wall (openH i).toNormal i p

lemma injH (i : a.State) (j : b.State) (e : H a = H b) : a = b := by
  refine TT.Theory.wall_inj i j ?_
  funext p
  rw [← wallH i, ← wallH j, e]

lemma step_time (i : a.State) (j : b.State) {s} (e : shiftT s (H a) = H b) : StepT s a b := by
  funext p
  rw [wallShift, ← wallH i, ← wallH j, ← e, VertexTheory.corner_shift]
  rfl

lemma step_invert (i : a.State) (j : b.State) (e : invert (H a) = H b) : StepI a b := by
  intro t w
  rw [← wallH i, ← wallH j, ← e, VertexTheory.corner_invert (openH i).toNormal]
  have tang :
      ATF.tang (algebraMap ℝ ℂ ∘ (-w).1) = ATF.tang (algebraMap ℝ ℂ ∘ w.1) := by
    ext
    simp [ATF.tang, Matrix.vecMulVec_apply, show (-w).1 = -w.1 from rfl]
  simp only [atf, tang]

lemma parity_step (i : a.State) : StepI a (parity a) := step_invert i (parity_state i) (invertH i)

lemma invH (i : a.State) (j : b.State) (e : StepI a b) : invert (H a) = H b :=
  (invertH i).trans (congrArg H (TT.Theory.wall_inj (parity_state i) j
    (funext fun p => (parity_step i _ _).symm.trans (e p.1 p.2))))

end

end

/-! ### Scale bookkeeping -/

lemma power_nonneg (n a) : 0 ≤ power n a :=
  add_nonneg (spn_nonneg ..) (spn_nonneg ..)

lemma power_mono (i : a.State) {k l : ℕ} (le : k ≤ l) : power k a ≤ power l a := by
  have r : Rapid a.2 := by rw [← star_star a.2]; exact i.neg.rapid.conj
  exact add_le_add (i.pos.rapid.spn_mono le) (r.spn_mono le)

lemma loss_floor (n) : 10^9 * (n+1) ≤ loss n := by
  rw [← Nat.cast_le (α := ℝ), loss_spec]
  push_cast
  linarith

variable [TT.Theory]

lemma bdd_eNorm {w} (f : RSec.Free w) (n) :
    BddAbove (eNorm n w '' ESU.half) := by
  obtain ⟨C, _, h⟩ := TT.Theory.weyl_est n
  have i := TT.Theory.state_ofWeyl f.toWeakFree
  let d := GravPair.ofWeyl w
  let bound := C * power (10*(n+100)) d
  have v x (hx : x ∈ ESU.phys) : eNorm n w x ≤ bound := by
    have near : ∀ᶠ y in 𝓝 x, 0 < ESU.z y :=
      SlabLaw.continuous_z.continuousAt.eventually (lt_mem_nhds hx)
    have e : w =ᶠ[𝓝 x] d.weyl := near.mono fun _ hy =>
      (TT.Theory.weyl_ofWeyl f.toWeakFree hy.le).symm
    exact (frNorm_congr e).trans_le (h d i x)
  refine ⟨bound, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have c : ContinuousAt (eNorm n w) x :=
    ((f.smooth x hx).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).continuousAt_frNorm ESU.isDFrame
  have le : closure (eNorm n w '' ESU.phys) ⊆ Set.Iic bound :=
    closure_minimal (by rintro _ ⟨_, h, rfl⟩; exact v _ h) isClosed_Iic
  exact le (mem_closure_image c (SlabLaw.closure_phys.symm ▸ hx))

lemma reverse_bound (n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w}, RSec.Free w →
      power n (GravPair.ofWeyl w) ≤ C * eSup (10*(n+100)) w ESU.half := by
  obtain ⟨C, c, h⟩ := TT.Theory.ofWeyl_est n
  exact ⟨C, c, fun f => (h _ f.toWeakFree).trans (mul_le_mul_of_nonneg_left
    (frSup_le frSup_nonneg fun _ hy => frNorm_le_frSup (bdd_eNorm f _) hy.1) c.le)⟩

variable [RealOps]

/-- Recover the oscillator pair from a slope. -/
def hear (h : TDisk) : GravPair :=
  Classical.epsilon fun a => a.State ∧ H a = h

variable [RealTheory]

lemma hear_spec {h} (s : Slope h) : (hear h).State ∧ H (hear h) = h :=
  Classical.epsilon_spec (slope_case s)

lemma boundH (n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : GravPair}, a.State →
      ∀ x, jnorm n (H a) x ≤ C * power (10*(n+200)) a := by
  obtain ⟨A, u, k⟩ := RealTheory.free_bound n
  obtain ⟨B, v, h⟩ := TT.Theory.weyl_est (n+100)
  refine ⟨A*B, mul_pos u v, fun i x => (k _ (free_data i) x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (frSup_le (mul_nonneg v.le (power_nonneg ..)) fun _ _ => h _ i _) u.le

lemma T_boundH (n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : GravPair}, a.State →
      TNorm n (H a) ≤ C * power (10*(n+200)) a := by
  obtain ⟨C, c, h⟩ := boundH n
  exact ⟨C, c, fun i =>
    TNorm_le (mul_nonneg c.le (power_nonneg ..)) fun _ _ => h i _⟩

@[instance_reducible] def makeSecMetric : SecMetric where
  med1 := H
  med2 a b := second (H a) (H b)
  med3 a b c := (third (H a) (H b) (H c)).1
  sec3 a b c := hear (third (H a) (H b) (H c)).2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.Orchestra.makeSecMetric

variable [OscAPI] [SchAPI] [Hyp.RealAPI] [Hyp.API] [Collar.Theory]
  [WCart.FluxTheory] [VertexTheory]

lemma hear_realFree {w} (f : RSec.Free w) : hear (realFree w) = GravPair.ofWeyl w :=
  let h := hear_spec ⟨_, f, rfl⟩
  injH h.1 (TT.Theory.state_ofWeyl f.toWeakFree) (h.2.trans (fromFree f).symm)

lemma bound_hear (n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w}, RSec.Free w →
      power n (hear (realFree w)) ≤ C * eSup (10*(n+100)) w ESU.half :=
  let ⟨_, c, h⟩ := reverse_bound n
  ⟨_, c, fun f => hear_realFree f ▸ h f⟩

end

/-!
## Arbitrary orthogonal transformations

Covariance of the metric representative for any data matching by wall
rotation or reflection. Inversion was proved from the projective
property; for the positive-determinant case, rotate the Weyl tensor on
the disk and classify.
-/

section

open MeasureTheory Filter
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

namespace Turn
open WCart Matrix Cal

local notation "ι" => algebraMap ℝ ℂ

def cast (R : Mat 3 3) := R.map ι

variable {R : Mat 3 3}

lemma cast_border : (Collar.border R).map ι = Collar.border (cast R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma cast_vec (x : V 3) : ι ∘ (R *ᵥ x) = cast R *ᵥ (ι ∘ x) := by
  ext i : 1
  simp [mulVec, dotProduct, cast]

lemma cast_orth (o : Rᵀ * R = 1) : (cast R)ᵀ * cast R = 1 := by
  change (Rᵀ.map ι) * (R.map ι) = 1
  rw [← Matrix.map_mul, o]
  simp [Matrix.map_one]

lemma cast_det (d : R.det = 1) : (cast R).det = 1 := by
  change ((ι).mapMatrix R).det = 1
  rw [← RingHom.map_det, d, map_one]

variable {O : CM 3}

lemma rank (o : Oᵀ * O = 1) (x) :
    O * vecMulVec x x = vecMulVec (O *ᵥ x) (O *ᵥ x) * O := by
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, mulVec_mulVec, o, one_mulVec]

lemma reflect (o : Oᵀ * O = 1) (x) :
    O * refM x = refM (O *ᵥ x) * O := by
  simp [refM, mul_sub, sub_mul, rank o]

def twist (O : CM 3) : CM 3 →L[ℝ] CM 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := pullC O
      map_add' := fun _ _ => by simp [pullC, mul_add, add_mul]
      map_smul' := fun _ _ => by simp [pullC] }

lemma trace_pull (o : Oᵀ * O = 1) (B) : (pullC O B).trace = B.trace := by
  rw [pullC, trace_mul_comm, ← mul_assoc, mul_eq_one_comm.mp o, one_mul]

lemma mul_pull (o : Oᵀ * O = 1) (A B) :
    pullC O A * pullC O B = pullC O (A*B) := by
  simp only [pullC, mul_assoc]
  rw [← mul_assoc O, mul_eq_one_comm.mp o, one_mul]

lemma plus (O A : CM 3) : pullC O A + (pullC O A)ᵀ = pullC O (A + Aᵀ) := by
  simp [pullC, mul_add, add_mul, mul_assoc]

lemma scalar (O : CM 3) (c : ℂ) (A) : c • pullC O A = pullC O (c • A) := by
  simp [pullC]

lemma atf_pull (o : Rᵀ * R = 1) (x) (B : CM 3) :
    atf x (pullC (cast R) B) = pullC (cast R) (atf (R *ᵥ x) B) := by
  have c := cast_orth o
  have p : ATF.tang (ι ∘ x) = pullC (cast R) (ATF.tang (ι ∘ (R *ᵥ x))) := by
    rw [cast_vec, pullC, mul_assoc, ATF.tang, ATF.tang, sub_mul, one_mul, ← rank c,
        mul_sub, ← mul_assoc, c, one_mul]
  simp only [atf, p, plus, scalar, mul_pull c, trace_pull c]
  simp only [pullC, mul_sub, sub_mul]

def action (R : Mat 3 3) : V 4 →L[ℝ] V 4 :=
  (Collar.border R).mulVecLin.toContinuousLinearMap

lemma act (R : Mat 3 3) (x) : action R x = Hyp.transform 0 R x :=
  transform_border R x

lemma fd_apply {f : V 4 → CM 3} {x} (h : DifferentiableAt ℝ f x) (i) :
    fdM f x i = fderiv ℝ f x ((Hyp.frame x).col i) := by
  ext a b : 1
  let l := (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap
  change fd (l ∘ f) x i = l _
  simp only [fd, D_real, ← map_smul, ← map_sum]
  rw [(l.hasFDerivAt.comp x h.hasFDerivAt).fderiv]
  refine congrArg (fun v => l (fderiv ℝ f x v)) ?_
  ext
  simp [Finset.sum_apply, Pi.single_apply]

lemma frame [Hyp.API] (o : Rᵀ * R = 1) (d : R.det = 1) (x) (i) :
    action R ((Hyp.frame x).col i) =
      ∑ j, Collar.border R j i • (Hyp.frame (action R x)).col j := by
  rw [act R x]
  have e := Hyp.frame_transform R 0 x
  rw [Hyp.frameRot_rot o d] at e
  ext k
  change (Collar.border R * Hyp.frame x) k i = _
  rw [← e]
  simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]

variable [Hyp.API]

lemma pullDC_fd (o : Rᵀ * R = 1) (d : R.det = 1)
    {f : V 4 → CM 3} {x} (h : DifferentiableAt ℝ f (action R x)) :
    fdM (twist (cast R) ∘ f ∘ action R) x =
      pullDC (cast R) (f (action R x)) (fdM f (action R x)) := by
  funext i
  let l := twist (cast R)
  have e := l.hasFDerivAt.comp x (h.hasFDerivAt.comp x (action R).hasFDerivAt)
  rw [fd_apply e.differentiableAt]
  erw [e.fderiv]
  change pullC (cast R) (fderiv ℝ f (action R x) (action R ((Hyp.frame x).col i))) = _
  rw [frame o d, map_sum]
  simp_rw [map_smul, ← fd_apply h]
  have z j : pullO (cast R) j = 0 := by rw [pullO, cast_det d, sub_self, zero_smul]
  rw [Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero => simp [pullDC, Collar.border, Collar.block, put]
  | succ i =>
    have m (j k) (A : CM 3) : cast R j k • A = R j k • A := algebraMap_smul ℂ (R j k) A
    simp [pullDC, z, m, Collar.border, Collar.block, put, pullC]

lemma z_act (o : Rᵀ * R = 1) (x) : z (action R x) = z x := by rw [act, Hyp.z_transform o]

def turnTensor (R : Mat 3 3) : R4 ℂ →L[ℂ] R4 ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := WCart.pull (Collar.border (cast R))
      map_add' := fun _ _ => pull_add ..
      map_smul' := fun _ _ => WCart.pull_smul .. }

omit [Hyp.API] in
lemma reflects_turn (o : Rᵀ * R = 1) (n : V 3) {A}
    (e : Reflects (ι ∘ (R *ᵥ n)) A) :
    Reflects (ι ∘ n) (turnTensor R A) := by
  rw [cast_vec] at e
  unfold Reflects
  change WCart.pull _ (WCart.pull _ _) = _
  rw [pull_pull, Collar.border_mul, reflect (cast_orth o), ← Collar.border_mul, ← pull_pull, e]
  rfl

def turned (R : Mat 3 3) (a : GravPair) :=
  turnTensor R ∘ asDisk a.weyl ∘ action R

variable [TT.Theory] [FluxTheory] [DiracTheory] {a : GravPair}
  (o : Rᵀ * R = 1) (d : R.det = 1) (i : a.State)

include i

omit [Hyp.API] [FluxTheory] in
lemma weyl_all (p) : IsW (a.weyl p) :=
  let s := TT.Theory.free_field i
  isW_both (s.stf p)
    (pullC_stf (TT.flipO_orth p.2) (s.stf (ESU.mirror p))) _

include o d

omit [Hyp.API] in
lemma chiralTurn (χ) :
    chiral χ ∘ turned R a =
      twist (cast R) ∘ (chiral χ ∘ asDisk a.weyl) ∘ action R := by
  funext x
  have hw : IsW (asDisk a.weyl (action R x)) := weyl_all i _
  change chiral _ (WCart.pull _ _) = _
  simp only [Function.comp_apply]
  rw [chiral_pull hw (cast_orth o), cast_det d, mul_one]
  rfl

lemma chiral_eq (χ x) (c : ChiralEq χ 0 (asDisk a.weyl) (action R x)) :
    ChiralEq χ 0 (turned R a) x := by
  rw [ChiralEq, source_zero] at c ⊢
  have h : DifferentiableAt ℝ (chiral χ ∘ asDisk a.weyl) (action R x) :=
    ((TT.chiralL χ).restrictScalars ℝ).differentiableAt.comp _
      ((cd_weyl i).differentiable (by simp) _)
  have hw : IsW (asDisk a.weyl (action R x)) := weyl_all i _
  change dirac _ ((chiral χ ∘ turned R a) x) (fdM (chiral χ ∘ turned R a) x) = _
  rw [chiralTurn o d i, pullDC_fd o d h]
  simp only [Function.comp_apply, Function.comp_def]
  change dirac _ (pullC _ _) _ = _
  rw [dirac_pull (cast_orth o) (chiral_stf hw _), cast_det d, mul_one, c]
  simp [pullB, pullC]

variable [Hyp.RealAPI]

lemma disk_free : TT.DiskFree (turned R a) := by
  have s := (free_data i).toWeakFree.disk
  refine ⟨fun x _ =>
      (((turnTensor R).restrictScalars ℝ).contDiff.comp
        ((cd_weyl i).comp (action R).contDiff)).contDiffAt,
    fun x _ => pull_isW (cast_orth o) (weyl_all i _),
    fun x hx => chiral_eq o d i _ x (s.plus _ (by rwa [z_act o])),
    fun x hx => chiral_eq o d i _ x (s.minus _ (by rwa [z_act o])),
    ?_⟩
  intro x hx
  have t : tail (action R x) = R *ᵥ tail x := by rw [act, Hyp.transform, Collar.tail_put]
  exact reflects_turn o _ (t ▸ s.reflects _ (by rwa [z_act o]))

lemma clas : ∃ b : GravPair, b.State ∧ ∀ x, 0 ≤ z x → asDisk b.weyl x = turned R a x :=
  let w := (disk_free o d i).esu
  ⟨_, TT.Theory.state_ofWeyl w, fun x hx =>
    (TT.Theory.weyl_ofWeyl w ((TT.mem_half_unstereo x).mpr hx)).trans
      (congrArg (turned R a) (TT.stereo_inv x))⟩

lemma classified {b} (sb : GravPair.State b) (step : StepO R a b) :
    ∀ x, 0 ≤ z x → asDisk b.weyl x = turned R a x := by
  obtain ⟨c, s, e⟩ := clas o d i
  suffices c = b from this ▸ e
  apply TT.Theory.wall_inj s sb
  funext ⟨t, w⟩
  let v : S2 := ⟨R *ᵥ w.1, by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, o, one_mulVec]; exact w.2⟩
  have g : c.field (t, S3.equator w) = pullC (cast R) (a.field (t, S3.equator v)) := by
    rw [← left_chiral, ← left_chiral a, ← equator, ← equator]
    change chiral _ (asDisk c.weyl _) = _
    rw [e _ (z_wall t w).ge]
    refine (congrFun (chiralTurn o d i Complex.I) _).trans ?_
    simp only [Function.comp_apply, act, Hyp.transform, Collar.tail_put, add_zero]
    rfl
  rw [← step t w v rfl]
  change (2/3 : ℂ) • atf _ _ = pullC (cast R) ((2/3 : ℂ) • atf _ _)
  rw [g, atf_pull o, scalar]

lemma proper [RealOps] [RealTheory] {b} (sb : GravPair.State b) (s : StepO R a b) :
    rotate R (H a) = H b := by
  refine (RealTheory.free_rotate (free_data i) (free_data sb) o (fun x hx => ?_)).symm
  rw [transform_border, four, four, classified o d i sb s _ (defZ_nonneg.mpr hx),
      show Complex.ofReal = (algebraMap ℝ ℂ : ℝ → ℂ) from rfl,
      TT.pull_disk, Hyp.frameRot_rot o d, cast_border, ← act]
  rfl

end Turn

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [Collar.Theory] [WCart.FluxTheory] [VertexTheory] [WCart.DiracTheory]

lemma rotateH {a b : GravPair} (i : a.State) (j : b.State)
    {R : Mat 3 3} (o : Rᵀ * R = 1) (s : StepO R a b) : rotate R (H a) = H b := by
  have d2 : R.det ^ 2 = 1 := by simpa [sq] using congrArg Matrix.det o
  rcases sq_eq_one_iff.mp d2 with d|d
  · exact Turn.proper o d i j s
  rw [show R = (-1) * (-R) by simp, ← rotate_comp]
  change rotate _ (invert _) = _
  rw [invertH i]
  apply Turn.proper (by simpa using o) (by norm_num [Matrix.det_neg, d]) (parity_state i) j
  intro t v w e
  have en : R *ᵥ v.1 = (-w).1 := by
    change _ = -w.1
    rw [← e, Matrix.neg_mulVec, neg_neg]
  rw [← parity_step i, ← s t v _ en]
  have m : (-R).map Complex.ofReal = -(R.map Complex.ofReal) := by ext; simp
  rw [m]; simp

end

/-!
## Real fields and complexification

Transfer vacuum and corner identities.
-/

open MeasureTheory Filter
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

open Cal Ext.EE.Spot WAction
local notation "eℂ" => scalarMap_algebraMap ℝ ℂ

variable {n : ℕ}
def cx : Mat n n →L[ℝ] CM n :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

def realPart : CM n →L[ℝ] Mat n n :=
  Complex.reCLM.toLinearMap.mapMatrix.toContinuousLinearMap

lemma cx_inj : Function.Injective (cx (n := n)) := Matrix.map_injective Complex.ofReal_injective

def cast (h : RDisk) : TDisk := cx ∘ h

lemma cast_ReT {h} (g : dag h = h) : cast (ReT h) = h := by
  ext x i j : 3
  exact (Complex.conj_eq_iff_re.mp (congrArg (fun h => h x i j) g))

lemma cast_affine (u k) : cast (affineR u k) = affine (cast u) (cast k) := by
  funext x
  simp only [cast, affine, affineR, Function.comp_apply, map_add, map_smul]

lemma nice_ReT {h : TDisk} {x} (n : niceM h x) : niceM (ReT h) x :=
  niceM_real.mpr ((niceM_real.mp n).mono fun _ cd =>
    realPart.contDiff.contDiffAt.comp _ cd)

lemma cast_bg : cast bg = baseB := rfl

lemma nice_bg [Collar.Theory] {x} : niceM bg x := FG.nice_base (E := ℝ)

section
variable [Collar.Theory] {x : V 4} {f g h : RDisk}

lemma cast_dN (hf : niceM f x) :
    cx (dN defZ bg f x) =
      dN defZ baseB (cast f) x :=
  ((eℂ).dT_map .ric 0 (Collar.nice_z _) nice_bg hf).symm

lemma cast_d2N (hf : niceM f x) (hg : niceM g x) :
    cx (d2N defZ bg f g x) =
      d2N defZ baseB (cast f) (cast g) x :=
  ((eℂ).d2T_map .ric 0 (Collar.nice_z _) nice_bg hf hg).symm

lemma cast_d3N (hf : niceM f x) (hg : niceM g x) (hh : niceM h x) :
    cx (d3N defZ bg f g h x) =
      d3N defZ baseB (cast f) (cast g) (cast h) x :=
  ((eℂ).d3T_map .ric 0 (Collar.nice_z _) nice_bg hf hg hh).symm

lemma cast_weyl (hf : niceM f x) (i j k l) :
    Complex.ofReal (linWeyl bg f x i j k l) = linWeyl baseB (cast f) x i j k l :=
  ((eℂ).linWeyl_map nice_bg hf i j k l).symm

end

lemma cast_wall (u : RDisk) (p) :
    cx (wallR u p) = wall (cast u) p :=
  ((eℂ).wall_map u p.1 p.2.val).symm

lemma cast_atf [Collar.Theory] {u : RDisk} (p : cyl)
    (g : niceM u (put p.1 p.2.val)) :
    cx (realATF u p) = atf p.2.1 (corner (cast u) p) := by
  have eq : corner (cast u) p = (FG.coef 3 u p.1 p.2.val).map (algebraMap ℝ ℂ) :=
    (eℂ).coef_map g 3
  rw [eq, atf_map (eℂ).commutes]
  rfl

lemma field_ReT {h} (t : TGood h) (r : Radial h) (g : dag h = h) : RealField (ReT h) where
  smooth := realPart.contDiff.comp t.smooth
  symm x := (t.symm x).map _
  per := congrArg ReT t.per
  radial x hx lt := ((eℂ).radialVar_map _ x).mp (by
    change FG.RadialVar (cast _) _
    rw [cast_ReT g]; exact r x hx lt)

lemma quiet_ReT [Collar.Theory] {h} (n : Normal h) (g : dag h = h) (p : cyl) :
    FG.Quiet (ReT h) p.1 p.2.val := by
  apply ((eℂ).quiet_map (nice_ReT (n.nice _ (tube_wall p.1 p.2)))).mp
  change FG.Quiet (cast _) _ _
  rw [cast_ReT g]; exact n.quiet p

lemma exact_ReT [RealOps] [VertexTheory] [Collar.Theory]
    {h} (e : Exact h) (g : dag h = h) : RealExact (ReT h) := by
  have n := VertexTheory.exact_normal e
  refine ⟨field_ReT e.toTGood e.radial g, quiet_ReT n g, fun p => ?_, ?_⟩
  · apply ((eℂ).cubicTF_map bg (nice_ReT (n.nice _ (tube_wall p.1 p.2)))).mp
    change FG.CubicTF baseB (cast _) _ _
    rw [cast_ReT g]; exact n.tf p
  · funext p
    apply cx_inj
    rw [cast_wall, cast_ReT g, e.fixed]
    exact (map_zero _).symm

lemma field_nice {h} (f : RealField h) (x) : niceM h x :=
  niceM_real.mpr (.of_forall fun _ => f.smooth.contDiffAt)

lemma nice_affineR {h k} (f : RealField h) (g : RealField k) (x) :
    niceM (affineR h k) x := by
  have t : ContDiff ℝ ∞ (affineR h k) :=
    f.smooth.add ((by fun_prop : ContDiff ℝ ∞ (fun x : V 4 => x 0 / (2*π))).smul g.smooth)
  exact niceM_real.mpr (.of_forall fun _ => t.contDiffAt)

lemma apo_state {x} (i : Grav.State x) : (apo x).State :=
  ⟨i, (star_star x).symm ▸ i⟩

lemma apo_flip (x) : (apo x).flip = apo x := by simp [apo, GravPair.flip]

lemma apo_of_flip {x : GravPair} (e : x.flip = x) : apo x.1 = x :=
  Prod.ext rfl (show x.flip.2 = _ from congrArg Prod.snd e)

lemma apo_wall [TT.Theory] (x) (p) : cx (Grav.wallReal x p) = (apo x).wall p := by
  rw [TT.Theory.wall_eq]
  simp only [apo, star_star, Grav.wallReal]
  ext i j : 1
  exact (Complex.add_conj _).symm

lemma dag_H [RealOps] [RealTheory] [TT.Theory] {x}
    (i : Grav.State x) : dag (H (apo x)) = H (apo x) := by
  rw [← flipH (apo_state i), apo_flip]

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [Collar.Theory] [WCart.FluxTheory] [VertexTheory]

lemma corner_real {x} (i : Grav.State x) :
    realATF (ReT (H (apo x))) = Grav.wallReal x := by
  funext p
  apply cx_inj
  rw [cast_atf _ (nice_ReT ((openH (apo_state i)).nice _ (tube_wall p.1 p.2))),
    cast_ReT (dag_H i), wallH (apo_state i), apo_wall]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Orchestra
