module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Dossier
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
import OAI.Analysis.Harmonic.SolidHarmonic.Sampling
import OAI.Analysis.AsymptoticField.ValuationHistory.Retime
import OAI.Analysis.AsymptoticField.ValuationHistory.Slice

/-!
# Receiving the signal

Paper IV aperture sensing. From the data in a sound dossier:

* `record` both the exterior velocity jet (to high accuracy) and its
  smooth stand-in. We don't require the *exact* exterior coefficient
  to be càdlàg in time: instead, a finite sampled version will do.
* Show exact vacuum and bounds on full velocity fields on the wing.
* `receive`: realize the velocity and its variation on the aperture
  by an `Altimeter`, i.e., fields in side coordinates with explicit
  càdlàg histories and strong spatial estimates.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.BeaconRegistration
open Analysis.AsymptoticField StableCascade FrameRegistration SensingAperture TwoRegionControl VJet
open Set Filter
open StableCascade.ReturnCalibration (screen)
open scoped FastNormed FastVector FastRealJet FastCol FastMatrix FastVJet
open scoped Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-! ## Fitting the exterior signal

Take a fixed finite sample at the inner ring. Both the exact jet
(from shell coefficients) and its sampled version fit the exterior
field on the side room, to high accuracy. For the nominal signal we
can thus arrange a single choice of fitted coefficients, on all the
times of the aperture, that also comes with the smooth proxy.
-/

section

variable [p : Params] [FarApart]

omit [FarApart] in
lemma ring_pos : 0 < soundingRing := cpowN_pos _

lemma tail_fee {x : AsymptoticVector3} (hx : ‖innerRing‖ ≤ ‖x‖) :
    seed * (‖soundingRing‖ / ‖x‖) ^ (p.K 1070 + 4) ≤ fleck := by
  have : 0 < ‖innerRing‖ := by tfast
  calc
    _ ≤ seed * (‖soundingRing‖ / ‖innerRing‖) ^ (p.K 1070 + 4) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) this hx) _) (Real.exp_nonneg _)
    _ ≤ fleck := by tfast

lemma disk_open : IsOpen sideDisk := um_box_isOpen (by tfast)

section Exact
variable [HarmColShift]
variable [HarmFrame] [HarmColOutgoing]

lemma exact_jet {f} (h : ClearShell f) {t : Tm} (ht : t ∈ harbour) :
    ∃ j : Col (VJet (p.K 1070)), ‖j‖ ≤ seed ∧ ∀ x, ‖innerRing‖ ≤ ‖x‖ → ‖x‖ ≤ ‖rSide‖ →
      JetBound {v | ‖v‖ ≤ ‖x‖} (ReturnCalibration.screen f t - outerWide j) x fleck := by
  obtain ⟨V, o, e⟩ := h.source t ht
  have shell (x : AsymptoticVector3) (hx : ‖x‖ = ‖soundingRing‖) : ‖V x‖ ≤ seed := by
    rw [← e (show ‖x‖ ≤ ‖rSide‖ by rw [hx]; tfast)]
    exact h.shell t ht x hx
  refine ⟨cout _ soundingRing innerRing V, ?_, ?_⟩
  · let L := cscaleOut (d := p.K 1070) (innerRing / soundingRing)
    refine ((L.le_of_opNorm_le (norm_cscaleOut_le_one (by tfast) _) _).trans_eq
      (one_mul _)).trans ?_
    exact Reader.shell.norm_apply_le _ (o.reg.ni.after ((NearlyInternalOn.const _).smul .id))
      (fun y hy => shell _ (by rw [norm_smul, norm_cshell hy, mul_one]))
  · intro x hx hm
    have a := cout_tail (p.K 1070) ring_pos o shell
      ((show ‖soundingRing‖ < ‖innerRing‖ by tfast).trans_le hx)
    refine (a.mono (tail_fee hx)).congr ?_
    rw [cout_rescale]
    filter_upwards [e.eventuallyEq_of_mem (disk_open.mem_nhds hm)] with y hy
    rw [Pi.sub_apply, hy, outerWide, couter_cscaleOut _ (by tfast), smul_inv_smul₀ (by tfast)]

end Exact

variable [HarmCol]

omit [FarApart] in
public lemma outerWide_sub {d} (j k : Col (VJet d)) :
    outerWide (j - k) = outerWide j - outerWide k :=
  funext fun _ => couter_sub _ _ _

public lemma outerWide_app {d} {X : Type} {E : ℕ → Type}
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model X E]
    {j : X → Col (VJet d)} {x : X → AsymptoticVector3} {D z A}
    (hj : JetBound D j z A) (hx : JetBound D x z ‖rSide‖) (h : ‖x z‖ = ‖rSide‖) :
    JetBound D (fun y => outerWide (j y) (x y)) z A := by
  have k := cjet_couter_far (x := innerRing⁻¹ • x z) hj.norm (by trop [h])
  rw [norm_smul, h] at k
  exact k.comp (f := fun y => (j y, innerRing⁻¹ • x y)) (hj.map.prod ((JetBound.const _).smul hx).map)

public lemma outerWide_jet {d} (j : Col (VJet d)) {x} (hx : ‖x‖ = ‖rSide‖) :
    JetBound sideDisk (outerWide j) x ‖j‖ :=
  outerWide_app (.const j) (.id_box hx.le) hx

variable [HarmColShift] [HarmFrame] [HarmColOutgoing]

lemma ClearShell.jet {f} (h : ClearShell f) {t} (ht : t ∈ harbour)
    {x} (hx : ‖x‖ = ‖rSide‖) :
    JetBound sideDisk (ReturnCalibration.screen f t) x seed := by
  obtain ⟨j, hj, e⟩ := exact_jet h ht
  have v := e x (by rw [hx]; tfast) hx.le
  rw [hx] at v
  rw [← sub_add_cancel (ReturnCalibration.screen f t) (outerWide j)]
  exact (v.add (outerWide_jet j hx)).mono (max_le (by tfast) hj)

variable {ι : Type} [Fintype ι]

lemma sample_fit (x : ι → AsymptoticVector3) (L : (ι → AsymptoticVector3) →L[𝓡] Col (VJet (p.K 1070)))
    (hx : ∀ i, ‖x i‖ = ‖innerRing‖) (hL : ‖L‖ ≤ 1)
    (recovers : ∀ j, L (fun i => outerWide j (x i)) = j)
    {f} (h : ClearShell f) :
    Fit f (fun t => L (fun i => ReturnCalibration.screen f t (x i))) := by
  let m := fun t => L (fun i => ReturnCalibration.screen f t (x i))
  have c : Channel times m :=
    ((channel (SmTime.trace f)).post (NearlyInternalOn.pi fun i =>
      (SolX.evalLift_ni (by decide)).after (NearlyInternalOn.id.prod (.const (x i))))).clm L
  suffices q : ∀ t ∈ Hyper.colRange times, ‖m t‖ ≤ yarn ∧
      ∀ y, ‖y‖ = ‖rSide‖ → JetBound sideDisk
        (ReturnCalibration.screen f t - outerWide (m t)) y fleck from
    ⟨c, fun _ ht => (q _ ht).1, fun _ ht => (q _ ht).2⟩
  intro t ht
  obtain ⟨j, hj, e⟩ := exact_jet h (times_harbour ht)
  have rings : ‖innerRing‖ ≤ ‖rSide‖ := by tfast
  have err : ‖m t - j‖ ≤ fleck := by
    rw [← recovers j, show m t = _ from rfl, ← map_sub]
    exact ((L.le_of_opNorm_le hL _).trans_eq (one_mul _)).trans
      ((pi_norm_le_iff_of_nonneg (by tfast : 0 ≤ fleck)).mpr fun i =>
        (e _ (hx i).ge ((hx i).le.trans rings)).norm)
  constructor
  · rw [← sub_add_cancel (m t) j]
    trop [hj, err]
  · intro y hy
    rw [← sub_sub_sub_cancel_right (ReturnCalibration.screen f t)
      (outerWide (m t)) (outerWide j), ← outerWide_sub]
    have v := e y (rings.trans hy.ge) hy.le
    rw [hy] at v
    exact (v.sub (outerWide_jet _ hy)).mono (max_le le_rfl err)

variable [Capacity] [Scheme] [Tests.Cuts] [Beacon] [Registry]

/-- Fit nominal and probe at once; obtain the echo by the *same*
finitely sampled functional. -/
public lemma Dossier.Sound.record {r : Dossier} (h : r.Sound) : ∃ u : Transcript, u.Apt r := by
  obtain ⟨ι, _, v, L, hv, hL, inv⟩ := shell_samples (p.K 1070)
  let x i := innerRing • v i
  have hx i : ‖x i‖ = ‖innerRing‖ := by rw [show x i = _ from rfl, norm_smul, hv, mul_one]
  have inv' j : L (fun i => outerWide j (x i)) = j := by
    simp only [x, outerWide, inv_smul_smul₀ (by tfast : innerRing ≠ 0), inv]
  choose g hg using fun i => h.echo _ (hx i)
  refine ⟨⟨_, _, fun t => L (fun i => g i t)⟩, sample_fit x L hx hL inv' h.nominal,
    sample_fit x L hx hL inv' h.probe, (RegularOn.pi fun i => (hg i).reg).clm L, ?_, ?_⟩
  · exact fun _ t ht => ((JetBound.pi (Real.exp_nonneg _)
      (fun i => (hg i).jet _ (buffer_full _ _ ht))).clm L).mono (by trop [hL])
  · intro b t ht
    dsimp only
    rw [← map_sub]
    exact ((L.le_of_opNorm_le hL _).trans_eq (one_mul _)).trans
      ((pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun i => (hg i).close b _ ht)

end

/-! ## Slot and side fields

Spatial estimates and exact identities for changing position units
and varying the frame. The wing is the side shell in slot coordinates
(with points of all directions).
-/

section

lemma regular_swivel : Regular swivel :=
  (RegularOn.id.fst.smul (.const _)).add RegularOn.id.snd.fst.crossHat

lemma swivel_bound (z : CFrame3) : ‖swivel z‖ ≤ ‖z‖ := by
  have h := (norm_crossHat z.2.1).le
  unfold swivel
  trop [h]

/-- Symmetric trace-free. -/
def Stf (M : AsymptoticMatrix3) := M.IsSymm ∧ M.trace = 0

variable {F G : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

lemma stf_vac (d : cdiv univ F x = 0) (c : ccurl univ F x = 0) :
    Stf (jacobianWithin univ F x) := by
  refine ⟨?_, (trace_jacobianWithin ..).trans d⟩
  rw [Matrix.IsSymm, ← sub_eq_zero, ← norm_eq_zero, ← norm_axial_eq, ← ccurl_eq_axial, c, norm_zero]

namespace Stf

variable {A B : AsymptoticMatrix3}

lemma smul (h : Stf A) (r : 𝓡) : Stf (r • A) := ⟨h.1.smul _, by simp [h.2]⟩
lemma add (h : Stf A) (g : Stf B) : Stf (A + B) := ⟨h.1.add g.1, by simp [h.2, g.2]⟩
lemma sub (h : Stf A) (g : Stf B) : Stf (A - B) := ⟨h.1.sub g.1, by simp [h.2, g.2]⟩

lemma comm (h : Stf A) (z) : Stf (swivel z * A - A * swivel z) := by
  refine ⟨?_, by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, h.1.eq]
  simp [swivel, mul_add, add_mul, transpose_crossHat]
  abel

end Stf

lemma stf_dirDerivWithin {M : AsymptoticVector3 → AsymptoticMatrix3} (r : RegularAt M x)
    (h : ∀ᶠ y in 𝓝 x, Stf (M y)) (v) : Stf (dirDerivWithin univ v M x) := by
  constructor
  · exact (r.cdat v).isSymm (h.mono fun _ hy => hy.1)
  · have e : (fun y => (M y).trace) =ᶠ[𝓝 x] (fun _ => 0) := h.mono fun _ hy => hy.2
    rw [← (r.cdat v).trace.eqn, dirDerivWithin_univ, e.fderiv_eq]
    simp

/-- Infinitesimal similarity action: Jacobian transformation. -/
lemma swing_matrix (h : RegularAt F x) (z) :
    jacobianWithin univ (swing z F) x =
      (swivel z * jacobianWithin univ F x - jacobianWithin univ F x * swivel z) -
      dirDerivWithin univ (swivel z *ᵥ x + z.2.2) (jacobianWithin univ F) x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  unfold swing
  have e := ((HasRegularDerivAlongAt.const (swivel z)).mulVec (h.cdat (Pi.single i 1))).sub
    ((h.cjac.cdat _).mulVec
      (((HasRegularDerivAlongAt.const (swivel z)).mulVec .id).add (.const z.2.2)))
  rw [jacobianWithin_mulVec, e.eqn]
  simp only [Matrix.zero_mulVec, zero_add, add_zero, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    jacobianWithin_mulVec, h.dirDerivWithin_of_jacobianWithin]
  rw [h.dirDerivWithin_comm]
  abel

lemma swing_stf (r : RegularAt F x)
    (h : ∀ᶠ y in 𝓝 x, Stf (jacobianWithin univ F y)) (z) :
    Stf (jacobianWithin univ (swing z F) x) := by
  rw [swing_matrix r]
  exact (h.self_of_nhds.comm z).sub (stf_dirDerivWithin r.cjac h _)

public lemma swing_add (r : RegularAt F x) (s : RegularAt G x) (z) :
    swing z (F + G) x = swing z F x + swing z G x := by
  rw [swing, swing, swing, Pi.add_apply, jacobianWithin_add r.diff s.diff,
    Matrix.mulVec_add, Matrix.add_mulVec]
  abel

variable [p : Params]

public abbrev wing := {x : AsymptoticVector3 | ‖x‖ = ‖rSide‖}

/-- Convert field both in position and velocity units, and recenter
to CW side coordinates. -/
@[expose] public def beneath (F : AsymptoticVector3 → AsymptoticVector3) (x) :=
  rSide⁻¹ • F (ofSide x)

public lemma regular_side : Regular ofSide :=
  (RegularOn.const _).add ((RegularOn.const _).smul .id)

lemma beneath_regular (h : Regular F) : Regular (beneath F) :=
  (RegularOn.const _).smul (h.after regular_side)

variable [FarApart]

public lemma wing_open : IsOpen wing := by
  rw [show wing = Metric.sphere (0 : AsymptoticVector3) ‖rSide‖ by ext; simp [wing]]
  exact IsUltrametricDist.isOpen_sphere _ (by tfast)

lemma room_small (hx : x ∈ room) : ‖x‖ < 1 :=
  lt_of_le_of_lt hx (by tfast)

public lemma side_mem (hx : x ∈ room) : ofSide x ∈ wing :=
  Assembly.norm_of_disk (room_small hx)

public lemma side_jet (hx : x ∈ room) : JetBound room ofSide x ‖rSide‖ := by
  have id : JetBound room (fun x => x) x 1 :=
    JetBound.id (room_small hx).le fun _ h => (room_small h).le
  exact ((JetBound.const pSide).add ((JetBound.const rSide).smul id)).mono
    (by rw [Assembly.norm_pSide, mul_one, max_self])

lemma beneath_jac :
    jacobianWithin univ (beneath F) x = jacobianWithin univ F (ofSide x) := by
  unfold beneath ofSide
  rw [jacobianWithin_smul_left, jacobianWithin_on_affine, inv_smul_smul₀ (by tfast)]

lemma beneath_jet {A} (hx : x ∈ room) (j : JetBound sideDisk F (ofSide x) A) :
    JetBound room (beneath F) x A :=
  ((JetBound.const _).smul (j.comp_ball (side_jet hx))).mono
    (mul_le_of_le_one_left j.nonneg (by tfast))

public lemma swing_jet {A} (hx : x ∈ wing) (j : JetBound sideDisk F x A) (z) :
    JetBound sideDisk (swing z F) x (‖z‖ * A) := by
  have jac := j.cjac (r := ‖rSide‖) (by tfast) fun _ h => mem_closedBall_zero_iff.mp h
  refine (((JetBound.const _).mulVec j).sub (jac.mulVec
    (((JetBound.const _).mulVec (.id_box hx.le)).add (JetBound.const _)))).mono ?_
  trop [swivel_bound z, j.nonneg]

variable [HarmCol]

omit [FarApart] in
public lemma evalWide_regular :
    Regular (fun p : FieldsAt × AsymptoticVector3 => evalWide p.1 p.2) :=
  NearlyInternal.RegOn.ceval RegularOn.id.fst ((RegularOn.const _).smul RegularOn.id.snd)

omit [FarApart] in
lemma evalWide_stf (j) (x) : Stf (jacobianWithin univ (evalWide j) x) := by
  change Stf (jacobianWithin univ (fun y => ceval j (Rc⁻¹ • y)) x)
  rw [jacobianWithin_comp_smul]
  exact (stf_vac (cdiv_ceval ..) (ccurl_ceval ..)).smul _

public lemma evalWide_jet (j) (hx : x ∈ wing) :
    JetBound sideDisk (evalWide j) x ‖j‖ := by
  exact NearlyInternal.CJet.ceval (JetBound.const j)
    (((JetBound.const _).smul (.id_box hx.le)).mono (by tfast))

end

/-! ## Exact histories in the room

Exact wind equations for the aperture assay, with estimates. The
`Altimeter` formulation takes the input velocities as *functions of
position valued in càdlàg histories*, so we can just apply the
temporal primitives afterwards. Testing spatial jets through fixed
time slices is enough.

For this step we use the input data on a slightly enlarged time
interval (the harbour); this makes truncating to controlled histories
especially easy, including throughout both entire endpoint fibres.
-/

open Hyper
variable [p : Params]

/-- Transmission by histories depending nearly-internally on space. -/
def Wire (f : Tm → AsymptoticVector3 → AsymptoticVector3) := ∃ u : Dial, NearlyInternal u ∧
  ∀ t ∈ harbour, ∀ x, (u x) t = f t x

lemma Wire.add {f g} (h : Wire f) (k : Wire g) :
    Wire (fun t x => f t x + g t x) :=
  let ⟨_, nu, hu⟩ := h
  let ⟨_, nv, hv⟩ := k
  ⟨_, nu.add nv, fun t ht x => (MCad.add_apply ..).trans (by rw [hu t ht, hv t ht])⟩

section

variable {X : Type} {E : ℕ → Type} [NormedAddCommGroup X] [Model X E]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [NormedSpace 𝓡 X] [ModelNorm X E]

/-- Transmit from a source history. -/
lemma wire {f} (src : MCad X) (g : X × AsymptoticVector3 → AsymptoticVector3)
    (n : NearlyInternalOn g (range src ×ˢ univ))
    (e : ∀ t ∈ harbour, ∀ x, g (src t, x) = f t x) : Wire f := by
  have h (x : AsymptoticVector3) (t) : ((src.prod (.const x)) t) ∈
    range src ×ˢ (univ : Set AsymptoticVector3) := by
    rw [MCad.prod_apply]
    exact ⟨⟨_, rfl⟩, trivial⟩
  have v := MCad.ni_prod.after
    ((NearlyInternalOn.const src).prod (MCad.ni_const (X := AsymptoticVector3)))
  refine ⟨_, (MCad.niOn_post n).comp v (fun _ _ => h _), fun t ht x => ?_⟩
  rw [MCad.post_apply_of_mem n (h x), MCad.prod_apply, MCad.const_apply, e t ht]

/-- The Jacobian transmits as well: it's nearly-internal jointly in
the source slice and position, using the crude full-space jet price
(which isn't good enough on the wing). -/
lemma wire_turn (u : MCad X) (z : MCad CFrame3) {g : X → AsymptoticVector3 → AsymptoticVector3} {A P}
    (n : NearlyInternal (Function.uncurry g)) (hp : P ∈ 𝓝 0)
    (cost : ∀ t, Regular (g (u t)) ∧ ∀ x, JetBound P (g (u t)) x A) :
    Wire (fun t => swing (z t) (g (u t))) := by
  let v := z.prod u
  apply wire v (fun p => swing p.1.1 (g p.1.2) p.2)
  · let S := range v ×ˢ (univ : Set AsymptoticVector3)
    have h : NearlyInternalOn (fun p => g p.1.2 p.2) S := n.after
      (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)
    have c : ∀ s ∈ range v, Regular (g s.2) ∧ ∀ x, JetBound P (g s.2) x A := by
      rintro _ ⟨t, rfl⟩
      rw [MCad.prod_apply]
      exact cost t
    have j := NearlyInternalOn.jacobianWithin_cjet (W := range v) (f := fun s => g s.2) h
      (fun s hs => (c s hs).1) hp .univ (fun s hs x _ => (c s hs).2 x)
    have m := regular_swivel.ni.after ((NearlyInternalOn.id (S := S)).fst.fst)
    exact (m.mulVec h).sub
      (j.mulVec ((m.mulVec NearlyInternalOn.id.snd).add NearlyInternalOn.id.fst.fst.snd.snd))
  · intro t _ x
    dsimp only [v]
    rw [MCad.prod_apply]

end

lemma wire_emit (f) : Wire (ReturnCalibration.screen f) :=
  wire (SmTime.trace f) _ (SolX.evalLift_ni (by decide)).onSet fun _ _ _ => rfl

lemma wire_wide [HarmCol] {f} (h : Channel (Icc tLoad tBack) f) :
    Wire (fun t => evalWide (f t)) :=
  let ⟨u, e⟩ := h
  wire u _ evalWide_regular.ni.onSet fun _ ht x => congrArg (evalWide · x) (e ht)

lemma wire_swing {f} (b : AmbientField.Blend f) (z : MCad CFrame3) :
    Wire (fun t => swing (z t) (ReturnCalibration.screen f t)) :=
  wire_turn (SmTime.trace f) z (SolX.evalLift_ni (by decide))
    (Metric.closedBall_mem_nhds _ (Real.exp_pos _)) (fun _ => ⟨b.reg _, b.jet _⟩)

variable [FarApart]

/-- Spatial prices and exact vacuum. -/
structure Airy (F : AsymptoticVector3 → AsymptoticVector3) (A : ℝ) : Prop where
  reg : Regular F
  jet : ∀ x ∈ wing, JetBound sideDisk F x A
  vac : ∀ x ∈ wing, Stf (jacobianWithin univ F x)

namespace Airy
variable {F G : AsymptoticVector3 → AsymptoticVector3} {A B : ℝ}

omit [FarApart] in
lemma mono (h : Airy F A) (a : A ≤ B) : Airy F B :=
  ⟨h.reg, fun _ hx => (h.jet _ hx).mono a, h.vac⟩

omit [FarApart] in
lemma add (h : Airy F A) (g : Airy G B) : Airy (F + G) (max A B) where
  reg := h.reg.add g.reg
  jet _ hx := (h.jet _ hx).add (g.jet _ hx)
  vac x hx := by
    rw [jacobianWithin_add (h.jet _ hx).reg.diff (g.jet _ hx).reg.diff]
    exact (h.vac _ hx).add (g.vac _ hx)

lemma turn (h : Airy F A) (z) : Airy (swing z F) (‖z‖ * A) where
  reg := ((RegularOn.const _).mulVec h.reg).sub
    ((h.reg.cjac uniqueDiffOn_univ).mulVec
      (((RegularOn.const _).mulVec .id).add (.const _)))
  jet _ hx := swing_jet hx (h.jet _ hx) _
  vac _ hx := swing_stf (h.jet _ hx).reg ((wing_open.eventually_mem hx).mono h.vac) _

lemma eval [HarmCol] (j) : Airy (evalWide j) ‖j‖ where
  reg := by
    have g := evalWide_regular.after ((RegularOn.const j).prod (RegularOn.id (S := univ)))
    exact g
  jet _ hx := evalWide_jet _ hx
  vac _ _ := evalWide_stf _ _

end Airy

lemma ClearShell.airy [HarmCol] [HarmFrame] [HarmColShift] [HarmColOutgoing]
    {f} (h : ClearShell f) {t} (ht : t ∈ harbour) :
    Airy (ReturnCalibration.screen f t) seed where
  reg := h.blend.reg t
  jet _ hx := h.jet ht hx
  vac x hx := by
    obtain ⟨_, w, e⟩ := h.source _ ht
    rw [jacobianWithin_congr (e.eventuallyEq_of_mem (disk_open.mem_nhds hx.le))]
    refine stf_vac (congrFun w.div _) (w.curl _ ?_)
    apply col_lt (clen_nonneg _)
    rw [norm_clen, hx]; tfast

omit [FarApart] in
lemma time_buffer :
    ∃ l r, colRange times ⊆ Ico l r ∧ Ico l r ⊆ harbour := by
  obtain ⟨l, hl⟩ := exists_projectsTo tLoad
  obtain ⟨r, hr⟩ := exists_projectsTo tBack
  refine ⟨l, r, fun t h =>
    ⟨(hl.lt h.1.represents (load_lt_approach.trans_le h.2.1)).le,
      h.1.represents.lt hr (h.2.2.trans_lt watch.pack_back)⟩, ?_⟩
  rintro t ⟨hl', hr'⟩
  have h := hl.moderate.between hr.moderate hl' hr'.le
  exact ⟨h, hl.le h.represents hl', h.represents.le hr hr'.le⟩

/-- Cut off before leaving the times of good control, then read
in side units. Every slice now has good spatial jet bounds, so we
get them for the history. -/
lemma Wire.dial {F : Tm → AsymptoticVector3 → AsymptoticVector3} (w : Wire F)
    (h : ∀ t ∈ harbour, Airy (F t) old) :
    ∃ u : Dial, Dial.Ok u ∧ ∀ t ∈ colRange times, ∀ x ∈ room,
      F t (ofSide x) = rSide • (u x) t := by
  obtain ⟨l, r, incl, s⟩ := time_buffer
  obtain ⟨g, ng, e⟩ := w
  let u : Dial := fun x => rSide⁻¹ • MCad.segment l r (g (ofSide x))
  have ein {t} (ht : t ∈ Ico l r) : (fun x => (u x) t) = beneath (F t) := by
    funext x
    simp only [u, MCad.smul_apply, MCad.segment_apply, ite_eq_left ht, e t (s ht)]
    rfl
  have jets (t) : Regular (fun x => u x t) ∧ ∀ x ∈ room, JetBound room (fun x => u x t) x old := by
    by_cases ht : t ∈ Ico l r
    · rw [ein ht]
      exact ⟨beneath_regular (h t (s ht)).reg, fun _ hx =>
        beneath_jet hx ((h t (s ht)).jet _ (side_mem hx))⟩
    · simp only [u, MCad.smul_apply, MCad.segment_apply, ite_eq_right ht, smul_zero]
      exact ⟨.const _, fun _ _ => (JetBound.const _).mono (by rw [norm_zero]; tfast)⟩
  have vac t (ht : t ∈ colRange times) x (hx : x ∈ room) :
      Stf (jacobianWithin univ (fun y => u y t) x) := by
    have a := h t (s (incl ht))
    rw [ein (incl ht), beneath_jac]
    exact a.vac _ (side_mem hx)
  have reg : RegularOn u room := by
    have n : NearlyInternal u :=
      (NearlyInternalOn.const _).smul
        (NearlyInternalOn.segment (ng.after regular_side.ni) (.const _) (.const _))
    have p : 0 < wi 0.0085 := Real.exp_pos _
    refine MCad.regularOn_of_slices ?_ p p n.onSet
      (fun t => (jets t).1.onSet)
      (fun t _ hx => ((jets t).2 _ hx).mono_set fun _ hy => mem_closedBall_zero_iff.mp hy)
    intro x hx y hy
    exact um_pass (mem_ball_iff_norm.mp hy).le hx
  refine ⟨u, ⟨reg, fun _ hx =>
    MCad.cjet_of_slices (reg.regAt (isOpen_room.mem_nhds hx)) (fun t => (jets t).2 _ hx),
    fun _ ht _ hx => (vac _ ht _ hx).1, fun _ ht _ hx => (vac _ ht _ hx).2⟩, ?_⟩
  intro t ht x _
  rw [congrFun (ein (incl ht)) x, beneath, smul_inv_smul₀ (by tfast)]

open Score

omit [FarApart] in
lemma harbour_tick {t} (h : t ∈ harbour) : ‖t.col‖ ≤ 1 :=
  gap_upper ((neg_one_lt_zero.trans watch.load_pos).le.trans h.2.1) (h.2.2.trans watch.back_one.le)

variable [Beacon] [Score]

omit [FarApart] in
lemma harbour_regular (r : Dossier) : Channel (Icc tLoad tBack) r.regular := by
  have t := load_lt_approach.le.trans (approach_pack.le.trans watch.pack_back.le)
  rw [← uIcc_of_le t]
  exact ((channel _).add ((Channel.curve r.regular_age.ni.onSet).smul (channel _))).add
    ((Channel.curve r.regular_rate.ni.onSet).smul (channel _))

omit [FarApart] in
public lemma Dossier.channel_regular (r : Dossier) : Channel times r.regular :=
  (harbour_regular r).mono (Icc_subset_Icc load_lt_approach.le watch.pack_back.le)

variable [Tests.Cuts] [Registry] [Beacon.Price] [Score.Valid] [Capacity] [Scheme]
variable [HarmCol] [HarmFrame] [HarmColShift] [HarmColOutgoing]

attribute [local trop_rule] MCad.norm_apply_le

/-- The exact data allow an Altimeter: first transmit the velocities
as histories, then apply `Wire.dial` with the improved prices. -/
public lemma Dossier.Sound.receive {r : Dossier} (h : r.Sound) : ∃ z, r.Facing z := by
  have wind : Wire r.velocity := (wire_wide (channel H)).add (BeaconRegistration.wire_emit _)
  have dot : Wire r.variation := ((wire_wide (harbour_regular r)).add
    (BeaconRegistration.wire_emit _)).add (wire_swing h.nominal.blend r.pose)
  have wind_air t (ht : t ∈ harbour) : Airy (r.velocity t) old :=
    ((Airy.eval (H t)).add (h.nominal.airy ht)).mono (by trop [Valid.H_norm])
  have dot_air t (ht : t ∈ harbour) : Airy (r.variation t) old :=
    (((Airy.eval (r.regular t)).add (h.probe.airy ht)).add
      ((h.nominal.airy ht).turn (r.pose t))).mono (by trop [h.pose, h.regular (harbour_tick ht)])
  obtain ⟨u, au, bu⟩ := wind.dial wind_air
  obtain ⟨v, av, bv⟩ := dot.dial dot_air
  exact ⟨⟨u, v⟩, ⟨au, av⟩, bu, bv⟩

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
