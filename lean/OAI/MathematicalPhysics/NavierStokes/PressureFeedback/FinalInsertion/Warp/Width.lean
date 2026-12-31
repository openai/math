module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Leader
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.Tropical.Matrix
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Lens
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.PhaseRuleAndSignalFeed
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Sound
import Mathlib.LinearAlgebra.Matrix.SchurComplement


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion.Warp

open Analysis.AsymptoticField
open Set Filter
open Real (exp)
open Matrix (vecMulVec)
open scoped Topology Matrix Matrix.Norms.Elementwise FastCol
open scoped MatRules ShearAmplifier.Estimates

open Cadence Leader
open VR (bill κ)
open BufferedCylinder (Day Hall)

variable [Scale]

/-! ## Geometric inputs -/

section
/-- Final wavevector on a station (vertical component one). -/
def k [Params] (s : Station) : AsymptoticVector3 := mk3 (-ShearAmplifier.α₂ • s.e) 1

/-- Horizontal sensing of a slip. -/
def sense [Params] (s : Station) (l : AsymptoticVector3) :=
  ShearAmplifier.probe * (s.e ⬝ᵥ hor l)

/-- Frequency k turned by cofactor of F. -/
def turn (F : AsymptoticMatrix3) (v : AsymptoticVector3) :=
  F.adjugate.transpose *ᵥ v

abbrev spin (z : VR.Pt) (a : 𝓡) := (z.1, z.2.1, z.2.2 + Pi.single VR.last a)

variable [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

/-- One-point tilt and deep smallness for the slip. -/
structure Tilt (s : Station) (t : 𝓡) (F J : AsymptoticMatrix3) (l : AsymptoticVector3) : Prop where
  factor : J = F * (1 + Matrix.vecMulVec l (k s))
  polar : k s ⬝ᵥ l = 0
  tilt : ‖sense s l‖ * ‖turn F (k s)‖ ≤ bill 760 * ‖turn F (asymptoticUnitVec 2)‖
  deep : t ∈ (LaunchDepth.Track.pairBand t2) nodeV →
    ‖F *ᵥ l‖ * ‖turn F (k s)‖ ≤ (bill 703)⁻¹

/-- Geometry input for the static motion. `F` before last,
`J` at last; on any port station. -/
structure Suitable [LaunchLabels.Address] [Material.Farm]
    (s : Station) (F J : VR.Pt → AsymptoticMatrix3) : Prop where
  tilt (z) : z ∈ VR.scope slab s.U → ∃ l, Tilt s z.1 (F z) (J z) l
  relative (z) : z ∈ VR.scope slab s.U →
    ∀ y ∈ VR.scope slab s.U,
      y.1 = z.1 → y.2.1 2 = z.2.1 2 →
      ‖y.2.1 - z.2.1‖ ≤ (κ 0.981)⁻¹ → ‖y.2.2 - z.2.2‖ ≤ (κ 0.981)⁻¹ →
      ‖F y * (F z)⁻¹‖ ≤ 1

variable [LaunchLabels.Address] [Material.Farm] [Room] [Marker]

/-- All station inputs: relative geometry plus prefix period
averaging and pointwise prices. -/
structure Seen (s : Station) (F J : VR.Pt → AsymptoticMatrix3) : Prop extends Suitable s F J where
  volume (z) : z ∈ VR.scope slab s.U → (F z).det = 1
  price (z) : z ∈ VR.scope slab s.U → max ‖F z‖ ‖J z‖ ≤ bill 813
  invariant (z) : z ∈ VR.scope slab s.U → ∀ a, F (spin z a) = F z
  probe (z) : z ∈ VR.scope slab s.U → ∀ a, F (VR.cycle z a) = F z ∧ J (VR.cycle z a) = J z
  mean (z) : z ∈ VR.scope slab s.U → intervalIntegral 0 1 (fun a => J (spin z a)) = F z
  support (z) : z ∈ VR.scope slab s.U → J z ≠ F z →
    z.2.1 ∈ yard 7.2 ∩ litPort 0.9

/-- Station inputs everywhere needed for the static shift. -/
def Visible (c : Columns) : Prop :=
  ∀ s : Station, s.isPort = true →
    Seen s (fun z => (read c 16 z).1) (fun z => (read c 17 z).1)

end

/-! ## Pointwise projection through the prefix frame -/

section
def normal (F : AsymptoticMatrix3) := turn F (asymptoticUnitVec 2)

def foot (F J : AsymptoticMatrix3) := (J - F) *ᵥ asymptoticUnitVec 2

/-- Normal rejection term, measured in the image. -/
def reject (v u : AsymptoticVector3) := ((v ⬝ᵥ u) / (v ⬝ᵥ v)) • v

/-- Horizontal slip, linear at fixed background. -/
def piece (F J : AsymptoticMatrix3) := F.adjugate *ᵥ (foot F J - reject (normal F) (foot F J))

attribute [scoped trop_rule] norm_asymptoticUnitVec norm_hor_le norm_mk3 norm_vecMulVec_le

variable {F J : AsymptoticMatrix3}

lemma unit (hF : F.det = 1) : IsUnit F.det := hF.symm ▸ isUnit_one
lemma turn_mul (hF : F.det = 1) (x : AsymptoticVector3) : turn F x ᵥ* F = x := by
  rw [turn, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Matrix.adjugate_mul, hF,
    one_smul, Matrix.vecMul_one]

lemma turn_dot (hF : F.det = 1) (x y : AsymptoticVector3) : turn F x ⬝ᵥ (F *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, turn_mul hF]

lemma normal_low (hF : F.det = 1) : 1 ≤ ‖normal F‖ * ‖F‖ := by
  simpa [normal, turn_mul hF, norm_asymptoticUnitVec] using norm_vecMul_le F (normal F)

lemma normal_pos (hF : F.det = 1) : 0 < ‖normal F‖ := by trop [normal_low hF]

lemma nz (hF : F.det = 1) : normal F ⬝ᵥ normal F ≠ 0 := by
  rw [← norm_pos_iff, norm_dotProduct_self]
  exact pow_pos (normal_pos hF) _

lemma normal_le (hF : F.det = 1) (hJ : J.det = 1) (h : ‖J * F⁻¹‖ ≤ 1) :
    ‖normal F‖ ≤ ‖normal J‖ := by
  have eq : normal F = normal J ᵥ* (J * F⁻¹) := by
    rw [← Matrix.vecMul_vecMul, normal, normal, turn_mul hJ, turn,
      Matrix.mulVec_transpose, Matrix.inv_def, hF, Ring.inverse_one, one_smul]
  rw [eq]
  trop [norm_vecMul_le (J * F⁻¹) (normal J), h]

lemma flat (hF : F.det = 1) : piece F J 2 = 0 := by
  have : asymptoticUnitVec 2 ⬝ᵥ piece F J = 0 := by
    rw [piece, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change normal F ⬝ᵥ _ = _
    rw [dotProduct_sub, reject, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ (nz hF), sub_self]
  simpa [asymptoticUnitVec] using this

lemma piece_self (F : AsymptoticMatrix3) : piece F F = 0 := by simp [piece, foot, reject]

@[scoped trop_rule]
lemma reject_le (x y : AsymptoticVector3) : ‖reject x y‖ ≤ ‖y‖ := by
  unfold reject
  trop [norm_dotProduct_self x]

variable [p : Params] {s : Station}

lemma price [Separated p] (h : max ‖F‖ ‖J‖ ≤ bill 813) : ‖piece F J‖ ≤ bill 813.2 := by
  unfold piece foot
  trop [h]

lemma sense_eq (s : Station) (x : AsymptoticVector3) :
    sense s x = ShearAmplifier.theta * (x 2 - k s ⬝ᵥ x) := by
  rw [sense, k, dotProduct_hor, hor_mk3, mk3_two, one_mul,
    sub_add_cancel_right, smul_dotProduct, smul_eq_mul, neg_mul, neg_neg,
    ← mul_assoc, ShearAmplifier.α₂, mul_div_cancel₀ _ ShearAmplifier.theta_pos.ne']

lemma k_norm [Separated p] (h : ‖s.e‖ = 1) : ‖k s‖ ≤ 1 := by unfold k; trop [h]

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Encore] [Act] {t a : 𝓡} {l : AsymptoticVector3}

namespace Tilt
variable (h : Tilt s t F J l)
include h

lemma image : foot F J = F *ᵥ l := by
  rw [foot, h.factor, mul_add, mul_one, add_sub_cancel_left, ← Matrix.mulVec_mulVec,
    Matrix.vecMulVec_mulVec]
  simp [asymptoticUnitVec, k]

lemma det (hF : F.det = 1) : J.det = 1 := by
  rw [h.factor, Matrix.det_mul, hF, one_mul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, h.polar, add_zero]

lemma carrier (hF : F.det = 1) : k s ᵥ* J⁻¹ = turn F (k s) := by
  have eq : turn F (k s) ᵥ* J = k s := by
    rw [h.factor, ← Matrix.vecMul_vecMul, turn_mul hF, Matrix.vecMul_add,
      Matrix.vecMul_one, Matrix.vecMul_vecMulVec, h.polar, zero_smul, add_zero]
  exact (congrArg (· ᵥ* J⁻¹) eq.symm).trans (by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (unit (h.det hF)), Matrix.vecMul_one])

/-- Price of rejection times turned frequency. -/
lemma reject_cost (hF : F.det = 1) :
    ‖F *ᵥ (l - piece F J)‖ * ‖turn F (k s)‖ * ‖ShearAmplifier.theta‖ ≤ bill 760 := by
  rw [Matrix.mulVec_sub, piece, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hF, one_smul,
    Matrix.one_mulVec, h.image, sub_sub_cancel, reject]
  have test := h.tilt
  rw [sense_eq, h.polar, sub_zero] at test
  have d : normal F ⬝ᵥ (F *ᵥ l) = l 2 := by
    rw [normal, turn_dot hF]
    simp [asymptoticUnitVec]
  rw [d]
  change _ ≤ bill 760 * ‖normal F‖ at test
  trop [test, norm_dotProduct_self (normal F)]

lemma sense_cost (hF : F.det = 1) : ‖sense s (piece F J)‖ ≤ bill 760 := by
  rw [sense_eq, flat hF, ← h.polar, ← dotProduct_sub, ← turn_dot hF]
  trop [h.reject_cost hF]

end Tilt

lemma taper (h : Taper a t) : ‖a‖ ≤ 1 := by
  rcases h with rfl | ⟨_, ha, hb⟩
  · exact norm_one.le
  exact (norm_mono ha hb).trans_eq norm_one

namespace Tilt

variable [Separated p] (h : Tilt s t F J l)
include h

lemma taper_cost (hF : F.det = 1) (ha : Taper a t) :
    ‖F *ᵥ (l - a • piece F J)‖ * ‖turn F (k s)‖ ≤ (bill 703)⁻¹ := by
  have cheap := h.reject_cost hF
  have ha' := taper ha
  rcases ha with rfl | ⟨ht, _⟩
  · rw [one_smul]; trop [cheap]
  rw [show l - a • piece F J = (1 - a) • l + a • (l - piece F J) by
    rw [sub_smul, one_smul, smul_sub]; abel,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  trop [cheap, ha', h.deep ht]

/-- Smallness in post-frame relative coordinates. -/
lemma flatten (hF : F.det = 1) (ha : Taper a t) :
    ‖F * (1 + vecMulVec (a • piece F J) (k s)) * J⁻¹ - 1‖ ≤ (bill 703)⁻¹ := by
  have eq : J - F * (1 + vecMulVec (a • piece F J) (k s)) =
      F * vecMulVec (l - a • piece F J) (k s) := by
    conv => lhs; lhs; rw [h.factor]
    rw [← mul_sub, add_sub_add_left_eq_sub, Matrix.sub_vecMulVec]
  rw [norm_sub_rev]
  conv => lhs; arg 1; lhs; rw [← Matrix.mul_nonsing_inv _ (unit (h.det hF))]
  rw [← sub_mul, eq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, h.carrier hF]
  trop [h.taper_cost hF ha]
end Tilt

end

variable [Separated p]

def Small (A : AsymptoticMatrix3) := ‖A - 1‖ ≤ (bill 702)⁻¹

namespace Small
variable {A B : AsymptoticMatrix3}

lemma det (h : Small A) : ‖A.det - 1‖ ≤ (bill 702)⁻¹ := by
  unfold Small at h
  rw [← Matrix.det_one (n := Fin 3)]
  trop [h]

lemma vol (h : Small A) : ‖A.det‖ = 1 := by trop [h.det]

lemma unit (h : Small A) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [h.vol]; exact zero_lt_one))

lemma inv (h : Small A) : Small A⁻¹ := by
  have d := h.vol
  have eq : A⁻¹ - 1 = (1 - A) * A⁻¹ := by rw [sub_mul, one_mul, Matrix.mul_nonsing_inv _ h.unit]
  unfold Small at *
  rw [eq]
  rw [norm_sub_rev] at h
  trop [h, d]

lemma mul (h : Small A) (k : Small B) : Small (A * B) := by
  unfold Small at *
  rw [← one_mul (1 : AsymptoticMatrix3)]
  trop [h, k]
end Small

/-- Shift price and relative comparison with the prefix frame.
`F` prefix, `J` post-final, `H` Jacobian of shift. -/
structure Post (F J H : AsymptoticMatrix3) : Prop where
  vol : F.det = 1
  det : J.det = 1
  cheap : Small (F * H * J⁻¹)
  price : ‖H‖ ≤ bill 814

variable {H : AsymptoticMatrix3}

omit [Separated p] in
lemma Post.coin (h : Post F J H) : (F * H * J⁻¹).det = H.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, h.vol, h.det]
  simp

lemma Post.fee (h : Post F J H) :
    ‖H‖ ≤ bill 814 ∧ ‖H.det - 1‖ ≤ (bill 702)⁻¹ := by
  rw [← h.coin]
  exact ⟨h.price, h.cheap.det⟩

lemma Post.move {F' J' H' : AsymptoticMatrix3} (h : Post F J H) (h' : Post F' J' H')
    (cost : Small (F' * F⁻¹)) :
    ‖(J' * H'⁻¹ - J * H⁻¹) * (J * H⁻¹)⁻¹‖ ≤ (bill 702)⁻¹ := by
  have u := h.cheap.unit
  rw [h.coin] at u
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ u,
    sub_mul, mul_assoc J, ← mul_assoc H⁻¹, Matrix.nonsing_inv_mul _ u, one_mul,
    Matrix.mul_nonsing_inv _ (unit h.det)]
  have c := h'.cheap.inv.mul (cost.mul h.cheap)
  rw [mul_assoc F H, mul_assoc F' F⁻¹, ← mul_assoc F⁻¹,
    Matrix.nonsing_inv_mul _ (unit h.vol), one_mul] at c
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ (unit h'.det), ← mul_assoc J',
    mul_assoc _ F'⁻¹, ← mul_assoc F'⁻¹, Matrix.nonsing_inv_mul _ (unit h'.vol), one_mul] at c
  exact c

private lemma actual {H₀ : AsymptoticMatrix3} (hj : J.det = 1) (h : max ‖F‖ ‖J‖ ≤ bill 813)
    (e : ‖H - H₀‖ ≤ (bill 824)⁻¹)
    (c : ‖F * H₀ * J⁻¹ - 1‖ ≤ (bill 703)⁻¹) :
    Small (F * H * J⁻¹) := by
  rw [Small, ← sub_add_sub_cancel _ (F * H₀ * J⁻¹), ← sub_mul, ← mul_sub]
  trop [c, h, e, congrArg norm hj]

lemma post [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] {t a : 𝓡}
    (h : ∃ l, Tilt s t F J l) (hF : F.det = 1)
    (hp : max ‖F‖ ‖J‖ ≤ bill 813) (he : ‖s.e‖ = 1) (ha : Taper a t)
    (e : ‖H - (1 + vecMulVec (a • piece F J) (k s))‖ ≤ (bill 824)⁻¹) :
    Post F J H := by
  obtain ⟨l, h⟩ := h
  have d := h.det hF
  refine ⟨hF, d, actual d hp e (h.flatten hF ha), ?_⟩
  trop [e, price hp, k_norm he, taper ha]

end

/-! ## Work widths -/

variable [p : Params]

/-- Line-direction width available for `F`, `J`. -/
abbrev wide := dirs (p.B 1200) (bill 815)
/-- Narrower in time and vertical; for the post-shift estimates. -/
abbrev narrow := dirs (p.B 2000) (bill 822)

variable [Separated p]

lemma narrow_wide : narrow ⊆ wide :=
  fun _ ⟨ht, hx, hz, ha⟩ => ⟨by trop [ht], hx, by trop [hz], ha⟩

lemma meet : dirs (p.B 2000) (bill 875) ⊆ narrow :=
  fun _ ⟨ht, hx, hz, ha⟩ => ⟨ht, hx, by trop [hz], ha⟩

variable {z y v : VR.Pt}

lemma label_small (hv : v ∈ wide) : ‖v.2.1‖ ≤ (κ 0.981)⁻¹ := by
  rw [norm_asymptoticVector3]
  trop [hv.2.1, hv.2.2.1]

omit [Separated p] in
lemma dirs_smul {b z' : ℝ} (hv : v ∈ dirs b z') {a : 𝓡} (ha : ‖a‖ ≤ 1) :
    a • v ∈ dirs b z' := by
  rcases hv with ⟨ht, hx, hz, hθ⟩
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · simp only [Prod.smul_fst]
    trop [ht, ha]
  · simp only [Prod.smul_snd, Prod.smul_fst, map_smul]
    trop [hx, ha]
  · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply]
    trop [hz, ha]
  · simp only [Prod.smul_snd, Pi.smul_apply]
    trop [hθ i, ha]

lemma narrow_nhds : narrow ∈ 𝓝 0 := by
  apply mem_of_superset (Metric.closedBall_mem_nhds (0 : VR.Pt) (show 0 < (bill 2000)⁻¹ by trop []))
  intro v hv
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hv
  refine ⟨by trop [hv.1], by trop [hv.2.1],
    by trop [hv.2.1, norm_le_pi_norm v.2.1 (2 : Fin 3)], ?_⟩
  intro i
  apply (norm_le_pi_norm _ _).trans (hv.2.2.trans ?_)
  unfold VR.angular; split_ifs <;> trop []

omit [Separated p] in
lemma rev (h : y - z ∈ narrow) : z - y ∈ narrow := by
  simpa using dirs_smul h (a := -1) (by simp)

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [LaunchLabels.Address] [Material.Farm]

abbrev site (s : Station) := VR.scope slab s.U
abbrev field := VR.scope slab (yard 8)

abbrev Fabric := VR.Pt → AsymptoticMatrix3

structure Styled (s : Station) (F : Fabric) : Prop where
  reg : RegularOn F (site s)
  period (i) (z : VR.Pt) : z ∈ site s → F (z + SymbolAlgebra.ea i) = F z
  jet : ∃ C, ∀ z ∈ site s, JetBound wide F z C

/-- Workspace on one port station: `Seen` plus regularity of both frames. -/
structure Bed [Marker] (s : Station) (F J : Fabric) : Prop extends Seen s F J where
  port : s.isPort = true
  before : Styled s F
  after : Styled s J
  step (z : VR.Pt) : z ∈ site s → ∀ v ∈ wide, z + v ∈ site s

def Installed [Marker] (F J : Fabric) :=
  ∀ s : Station, s.isPort = true → Bed s F J

section region
omit [Separated p]

variable {s : Station}

lemma site_field : site s ⊆ field :=
  fun _ hz => ⟨hz.1, yard_mono (by norm_num) hz.2.1.1, trivial⟩

omit [LaunchLabels.Address] [Material.Farm] in
lemma open_slab : OpenRep slab :=
  Ports.hours_openRep.inter (LaunchDepth.Track.open_path t2 _)

lemma open_site [StationLaw] (s) : OpenRep (site s) :=
  open_slab.prod ((StationLaw.openU s).prod .univ)

end region

lemma Bed.region [Marker] {s : Station} {F J : Fabric} (b : Bed s F J) :
    DiscRegion 𝓡 (site s) narrow where
  nhds := narrow_nhds
  add_smul _ _ hz hv _ ha :=
    b.step _ hz _ (narrow_wide (dirs_smul hv ha.le))

section setup

open PortEnvironment

variable [Room] [Location]

omit [Separated p] in
private lemma times : Room.world.U = slab := Location.U

omit [Separated p] in
private lemma fits [StationLaw] {s} : site s ⊆ Room.world.S := by
  intro z hz
  rw [Room.world.mem_S, times, Location.W]
  refine ⟨hz.1, (site_field hz).2.1, ?_⟩
  exact mem_iUnion.mpr ⟨s.slot, StationLaw.sector s hz.2.1.2⟩

private lemma goes [StationLaw] (w : Room.world.OK) {s} (hz : z ∈ site s)
    (hv : v ∈ wide) : z + v ∈ site s := by
  refine ⟨?_, StationLaw.stableU s ?_ ?_ hz.2.1, trivial⟩
  · rw [← times]
    exact w.u_add (times.symm ▸ hz.1) (by rw [Location.bt]; trop [hv.1])
  · simpa using (label_small hv).trans (show _ ≤ exp (-p.B 281) by trop [])
  · simpa using hv.2.2.1.trans_lt (show _ < exp (-p.B 800) by trop [])

variable [GridOK]

private lemma feeds : wide ⊆ Room.world.dirs := by
  intro v hv
  apply Gallery.dirs_floor
  refine ⟨by rw [Location.bt]; trop [hv.1], hv.2.1, hv.2.2.1.trans ?_, hv.2.2.2⟩
  unfold VR.flashRate
  trop [GridOK.v.hi, GridOK.v.lo]

variable [StationLaw]

private lemma styled {F : Fabric} {s} (h : Room.world.Nice F) :
    Styled s F where
  reg := h.reg.mono fits
  period i z hz := h.loops i z (fits hz)
  jet := by
    obtain ⟨C, j⟩ := h.jet
    exact ⟨C, fun _ hz => (j _ (fits hz)).mono_set feeds⟩

/-- Inherit frame symbol laws from the room where we read the columns. -/
lemma install [Marker] (w : Room.world.OK) (c : Columns)
    (h : Visible c) :
    Installed (fun z => (read c 16 z).1) (fun z => (read c 17 z).1) :=
  fun s p => {
    toSeen := h s p
    port := p
    before := styled (w.nice_mat (c 16).1)
    after := styled (w.nice_mat (c 17).1)
    step := fun _ hz _ hv => goes w hz hv
  }

end setup

end

/-! ### Splitting widths -/

lemma split_narrow (h : y - z ∈ narrow) :
    ∃ (a : 𝓡) (v : VR.Pt), ‖a‖ ≤ (bill 820)⁻¹ ∧ v ∈ wide ∧
      let q := y + a • v
      q.1 = z.1 ∧ q.2.1 2 = z.2.1 2 ∧
      ‖q.2.1 - z.2.1‖ ≤ (κ 0.981)⁻¹ ∧ q.2.2 = y.2.2 := by
  rcases h with ⟨ht, hx, hz, _⟩
  let a := cpowN (-p.B 820)
  have ha : ‖a‖ = (bill 820)⁻¹ := by unfold a; trop []
  let q : VR.Pt := (z.1, mk3 (hor y.2.1) (z.2.1 2), y.2.2)
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub] at ht hx hz
  refine ⟨a, a⁻¹ • (q - y), ha.le, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, fun i => ?_⟩
    · simp [q]
      rw [norm_sub_rev]
      trop [ha, ht]
    · simp [q]
      trop []
    · simp [q]
      rw [norm_sub_rev]
      trop [ha, hz]
    · simp [q]
      trop [VR.angular_pos i]
  · rw [smul_inv_smul₀ (cpowN_pos _).ne', add_sub_cancel]
    refine ⟨rfl, rfl, ?_, rfl⟩
    rw [norm_asymptoticVector3]
    simpa [q] using hx

lemma angle_split (h : y - z ∈ narrow) :
    ∃ a, ‖(y.2.2 + Pi.single VR.last a) - z.2.2‖ ≤ (κ 0.981)⁻¹ := by
  refine ⟨z.2.2 VR.last - y.2.2 VR.last, (pi_norm_le_iff_of_nonneg (by trop [])).mpr fun i => ?_⟩
  by_cases hi : i = VR.last
  · subst i; simp
    trop []
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
  refine (h.2.2.2 i).trans ?_
  rw [VR.angular, ite_eq_right hi]
  split <;> trop []

lemma change_line (ht : y.1 = z.1) (h : Change z.2.1 y.2.1 z.2.2 y.2.2) :
    ∃ (r a : 𝓡) (v : VR.Pt), ‖a‖ ≤ (bill 777)⁻¹ ∧ v ∈ narrow ∧
      z + a • v = VR.cycle y r := by
  let a := cpowN (-p.B 777)
  have ha : ‖a‖ = (bill 777)⁻¹ := by unfold a; trop []
  let r := z.2.2 VR.probe - y.2.2 VR.probe
  refine ⟨r, a, a⁻¹ • (VR.cycle y r - z), ha.le, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, fun i => ?_⟩
    · simp [VR.cycle, ht]
      trop []
    · change ‖hor (a⁻¹ • (y.2.1 - z.2.1))‖ ≤ _
      trop [ha, h.width]
    · simp [VR.cycle, h.vert]
      trop []
    · by_cases hi : i = VR.probe
      · subst i; simp [VR.cycle, r]
        trop [VR.angular_pos VR.probe]
      have cost := h.angles i hi
      simp [VR.cycle, hi, VR.angular]
      unfold VR.Footage.changeRate at cost
      split_ifs at cost ⊢ <;> trop [ha, cost]
  · rw [smul_inv_smul₀ (cpowN_pos _).ne', add_sub_cancel]

/-! ### Relative interpolation -/

namespace Bed

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [LaunchLabels.Address] [Material.Farm]
  [StationLaw] [Marker]
variable {F J : Fabric} {s : Station} (b : Bed s F J)
include b

omit [StationLaw] [Separated p] in
lemma reach (hz : z ∈ site s) (hv : v ∈ wide) (a : 𝓡) (ha : ‖a‖ < 1) :
    z + a • v ∈ site s := b.step _ hz _ (dirs_smul hv ha.le)

omit [Separated p] in
lemma line {f} (h : Styled s f) (hz : z ∈ site s) (hv : v ∈ wide) :
    Disc (fun a : 𝓡 => f (z + a • v)) := by
  obtain ⟨C, j⟩ := h.jet
  exact (BDisc.of_cjet_line (open_site _).isOpen h.reg j hv (b.reach hz hv)).disc

local instance : CompleteSpace AsymptoticMatrix3 := FiniteDimensional.complete 𝓡 _

/-- Relative bound at the analysis widths: split off vertical and time,
where narrow directions are tiny compared with wide, then use the
input bound (final angle immaterial). -/
lemma rel (hz : z ∈ site s) (hy : y ∈ site s) (h : y - z ∈ narrow) :
    ‖F y * (F z)⁻¹‖ ≤ 1 := by
  obtain ⟨r, ha⟩ := angle_split h
  obtain ⟨a, v, tiny, hv, time, vert, label, eq⟩ := split_narrow h
  have small : ‖a‖ < 1 := by trop [tiny]
  let q := y + a • v
  have hq : q ∈ site s := b.reach hy hv a small
  have cost : ‖F q * (F z)⁻¹‖ ≤ 1 := by
    rw [← b.invariant q hq r]
    refine b.relative z hz _ ⟨hq.1, hq.2.1, trivial⟩ time vert label ?_
    change ‖q.2.2 + _ - _‖ ≤ _
    rw [eq]; exact ha
  have vs : ‖F y - F q‖ ≤ ‖a‖ * bill 813 := by
    have D : BDisc (fun a : 𝓡 => F (y + a • v)) (bill 813) :=
      (b.line b.before hy hv).bdisc fun _ ht =>
        le_of_max_le_left (b.price _ (b.reach hy hv _ ht))
    simpa [q] using D.norm_sub_le (x := 0) (by simp) small
  rw [← sub_add_cancel (F y) (F q), add_mul]
  trop [cost, vs, tiny, b.price z hz, congrArg norm (b.volume z hz)]

lemma tight (hz : z ∈ site s) (hy : y ∈ site s) (ht : y.1 = z.1)
    (h : Change z.2.1 y.2.1 z.2.2 y.2.2) :
    Small (F y * (F z)⁻¹) := by
  obtain ⟨r, a, v, tiny, hv, e⟩ := change_line ht h
  have D : BDisc (fun a : 𝓡 => F (z + a • v) * (F z)⁻¹) 1 :=
    ((b.line b.before hz (narrow_wide hv)).matMul (.const _)).bdisc fun _ ht =>
      b.rel hz (b.region.add_smul hz hv ht) (by simpa using dirs_smul hv ht.le)
  have small : ‖a‖ < 1 := by trop [tiny]
  have c := D.norm_sub_le small (y := 0) (by simp)
  rw [e, (b.probe _ hy _).1, zero_smul, add_zero,
    Matrix.mul_nonsing_inv _ (unit (b.volume z hz)), sub_zero, mul_one] at c
  exact c.trans (by trop [tiny])

end Bed
end PressureFeedback.FinalInsertion.Warp

end

end OAI.MathematicalPhysics.NavierStokes
