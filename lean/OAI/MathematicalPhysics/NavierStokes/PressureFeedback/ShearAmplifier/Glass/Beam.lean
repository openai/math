module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Theory
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Arena
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.MVT


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Glass

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Estimates FastMatrix
open PlaneKinematics Sharp KernelSynthesis PressureLaw

-- Calibrate lemmas under common hypotheses throughout each stage.

variable [Scale]

/-! ## Clock estimates -/
section

variable [p : Params]

/-- Multiplicative band: quantity, target size, tolerance. -/
abbrev Band (x r m : ℝ) : Prop :=
  r / m ≤ x ∧ x ≤ r * m

/-- Parking depth. -/
abbrev P := Real.exp (0.205 * p.B 800 - p.B 720)

/-- Price itinerary and short sleeve landmarks. We needn't differentiate
the depth price `R`; we have residence on swings by `visits`,
and ordering and price information about the landmarks.
We have road before launch too. -/
class Trip where
  /-- Working interval, open. -/
  road : Set 𝓡
  R : 𝓡 → ℝ
  launch : 𝓡
  turn : 𝓡
  /-- End of the excursion, recoil top. -/
  crest : 𝓡
  /-- Start of pressure testing. -/
  gate : 𝓡

  open_road : IsOpen road
  ord : road.OrdConnected
  launch_mem : launch ∈ road
  finish_mem : finish ∈ road
  unit (t) : t ∈ road → ‖t‖ ≤ 1

  launch_le : launch ≤ turn
  turn_le : turn ≤ crest
  crest_le : crest ≤ gate
  gate_le : gate ≤ hand (-12)
  lead : launch + PressureLaw.margin ≤ hand (-12)
  short : finish - gate ≤ 10000

  range (t) : R t ∈ Icc 1 (kp 0.55)
  enter : R launch = kp 0.55
  down : AntitoneOn R (Iic turn)
  park : R turn = P
  up : MonotoneOn R (Icc turn crest)
  top : R crest = kp 0.5
  tail : AntitoneOn R (Ici crest)
  late : R gate ∈ Icc (spn 4) (spn 4.001)
  dwell : ∀ t ∈ Chart.dwell, R t ∈ Icc Chart.H (Chart.H * slow 260)

  visits {t s} : R t ≠ R s → ∀ d ∈ uIcc (R t) (R s),
    ∃ a b, a ≤ b ∧ Icc a b ⊆ uIcc t s ∧ (slow 209)⁻¹ ≤ ‖b - a‖ ∧
      ∀ u ∈ Icc a b, R u ∈ Icc d (d * slow 245)

lemma stay : hand (-12) ≤ hand 0 := hand_mono (by norm_num)
lemma stay' : hand 0 ≤ hand 12 := hand_mono (by norm_num)
lemma off : hand 12 ≤ finish := (hand_lt_finish (by rw [norm_ofNat_col])).le

lemma focus_wide : focusRange ⊆ wide :=
  Icc_subset_Icc (hand_mono (by norm_num)) (sub_le_self _ (cpowN_pos _).le)

variable [Trip] {t s : 𝓡}

open Trip

lemma short_tour (ht : t ∈ road) (hs : s ∈ road) : ‖t - s‖ ≤ 1 := by
  trop [unit _ ht, unit _ hs]

lemma subroad (ht : t ∈ road) (hs : s ∈ road) : uIcc t s ⊆ road :=
  ord.uIcc_subset ht hs

lemma road_icc (ht : t ∈ road) (hs : s ∈ road) : Icc t s ⊆ road :=
  ord.out ht hs

lemma turn_gate : turn ≤ gate := turn_le.trans crest_le
lemma launch_gate : launch ≤ gate := launch_le.trans turn_gate

lemma gate_finish : gate ≤ finish := gate_le.trans finish_wide.1
lemma launch_finish : launch ≤ finish := launch_gate.trans gate_finish

/-- Closed playback interval. -/
abbrev tape := Icc launch finish

lemma route : tape ⊆ road := road_icc launch_mem finish_mem
lemma wide_tape : wide ⊆ tape := Icc_subset_Icc_left (launch_gate.trans gate_le)

lemma turn_mem : turn ∈ road := route ⟨launch_le, turn_gate.trans gate_finish⟩

lemma last_gate (ht : gate ≤ t) : crest ≤ t := crest_le.trans ht

lemma wide_gate (ht : t ∈ wide) : gate ≤ t := gate_le.trans ht.1

/-- The trough up through end of recoil. -/
lemma trough (ht : t ≤ crest) : P ≤ R t := by
  rw [← park]
  rcases le_total t turn with a | a
  · exact down a le_rfl a
  · exact up ⟨le_rfl, turn_le⟩ ⟨a, ht⟩ a

lemma toward (ht : t ≤ crest) (hs : s ∈ uIcc turn t) : R s ≤ R t := by
  rcases mem_uIcc.mp hs with h | h
  · exact up ⟨h.1, h.2.trans ht⟩ ⟨h.1.trans h.2, ht⟩ h.2
  · exact down (h.1.trans h.2) h.2 h.1

lemma before_gate [HarmonicTransfer.FarApart] (ht : t ≤ gate) : spn 4 ≤ R t := by
  rcases le_total t crest with l | l
  · exact (trough l).trans' (by tfast)
  · exact late.1.trans (tail l crest_le ht)

/-- Throughout low-pricing time. -/
lemma high_floor [HarmonicTransfer.FarApart] (ht : t ≤ hand 12) : Chart.H ≤ R t := by
  rcases le_total t crest with l | l
  · exact (trough l).trans' (by tfast)
  · exact (dwell _ ⟨stay.trans stay', le_rfl⟩).1.trans (tail l (l.trans ht) ht)

lemma after_gate (ht : gate ≤ t) : R t ≤ spn 4.001 :=
  (tail crest_le (last_gate ht) ht).trans late.2

lemma after_dwell (ht : hand (-12) ≤ t) : R t ≤ Chart.H * slow 260 :=
  have m := last_gate gate_le
  (tail m (m.trans ht) ht).trans (dwell _ ⟨le_rfl, stay.trans stay'⟩).2

/-! ### Mean value controls for the packed clocks and shape rates -/

/-- An NI scalar with a specified rate; `step` gives a MVT witness. -/
structure Dial (f f' : 𝓡 → 𝓡) : Prop where
  of_deriv ::
  ni : NearlyInternalOn f road
  dot : ∀ t ∈ road, HasDerivAt f (f' t) t

namespace Dial

variable {f f' : 𝓡 → 𝓡} {a b c d : 𝓡}

lemma step (H : Dial f f') (ha : a ∈ road) (hb : b ∈ road) :
    ∃ t ∈ uIcc a b, f b - f a = f' t * (b - a) :=
  (H.ni.mono (subroad ha hb)).mvt (fun _ hx => H.dot _ (subroad ha hb hx))

variable (h : Dial f f')
include h

/-- For a nonnegative rate, the total displacement is at least
that across any shorter interval. -/
lemma advance (ha : a ∈ road) (hb : b ∈ road) (hr : ∀ t ∈ uIcc a b, 0 ≤ f' t)
    (sub : uIcc c d ⊆ uIcc a b) :
    ∃ t ∈ uIcc c d, ‖f' t‖ * ‖d - c‖ ≤ ‖f b - f a‖ := by
  have m := (h.ni.mono (subroad ha hb)).monotoneOn_of_deriv_nonneg ordConnected_uIcc
    fun _ hx => ⟨_, h.dot _ (subroad ha hb (interior_subset hx)), hr _ (interior_subset hx)⟩
  have z := sub left_mem_uIcc
  have w := sub right_mem_uIcc
  obtain ⟨t, ht, e⟩ := h.step (subroad ha hb z) (subroad ha hb w)
  refine ⟨_, ht, ?_⟩
  rw [← norm_mul, ← e]
  exact col_span (uIcc_subset_uIcc (m.mapsTo_uIcc z) (m.mapsTo_uIcc w))

/-- Norm constancy from a log-derivative bound on a short interval.
We exploit MVT *from the max*, avoiding Grönwall or integration
of the log derivative. -/
lemma flat (ha : a ∈ road) (hb : b ∈ road) {m : ℝ} (pos : 0 < m)
    (short : m * ‖b - a‖ < 1)
    (rate : ∀ t ∈ uIcc a b, ‖f' t‖ ≤ m * ‖f t‖) :
    ‖f b‖ = ‖f a‖ := by
  obtain ⟨c, hc, maxc⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc
    (h.ni.mono (subroad ha hb))
  have aux {x} (hx : x ∈ uIcc a b) : ‖f x‖ = ‖f c‖ := by
    obtain ⟨t, ht, e⟩ := h.step (subroad ha hb hc) (subroad ha hb hx)
    have hm := uIcc_subset_uIcc hc hx ht
    trop [pos, short, rate _ hm, maxc _ hm, maxc _ hx, congrArg norm e,
      col_span (uIcc_subset_uIcc hc hx)]
  rw [aux right_mem_uIcc, aux left_mem_uIcc]

end Dial

variable {f : 𝓡 → 𝓡}

lemma reg_intervalIntegral (hf : RegularOn f road) (hs : s ∈ road) :
    RegularOn (fun t => intervalIntegral s t f) road :=
  RegularOn.ci (f := fun _ => f) (hf.comp RegularOn.id.snd
      (fun _ hx => subroad hs hx.1 hx.2))
    (.const _) .id (StarLocal.of_isOpen open_road) open_road.uniqueDiffOn

lemma derive_intervalIntegral (hf : NearlyInternalOn f road) (hs : s ∈ road) (ht : t ∈ road) :
    HasDerivAt (fun t => intervalIntegral s t f) (f t) t :=
  (hasDerivWithinAt_intervalIntegral ord hf hs ht).hasDerivAt (open_road.mem_nhds ht)

lemma dial_intervalIntegral (hf : NearlyInternalOn f road) (hs : s ∈ road) :
    Dial (fun t => intervalIntegral s t f) f :=
  Dial.of_deriv (hf.intervalIntegral_right ord hs) (fun _ => derive_intervalIntegral hf hs)

namespace Dial

variable {f' : 𝓡 → 𝓡} (h : Dial f f')
include h

/-- For a nonnegative rate, can charge a *visit* to any subinterval.
This is how we lower-bound both clocks. -/
lemma listen (ha : t ∈ road) (hb : s ∈ road) (hr : ∀ u ∈ road, 0 ≤ f' u)
    {x y} (i : uIcc x y ⊆ uIcc t s)
    (sep : R x ≠ R y) (d : ℝ) (hv : d ∈ uIcc (R x) (R y)) :
    ∃ u ∈ uIcc x y, R u ∈ Icc d (d * slow 245) ∧
      ‖f' u‖ / slow 209 ≤ ‖f s - f t‖ := by
  obtain ⟨a, b, le, sub, len, max⟩ := visits sep d hv
  rw [← uIcc_of_le le] at sub max
  obtain ⟨u, hu, h⟩ := h.advance ha hb (fun _ ht => hr _ (subroad ha hb ht)) (sub.trans i)
  exact ⟨_, sub hu, max _ hu, by trop [len, h]⟩

end Dial

end

/-! ## Column and stroke analysis -/
section

/-! ### Projected length and normalized strain controlled by relative frame rate -/

attribute [scoped trop_rule] norm_dotProduct_le norm_dotProduct_self norm_crossProduct_le
  norm_mulVec_le GramTriple.norm_D GramTriple.norm_xx

@[scoped trop_rule]
lemma norm_r (g : Shape) : ‖g.r‖ = ‖g.Q‖ / ‖g.D‖ := norm_div ..

variable (z : GramTriple)

lemma norm_X : ‖z.X‖ ≤ ‖z.x‖ := GramTriple.norm_proj ..
lemma norm_Y : ‖z.Y‖ ≤ ‖z.y‖ := GramTriple.norm_proj ..

lemma norm_Q : ‖z.shape.Q‖ = (‖z.X‖ ^ 2)⁻¹ := (norm_inv z.xx).trans (congrArg _ z.norm_xx)

lemma norm_η : ‖z.shape.η‖ ≤ ‖z.Y‖ / ‖z.X‖ := by
  change ‖z.xx⁻¹ * (z.X ⬝ᵥ z.Y)‖ ≤ _
  trop []

lemma area (hz : z.Valid) : 1 ≤ ‖z.d‖ * ‖z.X‖ * ‖z.Y‖ := by
  trop [congrArg norm hz.ky_Y, hz.norm_ky]

/-- The column combination in the strain formula is normal to `X`. -/
lemma normal_length (hz : z.Valid) :
    ‖z.Y - z.shape.η • z.X‖ = ‖z.shape.r‖ * ‖z.X‖ := by
  have e : (z.D ^ 2 * z.xx) • (z.Y - z.shape.η • z.X) = z.ky := by
    rw [hz.ky_exp, smul_sub, smul_smul]
    congr 2
    change _ * (z.xx⁻¹ * z.xy) = _
    field_simp [hz.xx_pos.ne']
  trop [congrArg norm e, hz.norm_ky, area z hz, norm_Q z,
    show ‖z.shape.D‖ = ‖z.d‖ from z.norm_D]

lemma strain_rate (hz : z.Valid) (A : AsymptoticMatrix3) :
    ‖(z.dshape A).Q‖ ≤ ‖A‖ * ‖z.shape.Q‖ ∧
    ‖(z.dshape A).D‖ ≤ ‖A‖ * ‖z.shape.D‖ ∧
    ‖(z.dshape A).η‖ ≤ ‖A‖ * ‖z.shape.r‖ := by
  refine ⟨?_, ?_, ?_⟩
  · change ‖-(z.xx⁻¹) ^ 2 * z.dxx A‖ ≤ ‖A‖ * ‖z.xx⁻¹‖
    unfold GramTriple.dxx
    trop []
  · change ‖z.dD A‖ ≤ ‖A‖ * ‖z.D‖
    unfold GramTriple.dD
    trop []
  · let N := z.Y - z.shape.η • z.X
    rw [show (z.dshape A).η = z.xx⁻¹ * ((A *ᵥ z.X) ⬝ᵥ N + (A *ᵥ N) ⬝ᵥ z.X) from ?_]
    · trop [normal_length z hz]
    · change -(z.xx⁻¹) ^ 2 * z.dxx A * z.xy + z.xx⁻¹ * z.dxy A = _
      simp only [N, GramTriple.dxx, GramTriple.dxy,
        Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
        dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, show z.shape.η =
          z.xx⁻¹ * z.xy by rfl]
      ring

end

open Loom GramTriple

/-! ### Reading horizontal columns in mounted coordinates -/

section
variable {e : AsymptoticVector2} (F : AsymptoticMatrix3)

lemma tilt_axis (e : AsymptoticVector2) (a : 𝓡) :
    F *ᵥ mk3 e 0 = ((mount e a).push F).x - a • ((mount e a).push F).y := by
  rw [push_x, push_y, mount_x, mount_y, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  congr 1
  ext j; fin_cases j <;> simp [asymptoticUnitVec]

lemma mk3_flat (e : AsymptoticVector2) :
    F *ᵥ mk3 e 0 = e 0 • (F *ᵥ asymptoticUnitVec 0) + e 1 • (F *ᵥ asymptoticUnitVec 1) := by
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  congr 1
  ext j; fin_cases j <;> simp [asymptoticUnitVec]

lemma horizontal_cross (he : e ⬝ᵥ e = 1) (a : 𝓡) :
    (F *ᵥ asymptoticUnitVec 0) ⨯₃ (F *ᵥ asymptoticUnitVec 1) =
      (F *ᵥ mk3 e 0) ⨯₃ ((mount e a).push F).d := by
  rw [push_d, mount_d, mk3_flat, mk3_flat]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, cross_self]
  rw [← cross_anticomm (F *ᵥ asymptoticUnitVec 0) (F *ᵥ asymptoticUnitVec 1)]
  simp [dotProduct, Fin.sum_univ_two] at he
  symm
  calc
    _ = (e 0 * e 0 + e 1 * e 1) •
      ((F *ᵥ asymptoticUnitVec 0) ⨯₃ (F *ᵥ asymptoticUnitVec 1)) := by module
    _ = _ := by rw [he, one_smul]

lemma horizontal_max (he : e ⬝ᵥ e = 1) (a : 𝓡) :
    max ‖F *ᵥ mk3 e 0‖ ‖((mount e a).push F).d‖ =
      max ‖F *ᵥ asymptoticUnitVec 0‖ ‖F *ᵥ asymptoticUnitVec 1‖ := by
  rw [push_d, mount_d, mk3_flat, mk3_flat]
  simp [dotProduct, Fin.sum_univ_two] at he
  have rotate (u v : AsymptoticVector3) (p q : 𝓡) (h : p * p + q * q = 1) :
      max ‖p • u + q • v‖ ‖(-q) • u + p • v‖ = max ‖u‖ ‖v‖ := by
    let x := p • u + q • v
    let y := (-q) • u + p • v
    have id : x ⬝ᵥ x + y ⬝ᵥ y = u ⬝ᵥ u + v ⬝ᵥ v := by
      simp only [x, y, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      linear_combination (u ⬝ᵥ u + v ⬝ᵥ v) * h
    have d := congrArg norm id
    rw [norm_add_of_nonneg (asymptoticVector_dot_self_nonneg _) (asymptoticVector_dot_self_nonneg _),
      norm_add_of_nonneg (asymptoticVector_dot_self_nonneg _)
        (asymptoticVector_dot_self_nonneg _)] at d
    trop [d]
  exact rotate _ _ _ _ he

lemma cross_size (z : GramTriple) (v : z.Valid) :
    ‖z.x ⨯₃ z.d‖ = ‖z.d‖ * ‖z.X‖ := by
  have q := v.norm_ky
  rwa [ky, norm_smul, v.norm_Ω, one_mul, ← cross_anticomm z.x, norm_neg] at q

variable [p : Params] [HarmonicTransfer.FarApart]

/-- Ready for horizontal testing even on the varying lens shoulder. -/
lemma wedge_test (he : e ⬝ᵥ e = 1) (hF : F.det = 1)
    {a : 𝓡} (ha : ‖a‖ = ‖α‖)
    (hx : ‖((mount e a).push F).x‖ ≤ cap 702)
    (hy : ‖((mount e a).push F).y‖ ≤ cap 702 * bp)
    (hd : ‖((mount e a).push F).d‖ ≤ cap 702)
    (low : (cap 702)⁻¹ ≤ ‖((mount e a).push F).x ⨯₃ ((mount e a).push F).d‖) :
    Wedge F (cap 723) := by
  constructor
  · intro j hj
    have hor : max ‖F *ᵥ asymptoticUnitVec 0‖ ‖F *ᵥ asymptoticUnitVec 1‖ ≤ cap 723 := by
      rw [← horizontal_max F he a, tilt_axis F e a]
      trop [ha, hx, hy, hd]
    fin_cases j
    · exact le_trans (le_max_left ..) hor
    · exact le_trans (le_max_right ..) hor
    · contradiction
  · rw [upright_col hF, horizontal_cross F he a, tilt_axis F e a,
      map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
    trop [ha, hy, hd, low]

end

lemma carrier_axis (e : AsymptoticVector2) (F : AsymptoticMatrix3) (a : 𝓡) :
    F *ᵥ (mount e 0).d = ((mount e a).push F).d := by
  rw [push_d, mount_d, mount_d]

lemma vertical_axis (e : AsymptoticVector2) (F : AsymptoticMatrix3) (a : 𝓡) :
    F *ᵥ asymptoticUnitVec 2 = ((mount e a).push F).y := by
  rw [push_y, mount_y]

open Trip
variable [p : Params] [Trip] {t : 𝓡}

/-! ### Running shapes -/

structure Moves (g : 𝓡 → Shape) : Prop where
  reg : RegularOn g road
  pos : ∀ t ∈ road, (g t).Pos

/-- Clock accumulated from launch. -/
abbrev pathT (g : 𝓡 → Shape) := Shape.clock g launch

namespace Moves

variable {g : 𝓡 → Shape} (h : Moves g)

include h

lemma r_pos (ht : t ∈ road) : 0 < (g t).r := div_pos (h.pos t ht).1 (h.pos t ht).2

lemma D_reg : RegularOn (fun t => (g t).D) road := h.reg.snd
lemma Q_reg : RegularOn (fun t => (g t).Q) road := h.reg.fst.fst
lemma η_reg : RegularOn (fun t => (g t).η) road := h.reg.fst.snd
lemma r_reg : RegularOn (fun t => (g t).r) road :=
  h.Q_reg.div h.D_reg (fun _ ht => (h.pos _ ht).2.ne')

lemma T_reg : RegularOn (pathT g) road := reg_intervalIntegral h.Q_reg launch_mem

lemma T_dial : Dial (pathT g) (fun t => (g t).Q) := dial_intervalIntegral h.Q_reg.ni launch_mem

lemma T_step (ht : t ∈ road) :
    ∃ s ∈ road, pathT g t = (g s).Q * (t - launch) := by
  obtain ⟨s, hs, e⟩ := h.T_dial.step launch_mem ht
  rw [show pathT g launch = 0 from intervalIntegral_same .., sub_zero] at e
  exact ⟨_, subroad launch_mem ht hs, e⟩

end Moves

@[scoped trop_rule]
lemma depths (t) : Trop.Trigger (R t) (1 ≤ R t ∧ R t ≤ kp 0.55) := Trip.range t

/-! ### Axial history -/

abbrev Steady (F : Sharp.Path) := ClockAgreement.PathOK road F

def shapeOf (F : Sharp.Path) (z : GramTriple) (t) := (z.push (F t)).shape

/-- Rate of axial correction. -/
def axialCost (r : GramTriple) := -(r.axial r.x) * r.shape.Q

def axle (F : Sharp.Path) (z : GramTriple) (t) :=
  intervalIntegral launch t (fun u => axialCost (z.push (F u)))

namespace Steady

variable {F : Sharp.Path} (h : Steady F) {z : GramTriple}
include h

lemma tri_reg (z : GramTriple) : RegularOn (fun t => z.push (F t)) road :=
  reg_push (.const _) h.reg

lemma valid (hz : z.Valid) (ht : t ∈ road) : (z.push (F t)).Valid :=
  hz.push (h.det t ht)

lemma moves (hz : z.Valid) : Moves (shapeOf F z) :=
  ⟨GramTriple.reg_shape.comp (h.tri_reg z) (fun _ ht => h.valid hz ht),
    fun _ ht => (h.valid hz ht).shape_pos⟩

lemma axial_reg (hz : z.Valid) : RegularOn (fun t => axialCost (z.push (F t))) road :=
  (((reg_axial reg_x).comp (h.tri_reg z) (fun _ ht => h.valid hz ht)).neg).mul
    (h.moves hz).Q_reg

lemma axle_step (hz : z.Valid) (ht : t ∈ road) :
    ∃ u ∈ road, ‖axle F z t‖ ≤ ‖axialCost (z.push (F u))‖ := by
  obtain ⟨u, hu, e⟩ := (dial_intervalIntegral (h.axial_reg hz).ni launch_mem).step launch_mem ht
  rw [intervalIntegral_same, sub_zero] at e
  exact ⟨_, subroad launch_mem ht hu, by rw [axle, e]; trop [short_tour ht launch_mem]⟩

end Steady

omit p [Trip] in
lemma axial_price (r : GramTriple) :
    ‖axialCost r‖ ≤ ‖r.x‖ / ‖r.d‖ * ‖r.shape.Q‖ := by
  unfold axialCost
  trop [norm_axial r r.x]

/-- Shear-column update vector, before amplitude. -/
def offset (F : Sharp.Path) (z : GramTriple) (t : 𝓡) : AsymptoticVector3 :=
  pathT (shapeOf F z) t • (z.push (F t)).x + axle F z t • (z.push (F t)).d

/-- Full child matrix characterization after a stroke. The axial term in
`offset` is invisible to `shape`, but needed for `vec`. This is our interface
to optional shots/cutdowns (below for the lens; then again for the kick);
`hit` is the passage from the underlying axial stroke formula. -/
structure Hit (z : GramTriple) (F G : Sharp.Path) (amp : 𝓡) : Prop where
  valid : z.Valid
  post : Steady G
  vec : ∀ t ∈ road, ∀ w : AsymptoticVector3, G t *ᵥ w =
    F t *ᵥ w + (z.ky ⬝ᵥ w) • amp • offset F z t
  shape : ∀ t ∈ road, shapeOf G z t = Shape.hor amp launch (shapeOf F z) t

namespace Hit
variable {z : GramTriple} {F G : Sharp.Path} {amp : 𝓡} (h : Hit z F G amp)
include h

lemma matrix (ht : t ∈ road) :
    G t = F t + Matrix.vecMulVec (amp • offset F z t) z.ky := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.add_mulVec, GramTriple.outer_mulVec, h.vec t ht]

lemma x (ht : t ∈ road) : (z.push (G t)).x = (z.push (F t)).x := by
  rw [push_x, h.vec t ht, z.ky_x, zero_smul, add_zero, push_x]

lemma d (ht : t ∈ road) : (z.push (G t)).d = (z.push (F t)).d := by
  rw [push_d, h.vec t ht, z.ky_d, zero_smul, add_zero, push_d]

lemma y (ht : t ∈ road) :
    (z.push (G t)).y = (z.push (F t)).y + amp • offset F z t := by
  rw [push_y, h.vec t ht, h.valid.ky_y, one_smul, push_y]

end Hit

open Stroke

section
variable {s : Stroke} {z : GramTriple} {g : AsymptoticVector3}

lemma hit (hs : s.Good road) (p : Axis z s.k g) (flash : s.Flash road g) :
    Hit z s.F (s.child launch) (amp z s.k g) := by
  refine ⟨p.valid, ⟨hs.child_reg launch_mem, fun _ => hs.child_det launch_mem⟩, ?_,
    fun _ => p.child_shape hs flash launch_mem⟩
  intro t ht w
  let q u := (z.push (s.F u)).shape.Q
  let d u := axialCost (z.push (s.F u))
  let c := g ⬝ᵥ z.x
  let i := uIcc launch t
  have sub : i ⊆ road := subroad launch_mem ht
  have f : Steady s.F := ⟨hs.reg, hs.det⟩
  have nq : NearlyInternalOn q i := (f.moves p.valid).Q_reg.ni.mono sub
  have nd : NearlyInternalOn d i := (f.axial_reg p.valid).ni.mono sub
  have eq : EqOn s.n (fun u => c • (q u • z.x + d u • z.d)) i := by
    intro u hu
    rw [flash u (sub hu), p.instant_g (hs.det u (sub hu))]
    simp only [c, q, d, axialCost]
    module
  have wx := nq.smul (.const z.x)
  have wd := nd.smul (.const z.d)
  have carried : s.F t *ᵥ s.l launch t = c • offset s.F z t := by
    rw [Stroke.l, intervalIntegral_congr eq, intervalIntegral_smul
      (wx.add wd), intervalIntegral_add wx wd, intervalIntegral_smul_const nq,
      intervalIntegral_smul_const nd, Matrix.mulVec_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    rfl
  rw [s.child_vec, carried]
  have kv : s.k ⬝ᵥ w = (s.k ⬝ᵥ z.y) * (z.ky ⬝ᵥ w) :=
    (congrArg (· ⬝ᵥ w) p.wave).trans (smul_dotProduct ..)
  rw [kv, amp]
  unfold c
  module

lemma Steady.launch_hit {F} (h : Steady F) {k} (p : Axis z k g) :
    Hit z F ((Stroke.flash F k g).child launch) (amp z k g) :=
  hit (h.good ord open_road.uniqueDiffOn _ _) p (fun _ _ => rfl)

end

/-! ## Reference beam -/

/-- Reference short path at one label. Unit chart direction `e`,
raw frame `F`, strain `A` (velocity gradient; F' = A F). -/
structure Beam where
  e : AsymptoticVector2
  F : Sharp.Path
  A : Sharp.Path

namespace Beam

variable (b : Beam)

def tri (a : 𝓡) (t : 𝓡) := (GramTriple.mount b.e a).push (b.F t)
def g (a : 𝓡) (t : 𝓡) := (b.tri a t).shape
def v (a : 𝓡) (t : 𝓡) := (b.tri a t).dshape (b.A t)
def T (a : 𝓡) := pathT (b.g a)

/-- Base columns, already mounted horizontally. -/
structure Plate (t : 𝓡) (m : ℝ) : Prop where
  x : ‖(b.tri 0 t).x‖ ≤ m / R t
  d : ‖(b.tri 0 t).d‖ ≤ m / R t
  area : 1 / (m * R t ^ 2) ≤ ‖(b.tri 0 t).d ⨯₃ (b.tri 0 t).x‖
  y : ‖(b.tri 0 t).y‖ ≤ m * max (R t ^ 3) (kp 0.75) / R t
  strain : ‖b.A t‖ ≤ m

/-- Input prices at the geometry handoff; apply `Plate` with general prices,
and also with a much smaller tolerance in the deep region. -/
structure TruePath : Prop where
  steady : Steady b.F
  unit : b.e ⬝ᵥ b.e = 1
  deriv : ∀ t ∈ road, HasDerivAt b.F (b.A t * b.F t) t
  day : ∀ t ∈ road, b.Plate t (cap 351)
  chill : ∀ t ∈ road, cap 500 ≤ R t → b.Plate t (slow 208.5)
  first : ∀ t ∈ road, t ≤ crest → ‖(b.tri 0 t).y‖ ≤ cap 650 * R t ^ 2

section
omit p [Trip]

lemma d_eq (a t) : (b.tri a t).d = (b.tri 0 t).d :=
  (carrier_axis b.e (b.F t) a).symm.trans (carrier_axis _ _ 0)

lemma y_eq (a t) : (b.tri a t).y = (b.tri 0 t).y :=
  (vertical_axis b.e (b.F t) a).symm.trans (vertical_axis _ _ 0)

lemma tilt (a t) : (b.tri a t).x = (b.tri 0 t).x + a • (b.tri 0 t).y := by
  rw [← y_eq (a := a), ← sub_eq_iff_eq_add]
  exact (tilt_axis (b.F t) b.e a).symm

lemma proj_eq (a t) : (b.tri a t).proj = (b.tri 0 t).proj := by
  funext v
  simp only [GramTriple.proj, GramTriple.axial, b.d_eq a]

lemma Y_eq (a t) : (b.tri a t).Y = (b.tri 0 t).Y := by
  rw [GramTriple.Y, proj_eq, y_eq, ← GramTriple.Y]

lemma face (a t) : (b.tri a t).X = (b.tri 0 t).X + a • (b.tri 0 t).Y := by
  rw [GramTriple.X, proj_eq, tilt, GramTriple.proj_add, GramTriple.proj_smul]; rfl

end

namespace TruePath

variable {b} (h : b.TruePath)
include h

lemma valid (a) (ht : t ∈ road) : (b.tri a t).Valid :=
  (mount_valid h.unit _).push (h.steady.det t ht)

lemma tri_dot (a) (ht : t ∈ road) :
    HasDerivAt (b.tri a) ((b.tri a t).push (b.A t)) t := by
  rw [tri, GramTriple.push_push]
  refine HasRegularDerivAlongAt.comp_hasDerivAt (f := (GramTriple.mount b.e a).push) ?_ (h.deriv _ ht)
  unfold GramTriple.push
  jets; simp

lemma g_dot (a) (ht : t ∈ road) : HasDerivAt (b.g a) (b.v a t) t :=
  HasRegularDerivAlongAt.comp_hasDerivAt (f := GramTriple.shape)
    ((h.valid a ht).cd_shape _) (h.tri_dot a ht)

lemma moves (a) : Moves (b.g a) :=
  h.steady.moves (mount_valid h.unit a)

lemma trace (ht : t ∈ road) : (b.A t).trace = 0 := by
  have c := dirDerivWithin_det (h.deriv t ht).differentiableAt 1
  simp only [dirDerivWithin, fderivWithin_univ] at c
  rw [← _root_.deriv, ← _root_.deriv, (h.deriv t ht).deriv, trace_adj_mul_right,
    h.steady.det t ht, one_mul] at c
  exact c.symm.trans (((hasDerivAt_const _ (1 : 𝓡)).congr_of_eventuallyEq
    ((open_road.eventually_mem ht).mono h.steady.det)).deriv)

end TruePath

/-! ### Raw prices in the tilted chart -/

/-- Tilt multiplier, reflecting the crossover depth. -/
abbrev mag (t : 𝓡) := max 1 (‖α‖ * (R t) ^ 3)

/-- After mounting: sharp norms with tolerance `M`. -/
structure Fare (a t : 𝓡) (M : ℝ) : Prop where
  D : Band ‖(b.g a t).D‖ (R t)⁻¹ M
  X : Band ‖(b.tri a t).X‖ (mag t / R t) M
  x : ‖(b.tri a t).x‖ ≤ M * mag t / R t
  Q : Band ‖(b.g a t).Q‖ ((R t / mag t) ^ 2) M
  r : Band ‖(b.g a t).r‖ ((R t) ^ 3 / (mag t) ^ 2) M
  η : ‖(b.g a t).η‖ ≤ M * max ((R t) ^ 3) (kp 0.75) / mag t

variable [HarmonicTransfer.FarApart]

namespace TruePath
variable {b} (h : b.TruePath) {a : 𝓡}
include h

/-- At the crossover the wedge prevents cancellation. -/
lemma fare {m M} (mild : 1 ≤ m ∧ m ≤ cap 351 ∧ m ^ 40 ≤ M)
    (ha : Sight a) (ht : t ∈ road) (c : b.Plate t m) : b.Fare a t M := by
  have aeq := ha.norm_α
  have D : Band ‖(b.tri 0 t).d‖ (R t)⁻¹ (m ^ 2) := by
    constructor <;> trop [c.x, c.d, c.area, mild]
  have x : ‖(b.tri a t).x‖ ≤ m * mag t / R t := by
    trop [congrArg norm (b.tilt a t), aeq, c.x, c.y, mild]
  have X₀ : Band ‖(b.tri 0 t).X‖ (R t)⁻¹ (m ^ 2) := by
    constructor
    · have ca := c.area
      rw [← GramTriple.cross_d_X] at ca
      trop [ca, c.d, mild]
    · trop [norm_X (b.tri 0 t), c.x, mild]
  have Y₀ : (R t) ^ 2 / (m ^ 3) ≤ ‖(b.tri 0 t).Y‖ := by
    trop [area _ (h.valid 0 ht), c.d, X₀, mild]
  -- Tilted length. If the tilt piece and horizontal piece are
  -- unequal, the larger survives. If equal (crossover case),
  -- the lower bound comes from `ar`, i.e. projected area.
  have X : Band ‖(b.tri a t).X‖ (mag t / R t) (m ^ 10) := by
    constructor
    · have ar := area _ (h.valid a ht)
      rw [d_eq, Y_eq] at ar
      trop [congrArg norm (b.face a t), norm_Y (b.tri 0 t), ar, c.y, c.d, X₀, Y₀, aeq, mild]
    · trop [norm_X (b.tri a t), x, mild]
  have Dg : Band ‖(b.g a t).D‖ (R t)⁻¹ (m ^ 2) := by
    have hEq : ‖(b.g a t).D‖ = ‖(b.tri a t).d‖ := GramTriple.norm_D _
    rwa [hEq, d_eq]
  have Qg : Band ‖(b.g a t).Q‖ ((R t / mag t) ^ 2) (m ^ 20) := by
    rw [g, norm_Q]
    constructor <;> trop [X, mild]
  constructor
  · constructor <;> trop [Dg, mild]
  · constructor <;> trop [X, mild]
  · trop [x, mild]
  · constructor <;> trop [Qg, mild]
  · constructor <;> trop [Dg, Qg, mild]
  · have bound : ‖(b.g a t).η‖ ≤ ‖(b.tri 0 t).Y‖ / ‖(b.tri a t).X‖ :=
      by rw [← b.Y_eq a]; exact norm_η (b.tri a t)
    trop [bound, X, c.y, norm_Y (b.tri 0 t), mild]

lemma all (ha : Sight a) (ht : t ∈ road) : b.Fare a t (cap 351.1) :=
  h.fare ⟨by tfast, le_rfl, by tfast⟩ ha ht (h.day t ht)

lemma deep (ha : Sight a) (ht : t ∈ road) (r : cap 500 ≤ R t) :
    b.Fare a t (slow 208.4) :=
  h.fare ⟨by tfast, by tfast, by tfast⟩ ha ht (h.chill t ht r)

lemma speed (ha : Sight a) (ht : t ∈ road) :
    ‖(b.g a t).Q‖ ≤ cap 351.1 * bp := by
  trop [(h.all ha ht).Q]

lemma elapsed (ha : Sight a) (ht : t ∈ road) : ‖b.T a t‖ ≤ cap 351.1 * bp := by
  obtain ⟨s, hs, e⟩ := (h.moves a).T_step ht
  rw [T, e]
  trop [h.speed ha hs, short_tour ht launch_mem]

omit [HarmonicTransfer.FarApart] in
lemma clock : Dial (b.T a) (fun t => (b.g a t).Q) := (h.moves a).T_dial

omit [HarmonicTransfer.FarApart] in
lemma forward (a t) (ht : t ∈ road) : 0 ≤ (b.g a t).Q := ((h.moves a).pos _ ht).1.le

/-- A swing through the crossover depth banks time on the
clock. On the approach to the turn, then again during recoil. -/
lemma swing (ha : Sight a) {s t : 𝓡} (hs : s ∈ road) (ht : t ∈ road)
    (sub : ∃ x y, uIcc x y ⊆ uIcc s t ∧ kp 0.41 < R x ∧ R y < kp 0.41) :
    bp / cap 352 ≤ ‖b.T a t - b.T a s‖ := by
  obtain ⟨x, y, hxy, hx, hy⟩ := sub
  obtain ⟨u, hu, r, lag⟩ := h.clock.listen hs ht (h.forward a) hxy
    (hy.trans hx).ne' (kp 0.41) (mem_uIcc.mpr (Or.inr ⟨hy.le, hx.le⟩))
  trop [r.1, r.2, (h.all ha (subroad hs ht (hxy hu))).Q, lag]

lemma turn_size (ha : Sight a) : Band ‖b.T a turn‖ bp (cap 352) := by
  have low := h.swing ha launch_mem turn_mem
    ⟨launch, turn, Subset.rfl, by rw [enter]; tfast, by rw [park]; tfast⟩
  rw [show b.T a launch = 0 from intervalIntegral_same .., sub_zero] at low
  exact ⟨low, by trop [h.elapsed ha turn_mem]⟩

lemma turn_pos (ha : Sight a) : 0 < b.T a turn := by
  have nz : b.T a turn ≠ 0 := norm_pos_iff.mp (by trop [h.turn_size ha])
  refine lt_of_le_of_ne ?_ (Ne.symm nz)
  obtain ⟨s, hs, e⟩ := (h.moves a).T_step turn_mem
  rw [T, e]
  exact mul_nonneg (h.forward a s hs) (sub_nonneg.mpr launch_le)

lemma second_size (ha : Sight a) (ht : t ∈ road) (last : crest ≤ t) :
    Band ‖b.T a t - b.T a turn‖ bp (cap 352) := by
  refine ⟨h.swing ha turn_mem ht ?_, by trop [h.elapsed ha ht, h.turn_size ha]⟩
  refine ⟨crest, turn, uIcc_subset_uIcc ?_ left_mem_uIcc,
    by rw [top]; tfast, by rw [park]; tfast⟩
  exact mem_uIcc.mpr (Or.inl ⟨turn_le, last⟩)

lemma first_size (ha : Sight a) (ht : t ∈ road) (first : t ≤ crest) :
    ‖b.T a t - b.T a turn‖ ≤ cap 351.1 * (R t) ^ 2 := by
  obtain ⟨s, hs, e⟩ := h.clock (a := a) |>.step turn_mem ht
  rw [e]
  trop [(h.all ha (subroad turn_mem ht hs)).Q, short_tour ht turn_mem, toward first hs]

section

omit [HarmonicTransfer.FarApart]

lemma rates (a) (ht : t ∈ road) :
    ‖(b.v a t).Q‖ ≤ ‖b.A t‖ * ‖(b.g a t).Q‖ ∧
    ‖(b.v a t).D‖ ≤ ‖b.A t‖ * ‖(b.g a t).D‖ ∧
    ‖(b.v a t).η‖ ≤ ‖b.A t‖ * ‖(b.g a t).r‖ :=
  strain_rate _ (h.valid a ht) _

lemma η_dial : Dial (fun t => (b.g a t).η) (fun t => (b.v a t).η) :=
  Dial.of_deriv (h.moves a).η_reg.ni fun _ ht => (h.g_dot a ht).fst.snd

lemma Q_dial : Dial (fun t => (b.g a t).Q) (fun t => (b.v a t).Q) :=
  Dial.of_deriv (h.moves a).Q_reg.ni fun _ ht => (h.g_dot a ht).fst.fst

lemma D_dial : Dial (fun t => (b.g a t).D) (fun t => (b.v a t).D) :=
  Dial.of_deriv (h.moves a).D_reg.ni fun _ ht => (h.g_dot a ht).snd

end

/-! ### Cavity windows (used in the pressure programming) -/

omit h [HarmonicTransfer.FarApart] in
lemma hand0_mem : hand 0 ∈ road :=
  route (wide_tape ⟨stay, stay'.trans off⟩)

/-- Reading displacements from the handoff dwell. Below the "deep"
threshold the tiny price needn't hold, but we have so much slack
in depth that it works out. -/
lemma shift (ha : Sight a) (ht : t ∈ road) {r}
    (hr : Chart.H ≤ r) (slice : ∀ s ∈ uIcc (hand 0) t, R s ≤ r * slow 260) :
    ‖(b.g a t).Q‖ ≤ slow 208.3 * r ^ 2 ∧
    ‖(b.g a t).r‖ ≤ slow 208.3 * r ^ 3 ∧
    ‖(b.g a t).η - (b.g a (hand 0)).η‖ ≤ slow 208.3 * r ^ 3 ∧
    ‖b.T a t - b.T a (hand 0)‖ ≤ slow 208.3 * r ^ 2 := by
  have speed {s} (hs : s ∈ uIcc (hand 0) t) :
      ‖(b.g a s).Q‖ ≤ slow 208.3 * r ^ 2 ∧
      ‖(b.g a s).r‖ ≤ slow 208.3 * r ^ 3 ∧
      ‖(b.v a s).η‖ ≤ slow 208.3 * r ^ 3 := by
    have mem := subroad hand0_mem ht hs
    rcases le_total (cap 500) (R s) with d | d
    · have f := h.deep ha mem d
      refine ⟨?_, ?_, ?_⟩ <;>
        trop [f.Q, f.r, (h.chill s mem d).strain, h.rates a mem, hr, slice s hs]
    · have f := h.all ha mem
      refine ⟨?_, ?_, ?_⟩ <;>
        trop [f.Q, f.r, (h.day s mem).strain, h.rates a mem, hr, d]
  have st := speed right_mem_uIcc
  refine ⟨st.1, st.2.1, ?_, ?_⟩
  · obtain ⟨s, hs, e⟩ := h.η_dial (a := a) |>.step hand0_mem ht
    rw [e]
    trop [speed hs, short_tour ht hand0_mem]
  · obtain ⟨s, hs, e⟩ := h.clock (a := a) |>.step hand0_mem ht
    rw [e]
    trop [speed hs, short_tour ht hand0_mem]

lemma later (ha : Sight a) (w : t ∈ wide) :
    Chart.Later (b.g a t) ((b.g a t).η - (b.g a (hand 0)).η)
      (b.T a t - b.T a (hand 0)) := by
  have ht := route (wide_tape w)
  have pos := h.all ha ht
  have i := h.shift ha ht le_rfl (fun s hs => after_dwell (by
    rcases mem_uIcc.mp hs with l | l
    · exact stay.trans l.1
    · exact w.1.trans l.1))
  constructor
  · trop [i]
  · trop [pos.Q, after_dwell w.1]
  · trop [pos.η, after_dwell w.1]
  · trop [i]
  · trop [i]
  · trop [i]

lemma dwell_price (ha : Sight a) (w : t ∈ Chart.dwell) :
    Chart.loss⁻¹ * Chart.H ^ 2 ≤ ‖(b.g a t).Q‖ := by
  have ht := route (wide_tape ⟨w.1, w.2.trans off⟩)
  have p := dwell t w
  trop [(h.deep ha ht (le_trans (by tfast) p.1)).Q, p.1, p.2]

lemma earlier (ha : Sight a) (ht : t ∈ road) (early : t ≤ hand 12) :
    Chart.Earlier (b.g a t) ((b.g a t).η - (b.g a (hand 0)).η)
      (b.T a t - b.T a (hand 0)) := by
  have floor := high_floor early
  have pos := h.deep ha ht (le_trans (by tfast) floor)
  refine ⟨by trop [pos.D, floor], ?_⟩
  rcases le_total (kp 0.06) (R t) with huge | warm
  · exact Or.inl ⟨by trop [pos.D, huge], by trop [pos.r, huge]⟩
  right
  have last : crest ≤ t :=
    le_of_not_ge (fun i => (trough i).not_gt (warm.trans_lt (by tfast)))
  have s := h.shift ha ht floor (fun u hu => by
    rcases mem_uIcc.mp hu with l | l
    · trop [after_dwell (stay.trans l.1), floor]
    · trop [tail last (last.trans l.1) l.1])
  have amp :
      (R t) ^ 2 ≤ slow 208.3 * max (Chart.H ^ 2) ‖b.T a t - b.T a (hand 0)‖ := by
    rcases le_or_gt (R t) (R (hand 0)) with near | far
    · trop [near, after_dwell stay]
    -- Away from dwell: elapsed clock pays the larger depths.
    obtain ⟨u, hu, r, fee⟩ := h.clock.listen hand0_mem ht
      (h.forward a) Subset.rfl far.ne _ right_mem_uIcc
    have pu := h.deep ha (subroad hand0_mem ht hu) (le_trans (by tfast) (floor.trans r.1))
    trop [pu.Q, fee, r.1, r.2, warm]
  exact ⟨by trop [pos.r, s, warm], by trop [s, amp], by trop [s, amp]⟩

end TruePath
end Beam

variable [HarmonicTransfer.FarApart]

/-! ## First lens insertion and testing across its pricing range -/

namespace Beam

def lens (b : Beam) (a L : 𝓡) := (strong a L).move b.e launch b.F

namespace TruePath
variable {b : Beam} (h : b.TruePath) {a L : 𝓡}
include h

omit [HarmonicTransfer.FarApart] in
lemma lens_hit (ha : Sight a) (L) :
    Hit (mount b.e a) b.F (b.lens a L) L := by
  have eq := h.steady.launch_hit (lens_axis h.unit ha.ne_zero L)
  rw [lens_amp _ ha.ne_zero] at eq
  exact eq

lemma d_bound (ha : Sight a) (ht : t ∈ road) :
    Band ‖(b.tri a t).d‖ (R t)⁻¹ (cap 351.1) := by
  rw [show ‖(b.tri a t).d‖ = ‖(b.g a t).D‖ from (norm_D _).symm]
  exact (h.all ha ht).D

lemma axial_bound (ha : Sight a) (ht : t ∈ road) :
    ‖axle b.F (mount b.e a) t‖ ≤ cap 352 * bp := by
  obtain ⟨s, hs, e⟩ := h.steady.axle_step (mount_valid h.unit a) ht
  refine e.trans ((axial_price (b.tri a s)).trans ?_)
  change _ * ‖(b.g a s).Q‖ ≤ _
  have f := h.all ha hs
  trop [f.Q, f.x, h.d_bound ha hs]

lemma y_bound (ha : Sight a) (hL : ‖L‖ ≤ spn 1.062) (ht : t ∈ road) :
    ‖((mount b.e a).push (b.lens a L t)).y‖ ≤
      cap 701 * max (R t ^ 2) (bp / R t) := by
  rw [(h.lens_hit ha L).y ht]
  change ‖(b.tri a t).y + L • (b.T a t • (b.tri a t).x +
    axle b.F (mount b.e a) t • (b.tri a t).d)‖ ≤ _
  rw [b.y_eq]
  trop [h.elapsed ha ht, h.axial_bound ha ht, h.d_bound ha ht, (h.all ha ht).x, (h.day t ht).y, hL]

lemma columns (ha : Sight a) (hL : ‖L‖ ≤ spn 1.062) (ht : t ∈ road) :
    Columns b.e (b.lens a L t) (R t) := by
  have y := h.y_bound ha hL ht
  constructor
  · rw [tilt_axis _ _ a, (h.lens_hit ha L).x ht, ← tri]
    trop [y, (h.all ha ht).x, ha.norm_α]
  · rw [vertical_axis b.e _ a]
    trop [y]
  · rw [carrier_axis _ _ a, (h.lens_hit ha L).d ht, ← tri]
    trop [h.d_bound ha ht]

lemma wedge (ha : Sight a) (hL : ‖L‖ ≤ spn 1.062) (ht : t ∈ road)
    (late : gate ≤ t) : Wedge (b.lens a L t) (cap 723) := by
  have hit := h.lens_hit ha L
  have r := after_gate late
  refine wedge_test _ h.unit (hit.post.det t ht) ha.norm_α ?_ ?_ ?_ ?_
  · rw [hit.x ht, ← tri]
    trop [(h.all ha ht).x, r]
  · trop [h.y_bound ha hL ht, r]
  · rw [hit.d ht, ← tri]
    trop [h.d_bound ha ht]
  · rw [hit.x ht, hit.d ht, ← tri, cross_size _ (h.valid a ht)]
    trop [h.d_bound ha ht, (h.all ha ht).X, r]

end TruePath
end Beam

end PressureFeedback.ShearAmplifier.Glass

end

end OAI.MathematicalPhysics.NavierStokes
