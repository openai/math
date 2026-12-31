module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Turn.Itinerary
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus

/-!
# Vertical trajectory of a mark

Given a Seat at the junction, we take its trajectory through
the vertical stretch. Here we verify the geometry, including
isolation (Neighbors), with caps and terminal nozzle. In
particular we did not need a cutoff for the cap distinction:
this is a law on marks, not part of constructing the maps.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Turn
open Analysis.AsymptoticField Set Filter Topology Stretch
open scoped FastCol
variable [Scale] [Params]

/-- Location at a vertical stage `E`, given position at junction. -/
def seatAt (T : Turn) (E : 𝓡) := T.fw true 1 E

/-- Exception flag, written using junction position. -/
def flag (T : Turn) (E : 𝓡) (x : AsymptoticVector3) :=
  T.black (x 2) ∧ ‖L (T.seatAt E x)‖ < ‖K (T.seatAt E x)‖

lemma flag_act (T : Turn) (E) (g : O2) (x : AsymptoticVector3) :
    T.flag E (g.act x) ↔ T.flag E x := by simp [flag, seatAt, fw_act]

/-- Backward formula in the radial core. -/
def innerV (T : Turn) (E F : 𝓡) (y : AsymptoticVector3) :=
  mk3 ((T.squeeze E F (y 2))⁻¹ • hor y) (T.V.p.back E F (y 2))

namespace Good

variable [FarApart] {T : Turn} (h : T.Good)
include h

lemma seat_one (x) : T.seatAt 1 x = x := h.fw_self le_rfl true x

variable {E F : 𝓡} (he : 1 ≤ E) (hf : E ≤ F)
variable {x y : AsymptoticVector3} (s : T.Seat x)
include he s

/-! ## Vertical mechanics -/

lemma seat_eq : T.seatAt E x =
    mk3 (T.squeeze 1 E (T.rise E (x 2)) • hor x) (T.rise E (x 2)) :=
  h.v_map le_rfl he (by unfold radius; linarith only [h.rp, s.upper])
    (h.vert.duet.φ_one (x 2)).symm

lemma seat_z : T.seatAt E x 2 = T.rise E (x 2) := by rw [h.seat_eq he s]; rfl

lemma seat_hor :
    hor (T.seatAt E x) = T.squeeze 1 E (T.seatAt E x 2) • hor x := by
  rw [h.seat_z he s, h.seat_eq he s, hor_mk3]

lemma seat_hor_inv :
    (T.squeeze 1 E (T.seatAt E x 2))⁻¹ • hor (T.seatAt E x) = hor x := by
  rw [h.seat_hor he s, inv_smul_smul₀ ((h.rel_squeeze le_rfl he).pos _).ne']

lemma seat_L :
    L (T.seatAt E x) = T.squeeze 1 E (T.seatAt E x 2) * L x :=
  radius_smul ((h.rel_squeeze le_rfl he).pos _).le (h.seat_hor he s)

lemma seat_Ln :
    ‖L (T.seatAt E x)‖ = ‖T.squeeze 1 E (T.seatAt E x 2)‖ := by
  rw [h.seat_L he s, norm_mul, s.unit, mul_one]

lemma seat_inside : |T.seatAt E x 2| < topZ := by
  rw [h.seat_z he s]
  exact h.rise_inside he ((K_pos_iff x).mp s.vert)

lemma seat_spot : Spot (T.seatAt E x) where
  horiz := by rw [h.seat_L he s]; exact mul_pos ((h.rel_squeeze le_rfl he).pos _) s.horiz
  vert := (K_pos_iff _).mpr (h.seat_inside he s)
  horiz_le := by rw [h.seat_Ln he s]; exact h.squeeze_hi le_rfl he _

lemma seat_bound : L (T.seatAt E x) ≤ T.radius / 100 := by
  rw [h.seat_L he s]
  exact (mul_le_mul (h.squeeze_le le_rfl he _).le s.upper s.horiz.le zero_le_two).trans
    (by unfold radius; linarith only [h.rp])

lemma seat_near (k : ‖K (T.seatAt E x)‖ < 1) :
    L (T.seatAt E x) ≤ T.radius * rim true E / 100 := by
  rw [h.seat_L he s]
  have m := rim_pos he true
  refine (mul_le_mul (h.squeeze_near he (z := T.seatAt E x 2) k).1.le
    s.upper s.horiz.le (by positivity)).trans ?_
  unfold radius
  linarith only [mul_pos h.rp m]

lemma seat_reach :
    longLen (T.seatAt E x) = max ‖K (T.seatAt E x)‖ ‖rim true E‖ := by
  rcases (h.seat_spot he s).vert_le.eq_or_lt with e | l
  · have m : ‖rim true E‖ ≤ 1 := by
      simpa using norm_mono (rim_pos he true).le (rim_le he true)
    rw [longLen, e, max_eq_right (h.seat_spot he s).horiz_le, max_eq_left m]
  rw [longLen, h.seat_Ln he s, (h.squeeze_near he (z := T.seatAt E x 2) l).2, max_comm]

include hf

lemma seat_fw : T.fw true E F (T.seatAt E x) = T.seatAt F x := by
  have l : L (T.seatAt E x) ≤ T.radius :=
    (h.seat_bound he s).trans (by linarith only [h.radius_pos])
  rw [h.v_map he hf l (h.seat_z he s), h.seat_hor he s, h.seat_z he s,
    h.seat_eq (he.trans hf) s, h.squeeze_trans le_rfl he hf, smul_smul, mul_comm]

lemma seat_bw : T.bw true E F (T.seatAt F x) = T.seatAt E x := by
  rw [← h.seat_fw he hf s, h.bw_fw he hf]

lemma seat_Lratio : L (T.seatAt F x) =
    T.squeeze E F (T.seatAt F x 2) * L (T.seatAt E x) := by
  rw [h.seat_L (he.trans hf) s, h.seat_L he s, h.seat_z (he.trans hf) s, h.seat_z he s,
    h.squeeze_trans le_rfl he hf, mul_assoc, mul_left_comm]

lemma seat_Kratio : ‖K (T.seatAt E x)‖ =
    ‖K (T.seatAt F x)‖ * ‖T.squeeze E F (T.seatAt F x 2)‖ ^ 2 := by
  change ‖gapScale _‖ = ‖gapScale _‖ * _
  rw [h.seat_z he s, h.seat_z (he.trans hf) s]
  exact h.thick_ratio he hf s.two_le

lemma flag_mono (c : T.flag E x) : T.flag F x := by
  have l := c.2
  refine ⟨c.1, ?_⟩
  rw [h.seat_Lratio he hf s]
  rw [h.seat_Kratio he hf s] at l
  trop [l, h.squeeze_hi he hf (T.seatAt F x 2)]

omit hf

lemma seat_K : ‖K x‖ = ‖K (T.seatAt E x)‖ * ‖L (T.seatAt E x)‖ ^ 2 := by
  rw [h.seat_Ln he s, ← h.seat_Kratio le_rfl he s, h.seat_one]

lemma seat_depth : ‖K x‖ ≤ ‖K (T.seatAt E x)‖ := by
  rw [h.seat_K he s]
  trop [(h.seat_spot he s).horiz_le]

lemma tiny_black (c : T.black (x 2)) (k : ‖L (T.seatAt E x)‖ < ‖K (T.seatAt E x)‖) :
    ‖L (T.seatAt E x)‖ ≤ de (-40) := by
  have l : ‖K x‖ ≤ ‖maxExp‖⁻¹ := h.black_len s.two_le c
  trop [l, h.seat_K he s, k]

lemma seat_post (m : E ≤ maxExp) :
    T.Post (rim true E) (T.seatAt E x) (T.flag E x) where
  toSpot := h.seat_spot he s
  bound := h.seat_bound he s
  L_ge := (rim_ge he m true).trans (by rw [h.seat_Ln he s]; exact h.squeeze_lo he _)
  K_ge := s.K_ge.trans (h.seat_depth he s)
  reach := h.seat_reach he s
  near := h.seat_near he s
  short c := ⟨c.2, h.tiny_black he s c.1 c.2⟩

lemma seat_ax : T.V.p.back 1 E (T.seatAt E x 2) = x 2 := by
  rw [h.seat_z he s, rise, h.vert.duet.back_φ he, h.vert.duet.φ_one]

/-- The axial scale is also stable under small isotropic variations.
When short, we use the analogous stability at the junction. -/
lemma seat_neighbors (t : T.Seat y) (ng : Neighbors x y False False) :
    Neighbors (T.seatAt E x) (T.seatAt E y) (T.flag E x) (T.flag E y) := by
  intro l
  let p := T.seatAt E x
  let q := T.seatAt E y
  let d := T.squeeze 1 E
  have m : Spot p := h.seat_spot he s
  have dz : ‖q 2 - p 2‖ < longLen p := (norm_le_pi_norm (q - p) 2).trans_lt l
  have hz := dz.trans_le m.long_le
  have D : Relative d := h.rel_squeeze le_rfl he
  have lx : ‖L p‖ = ‖d (p 2)‖ := h.seat_Ln he s
  have ly : ‖L q‖ = ‖L p‖ :=
    (h.seat_Ln he t).trans ((D.stable hz).trans lx.symm)
  have lp : 0 < ‖L p‖ := norm_pos_iff.mpr m.horiz.ne'
  have kx : ‖K x‖ = ‖K p‖ * ‖L p‖ ^ 2 := h.seat_K he s
  have ky : ‖K y‖ = ‖K q‖ * ‖L q‖ ^ 2 := h.seat_K he t
  have dl : ‖y 2 - x 2‖ = ‖L p‖ ^ 2 * ‖q 2 - p 2‖ := by
    have e := (rate_rel h.vert.duet le_rfl he).change_var
      (h.vert.duet.back_road le_rfl he).toLine hz
    rw [show T.V.p.back 1 E (p 2) = x 2 from h.seat_ax he s,
      show T.V.p.back 1 E (q 2) = y 2 from h.seat_ax he t,
      ← h.squeeze_sq le_rfl he, norm_pow] at e
    rw [lx]
    exact e
  have kk : ‖K q‖ = ‖K p‖ := by
    rcases le_total ‖L p‖ ‖K p‖ with k | k
    · -- The evident direct comparison.
      rw [longLen, max_eq_right k] at dz
      have j := (norm_K_sub (show Spot q from h.seat_spot he t).two_le
          m.two_le).trans_lt dz
      trop [j]
    · -- Compare at junction. Horizontal (as well as axial) closeness is available there.
      have ax : ‖y 2 - x 2‖ < 1 := by trop [dl, hz, m.horiz_le]
      have hp : ‖hor q - hor p‖ < ‖L p‖ := by
        rw [← map_sub, ← max_eq_left k]
        exact (norm_hor_le _).trans_lt l
      have ho : ‖hor y - hor x‖ < 1 := by
        rw [norm_L] at hp
        have r := D.inv.close_smul hz (h.seat_hor_inv he s) hp
        rwa [h.seat_hor_inv he t, ← norm_L x, s.unit] at r
      have e := (ng (by rw [s.long, norm_asymptoticVector3, map_sub]; exact max_lt ho ax)).2.1
      trop [e, kx, ky, lp, ly]
  refine ⟨ly, kk, ?_⟩
  change (T.black (y 2) ∧ ‖L q‖ < ‖K q‖) ↔ T.black (x 2) ∧ ‖L p‖ < ‖K p‖
  rw [ly, kk]
  -- For caps we only need black stability when K is longer.
  refine and_congr_left fun k => ?_
  rw [longLen, max_eq_right k.le] at dz
  have ax : ‖y 2 - x 2‖ < ‖K x‖ := by trop [dl, dz, kx, lp]
  have ay : ‖x 2 - y 2‖ < ‖K y‖ := by rw [norm_sub_rev]; trop [ax, kx, ky, kk, ly]
  exact ⟨fun c => h.black_near t.two_le c ay,
    fun c => h.black_near s.two_le c ax⟩

/-! ## Entry and terminal tests -/

section
omit he

lemma no_flag : ¬T.flag 1 x := by
  rintro ⟨_, l⟩
  rw [h.seat_one, s.unit] at l
  exact s.vert_le.not_gt l

lemma final_depth : ‖K (T.seatAt maxExp x)‖ = 1 := by
  have m := h.seat_K maxExp_big s
  rw [h.seat_Ln maxExp_big s, h.seat_z maxExp_big s,
    h.squeeze_n_sq maxExp_big s.two_le,
    show gapScale (x 2) = K x from rfl] at m
  trop [m, s.K_ge]

lemma profile_fits :
    T.profile (T.seatAt maxExp x 2) ≤ T.radius * L (T.seatAt maxExp x) ∧
    L (T.seatAt maxExp x) ≤ T.radius * T.profile (T.seatAt maxExp x 2) := by
  rw [T.profile_inner (h.seat_inside maxExp_big s).le, h.seat_L maxExp_big s,
    div_eq_mul_one_div, mul_left_comm,
    mul_left_comm T.radius (T.squeeze ..)]
  have p := ((h.rel_squeeze le_rfl maxExp_big).pos (T.seatAt maxExp x 2)).le
  have a : 1 ≤ 10 * T.R * L x := (inv_le_iff_one_le_mul₀' (by have := h.rp; positivity)).mp s.lower
  constructor
  · apply mul_le_mul_of_nonneg_left _ p
    unfold radius
    linarith
  · apply mul_le_mul_of_nonneg_left _ p
    unfold radius
    linarith [s.upper, h.rp]

lemma not_black (l : |T.seatAt maxExp x 2| ≤ 0.95) :
    ¬T.black (x 2) :=
  bright (by rwa [← h.seat_z maxExp_big s])

end

/-!
## Return boxes and pivots through the vertical stretch

There is no anisotropy cost for back maps in box units here either.
Outside caps we show a short pivot persists, using X probes brought
through the horizontal segment. Where the axial coordinate is
shorter, we may need a Z probe instead. Then axial length is less
than one and the normalized shear from the radial multiplier is negligible.
-/

include hf

omit s in
lemma bw_innerV {y} (hy : L (T.innerV E F y) ≤ T.radius) :
    T.bw true E F y = T.innerV E F y := by
  obtain ⟨z, e⟩ := (h.v_road (he.trans hf)).bij.2 (y 2)
  have k : T.innerV E F y 2 = T.rise E z := by
    change T.V.p.back E F (y 2) = _
    rw [← e]
    exact h.vert.duet.back_φ (he.trans hf) _ _
  have f := h.v_map he hf hy k
  rw [e, show hor (T.innerV E F y) = _ from hor_mk3 _ _,
    smul_inv_smul₀ ((h.rel_squeeze he hf).pos _).ne', mk3_hor] at f
  exact (congrArg (T.bw true E F) f.symm).trans (h.bw_fw he hf _ _)

/-- Exactness throughout the cell. Indeed in the backward formula,
output radius varies relatively little. -/
lemma bw_innerV_cell {y} (hy : y ∈ cell (T.seatAt F x)) :
    T.bw true E F y = T.innerV E F y := by
  let q := T.seatAt F x
  let p := T.seatAt E x
  have spot : Spot q := h.seat_spot (he.trans hf) s
  let D := h.rel_squeeze he hf
  have l := (spot.coord_lt.mp hy).2.trans_le spot.vert_le
  have e : (T.squeeze E F (q 2))⁻¹ * L q = L p :=
    (inv_mul_eq_iff_eq_mul₀ (D.pos _).ne').mpr (h.seat_Lratio he hf s)
  apply h.bw_innerV he hf
  rw [innerV, radius_smul (x := y) (inv_pos.mpr (D.pos (y 2))).le (hor_mk3 _ _)]
  have c := D.inv.close_smul l e (um_symm_lt (spot.L_close hy))
  refine (sub_le_iff_le_add.mp (col_lt (L_nonneg _) c).le).trans ?_
  linarith only [h.radius_pos, show L p ≤ _ from h.seat_bound he s]

/-- Vertical backward transitions are cheap in box units. -/
lemma seat_return :
    Returns (T.seatAt E x) (T.seatAt F x) (T.bw true E F) := by
  let q := T.seatAt F x
  let p := T.seatAt E x
  have spot : Spot q := h.seat_spot (he.trans hf) s
  have ctr : T.bw true E F q = p := h.seat_bw he hf s
  let d := T.squeeze E F
  let r := T.V.p.rate E F
  let b := T.V.p.back E F
  have D : Relative d := h.rel_squeeze he hf
  have R : Relative r := rate_rel h.vert.duet he hf
  have B : ScalarLine.Line b r := (h.vert.duet.back_road he (he.trans hf)).toLine
  refine Returns.of_cell spot ctr (h.regular_bw he hf _) (fun _ => h.bw_innerV_cell he hf s) ?_
  intro v hv
  have a : PositiveOrderJetBound (ScalarLine.dirs 1)
    (fun w => pos q w 2) v (ScalarLine.dirs ‖K q‖) := by
    simpa only [sub_add_cancel] using (jet_ax_pos q hv).map.add_const (q 2)
  have k := (spot.coord_lt.mp (spot.pos_mem_cell.mpr hv)).2
  have k1 := k.trans_le spot.vert_le
  refine coord_jet ?_ ?_
  · simp only [innerV, hor_mk3]
    have j := ((D.inv.jet _).mono_ball spot.vert_le).comp a
    refine (j.smul (jet_hor_pos q hv)).mono ?_
    rw [norm_inv, D.stable k1, show L q = d (q 2) * L p from h.seat_Lratio he hf s]
    trop
  · change JetBound _ (fun w => b (pos q w 2) - p 2) _ _
    have sc : ‖K p‖ = ‖K q‖ * ‖r (q 2)‖ := by
      have m := h.seat_Kratio he hf s
      rw [← norm_pow, h.squeeze_sq he hf] at m
      exact m
    refine ((B.sub_const (p 2)).jetNorm ((R.jet _).mono_ball spot.vert_le) ?_ ?_).comp a
    · have e : b (q 2) = p 2 := congrFun
        ((h.bw_innerV_cell he hf s (mem_cell_self _)).symm.trans ctr) 2
      rw [← e, R.change_var B k1, sc]
      trop [k]
    · rw [sc, R.stable k1]

omit hf

lemma seat_base : T.bw true 1 E (T.seatAt E x) = x :=
  (h.seat_bw le_rfl he s).trans (h.seat_one x)

/-- Linearization: the only shear is multiplied by the axial
increment and costs small when output K is short. -/
lemma seat_dirDerivWithin (a : 𝓡) :
    let y := T.seatAt E x
    let d := T.squeeze 1 E (y 2)
    ∃ c : AsymptoticVector2, ‖c‖ ≤ ‖a‖ ∧ ∀ u,
      dirDerivWithin univ (mk3 u a) (T.bw true 1 E) y = mk3 (c + d⁻¹ • u) (a * d ^ 2) := by
  intro y d
  have eq : T.bw true 1 E =ᶠ[𝓝 y] T.innerV 1 E :=
    Eventually.mono ((isOpen_cell y).mem_nhds (mem_cell_self _))
      fun _ hx => h.bw_innerV_cell le_rfl he s hx
  let D := fun z => (T.squeeze 1 E z)⁻¹
  have j : Relative D := (h.rel_squeeze le_rfl he).inv
  let b := T.V.p.back 1 E
  have l : ScalarLine.Line b (T.V.p.rate 1 E) := (h.vert.duet.back_road le_rfl he).toLine
  refine ⟨dirDerivWithin univ a D (y 2) • hor y, ?_, fun u => ?_⟩
  · have e : ‖hor y‖ = ‖d‖ := (norm_L y).symm.trans (h.seat_Ln he s)
    have cost := ((j.jet (y 2)).map.dirDerivWithin_ball zero_lt_one a).norm
    change ‖dirDerivWithin univ a D (y 2)‖ ≤ ‖a‖ * (‖d⁻¹‖ / 1) at cost
    trop [cost, e]
  · rw [dirDerivWithin_univ, eq.fderiv_eq, ←dirDerivWithin_univ]
    have i : HasRegularDerivAlongAt y (mk3 u a) (fun z => z 2) a := HasRegularDerivAlongAt.id.apply 2
    have m : HasRegularDerivAlongAt y (mk3 u a) hor u := by
      simpa using (HasRegularDerivAlongAt.id (x := y) (v := mk3 u a)).clm hor
    rw [show d ^ 2 = T.V.p.rate 1 E (y 2) from h.squeeze_sq le_rfl he _]
    exact (CDAt.mk3 ((i.after D (j.reg.regAt univ_mem)).smul m)
      ((Asymptotic.ScalarLine.Line.cdat l).comp i)).eqn

variable {b : AsymptoticVector3 → AsymptoticVector3}
  (rb : Regular b) {z : AsymptoticVector3} {da dz : 𝓡}
include rb

lemma seat_loud {u v} (l : Loud z da dz b x u)
    (e : dirDerivWithin univ v (T.bw true 1 E) (T.seatAt E x) = u) :
    Loud z da dz (b ∘ T.bw true 1 E) (T.seatAt E x) v := by
  have j := ((h.regular_bw le_rfl he true).regAt (x := T.seatAt E x) univ_mem).cdat v
  have m := (j.after b (rb.regAt univ_mem)).2
  rw [h.seat_base he s, e] at m
  unfold Loud
  rw [Function.comp_def, m]
  exact l

lemma seat_loudX (l : LoudX z da dz b x) :
    LoudX z da dz (b ∘ T.bw true 1 E) (T.seatAt E x) := by
  obtain ⟨c, k, e⟩ := h.seat_dirDerivWithin he s 0
  have zero : c = 0 := by simpa using k
  refine h.seat_loud he s rb l ?_
  rw [arm, e, zero, zero_add, zero_mul, h.seat_hor_inv he s]
  rfl

/-- Enough for a probe if K is short. Take the Z probe at the
junction point, scale and correct for shear. -/
lemma seat_loudZ (l : LoudZ z da dz b x) (k : ‖K (T.seatAt E x)‖ ≤ ‖L (T.seatAt E x)‖) :
    Probe z da dz (b ∘ T.bw true 1 E) (T.seatAt E x) := by
  let y := T.seatAt E x
  let d := T.squeeze 1 E (y 2)
  have pos : 0 < d := (h.rel_squeeze le_rfl he).pos _
  let a := K x / d ^ 2
  have bound : ‖a‖ ≤ ‖K y‖ := by
    rw [show a = K x / d ^ 2 from rfl, norm_div, h.seat_K he s, h.seat_Ln he s]
    change ‖K y‖ * ‖d‖ ^ 2 / ‖d ^ 2‖ ≤ _
    trop
  obtain ⟨c, m, e⟩ := h.seat_dirDerivWithin he s a
  refine ⟨mk3 (d • -c) a, ?_, h.seat_loud he s rb l ?_⟩
  · rw [norm_asymptoticVector3, hor_mk3, norm_smul, norm_neg, shortLen, min_eq_right k]
    have bd : ‖d‖ ≤ 1 := h.squeeze_hi le_rfl he _
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) bd).trans (m.trans bound)) bound
  · rw [e]
    change mk3 (c + d⁻¹ • d • -c) (K x / d ^ 2 * d ^ 2) = _
    rw [inv_smul_smul₀ pos.ne', add_neg_cancel, div_mul_cancel₀ _ (pow_ne_zero _ pos.ne')]

/-- Outside caps we always have a probe; we use only availability of
X on bright points and Z near guides, supplied separately by horizontal geometry. -/
lemma seat_probe
    (vx : ¬T.black (x 2) → LoudX z da dz b x)
    (vz : ‖K x‖ < 1 → LoudZ z da dz b x) (safe : ¬T.flag E x) :
    Probe z da dz (b ∘ T.bw true 1 E) (T.seatAt E x) := by
  let y := T.seatAt E x
  by_cases c : T.black (x 2)
  · have l : ‖K x‖ < 1 := (h.black_len s.two_le c).trans_lt (by trop)
    exact h.seat_loudZ he s rb (vz l) (not_lt.mp fun k => safe ⟨c, k⟩)
  rcases le_or_gt ‖L y‖ ‖K y‖ with k | k
  · exact (h.seat_loudX he s rb (vx c)).probe k
  · have l := (h.seat_depth he s).trans_lt (k.trans_le (h.seat_spot he s).horiz_le)
    exact h.seat_loudZ he s rb (vz l) k.le

end Good
end HarmonicTransfer.Tip.Turn

end

end OAI.MathematicalPhysics.NavierStokes
