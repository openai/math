module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole.Playback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Digit

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole.Chamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Functor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Optical stencil: implementation of `Pole.LaneTheory`

Everything here aims at the reading theorem of `Playback`,
calculating effects of playing an optical stencil in an ordinary
packet: smallness at the marked term for vacuum and bare responses,
and the film (finite divided difference data) predicted by the
double pole for optical gain.

* **Booth**: geometry, film calculation, assembly at a pose
  from slot-wise data (`Poster`).
* **Palette**: stamp kinematics, pullback and pole adapter,
  casting criterion.
* **Cast**: furnishing the microscopic lines.

The proof will go by *layers*, e.g. the poster criterion is
essentially about slot integration and optical aperture, and asks
for a pole input; the casting criterion is more microscopic and
includes matches of poses and slots for getting the pole input,
not touching the optical problem itself. Finally Digit will
supply those matches from actual data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
# Booth

For the double-pole stencil calculation. We sit in an actual pose,
use its frame to sample angles, and obtain:

* a boosted slit chamber with the geometry required by the pole;
* an analytic angular parametrization on the thick slit, with the
  affine denominator's argument equal to the sampling coordinate
  plus a tiny shift;
* enough **physical** optical aperture to access thin insets at the
  actual knots.

In particular, the slit needn't be chosen with any awareness of
where optical equations ought to be available beyond those insets.
-/

section
open scoped XPay

open ZoomCalc
open scoped Matrix
open Pen

variable [Zoom] {s : Staff}

namespace Site

variable (r : Site) (l : WZ.Slip s)

def chart : PoseChart :=
  ⟨l.snap.wing r.e, r.z, r.a.1, l.snap.mill.α⟩

def poleAxis : Vec := PoseChart.axis r.a.2

def plate : Plate where
  hit := (r.chart l).hit
  jac := (r.chart l).jac
  scale := (l.snap.mill.α : KC)^2

/-- Unital complex inclusion. -/
abbrev ι : K →+* KC := algebraMap K KC

/-- Pole microscope through the pose.

* Pen index N=200000 for carrier size, Q=160000 for optical
  displacement: we're in the regime extreme in the small-Q/N direction.
* A=400000: much tinier boost scale, hence a large cost if
  we attempt thick-slit sampling physically.
* Chamber widths: in position we can afford a thin strip since
  even the optical residue isn't probing all the way down to carrier
  scale. In momentum we use the thick/thin strategy of `Pole`.
-/
def slit : Slit where
  inv x := (((r.chart l).pulled l.snap.nom x)⁻¹).map ι
  w := l.k.w 104000
  h := l.k.w 109000
  N := l.k.w 200000
  Q := l.k.w 160000
  A := l.k.w 400000
  z := r.poleAxis
  q := l.snap.mill.q
  r := (valZ (r.frame l.snap).rho).toReal

def send (z : Cameo.Screen) : Vec := (r.frame l.snap).send (l.snap.scale • z)

def recv (p : Vec) : Vec := ((r.chart l).jac r.poleAxis)ᵀ *ᵥ p

/-- Angular probe in boosted covectors. -/
def ray (z : Cameo.Screen) : Vec := r.recv l (r.send l z)

def shift : Cameo.Screen :=
  l.snap.scale⁻¹ • (r.frame l.snap).y (r.frame l.snap).minus

/-- Pose chart checks. Also used away from optical sampling. -/
structure Booth (g : Stave.Gear) : Prop where
  aligned : Aligned l.k g l.snap.mill
  nominal : Stave.Nominal g l.snap.nom
  valid : (r.chart l).Valid l.snap.nom g (l.k.w 400000)
  lit : (r.chart l).Lit r.a.2

/-- Pose chart checks with a fee-controlled optical frame. -/
structure Focus (g : Stave.Gear) (b : ℝ) : Prop extends r.Booth l g where
  entry : b ≤ l.k.w 0
  frame : (r.frame l.snap).Valid b

/-! ## Axis identities -/

theorem hit_axis : (r.chart l).hit r.poleAxis = r.hit l.snap :=
  (r.chart l).hit_axis _

theorem frame_axis : (r.chart l).frame r.poleAxis = (r.frame l.snap).F := by
  rw [poleAxis, PoseChart.frame, PoseChart.Z_axis, PoseChart.a_axis]
  rfl

theorem screen_axis : (r.chart l).screen l.snap.nom r.poleAxis = r.Γ l.snap := by
  rw [poleAxis, PoseChart.screen, PoseChart.metric, PoseChart.Z_axis, PoseChart.a_axis]
  rfl

theorem pol_axis : (r.chart l).pol r.poleAxis = r.pol l.snap := by
  rw [poleAxis, PoseChart.pol, PoseChart.Z_axis, PoseChart.a_axis]
  rfl

/-! ## Matrix dilations -/

section

variable (α : K)

open PoseChart

theorem weight_across (i) : weights α (screen i) = α :=
  (ite_eq_right (screen_ne_zero i)).trans (ite_eq_right (screen_ne_three i))

theorem boost_transpose : (boost α)ᵀ = boost α := by simp [boost]

theorem boost_inv_mul (ha : α ≠ 0) : boost α⁻¹ * boost α = 1 := by
  rw [boost, boost, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg _ (funext fun i => ?_)
  change weights α⁻¹ i * weights α i = 1
  unfold weights; split
  · rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha)]
  · split
    · exact one_mul _
    · exact inv_mul_cancel₀ ha

theorem boost_inv (ha : α ≠ 0) : (boost α)⁻¹ = boost α⁻¹ :=
  Matrix.inv_eq_left_inv (boost_inv_mul α ha)

theorem boost_apply (u : Vec) (i) : (boost α *ᵥ u) i = weights α i * u i :=
  Matrix.mulVec_diagonal ..

end

variable {r l} {g : Stave.Gear} {b : ℝ} {x u : Vec}

local notation "c₀" => r.chart l
local notation "M₀" => PoseChart.pulled (r.chart l) l.snap.nom
local notation "J₀" => PoseChart.jac (r.chart l)
local notation "d₀" => r.slit l
local notation "α" => l.snap.mill.α
local notation "q" => l.snap.mill.q
local notation "W" => l.k.w
local notation "F₀" => r.frame l.snap

open PoseChart (boost weights)

/-! ## Strip geometry -/

theorem jac_eq (r : Site) (l : WZ.Slip s) (x) :
    (r.chart l).jac x = (r.chart l).frame x * boost l.snap.mill.α := rfl

namespace Booth

variable (h : r.Booth l g)
include h

theorem alpha : ExactPrice (W 400000) α := h.aligned.fine.dials.α.toExactPrice

theorem displacement : ExactPrice (W 160000) q := h.aligned.fine.dials.q.toExactPrice

theorem scale : ExactPrice (W 160000 - W 400000) l.snap.scale :=
  h.displacement.div h.alpha

theorem inv_jac (x) : (J₀ x)⁻¹ = boost α⁻¹ * ((c₀).frame x)⁻¹ := by
  rw [jac_eq, Matrix.mul_inv_rev, boost_inv _ h.alpha.ne_zero]

theorem inv_M (x) :
    (M₀ x)⁻¹ = α^2 •
      ((J₀ x)⁻¹ * (l.snap.nom ((c₀).hit x))⁻¹ * ((J₀ x)⁻¹)ᵀ) := by
  rw [PoseChart.pulled, show (c₀).β = α from rfl,
    EE.Spot.inv_smul (inv_ne_zero (pow_ne_zero _ h.alpha.ne_zero)), inv_inv]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv,
    ← mul_assoc]

theorem fee : PoseChart.fee g ≤ W 5 := by
  unfold PoseChart.fee
  penfee [h.aligned.entry]

theorem strip :
    disc (W 10) r.poleAxis ⊆ PoseChart.strip g (W 400000) r.a.2 := by
  intro x hx
  rw [mem_disc] at hx
  constructor
  · have t : High (W 10) (PoseChart.trans x - PoseChart.trans r.poleAxis) :=
      high_pi_iff.mpr fun i => hx.apply i.castSucc
    rw [poleAxis, PoseChart.trans_axis, sub_zero] at t
    exact t.mono (by penfee [])
  · rw [mem_disc, ← PoseChart.axis_end r.a.2]
    exact (hx.apply 3).mono (by penfee [h.fee])

theorem cell :
    disc (W 10) r.poleAxis ⊆ (c₀).cell (W 400000) :=
  h.strip.trans (h.valid.strip_sub h.lit)

end Booth

theorem parent_disc : (d₀).parent ⊆ disc (W 175000) r.poleAxis := by
  intro x hx
  rw [mem_disc]
  refine high_pi_iff.mpr fun i => (hx i).mono ?_
  unfold Slit.xFee slit
  dsimp only
  split <;> penfee []

theorem room_parent : (d₀).room ⊆ (d₀).parent := by
  intro x hx i
  refine (hx i).mono ?_
  unfold Slit.xFee slit
  dsimp only
  split <;> penfee []

theorem outer : (d₀).parent ⊆ disc (W 10) r.poleAxis :=
  parent_disc.trans (disc_anti (by penfee []))

namespace Booth

variable (h : r.Booth l g)
include h

theorem symm (x) : (M₀ x).IsSymm := by
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (h.nominal.symm _).eq, Matrix.transpose_transpose, mul_assoc]

theorem unit_M (hx : x ∈ disc (W 10) r.poleAxis) : IsUnit (M₀ x).det :=
  (h.valid.pulled_low (h.cell hx)).ne_zero.isUnit

theorem unit_jac (hx : x ∈ disc (W 10) r.poleAxis) : (J₀ x).det ≠ 0 := by
  rw [h.valid.jac_det]
  exact mul_ne_zero (pow_ne_zero _ h.alpha.ne_zero)
    (h.valid.frame_low (h.cell hx)).ne_zero

theorem row (hx : x ∈ disc (W 10) r.poleAxis) (i) :
    (M₀ x)⁻¹ 0 i = if i = 3 then -1 else 0 := by
  have t := congrArg (fun m => m 3 i) (Matrix.mul_nonsing_inv _ (h.unit_M hx))
  simp [Matrix.mul_apply, h.valid.rosen (h.cell hx), Matrix.one_apply,
    neg_eq_iff_eq_neg, eq_comm (a := (3 : Fin 4))] at t
  rw [t]; split
  · rfl
  · exact neg_zero

theorem light_inv (hx : x ∈ disc (W 10) r.poleAxis) :
    Price (-W 5) (M₀ x)⁻¹ :=
  (h.valid.pulled_inv.price (h.cell hx)).mono (neg_le_neg h.fee)

/-- To see the small components it suffices to factor out the diagonal
matrices, not just invoke qualitative Rosen geometry. -/
theorem fine_inv (hx : x ∈ disc (W 10) r.poleAxis) :
    (∀ i, Price (W 400000 - W 6) ((M₀ x)⁻¹ (screen i) 3)) ∧
      Price (2*W 400000 - W 6) ((M₀ x)⁻¹ 3 3) := by
  let f := ((c₀).frame x)⁻¹
  let H := f * (l.snap.nom ((c₀).hit x))⁻¹ * fᵀ
  have pf := h.valid.frame_inv.price (h.cell hx)
  have ph : Price (-W 6) H :=
    ((pf.matMul (h.nominal.inv_price _)).matMul pf.transposeZ).mono
      (by penfee [h.fee, h.aligned.entry])
  have eq : (M₀ x)⁻¹ = α^2 • (boost α⁻¹ * H * boost α⁻¹) := by
    rw [h.inv_M, h.inv_jac, Matrix.transpose_mul, boost_transpose]
    dsimp only [H, f]
    simp only [mul_assoc]
  have tip i : (M₀ x)⁻¹ i 3 = α^2 * (weights α⁻¹ i * H i 3) := by
    rw [eq, Matrix.smul_apply, boost, Matrix.mul_diagonal, Matrix.diagonal_mul,
      show weights α⁻¹ 3 = 1 from rfl, mul_one, smul_eq_mul]
  constructor
  · intro i
    rw [tip, weight_across]
    penprice [h.alpha, ph.entry (screen i) 3]
  · rw [tip, show weights α⁻¹ 3 = 1 from rfl, one_mul]
    penprice [h.alpha, ph.entry 3 3]

theorem hol_hit : Hol (c₀).hit (disc (W 10) r.poleAxis) :=
  (h.valid.hit.hol h.lit).mono h.strip

theorem plate_good : (r.plate l).Good d₀ where
  nonzero := pow_ne_zero _ h.alpha.ofK.ne_zero
  hit hx := h.hol_hit.atZ ⟨_, disc_subset (outer (room_parent hx))⟩
  regular hx :=
    ((h.valid.jac.hol h.lit).mono h.strip).atZ ⟨_, disc_subset (outer (room_parent hx))⟩
  jac hx := h.valid.dif_hit (h.cell (outer (room_parent hx)))
  unit hx := h.unit_jac (outer (room_parent hx))

theorem hit_move [ArcTheory] (hx : x ∈ (d₀).room) :
    Price (W 170000) ((c₀).hit x - r.hit l.snap) := by
  rw [← hit_axis]
  refine (h.hol_hit.price_sub_of_difZ (p := -W 5) ?_ (outer (room_parent hx))
    mem_disc_self (mem_disc.mp (parent_disc (room_parent hx))).price).mono
      (by penfee [])
  intro z hz v hv
  rw [h.valid.dif_hit (h.cell hz)]
  exact ((h.valid.jac.price (h.cell hz)).mulVec hv).mono (by penfee [h.fee])

end Booth

namespace Focus

variable (h : r.Focus l g b)
include h

theorem rho : ExactPrice (d₀).r (F₀).rho := by
  obtain ⟨p, hp⟩ := exists_exact h.frame.rho_ne
  simp only [slit, exactPrice_iff_valZ.mp hp, EReal.toReal_coe]
  exact hp

theorem slit_good : (d₀).Good where
  positive := l.k.pos _
  fee := by dsimp only [slit]; penfee []
  freq := by dsimp only [slit]; penfee []
  scale := by dsimp only [slit]; penfee []
  boost := by dsimp only [slit]; penfee []
  lower := by
    change -W 104000 ≤ _
    penprice [h.entry, h.rho, h.frame.rho]
  upper := by
    change _ ≤ W 104000
    penprice [h.entry, h.rho, h.frame.rho_low]
  displacement := h.displacement.ofK
  hol := ((h.valid.pulled_inv.hol h.lit).mono (outer.trans h.strip)).cmat
  symm {x} _ := (h.symm x).inv.map _
  price hx := (h.light_inv (outer hx)).cmat.mono (by dsimp only [slit]; penfee [])
  row {x} hx i := by
    change ι ((M₀ x)⁻¹ 0 i) = _
    rw [h.row (outer hx)]
    split
    · rw [map_neg, map_one]
    · exact map_zero _
  cross hx i := ((h.fine_inv (outer hx)).1 i).ofK.mono (by dsimp only [slit]; penfee [])
  last hx := (h.fine_inv (outer hx)).2.ofK.mono (by dsimp only [slit]; penfee [])

end Focus

/-! ## Receiving and sending -/

theorem recv_apply (p : Vec) (i) :
    r.recv l p i = weights α i * ((F₀).Fᵀ *ᵥ p) i := by
  rw [recv, jac_eq, frame_axis, Matrix.transpose_mul, boost_transpose,
    ← Matrix.mulVec_mulVec, boost_apply]

theorem recv_amp (p : Vec) : -r.recv l p 3 = (F₀).amp p := by
  rw [recv_apply, show weights α 3 = 1 from rfl, one_mul, KnotFrame.amp, dotProduct_comm]
  rfl

theorem transpose_cancel (M : Pole.Mat) (h : M.det ≠ 0) (p : Vec) :
    (M⁻¹)ᵀ *ᵥ Mᵀ *ᵥ p = p := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ h.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec]

namespace Booth

variable (h : r.Booth l g)
include h

theorem launch_recv (p : Vec) :
    (r.plate l).launch (r.poleAxis, r.recv l p) = (r.hit l.snap, p) :=
  Prod.ext (hit_axis ..) (transpose_cancel _ (h.unit_jac mem_disc_self) _)

theorem recv_screen (p : Vec) (i : Fin 2) :
    (d₀).P r.poleAxis (r.recv l p) (screen i) =
      ι (α * (F₀).y ((F₀).sharp p) i) := by
  refine (ι.map_mulVec _ _ _).symm.trans ?_
  rw [h.inv_M, hit_axis, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, recv,
    transpose_cancel _ (h.unit_jac mem_disc_self), ← Matrix.mulVec_mulVec,
    h.inv_jac, frame_axis, ← Matrix.mulVec_mulVec, Pi.smul_apply, boost_apply, weight_across]
  rw [smul_eq_mul, ← mul_assoc, sq, mul_inv_cancel_right₀ h.alpha.ne_zero]
  rfl

end Booth

namespace Focus

variable (h : r.Focus l g b) {z : Cameo.Screen}
include h

theorem ray_amp (z) : Slit.rho (r.ray l z) = ι (F₀).rho := by
  change -ι (r.recv l _ _) = _
  rw [← map_neg, recv_amp, send, h.frame.amp_send]

/-- With angular sampling in the physical knot frame, we hit
exactly the same angle, up to **constant** shift, in slit
coordinates. -/
theorem ray_angle (z) (i) : (d₀).Z (r.ray l z) i = ι ((z + r.shift l) i) := by
  rw [Slit.Z, h.ray_amp]
  change (d₀).P r.poleAxis (r.recv l _) _ / (ι (F₀).rho * ι q) = _
  rw [h.recv_screen, send, h.frame.sharp_send, KnotFrame.y_smul, h.frame.y_dir,
    ← map_mul, ← map_div₀]
  refine congrArg ι ?_
  simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Snap.scale]
  have ha := h.alpha.ne_zero
  have hr := h.frame.rho_ne
  have hq := h.displacement.ne_zero
  field_simp
  ring

theorem entry_fee : KnotFrame.fee b ≤ W 5 := by
  unfold KnotFrame.fee
  penfee [h.entry]

theorem shift_price : Price (W 399000) (r.shift l) := by
  have f := (h.frame.legible.F_inv.mulVec h.frame.minus)
  exact (h.scale.inv.price.smul (price_pi_iff.mpr fun i => f.apply _)).mono
    (by penfee [h.entry, h.entry_fee])

theorem rise_drop (i) :
    ((F₀).Fᵀ *ᵥ (F₀).m *ᵥ (F₀).plus) (screen i) = 0 := by
  have s : (F₀).mF.IsSymm := by
    rw [Matrix.IsSymm, KnotFrame.mF, Matrix.transpose_mul, Matrix.transpose_mul,
      h.frame.legible.symm.eq, Matrix.transpose_transpose, mul_assoc]
  rw [Matrix.mulVec_mulVec]
  change (F₀).mF (screen i) 3 = 0
  rw [← s.apply, h.frame.legible.rosen, ite_eq_right (screen_ne_zero _)]

/-- No quadratic dependence in the screen covector before
boosting, essential to keep it in the thick chamber. -/
theorem linear_send (i) (ξ) :
    ((F₀).Fᵀ *ᵥ (F₀).send ξ) (screen i) =
      (F₀).rho * ((F₀).Fᵀ *ᵥ (F₀).m *ᵥ ((F₀).minus + (F₀).screen *ᵥ ξ)) (screen i) := by
  rw [KnotFrame.send_def, KnotFrame.flat, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Pi.smul_apply, Pi.add_apply, Pi.smul_apply, rise_drop h, smul_zero, add_zero, smul_eq_mul]

theorem thick (hz : z ∈ disc 0 0) : (d₀).Thick (r.ray l z) := by
  rw [mem_disc, sub_zero] at hz
  have v : Price (-(W 400000 - W 160000)) (l.snap.scale • z) := by
    simpa only [neg_sub, add_zero] using h.scale.price.smul hz.price
  have mt := h.frame.legible.F.transposeZ
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · rw [h.ray_amp]; exact h.rho.ofK
  · refine high_pi_iff.mpr fun i => ?_
    rw [h.ray_angle]
    exact ((hz.add (h.shift_price.high (by penfee []))).apply i).ofK
  · rw [ray, recv_apply, show weights α 0 = α^2 from rfl]
    have p := h.frame.send (by penfee []) v
    exact ((h.alpha.price.pow 2).mul ((mt.mulVec p).apply _)).mono
      (by dsimp only [slit]; penfee [h.entry, h.entry_fee])
  · rw [ray, recv_apply, weight_across, send, linear_send h]
    have x := (h.frame.screen_price.mulVec v)
    have u := mt.mulVec (h.frame.legible.m.mulVec ((h.frame.minus.mono (by penfee [])).add x))
    exact (h.alpha.price.mul (h.frame.rho.mul (u.apply _))).mono
      (by dsimp only [slit]; penfee [h.entry, h.entry_fee])

theorem ray_hol : Hol (r.ray l) Set.univ :=
  (Hol.const _).mulVecZ
    (h.frame.send_hol.comp ((Hol.const _).smul Hol.id) (Set.mapsTo_univ ..))

/-! ## Tiny angles and thin inset -/

theorem scale_tiny (hz : Price (W 610000) z) :
    Price (W 600000) (l.snap.scale • z) :=
  (h.scale.price.smul hz).mono (by penfee [])

theorem tiny (hz : Price (W 610000) z) : Price (-W 10) (r.send l z) :=
  (h.frame.send (p := 0) le_rfl ((h.scale_tiny hz).mono (by penfee []))).mono
    (by penfee [h.entry_fee])

theorem tiny_diff (hz : Price (W 610000) z) :
    Price (W 590000) (r.send l z - (F₀).send 0) :=
  (h.frame.lip (p := 0) le_rfl ((h.scale_tiny hz).mono (by penfee [])) .zero (W 600000)
    (by rw [sub_zero]; exact h.scale_tiny hz)).mono (by penfee [h.entry_fee])

theorem spot (hz : Price (W 610000) z) : (d₀).Spot (r.ray l z) := by
  refine ⟨h.thick (by rw [mem_disc, sub_zero]; exact hz.high (by penfee [])), fun i => ?_⟩
  rw [ray, recv_apply, weight_across]
  exact (h.alpha.price.mul ((h.frame.legible.F.transposeZ.mulVec (h.tiny hz)).apply _)).mono
    (by dsimp only [slit]; penfee [h.entry])

end Focus

namespace Booth

variable (h : r.Booth l g)
include h

/-- After undoing the boost, a thin covector motion is still small. -/
theorem thin_move {v} (hv : v ∈ (d₀).thin u) :
    Price (W 175000) (boost α⁻¹ *ᵥ (v-u)) := by
  refine price_pi_iff.mpr fun i => ?_
  rw [boost_apply, Pi.sub_apply]
  have k := (hv i).price
  unfold weights
  unfold Slit.uFee at k
  dsimp only [slit] at k
  split_ifs at k ⊢ <;> penprice [k, h.alpha]

/-- Small covector motion, even when we pull from the pose and launch away
from it. The frame displacement term loses no boost power. -/
theorem recv_move [ArcTheory] (hx : x ∈ (d₀).room) (hp : Price (-W 10) u)
    {v} (hv : v ∈ (d₀).thin (r.recv l u)) :
    Price (W 165000) (((J₀ x)⁻¹)ᵀ *ᵥ v - u) := by
  have xx := outer (room_parent hx)
  have cc := h.cell xx
  have s := ((h.valid.frame.hol h.lit).mono h.strip).price_sub_disc
    (fun _ hz => h.valid.frame.price (h.cell hz))
    xx mem_disc_self (mem_disc.mp (parent_disc (room_parent hx))).price
  rw [show ((J₀ x)⁻¹)ᵀ *ᵥ v - u = ((J₀ x)⁻¹)ᵀ *ᵥ (v - (J₀ x)ᵀ *ᵥ u)
    from by rw [Matrix.mulVec_sub, transpose_cancel _ (h.unit_jac xx)]]
  rw [h.inv_jac, Matrix.transpose_mul, boost_transpose, ← Matrix.mulVec_mulVec]
  have eq : boost α⁻¹ *ᵥ (v - (J₀ x)ᵀ *ᵥ u) =
      boost α⁻¹ *ᵥ (v - r.recv l u) -
      ((c₀).frame x - (c₀).frame r.poleAxis)ᵀ *ᵥ u := by
    simp only [recv, jac_eq, Matrix.mulVec_sub, Matrix.transpose_mul,
      boost_transpose, Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    simp only [← mul_assoc, boost_inv_mul _ h.alpha.ne_zero, one_mul,
      sub_sub_sub_cancel_right]
  rw [eq]
  have s' := (s.transposeZ.mulVec hp).mono (show W 170000 ≤ _ by penfee [h.fee])
  have e := ((h.thin_move hv).mono (by penfee [])).sub s'
  exact ((h.valid.frame_inv.price cc).transposeZ.mulVec e).mono (by penfee [h.fee])

/-- No determinant extension is needed: the inverse Jacobian is
directly regular on the chamber. -/
theorem launch_hol : Hol (r.plate l).launch ((d₀).inset u) := by
  have H : Set.MapsTo Prod.fst ((d₀).inset u) (PoseChart.strip g (W 400000) r.a.2) :=
    fun _ hz => h.strip (outer (room_parent hz.1))
  exact ((h.valid.hit.hol h.lit).comp Hol.id.fst H).pair
    (((h.valid.jac_inv.hol h.lit).comp Hol.id.fst H).transposeZ.mulVecZ Hol.id.snd)

end Booth

namespace Focus

variable (h : r.Focus l g b) {z : Cameo.Screen}
include h

/-- Even over a whole inset there is optical access. -/
theorem launch [ArcTheory] (hz : Price (W 610000) z)
    {p : Phase} (hp : p ∈ (d₀).inset (r.ray l z)) :
    (r.plate l).launch p ∈ disc (W 105000) (r.pole l.snap) := by
  have k := h.recv_move hp.1 (h.tiny hz) hp.2
  rw [mem_disc, high_prod_iff]
  constructor
  · exact (h.hit_move hp.1).high (by penfee [])
  · have t := k.add ((h.tiny_diff hz).mono (by penfee []))
    rw [sub_add_sub_cancel] at t
    exact t.high (by penfee [])

end Focus

/-! ## Null sampling -/

theorem form_quad (M : CM) (p : Vec) : Score.form M p = Pole.quad M p := by
  rw [Score.form, Pole.quad, dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change _ = vu p i * ∑ j, M i j * vu p j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ =>
    (mul_assoc _ _ _).trans (mul_left_comm _ _ _))

theorem Focus.null (h : r.Focus l g b) (z) :
    Score.Q l.snap.nominal (r.hit l.snap, r.send l z) = 0 := by
  rw [Score.Q, form_quad]
  change KC.cvec (r.send l z) ⬝ᵥ (KC.cmat (F₀).m)⁻¹ *ᵥ KC.cvec (r.send l z) = 0
  rw [← KC.cmat_inv, ← KC.cvec_mulVec, ← KC.c_dotProduct]
  change ι ((F₀).quad (r.send l z)) = 0
  rw [send, h.frame.quad_send, map_zero]

theorem Booth.quarter (h : r.Booth l g) :
    (c₀).quarter l.snap.nom r.poleAxis ^ 4 = (r.Γ l.snap).det := by
  have k := h.valid.quarter_pos (h.cell mem_disc_self)
  rw [PoseChart.quarter, Wing.quarter, screen_axis] at *
  have v := K.sqrt_pos.mp k
  rw [show 4 = 2*2 from rfl, pow_mul, K.sq_sqrt v.le, K.sq_sqrt (K.sqrt_pos.mp v).le]

end Site

/-! ## Widths of a year

We use, in particular:

* the grain price of finite DD is enormous, so all sample angles are tiny;
* stencil order vs. stencil width and tolerance: we have overwhelming
  vanishing order at disposal.

Harmless to have very many stencil nodes and probe very high orders:
the price arithmetic here doesn't charge any finite repetitions.
-/

open Cameo

variable [Request] [Design] [Forecast]

abbrev InYear (k : Key) (y : Year) : Prop := ∃ a, k.w = y.pen a

variable {k : Key} {y : Year}

omit [Zoom] in
theorem InYear.big (h : InYear k y) : k.w 1000000 ≤ grain y := by
  obtain ⟨a, eq⟩ := h
  rw [eq]
  exact (y.width_bounds ..).2.le.trans (by xpay y.pos [])

theorem InYear.tiny (h : InYear k y) (d : Framelet) (i) :
    Price (k.w 610000) (d.sample (grain y) i) :=
  (d.price_sample _ i).mono ((k.mono (show 610000 ≤ 1000000 by decide)).trans h.big)

omit [Zoom] in
theorem InYear.stop (h : InYear k y) : 10^60 * (k.w 1000000 + y.tol) ≤
    k.w 155000 * Print.stop y.menu := by
  obtain ⟨a, eq⟩ := h
  rw [eq]
  have hi := (y.width_bounds (Year.penPage a) 1000000).2.le
  have lo := Cameo.x_le_pen y a 155000
  exact (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity)).trans
    ((show _ ≤ y.x * Print.stop y.menu by xpay y.pos []).trans
      (mul_le_mul_of_nonneg_right lo (by positivity)))

omit [Zoom] in
theorem tol_pos (y : Year) : 0 < y.tol := by xpay y.pos []

theorem InYear.fee {l : WZ.Slip s} (h : InYear l.k y) (r : Site) :
    4*(r.slit l).fee ≤ l.k.w 155000 * Print.stop y.menu := by
  apply le_trans _ h.stop
  dsimp only [Slit.fee, Site.slit]
  penfee [tol_pos y]

variable {m : Menu}

def swatch (k : Key) : Solo.Swatch (Index m) where
  node i := i.val + 1
  inj _ _ h := Fin.ext (Nat.cast_injective (add_right_cancel h))
  δ := k.w 155000
  nonneg := (k.pos _).le

theorem swatch_x (k : Key) : (swatch (m := m) k).x = node := by
  funext i
  simp [Solo.Swatch.x, swatch, node]

theorem node_exact (i : Index m) : ExactPrice 0 (node i) := by
  convert ExactPrice.real (show (i.val : ℝ) + 1 ≠ 0 by positivity) using 1
  simp [node]

variable [Press]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Play

open Site (ι)

/-! ## A chord calculation -/

/-- Through a pose. This coefficient is independent of node. It uses
the *actual* chirp wage; no approximation to a stationary formula. -/
def paid (t : Play m) (l : WZ.Slip (Print.staff m)) (r : Site) (v : K) : KC :=
  ((r.Γ l.snap).det⁻¹)^6 • (t.row l r • t.wage l r v)

/-- Each node here represents a lane at one fixed value of the slot
coordinate. The anchor argument has already been inserted in `f`;
`f` includes the lane-spacing weight. Its exact relation to the
pole output at tiny angles is all the aperture agreement we'll need. -/
structure Chord (t : Play m) (l : WZ.Slip (Print.staff m)) (r : Site) (v : K)
    (c : Solo.Scene) (I : Finset σ) (a : Index m → Cue σ)
    (f : Index m → Vec → KC) : Prop where
  staged : Staged (swatch l.k) c (r.slit l) I a
  b_price : Price 0 (t.bvec l)
  b (i) : (a i).b = ι ∘ t.bvec l
  node (i) : (a i).node = ι (node i)
  coef (i) : (a i).coef c (r.slit l) I = t.paid l r v
  exact (i) {W V} : (a i).Output c (r.slit l) I W V →
    ∀ z, Price (l.k.w 610000) z →
    f i (r.send l z) = t.base * (r.slit l).q^2 * (t.weight i • W (r.ray l z))

namespace Chord

variable {l : WZ.Slip (Print.staff y.menu)} {t : Play y.menu} {v : K} {r : Site}
variable {f : Index y.menu → Vec → KC} {c : Solo.Scene}
variable {I : Finset σ} {a : Index y.menu → Cue σ}
variable {b w : ℝ} {g : Stave.Gear}
variable (h : t.Chord l r v c I a f) (u : r.Focus l g b)
include h u

local notation "D" => r.slit l
local notation "F₀" => r.frame l.snap

theorem lead (i : Index y.menu) (z : Screen) :
    (a i).leading c (D) I (r.ray l z) =
      kernel (Pole.node i) (t.bvec l) (z + r.shift l) •
        ((F₀).rho^2 • t.paid l r v) := by
  have eq : (D).inc (a i).node (a i).b (r.ray l z) =
      ι (Pole.node i + t.bvec l ⬝ᵥ (z + r.shift l)) := by
    rw [Slit.inc, h.node, h.b, map_add]
    simp only [dotProduct, u.ray_angle, map_sum, map_mul, Function.comp_apply]
  rw [Cue.leading, h.coef, u.ray_amp, eq, mul_comm, mul_comm (ι _ ^2),
    kernel, Algebra.smul_def, Algebra.smul_def]
  change _ = ι _ * (ι _ * _)
  rw [map_pow, map_inv₀, map_pow, mul_assoc]

theorem column (z : Screen) :
    ∑ i, t.weight i • (a i).leading c (D) I (r.ray l z) =
      Cameo.column Pole.node t.weight (t.bvec l) (z + r.shift l) •
        ((F₀).rho^2 • t.paid l r v) := by
  simp only [h.lead u, Cameo.column, Finset.sum_smul, mul_smul]

/-- The response at knots, for one slot coordinate, after stencil
weighting. DD is safe even though the physical angle varies extremely
little across the knots. -/
theorem delivery [ArcTheory] [KnotTheory] [Pole.Theory] (yr : InYear l.k y)
    (run : t.Runs l w) (d : Framelet) :
    Price (w + l.k.w 108000)
      (film y l.snap.scale (F₀) (fun p => ∑ i, f i p) d -
        t.base * (t.factor l r d • (t.row l r • t.wage l r v))) := by
  obtain ⟨W, V, R⟩ := Theory.expansion h.staged
  let M := (F₀).rho^2 • t.paid l r v
  have hm : Price (-l.k.w 110000) M := by
    have rc := (R.output 0).coef
    rw [h.coef] at rc
    apply ((u.frame.rho.pow 2).smul rc).mono
    dsimp only [Site.slit]
    penfee [u.entry]
  -- The optical sum we actually want, continued in angle (and
  -- divided by the base). Its difference from Kcol • M will be
  -- small and analytic through the disc.
  let G (z : Screen) :=
    (D).q^2 * ∑ i, t.weight i • W i (r.ray l z)
  have hol : Hol G (disc 0 0) :=
    .mul (.const _) (.sum (fun i _ => .smul (.const _) <|
      (R.output i).hol.comp (u.ray_hol.mono (Set.subset_univ _))
        (fun _ hx => u.thick hx)))
  let Kcol := Cameo.column Pole.node t.weight (t.bvec l)
  have shift {z} (hz : z ∈ disc 0 0) :
      Price (l.k.w 399000) (Kcol (z + r.shift l) - Kcol z) := by
    have k : Hol Kcol (disc 0 0) := hol_column node_exact h.b_price
    have s : Price (l.k.w 399000) ((z + r.shift l) - z) := by
      simpa using u.shift_price
    simpa using k.price_sub_disc (fun _ => price_column node_exact run.price h.b_price)
      (disc_subset hz (mem_disc.mpr (s.high (by penfee [])))) hz s
  have price {z} (hz : z ∈ disc 0 0) :
      Price (l.k.w 108000) (G z - Kcol z • M) := by
    have k := R.test _ (yr.fee _) run.price (by rw [swatch_x]; exact run.moment) (u.thick hz)
    rw [h.column u] at k
    have k' : Price (l.k.w 108000) (G z - Kcol (z + r.shift l) • M) :=
      k.mono (by dsimp only [Site.slit]; penfee [])
    have ks := (shift hz).smul hm
    rw [sub_smul] at ks
    simpa only [sub_add_sub_cancel] using k'.add (ks.mono (by penfee []))
  -- Knot calculus on the continued sum, then return to actual values.
  have k := KnotTheory.kernel_dd (c := d) node_exact run.price h.b_price hm
    (grain_pos y) (fun _ hs _ => ⟨G, hol.mono (disc_anti hs.le),
      fun _ hz => price (disc_anti hs.le hz), rfl⟩)
  have actual :
      film y l.snap.scale (F₀) (fun p => ∑ i, f i p) d =
        t.base * dd _ (grain y) G d := by
    change _ = t.base • (_ : KC)
    rw [← dd_const_smul]
    refine dd_congr fun j => ?_
    dsimp only [G]
    rw [smul_eq_mul, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h.exact i (R.output i) _ (yr.tiny _ _)
  rw [actual, ← mul_sub, factor, mul_smul, mul_smul]
  exact (run.base.mul k).mono (by penfee [yr.big])

end Chord

/-! ## Slot summation -/

variable (t : Play m) (l : WZ.Slip (Print.staff m)) (r : Site)

section

omit [Press]

def clock (i : Index m) (v : K) : K :=
  l.snap.clkM r.e (Solo.plot (t.lane l i) r.z r.a v)

def slot {A : Type} [SMul K A] (i : Index m) (v : K) (f : K → A) : A :=
  Badge.step (Print.staff m).lanes • f (t.clock l r i v)

def stack {A : Type} [AddCommMonoid A] [SMul K A] (f : K → A) (v : K) : A :=
  ∑ i, t.slot l r i v f

theorem lift_clock (i : Index m) (U) : LiftsOn (t.clock l r i) U := by
  unfold clock
  dsimp only [Snap.clkM, Solo.plot, Pen.Spot.t, Pen.Spot.z, Pen.Spot.l, Pen.Spot.a, Solo.bell]
  exact .sub (.add (.const _) (.mul (.const _) .id)) (.const _)

omit [Request] [Design] [Forecast] in
theorem visible_lifts {l : WZ.Slip s} {Ω : Avg.Port} {I} {f : K → OH}
    (h : WZ.Coupon.View.Visible l Ω I f) {z} (hz : z ∈ Ω) :
    Lifts (fun cm => f cm z) := by
  obtain ⟨_, V⟩ := h.well
  exact V.lifts.comp (f := fun cm => (cm, z)) (.pair .id (.const _)) (fun _ _ => hz)

/-- Mask mean turns into slot averages. -/
def Mask : Prop :=
  ∀ {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : K → A}, Lifts f → PeriodicZ f →
    (∀ cm, f cm ≠ 0 → l.staged cm (r.hit l.snap)) →
    integralZ unitZ (fun z : Clock (Fin 1) => f (z 0)) = Solo.wash (t.stack l r f)

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : K → A} {p : ℝ}

theorem lifts_stack (hf : Lifts f) : LiftsOn (t.stack l r f) Solo.bank :=
  .sum fun _ _ => .smul (.const _) (LiftsOn.comp hf (lift_clock ..) (Set.mapsTo_univ ..))

variable [IntegrationTheory] [GenericTheory]

omit [Request] [Design] [Forecast] in
theorem wash_price (hf : LiftsOn f Solo.bank)
    (hp : ∀ v ∈ Solo.bank, Price p (f v)) :
    Price p (Solo.wash f) := by
  have s : (boxZ (-3 : K) 3).set = Solo.bank :=
    (boxZ_set_k ..).trans (Set.uIcc_of_le (by norm_num))
  unfold Solo.wash
  apply (price_integralZ_finite (p := 0) (q := p) ?_ (s ▸ hf) (s ▸ hp)).mono (zero_add _).ge
  rw [boxZ_mass_k]
  penprice []

/-- Either there is no staged anchor at this position, or we can
read the price from the slot averages at a posed site. -/
theorem mask_price (hf : Lifts f) (hperiod : PeriodicZ f) (x : Vec)
    (showing : ∀ cm, f cm ≠ 0 → l.staged cm x)
    (test : ∀ r : Site, x = r.hit l.snap → r.Posed l →
       t.Mask l r ∧ ∀ v ∈ Solo.bank, Price p (t.stack l r f v)) :
    Price p (integralZ unitZ (fun z : Clock (Fin 1) => f (z 0))) := by
  by_cases h : ∃ cm, f cm ≠ 0
  · obtain ⟨cm, hcm⟩ := h
    obtain ⟨_, e, _, ⟨q, ⟨rfl, tile, _⟩, face, _⟩, _⟩ := showing _ hcm
    obtain ⟨mask, bound⟩ := test ⟨e, q.z, q.a, 0⟩ rfl ⟨face, tile⟩
    rw [mask hf hperiod showing]
    exact wash_price (t.lifts_stack _ _ hf) bound
  · push Not at h
    simp [h]

end

end

/-! ## Poster criterion -/

/-- Optical data through a site: for each slot coordinate we can
form a cue and hence identify a played chord of the whole stencil. -/
def Plays {u : WZ.Coupon l} (v : u.View) (h : K) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ)
    (c : Solo.Scene) (I : Finset σ) (a : Index m → Cue σ),
    t.Chord l r h c I a (fun i p => t.slot l r i h (fun cm => v.gain cm (r.hit l.snap, p)))

/-- Site checklist. The first three items don't depend on the site
reference covector, nor does the wage lifting requirement. -/
structure Poster (y : Year) (w : ℝ) (t : Play y.menu)
    {l : WZ.Slip (Print.staff y.menu)} (r : Site)
    {u : WZ.Coupon l} (v : u.View) (Ω : Avg.Port) : Prop where
  mask : t.Mask l r
  local_price (h : K) : h ∈ Solo.bank →
    Price (w + y.tol) (t.stack l r (fun cm => u.F cm Finset.univ (r.hit l.snap)) h) ∧
    ∀ p : Vec, Price (-l.k.w 100000) p →
      Price (w + y.tol) (t.stack l r (fun cm => u.ham cm Finset.univ (r.hit l.snap, p)) h)
  booth : ∃ g, r.Booth l g
  wage : LiftsOn (t.wage l r) Solo.bank
  plays : r.Lit l Ω → ∀ h ∈ Solo.bank, t.Plays l r v h

end Play

namespace Play.Poster

variable {l : WZ.Slip (Print.staff y.menu)} {u : WZ.Coupon l} {v : u.View} {Ω : Avg.Port}
variable {t : Play y.menu} {w : ℝ} {r : Site}
variable (P : Poster y w t r v Ω)
include P

theorem focus (h : r.Lit l Ω) : ∃ g b, r.Focus l g b :=
  let ⟨g, hg⟩ := P.booth
  let ⟨b, bw, hb⟩ := h.valid
  ⟨g, b, hg, bw, hb⟩

variable (yr : InYear l.k y) (rr : t.Runs l w)
include yr rr

theorem knot (h : r.Lit l Ω) (d : Framelet) (i) :
    let z := r.sample l.snap y d i
    z ∈ Ω ∧ Price (-l.k.w 100000) z.2 ∧ Score.Q l.venue z = 0 := by
  obtain ⟨_, _, g⟩ := P.focus h
  have k := yr.tiny d i
  rw [rr.venue]
  refine ⟨(h.disc _ ?_).1, (g.tiny k).mono (by penfee []), g.null _⟩
  rw [mem_disc, high_prod_iff]
  exact ⟨show High _ (r.hit l.snap - r.hit l.snap) from by simp,
    (g.tiny_diff k).high (by penfee [])⟩

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [KnotTheory] [Pole.Theory]

theorem gain (hv : v.Valid Ω) (h : r.Lit l Ω) (d : Framelet) :
    Price (w + l.k.w 108000)
      (film y l.snap.scale (r.frame l.snap) (fun p => v.mean (r.hit l.snap, p)) d -
        t.model l r d) := by
  let z := r.sample l.snap y d
  have zz i : z i ∈ Ω := (P.knot yr rr h d i).1
  let f i cm := v.gain cm (z i)
  have lf i : Lifts (f i) := by
    exact visible_lifts hv.gain (zz i)
  have mean i : v.mean (z i) = Solo.wash (t.stack l r (f i)) :=
    P.mask (lf i) (hv.gain.periodic (zz i)) (fun _ H =>
      (hv.gain.shows (zz i) H).staged (Finset.mem_univ _))

  -- Move all arithmetic into the slot.
  change Price _ ((∑ i, d.scale (grain y) i • v.mean (z i)) - _)
  simp only [mean, model, wash, Solo.wash, ← integralZ_smul,
    ← integralZ_const_mul_c, ← integralZ_sum, ← integralZ_sub]
  refine wash_price (.sub ?_ ?_) (fun s hs => ?_)
  · exact .sum fun i _ => .smul (.const _) (t.lifts_stack l r (lf i))
  · exact .mul (.const _) (.smul (.const _) (.smul (.const _) P.wage))
  · obtain ⟨σ, inst, dec, c, I, a, H⟩ := P.plays h s hs
    obtain ⟨_, _, g⟩ := P.focus h
    exact H.delivery g yr rr d

omit P in
theorem reading [Chief] (hu : u.Good) (hv : v.Valid Ω)
    (all : ∀ r : Site, r.Posed l → Poster y w t r v Ω) :
    Reading y w t v Ω where
  knot h := (all _ h.toPosed).knot yr rr h
  gain h := (all _ h.toPosed).gain yr rr hv h
  vac := by
    intro x
    let f cm := u.F cm Finset.univ x
    apply t.mask_price l (f := f) ?_ ?_ x
    · intro _ H
      exact (hu.F.shows H).staged (Finset.mem_univ _)
    · rintro r rfl h
      exact ⟨(all _ h).mask, fun _ hs => ((all _ h).local_price _ hs).1⟩
    · obtain ⟨_, V⟩ := hu.F.uniform Finset.univ
      exact LiftsOn.comp V.lifts (f := fun cm => (cm, x))
        (.pair .id (.const _)) (Set.mapsTo_univ ..)
    · exact fun _ _ h => congrFun (hu.F.periodic _ _ _ h) _
  bare := by
    rintro ⟨x, p⟩ hz hp
    let f cm := u.ham cm Finset.univ (x, p)
    have H := hv.ham Finset.univ
    apply t.mask_price l (f := f) (visible_lifts H hz) (H.periodic hz) x
    · intro _ h
      exact (H.shows hz h).staged (Finset.mem_univ _)
    · rintro r rfl h
      exact ⟨(all _ h).mask, fun _ hs => ((all _ h).local_price _ hs).2 p hp⟩

end Play.Poster

end

/-!
# Palette

On a played line each stamp has the same velocity and solver,
but the weights (hence longitudinal offsets) carry the optical
displacement. We derive a pole input for any suitable microscopic line
with such reference tuning, including the exact half-axis gauge and the
required accuracy of *moving* exceptional divisors.

We work at a sampling site, assuming the lines in the slot of each lane
are in tune with their stamps and faithfully represent the wave data of
an ordinary packet. We include:

* how to pull the optical equations into the pole calculation, including
  phase extraction on slits by traveling through a peel;
* transfer of charges, stencil bounds and the identification of the
  coefficient with the actual wage;
* assembly criterion `Casting` for the reading theorem.

The criterion is about *matching data*: thanks to the microscopic work,
we don't ask directly for estimates or vanishing of the gains on lanes
(e.g., we don't need any comparison between optical equations in different
slots). And thanks to the continuation and slit methods, we need the
optical equations only on a narrow angular patch in the original phase
domain at sites lit for measurement.
-/

section

open ZoomCalc
open scoped Matrix
open Pen

namespace Play

open WZ
open Finset (univ)

abbrev Part := Fin 24

abbrev Parts := Finset Part

/-! ## Finite transaction labels -/

local notation "L" => Press.left

theorem in_left {i : Part} : i ∈ L ↔ i.val < 12 := by simp [Press.left]

theorem card_left : Press.left.card = 12 := by decide

def say (S : Parts) : Pen.Voice := Leaf.voice (solo := false) false S

variable {S : Parts}

theorem say_at (S : Parts) (j) : say S j = if j ∈ S then 1 else 0 :=
  Leaf.voice_transaction false S j

theorem half_label (h : (say S).label.Half) : S = L ∨ S = Lᶜ := by
  obtain ⟨n, hn, hn'⟩ := h
  have key (j) :
      (if j ∈ S then 1 else 0) - (if 0 ∈ S then 1 else 0) =
        (if j ∈ L then n else 0) - n := by
    have e := congrArg (Label.miss 0) hn'
    rw [Label.half, Label.miss_label, Label.miss_label] at e
    simpa [say_at, in_left, Pen.Voice.half] using congrFun e j
  have iff_mem (j) : (j ∈ S ↔ 0 ∈ S) ↔ j ∈ L := by
    calc
      _ ↔ (if j ∈ S then (1 : ℤ) else 0) - (if 0 ∈ S then 1 else 0) = 0 := by
        split_ifs with a b b <;> simp [a, b]
      _ ↔ _ := by rw [key, sub_eq_zero]; simp [Ne.symm hn]
  by_cases w : 0 ∈ S
  · left; ext j; simpa only [w, iff_true] using iff_mem j
  · right; ext j
    simpa only [w, iff_false, not_not, Finset.mem_compl] using (iff_mem j).not

theorem not_half (h : S ⊂ L ∨ S ⊂ Lᶜ) : ¬(say S).label.Half := by
  have hc : S.card < 12 := by
    rcases h with h | h
    · simpa only [card_left] using Finset.card_lt_card h
    · simpa only [Finset.card_compl, card_left, Fintype.card_fin] using Finset.card_lt_card h
  intro hh
  rcases half_label hh with rfl | rfl
  · exact hc.ne card_left
  · exact hc.ne (by rw [Finset.card_compl, card_left]; rfl)

theorem sum_parts {A : Type} [AddCommGroup A] (f : Part → A)
    (h : ∑ j, f j = 0) :
    ∑ j ∈ Lᶜ, f j = -(∑ j ∈ L, f j) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, Finset.sum_add_sum_compl, h]

theorem sum_counts {A : Type} [CommRing A] (f : Part → A) (S : Parts) :
    momentA (counts f (say S)) = ∑ j ∈ S, f j := by
  simp [momentA, counts, say_at]

theorem sum_half {A : Type} [CommRing A] (f : Part → A) :
    momentH f = ∑ j ∈ L, f j := by
  have e : Pen.Voice.half 1 = say L := by funext j; simp [Pen.Voice.half, say_at, in_left]
  rw [momentH, e, sum_counts]

/-! ## Selected lanes -/

variable [Zoom]
variable [Request] [Design] [Forecast]
variable {m : Menu} (t : Play m) (l : Slip (Print.staff m))

def sel : Finset (Print.staff m).Lane := univ.image (t.lane l)

theorem lane_mem (i) : t.lane l i ∈ t.sel l :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem injective_lane : Function.Injective (t.lane l) := by
  intro i j e
  have w := congrArg (Print.shape m) e
  erw [lane, lane, Print.shape_lane, Print.shape_lane] at w
  injection w

theorem sum_sel {A : Type} [AddCommMonoid A] (f : (Print.staff m).Lane → A) :
    ∑ i ∈ t.sel l, f i = ∑ i : Index m, f (t.lane l i) :=
  Finset.sum_image (t.injective_lane l).injOn

theorem solo_lane (i) : (Print.staff m).solo (t.lane l i) = false :=
  Print.solo_lane ..

variable {t l} [Press] {p : ℝ}

theorem Runs.batch (h : t.Runs l p) (i) : (Print.staff m).batch (t.lane l i) = l.book := by
  erw [lane, Print.batch_lane, Slip.book, h.txn]; rfl

theorem Runs.live (h : t.Runs l p) {z x} (hv : l.staged z x) :
    ∃ j ∈ t.sel l, ∃ e, l.snap.hardFoot e j x l.ct z := by
  obtain ⟨j, e, hj, hv, hi⟩ := hv
  refine ⟨j, ?_, e, hv⟩
  by_contra bad
  rw [h.plus] at hi
  apply hi (h.blank j hj ?_ e)
  rintro i rfl
  exact bad (t.lane_mem l i)

/-! ## Optical palette -/

structure Palette (t : Play m) (l : Slip (Print.staff m)) (p : ℝ) : Prop extends t.Runs l p where
  fine : l.snap.mill.Fine l.k

def paint (t : Play m) (l : Slip (Print.staff m)) (i : Index m) :=
  l.snap.mill.paint (t.lane l i)

def shim : Weights K := algebraMap ℝ K ∘ (Press.family true).shim

section

omit [Request] [Design] [Forecast]

theorem wprice (j) : Price 0 (wvec j) := Price.real _

theorem shimprice (j) : Price 0 (shim j) := Price.real _

theorem incidence (hs : S = L ∨ S = Lᶜ) : ∑ j ∈ S, wvec j = 0 := by
  have h := Press.proper true
  have z : ∑ j ∈ L, (Press.family true).wt j = 0 := by
    rw [← sum_half]
    exact h.half_wt rfl
  unfold wvec
  simp only [Function.comp_apply, ← map_sum]
  rcases hs with rfl | rfl
  · rw [z, map_zero]
  · rw [sum_parts _ h.wt.scalar, z, neg_zero, map_zero]

theorem sum_shim : ∑ j ∈ L, shim j = 1 := by
  unfold shim
  simp only [Function.comp_apply, ← map_sum]
  rw [← sum_half, (Press.proper true).half_shim rfl, map_one]

end

namespace Palette

variable (h : t.Palette l p)
include h

theorem formula (i) :
    t.paint l i =
      Print.txnPaint l.snap.mill.ζ t.line.val (l.snap.mill.q * node i) 0 true t.pol := by
  obtain ⟨knobs, e⟩ := h.mill
  erw [paint, e, lane, Print.paint_lane]
  rfl

theorem velocity (i) : (t.paint l i).t = t.tvec l := by rw [h.formula]; rfl

theorem weight (i j) :
    (t.paint l i).wt j = wvec j + l.snap.mill.q * node i * shim j := by
  rw [h.formula]; rfl

theorem pol (i) : (t.paint l i).pol = t.pol := by rw [h.formula]; rfl

theorem quality (i) : (t.paint l i).Fine l.k false := by
  have m := h.fine.paint (t.lane l i)
  rw [solo_lane] at m
  exact m

theorem trans (i) : (t.paint l i).Transaction l.k := (h.quality i).txn rfl

theorem tprice : Price 0 (t.tvec l) := (h.velocity 0) ▸ (h.quality 0).t

theorem qprice : Price (l.k.w 160000) l.snap.mill.q := h.fine.dials.q.price

theorem bprice : Price 0 (t.bvec l) :=
  Price.sum fun j _ => ((wprice j).smul (h.tprice.apply j)).mono (by norm_num)

theorem variation (i j) :
    Price (l.k.w 160000) ((t.paint l i).wt j - wvec j) := by
  rw [h.weight, add_sub_cancel_left]
  penprice [h.qprice, (node_exact i).price, shimprice j]

open Solo (Swatch Cyan)

/-- As the weights vary affinely in optical displacement, cyan holds
right up to the displacement price. -/
theorem cyan (s : Swatch (Index m)) (hx : s.x = node) (hs : s.δ ≤ l.k.w 160000) :
    Cyan s 0 (fun i => (t.paint l i).wt) := by
  apply Cyan.pi_iff.mpr
  intro j
  simp only [h.weight, ← hx]
  refine (Cyan.const (wprice j)).add ?_
  exact (((Cyan.const h.qprice).mul Cyan.node).mul (Cyan.const (shimprice j))).mono
    (by rw [add_zero]; exact sub_nonneg.mpr hs)

/-- Longitudinal separation on all proper labels except the
two halves. -/
theorem regular (i) (hs : Mid S) (hL : S ≠ L) (hR : S ≠ Lᶜ) :
    ExactPrice 0 (∑ j ∈ S, (t.paint l i).wt j) := by
  rw [← sum_counts]
  refine (h.trans i).long (Leaf.label_proper false hs) fun _ he =>
    (half_label he).elim hL hR

theorem long_left (i) :
    ∑ j ∈ L, (t.paint l i).wt j = l.snap.mill.q * node i := by
  simp only [h.weight, Finset.sum_add_distrib, incidence (Or.inl rfl),
    zero_add, ← Finset.mul_sum, sum_shim, mul_one]

theorem long_right (i) :
    ∑ j ∈ Lᶜ, (t.paint l i).wt j = -(l.snap.mill.q * node i) := by
  rw [sum_parts _ (h.trans i).balance.scalar, h.long_left]

theorem side_left (i u) :
    Price (l.k.w 160000)
      ((∑ j ∈ L, (t.paint l i).wt j * t.tvec l j u) - t.bvec l u) := by
  simp only [bvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, ← sub_mul]
  exact Price.sum (fun j _ =>
    ((h.variation i j).mul ((h.tprice.apply j).apply u)).mono (by rw [add_zero]))

theorem side_right (i u) :
    Price (l.k.w 160000)
      ((∑ j ∈ Lᶜ, (t.paint l i).wt j * t.tvec l j u) + t.bvec l u) := by
  have v := (h.trans i).balance.vector
  rw [h.velocity] at v
  rw [sum_parts _ (congrFun v u), neg_add_eq_sub, ← neg_sub]
  exact (h.side_left i u).neg

end Palette

/-! ## A compatible scene -/

open Site (ι)

/-- Scene of the snapshot at this site. -/
structure Room (l : Slip (Print.staff m)) (r : Site) (c : Solo.Scene) : Prop where
  scene : c.Good
  w : c.w = l.k.w 104000
  h : c.h = l.k.w 109000
  N : c.N = l.k.w 200000
  here : r.poleAxis ∈ c.D
  bg {x} : x ∈ c.D → c.bg x = ((r.chart l).pulled l.snap.nom x).map ι
  Γ : c.Γ r.poleAxis = (r.Γ l.snap).map ι
  G : c.G r.poleAxis = ((r.Γ l.snap)⁻¹).map ι
  pol : c.pol r.poleAxis = (r.pol l.snap).map ι
  amp : c.amp r.poleAxis = ι (((r.chart l).quarter l.snap.nom r.poleAxis)⁻¹)

variable {r : Site} {c : Solo.Scene} {b : ℝ} {g : Stave.Gear}

local notation "W" => l.k.w
local notation "D" => r.slit l

namespace Room

omit [Press]
variable (h : Room l r c)
include h

theorem patch : (D).room ⊆ Solo.patch c.R c.w r.poleAxis := by
  intro x hx j
  have v := (Site.parent_disc (Site.room_parent hx)).apply j
  refine v.mono ?_
  rw [Solo.rate, Solo.Tariff.R, h.w, h.h]
  split <;> penfee []

theorem room : (D).room ⊆ c.D :=
  h.patch.trans (h.scene.stable_w h.here)

theorem inv {x} (hx : x ∈ (D).room) : (D).inv x = (c.bg x)⁻¹ := by
  rw [h.bg (h.room hx)]
  exact KC.cmat_inv _

theorem amp_pow (a : r.Booth l g) :
    c.amp (D).z ^ 24 = ι (((r.Γ l.snap).det⁻¹)^6) := by
  change c.amp r.poleAxis ^ (4*6) = _
  rw [h.amp, ← a.quarter, ← map_pow, pow_mul, inv_pow]

theorem p_le : c.p ≤ W 104000 := h.scene.tariff.p_lt_w.le.trans h.w.le

theorem width {A : Type} [Arcs A] {f : Vec → A}
    (hf : Solo.Width c.D c.R c.w f) : Hol f (D).room :=
  (hf h.here).mono h.patch

end Room

/-! ## Tuned cue

A stamp reads the velocity, frequency, etc. in the band data.
Turns into control of the actual microscopic data by the
`Solo` tuning conditions. In particular we can use this
control through the slit room to check the *moving* resonance.
-/

def cue (t : Play m) (l : Slip (Print.staff m)) (r : Site) (i : Index m)
    (B : Solo.Band Part) (f : Solo.Line Part) : Cue Part where
  band := B
  line := f
  node := ι (node i)
  b := ι ∘ t.bvec l
  unit := 1
  freq := ι ∘ wvec
  word := t.pol
  seed j := f.input j r.poleAxis (t.pol j)

/-- Conditions on one microscopic line. -/
structure Tuned (t : Play m) (l : Slip (Print.staff m)) (r : Site) (i : Index m)
    (c : Solo.Scene) (B : Solo.Band Part) (f : Solo.Line Part) : Prop where
  line : f.Good c B
  leaf (j) : f.input j r.poleAxis = Pi.single (t.pol j) (f.input j r.poleAxis (t.pol j))
  v : B.v = fun j => ι ∘ t.tvec l j
  freq : B.refHz = ι ∘ (t.paint l i).wt
  gauge {S : Parts} : ¬(say S).label.Half → ∀ x,
    B.gauge S x = SW.Rosen.gauge ((ι (momentA (counts (t.paint l i).wt (say S))))⁻¹)

namespace Tuned

variable {i : Index m} {B : Solo.Band Part} {f : Solo.Line Part} {x : Vec}

variable (h : t.Tuned l r i c B f) (e : t.Palette l p) (u : Room l r c)
include h

local notation "C" => t.cue l r i B f
local notation "ω" => Paint.wt (t.paint l i)
local notation "v₀" => t.tvec l

theorem hz (S) : (C).hz S = ι (∑ j ∈ S, ω j) := by
  simp [Cue.hz, cue, h.freq]

theorem slice (hs : S ⊂ L ∨ S ⊂ Lᶜ) (x) :
    B.gauge S x = SW.Rosen.gauge (((C).hz S)⁻¹) := by
  rw [h.gauge (not_half hs), sum_counts, h.hz]

theorem detune_side (j x a) :
    f.detune c B j x (screen a) = f.hz j * ι (v₀ j a) := by
  rw [Solo.Line.detune, h.v]
  fin_cases a <;> rfl

include u

theorem detune (hx : x ∈ c.D) (j a) :
    Price (W 190000) (f.k j x a - f.detune c B j x a) :=
  ((h.line.pitch.detune j hx).apply a).mono (by rw [u.N]; penfee [])

theorem drift (j) : Price (W 190000) (f.hz j - ι (ω j)) := by
  have v := h.line.pitch.hz_sub j
  rw [h.freq] at v
  exact v.mono (by rw [u.N]; penfee [u.p_le])

theorem long (hx : x ∈ c.D) (S) :
    Price (W 190000) ((C).k S x 0 - ι (∑ j ∈ S, ω j)) := by
  rw [Cue.k, Finset.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro j _
  have k := h.detune u hx j 0
  change Price _ (_ - f.hz j * 1) at k
  rw [mul_one] at k
  rw [← sub_add_sub_cancel _ (f.hz j)]
  exact k.add (h.drift u j)

include e

theorem side (hx : x ∈ c.D) (S a) :
    Price (W 190000) ((C).k S x (screen a) - ι (∑ j ∈ S, ω j * v₀ j a)) := by
  rw [Cue.k, Finset.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro j _
  rw [← sub_add_sub_cancel _ (f.detune c B j x (screen a))]
  refine (h.detune u hx j (screen a)).add ?_
  rw [h.detune_side, map_mul, ← sub_mul]
  exact ((h.drift u j).mul ((e.tprice.apply j).apply a).ofK).mono (by rw [add_zero])

/-- The exceptional denominators use true half-frequency rather than
zero-incidence frequencies; e.g. we cannot ignore the shim in the
longitudinal component. -/
theorem shift (a : K)
    (freq : ∑ j ∈ S, ω j = l.snap.mill.q * node i * a)
    (vel : ∀ k, Price (W 160000)
      ((∑ j ∈ S, ω j * v₀ j k) - a * t.bvec l k)) :
    (C).Shift D S (ι a) where
  long hx := by
    have z := h.long u (u.room hx) S
    rw [freq, mul_assoc, map_mul, map_mul] at z
    exact z.mono (by dsimp only [Site.slit]; penfee [])
  side hx k := by
    rw [← sub_add_sub_cancel _ (ι (∑ j ∈ S, ω j * v₀ j k))]
    refine ((h.side e u (u.room hx) S k).mono (by dsimp only [Site.slit]; penfee [])).add ?_
    change Price _ (_ - _ * ι (t.bvec l k))
    rw [← map_mul, ← map_sub]
    exact (vel k).ofK.mono (by dsimp only [Site.slit]; penfee [])

theorem left : (C).Shift D L 1 := by
  rw [← map_one ι]
  exact h.shift e u _ (by rw [e.long_left, mul_one])
    (fun k => by rw [one_mul]; exact e.side_left i k)

theorem right : (C).Shift D (Lᶜ) (-1) := by
  rw [← map_one ι, ← map_neg]
  exact h.shift e u _ (by rw [e.long_right, mul_neg_one])
    (fun k => by rw [neg_one_mul, sub_neg_eq_add]; exact e.side_right i k)

theorem good (a : r.Focus l g b) (taper : c.taper r.poleAxis = 1) :
    (C).Good c D L where
  slit := a.slit_good
  line := h.line
  size := Fintype.card_fin _
  half := card_left
  w := u.w.symm
  h := u.h.symm
  N := u.N.symm
  room := u.room
  inv := u.inv
  taper := taper
  y hs := by
    obtain ⟨_, v⟩ := h.line.y (Solo.proper_iff.mpr ⟨hs.1.ne_empty, hs.2⟩)
    exact u.width v.width
  k j := u.width (h.line.pitch.k j)
  gauge _ hs x _ := h.slice hs x
  regular hs hl hr := by
    rw [h.hz]
    exact (e.regular i hs hl hr).ofK.low.mono u.scene.tariff.p_pos.le
  node := (node_exact i).ofK
  slope k := (e.bprice.apply k).ofK
  unit := ExactPrice.one
  left := h.left e u
  right := h.right e u
  freq j := by
    change Price _ (B.refHz j - ι (wvec j))
    rw [h.freq, Function.comp_apply, ← map_sub]
    exact (e.variation i j).ofK.mono (by dsimp only [Site.slit]; penfee [])
  incidence S hs := by
    change ∑ j ∈ S, ι (wvec j) = 0
    rw [← map_sum, incidence hs, map_zero]
  seed j := h.leaf j

end Tuned

end Play

/-! ## From optical coupons to raw optical equations -/

open WZ
open Set (MapsTo)

section Lens

variable [Zoom] {s : Staff} {l : Slip s} {u : Coupon l} {Ω : Avg.Port}

/-- The single-node equations at a fixed mask clock. -/
def lens (v : u.View) (m : K) : Pole.Raw l.Leaves where
  H := u.ham m
  G I n := v.g m n I

theorem diff (v : u.View) (m n I) :
    v.diff m n I = deltaSeq ((lens v m).G I) n := by cases n <;> rfl

theorem crossed (v : u.View) (m n I z) :
    v.crossed m n I z = (lens v m).bias I n z := by
  simp [Coupon.View.crossed, Raw.bias, diff, cuts, Finset.nonempty_iff_ne_empty]
  rfl

theorem gain (v : u.View) (h : l.solo = false) (m z) :
    v.gain m z = (lens v m).gain z := by
  simp [Coupon.View.gain, Raw.gain, crossed, show arity l.solo = 24 by rw [h]]

variable {v : u.View} {r : Site} {m : K} {f : Solo.Line l.Leaves}

local notation "D" => r.slit l

/-- A chosen lane spot along the slit. -/
structure Projected (l : Slip s) (r : Site) (m : K) (f : Solo.Line l.Leaves)
    (i : s.Lane) (q : Spot) (actual : Vec → Spot) : Prop where
  batch : s.batch i = l.book
  live : l.snap.live r.e i q
  tile : IntK (l.ct - l.snap.clkT r.e q)
  hol : Hol (fun x => ((actual x).a, (actual x).t)) (r.slit l).room
  close : MapsTo (fun x => ((actual x).a, (actual x).t)) (r.slit l).room
    (disc (l.k.w 101000) (q.a, q.t))
  retouch {x} : x ∈ (r.slit l).room →
    l.snap.retouch r.e q (actual x).a (actual x).t = actual x
  hit {x} : x ∈ (r.slit l).room →
    (r.chart l).hit x = l.snap.hit r.e (actual x)
  clock {x} : x ∈ (r.slit l).room → l.snap.clkM r.e (actual x) = m
  ratio {I} : Mid I → Hol
    (fun x => f.phase I x / l.snap.rep r.e i (l.label I) (actual x)) (r.slit l).room

/-- Either missing throughout (support test), or seen in projection. -/
def Image (l : Slip s) (r : Site) (m : K) (f : Solo.Line l.Leaves) :=
  (∀ x ∈ (r.slit l).room, ¬l.present m ((r.chart l).hit x)) ∨
    ∃ i q actual, Projected l r m f i q actual

variable [ArcTheory]

theorem well_hol {I} {f : K → OH} (h : Coupon.View.Visible l Ω I f) (m)
    {z} (hz : z ∈ Ω) : HolAt (f m) z := by
  obtain ⟨w, w'⟩ := h.well
  have k : HolAt (Function.uncurry f) (m, z) := ⟨w, w'.hol (m, z) hz⟩
  have b : HolAt (fun x => (m, x)) z := (HolAt.const m).pair HolAt.id
  exact k.comp b

/-- The generator with phase divided out is holomorphic along the inset,
given the appropriate identification of this mask sample. -/
theorem Image.arc (h : Image l r m f) (hv : v.Valid Ω)
    {I} (hI : Mid I) (hp : ∀ x ∈ (D).room, ExactPrice 0 (f.phase I x)) (n)
    {x : K → Vec} (ax : Arc x) (mx : MapsTo x delta (D).room)
    {z} (az : Arc z) (mz : MapsTo z delta Ω)
    (dz : MapsTo z delta (disc (l.k.w 10) (z 0)))
    (hit : ∀ τ ∈ delta, (z τ).1 = (r.chart l).hit (x τ)) :
    Arc (fun τ => v.g m n I (z τ) / f.phase I (x τ)) := by
  rcases h with h | ⟨i, q, actual, h⟩
  · refine (Arc.const (0 : KC)).congr (fun τ hτ => ?_)
    have e : v.g m n I (z τ) = 0 := by
      by_contra he
      have t := ((hv.g n I).shows (mz hτ) he).present hI.1
      rw [hit τ hτ] at t
      exact h _ (mx hτ) t
    rw [e, zero_div]
  -- Peel off the spot representative phase using the moving
  -- spot at fixed mask clock. Then divide again by the ratio:
  -- holomorphic along the arc and exactly priced.
  let rep (τ) := l.snap.rep r.e i (l.label I) (actual (x τ))
  have exact_rep (τ) : ExactPrice 0 (rep τ) := ExactPrice.phase _
  have num : Arc (fun τ => v.g m n I (z τ) / rep τ) := by
    refine (hv.peel n r.e i hI (l.takes h.batch I) q h.live h.tile _ z (h.hol ax mx)
      (fun _ hτ => h.close (mx hτ)) az (mz zero_mem_delta) dz ?_).congr ?_
    · intro τ hτ
      dsimp only
      rw [h.retouch (mx hτ), hit τ hτ, h.hit (mx hτ)]
    · intro τ hτ
      dsimp only
      rw [h.retouch (mx hτ), h.clock (mx hτ)]
  have den τ (hτ : τ ∈ delta) : ExactPrice 0 (f.phase I (x τ) / rep τ) := by
    simpa only [sub_zero] using (hp _ (mx hτ)).div (exact_rep τ)
  have arc := num.div (h.ratio hI ax mx)
    (fun _ hτ => (den _ hτ).price) (den _ zero_mem_delta).low
  exact arc.congr (fun τ _ => div_div_div_cancel_right₀ (exact_rep τ).ne_zero _ _)

/-- Therefore we identify the optical equations, including required
regularity and some price bound through the chamber. -/
theorem Image.live (h : Image l r m f) (hv : v.Valid Ω)
    (hr : r.Lit l Ω) {g b} (ha : r.Focus l g b)
    (hp : ∀ x ∈ (D).room, ∀ I, ExactPrice 0 (f.phase I x))
    {z} (hz : Price (l.k.w 610000) z) :
    (lens v m).Live D (r.ray l z) (r.plate l) f.phase := by
  have at_launch {y} (hy : y ∈ (D).inset (r.ray l z)) :=
    hr.disc _ (ha.launch hz hy)
  have small {y} (hy : y ∈ (D).inset (r.ray l z)) :
      (r.plate l).launch y ∈ disc (l.k.w 10) (r.pole l.snap) :=
    High.mono (ha.launch hz hy) (by penfee [])
  refine ⟨ha.plate_good,
    fun _ hy => well_hol (hv.ham _) _ (at_launch hy).1,
    fun _ _ hy => well_hol (hv.g _ _) _ (at_launch hy).1, ?_, ?_, ?_⟩
  · intro I n hI _ a ar ma
    refine h.arc hv hI (fun _ hx => hp _ hx I) n ar.fst (fun _ ht => (ma ht).1)
      (ha.launch_hol ar ma) (fun _ ht => (at_launch (ma ht)).1) ?_ (fun _ _ => rfl)
    rw [disc_eq (small (ma zero_mem_delta))]
    exact fun _ ht => small (ma ht)
  · intro I n _ _
    obtain ⟨p, k⟩ := (hv.g n I).bounded
    exact ⟨p-0, fun y hy => (k m _ (at_launch hy).1).div (hp _ hy.1 I).low⟩
  · intro I n y hI _ hy
    refine (hv.equation m n hI _ (at_launch hy).1).trans ?_
    rw [(at_launch hy).2, Coupon.View.rhs, Pi.add_apply, crossed]
    split <;> simp [lens]

end Lens

/-! ## Vacuum and bare charges, boost rates -/

open Site (ι)
open Finset (univ)

variable [Zoom]

section

variable {s : Staff}

def Site.boost (r : Site) (l : Slip s) := (r.chart l).boostFrame r.poleAxis

variable {l : Slip s} {r : Site}

theorem Site.Booth.fit {g} (a : r.Booth l g) : (r.boost l).Fit (l.k.w 400000) :=
  a.valid.fit a.alpha (by penfee []) (by penfee [a.fee])
    (a.cell mem_disc_self)

def density (u : Coupon l) (m : K) (r : Site) : CM :=
  (r.boost l).charge (u.F m univ (r.hit l.snap))

/-- Evaluation as linear function of an upper coefficient. -/
def evalQuad (p : Vec) : CM →ₗ[KC] KC where
  toFun M := quad M p
  map_add' x y := by rw [quad, Matrix.add_mulVec, dotProduct_add]; rfl
  map_smul' a x := by rw [quad, Matrix.smul_mulVec, dotProduct_smul]; rfl

theorem eval_price {x : CM} {p : Vec} {a b : ℝ} (hx : Price a x) (hp : Price b p) :
    Price (b + (a + b)) (evalQuad p x) :=
  hp.cvec.dotZ (hx.mulVec hp.cvec)

theorem eval_boost (f : Boost.Frame) (p : Vec) (M : CM) :
    evalQuad p (f.j⁻¹ * M * (f.j⁻¹)ᵀ) = quad M ((f.J⁻¹)ᵀ *ᵥ p) := by
  have eq : vu ((f.J⁻¹)ᵀ *ᵥ p) = (f.j⁻¹)ᵀ *ᵥ vu p := by
    rw [f.j_inv]
    exact KC.cvec_mulVec _ _
  change vu p ⬝ᵥ (_ * _ * _) *ᵥ vu p = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, quad, eq]

theorem ham_upper {u : Coupon l} {m I z c X}
    (eq :
      let f := (r.chart l).boostFrame z.1
      let U := EE.Formal.upper (u.series m) (MI.mark I) ((r.chart l).hit z.1)
      (r.plate l).scale • (f.j⁻¹ * U * (f.j⁻¹)ᵀ) = c • X) :
    (r.plate l).scale * u.ham m I ((r.plate l).launch z) = c * evalQuad z.2 X := by
  rw [← smul_eq_mul c, ← map_smul, ← eq, map_smul, eval_boost, ← Site.form_quad]
  have same : (r.plate l).launch z =
      ((r.chart l).hit z.1, (((r.chart l).boostFrame z.1).J⁻¹)ᵀ *ᵥ z.2) := rfl
  rw [same, smul_eq_mul, Coupon.ham, Score.form]

end

variable [Request] [Design] [Forecast]

namespace Play

section

variable {m : Menu} {l : Slip (Print.staff m)} {u : Coupon l} {r : Site}

def prepay (t : Play m) (l : Slip (Print.staff m)) : KC :=
  t.base * ι ((l.snap.mill.q * l.snap.mill.α)^2)

/-- One line representing a mask-slot reading. Geometric conditions on
a slit through the pose, independent of the optical solution. -/
structure Synced (t : Play m) (u : Coupon l) (r : Site) (i : Index m) (v : K)
    (c : Solo.Scene) (f : Solo.Line l.Leaves) (leaf : l.Leaves → KC) : Prop where
  density : density u (t.clock l r i v) r = (∏ j, leaf j) • f.F c univ r.poleAxis
  ham (I z) : z.1 ∈ (r.slit l).room →
    (r.plate l).scale * u.ham (t.clock l r i v) I ((r.plate l).launch z) =
      (∏ j ∈ I, leaf j) * evalQuad z.2 (f.up I z.1)
  cost : Badge.step (Print.staff m).lanes • (∏ j, leaf j) = t.weight i • t.prepay l
  image : Image l r (t.clock l r i v) f

namespace Synced

variable {t : Play m} {i : Index m} {v : K} {g : Stave.Gear}
variable {c : Solo.Scene} {f : Solo.Line l.Leaves} {leaf : l.Leaves → KC}
variable (h : t.Synced u r i v c f leaf)
include h

theorem stack_density :
    (r.boost l).charge (t.slot l r i v (fun m => u.F m univ (r.hit l.snap))) =
      t.prepay l • t.weight i • f.F c univ r.poleAxis := by
  rw [slot, LinearMap.map_smul_of_tower]
  rw [← Pole.density, h.density, ← smul_assoc, h.cost, smul_assoc, smul_comm]

theorem adjust (w : KC) :
    Badge.step (Print.staff m).lanes • ((∏ j, leaf j) * w) =
      t.prepay l • t.weight i • w := by
  rw [← smul_eq_mul, ← smul_assoc, h.cost, smul_assoc, smul_comm]

theorem stack_bare (a : r.Booth l g) (p : Vec) :
    (r.plate l).scale * t.slot l r i v (fun m => u.ham m univ (r.hit l.snap, p)) =
      evalQuad (r.recv l p) (t.prepay l • t.weight i • f.up univ r.poleAxis) := by
  have k : r.poleAxis ∈ (r.slit l).room := (r.slit l).center
  rw [slot, ← a.launch_recv, mul_smul_comm, h.ham _ _ k, h.adjust,
    map_smul, LinearMap.map_smul_of_tower]

variable [ArcTheory] {b : ℝ} {V : u.View} {Ω : Avg.Port}

theorem tunes (hv : V.Valid Ω) (hr : r.Lit l Ω) (a : r.Focus l g b)
    (hp : ∀ x ∈ (r.slit l).room, ∀ I, ExactPrice 0 (f.phase I x))
    {z} (hz : Price (l.k.w 610000) z) :
    (lens V (t.clock l r i v)).Tunes (r.slit l) (r.ray l z) (r.plate l) f leaf where
  toLive := h.image.live hv hr a hp hz
  ties _ hz := h.ham _ _ hz.1

omit [ArcTheory] h in
theorem prepaid :
    t.prepay l = (r.plate l).scale * (t.base * (r.slit l).q^2) := by
  rw [prepay, map_pow, map_mul, mul_pow, mul_comm (_^_) (_^_), mul_left_comm]
  rfl

omit h in
theorem exact {I W G} {A : Cue l.Leaves} (hs : t.Synced u r i v c A.line leaf)
    (hv : V.Valid Ω) (hr : r.Lit l Ω) (a : r.Focus l g b) (tx : l.solo = false)
    (room : Room l r c) (f : A.line.Good c A.band)
    (out : A.Output c (r.slit l) I W G) (z) (hz : Price (l.k.w 610000) z) :
    t.slot l r i v (fun m => V.gain m (r.hit l.snap, r.send l z)) =
      t.base * (r.slit l).q^2 * (t.weight i • W (r.ray l z)) := by
  have k := hs.tunes hv hr a (fun _ hx => f.phase (room.room hx)) hz
  apply mul_left_cancel₀ a.plate_good.nonzero
  have e : (r.plate l).launch ((r.slit l).z, r.ray l z) = (r.hit l.snap, r.send l z) :=
    a.launch_recv _
  rw [slot, mul_smul_comm, gain _ tx, ← e,
    out.exact (a.spot hz) k, hs.adjust, prepaid (r := r), smul_eq_mul, mul_assoc]

end Synced

end

/-! ## The stencilled vacuum and bare response

The sums in question are over the nodes at one slot coordinate.
With boost and charges `Synced` they turn into true stencil
sums with regularity from `Solo`. Hence by the year widths
they are still small even after reversing charges.
-/

variable [Press]
variable {y : Year} {l : Slip (Print.staff y.menu)} {u : Coupon l}
variable {t : Play y.menu} {c : Solo.Scene} {r : Site} {v : K}
variable {B : Index y.menu → Solo.Band l.Leaves} {f : Index y.menu → Solo.Line l.Leaves}
variable {w : ℝ} {g : Stave.Gear}

open Solo (Inked Cyan)

local notation "s" => swatch l.k
local notation "W" => l.k.w

theorem prepaid_price (P : t.Palette l w) : Price w (t.prepay l) := by
  have h := (P.qprice.mul P.fine.dials.α.price).pow 2
  exact (P.toRuns.base.mul h.ofK).mono (by penfee [])

theorem stencil_gain (yr : InYear l.k y) (P : t.Palette l w) (z : Index y.menu → CM)
    (h : Cyan s (-W 300000) z) :
    Price (w + y.tol + W 500000) (∑ i, t.prepay l • t.weight i • z i) := by
  rw [← Finset.smul_sum]
  refine ((prepaid_price P).smul (h.test (Print.stop y.menu) P.price ?_)).mono ?_
  · intro j hj
    rw [swatch_x]
    exact P.moment j hj
  · dsimp only [swatch]
    exact le_trans (by penfee [tol_pos y])
      (add_le_add le_rfl (add_le_add le_rfl yr.stop))

variable [Solo.Theory]

omit [Press] in
theorem density_cyan (tx : l.solo = false) (h : Room l r c) (H : Inked s c B f) :
    Cyan s (-W 300000) (fun i => (f i).F c univ r.poleAxis) := by
  have k := ((H.payment h.here).mul (Cyan.const (h.scene.n.price.pow 2))).smul
    ((Solo.Theory.regular H).top h.here)
  refine (k.congr ?_).mono (by rw [h.N]; penfee [h.p_le])
  intro i
  rw [← (H.good i).factor_f h.here, Solo.Line.factor, Solo.Scene.enh,
    Finset.card_univ, Leaf.card, ite_eq_right (by rw [tx]; decide), mul_one]
  rfl

variable (yr : InYear l.k y) (P : t.Palette l w)
variable (a : r.Booth l g) (h : Room l r c) (H : Inked (swatch l.k) c B f)
variable (sync : ∀ i, ∃ leaf, t.Synced u r i v c (f i) leaf)
include yr P a h H sync

theorem stack_vac :
    Price (w + y.tol) (t.stack l r (fun m => u.F m univ (r.hit l.snap)) v) := by
  rw [← a.fit.valid.refund_charge (t.stack ..), stack, map_sum]
  simp only [fun i => (sync i).choose_spec.stack_density]
  exact (a.fit.refund (stencil_gain yr P _ (density_cyan P.txn h H))).mono (by penfee [])

theorem stack_bare {p} (hp : Price (-W 100000) p) :
    Price (w + y.tol) (t.stack l r (fun m => u.ham m univ (r.hit l.snap, p)) v) := by
  have k := ((Solo.Theory.regular H).up_top h.here).mono
    (q := -W 300000) (by rw [h.N]; penfee [h.p_le])
  have pr : Price (-3 * W 400000 + -W 100000) (r.recv l p) :=
    a.fit.jac.transposeZ.mulVec hp
  have sc : ExactPrice _ (r.plate l).scale := a.alpha.ofK.pow 2
  have z := sc.low.inv.mul (eval_price (stencil_gain yr P _ k) pr)
  rw [map_sum] at z
  simp only [← fun i => (sync i).choose_spec.stack_bare a p, ← Finset.mul_sum,
    inv_mul_cancel_left₀ sc.ne_zero] at z
  exact z.mono (by penfee [])

end Play

namespace Play

/-! ## Rates and mask integration -/

variable {m : Menu} {l : Slip (Print.staff m)} {t : Play m}
variable [Press] {p : ℝ}

theorem Runs.denom (h : t.Runs l p) (i e) :
    (∏ j, l.drum (t.lane l i) e j false) * ι (Badge.step (Print.staff m).lanes) ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => h.drum i e j)
    ((map_ne_zero ι).mpr (by unfold Badge.step; positivity))

theorem Palette.rate_ne (h : t.Palette l p) (i e) : t.rate l i e ≠ 0 :=
  div_ne_zero
    (mul_ne_zero (mul_ne_zero h.base_ne (pow_ne_zero _
      ((map_ne_zero ι).mpr (mul_ne_zero h.fine.dials.q.ne_zero h.fine.dials.α.ne_zero))))
      ((map_ne_zero ι).mpr (h.weight_ne i))) (h.toRuns.denom i e)

theorem Runs.rate (h : t.Runs l p) (i e) :
    Badge.step (Print.staff m).lanes •
      ((∏ j, l.drum (t.lane l i) e j false) * t.rate l i e) =
      t.weight i • t.prepay l := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, mul_comm (algebraMap K KC _),
    prepay, map_pow, mul_comm (algebraMap K KC (t.weight i))]
  exact mul_div_cancel₀ _ (h.denom i e)

omit [Press] in
theorem wash_eq (t : Play m) (l : Slip (Print.staff m)) (r : Site)
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] (f : K → A) :
    Solo.wash (t.stack l r f) =
      ∑ i ∈ t.sel l, Badge.step (Print.staff m).lanes •
        Solo.wash (fun v => f (l.snap.clkM r.e (Solo.plot i r.z r.a v))) := by
  rw [sum_sel]
  simp only [Solo.wash, stack, slot, ← integralZ_smul, ← integralZ_sum]; rfl

end Play

/-! ## Wage coefficient -/

namespace Play

omit [Request] [Design] [Forecast] in
theorem wy_map [Tree.Theory] (Γ G E : Pen.Mat K) (t : Velocity K) (w : Weights K)
    (b : Cameo.Screen) (pol : Print.Pols) :
    ι (Wy Press.left Γ G E t w b pol) =
      Wy Press.left (Γ.map ι) (G.map ι) (E.map ι) (fun i => ι ∘ t i)
        (ι ∘ w) (ι ∘ b) pol := by
  have hc : 2 ≤ Press.left.card := by rw [card_left]; decide
  have hd : 2 ≤ (Press.leftᶜ).card := by rw [Finset.card_compl, card_left]; decide
  simp only [Wy, map_mul, map_div₀, map_ofNat, Gen.Functor.map_stretch,
    Gen.Functor.map_opticRow _ _ _ _ _ _ _ _ hc, Gen.Functor.map_opticRow _ _ _ _ _ _ _ _ hd]

variable {m : Menu} {l : Slip (Print.staff m)} {t : Play m} {r : Site}
variable {c : Solo.Scene} {v : K}

/-- This identity is through each slot, before averaging. -/
def Pays (t : Play m) (l : Slip (Print.staff m)) (r : Site) (f : Solo.Line Part) (v : K) :=
  f.payment r.poleAxis * (∏ j, f.input j r.poleAxis (t.pol j)) = t.wage l r v

/-- Read liftability off the actual microscopic line. -/
theorem lift_wage {B} {L : Solo.Lane Part}
    (h : L.Good c B) (here : r.poleAxis ∈ c.D) (w : Solo.bank ⊆ L.window)
    (pay : ∀ v ∈ Solo.bank, t.Pays l r (L.line v) v) :
    LiftsOn (t.wage l r) Solo.bank := by
  have visit : LiftsOn (fun v => (v, r.poleAxis)) Solo.bank :=
    .pair .id (.const _)
  have visit_mem : MapsTo (fun v => (v, r.poleAxis)) Solo.bank (L.strip c) :=
    fun _ hv => ⟨w hv, here⟩
  have product {g : K → Part → KC} (s : Parts) (hg : ∀ j, LiftsOn (fun v => g v j) Solo.bank) :
      LiftsOn (fun v => ∏ j ∈ s, g v j) Solo.bank := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .const _
    | insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hg j).mul ih
  have theta : LiftsOn (fun v => (L.line v).payment r.poleAxis) Solo.bank :=
    product univ (fun j => (h.theta j).comp visit visit_mem)
  have seed : LiftsOn (fun v => ∏ j, (L.line v).input j r.poleAxis (t.pol j)) Solo.bank :=
    product univ (fun j => ((h.input j).comp visit visit_mem).apply (t.pol j))
  exact (theta.mul seed).congr (fun _ hv => pay _ hv)

variable [Press]

/-- The microscope's coefficient through one slot: phase and
input product grouped as the actual wage. -/
theorem Tuned.coef [Tree.Theory] {f : Solo.Line Part} {i : Index m} {B g}
    (h : t.Tuned l r i c B f) (a : r.Booth l g) (e : Room l r c)
    (pay : t.Pays l r f v) :
    (t.cue l r i B f).coef c (r.slit l) Press.left = t.paid l r v := by
  rw [Cue.coef, e.amp_pow a, paid, Algebra.smul_def, Algebra.smul_def]
  dsimp only [cue]
  rw [show (r.slit l).z = r.poleAxis from rfl]
  rw [e.Γ, e.G, e.pol, h.v, ← wy_map, ← pay]
  ac_rfl

end Play

/-! ## Adapter assembly -/

/-- Use in order to make the leaf type definitionally the transaction
alphabet. The slip will be put into this form as needed. -/
abbrev pin {s : Staff} (l : Slip s) : Slip s := { l with solo := false, neg := false }

namespace Play

variable [Press] {y : Year} {l : Slip (Print.staff y.menu)}

/-- Conditions to identify the played microscopic lines and move
between a site, a lane, and its slot samples. -/
structure Cast (t : Play y.menu) (u : Coupon (pin l)) (r : Site) (c : Solo.Scene)
    (B : Index y.menu → Solo.Band Part) (L : Index y.menu → Solo.Lane Part) : Prop where
  booth : ∃ g, r.Booth (pin l) g
  room : Room (pin l) r c
  taper : 1/2 ≤ ((pin l).snap.wing r.e).canvas r.a → c.taper r.poleAxis = 1
  mask : t.Mask (pin l) r
  lane (i) : (L i).Good c (B i)
  window (i) : Solo.bank ⊆ (L i).window
  ink : ∀ v ∈ Solo.bank, Solo.Inked (swatch (pin l).k) c B (fun i => (L i).line v)
  tune (i) : ∀ v ∈ Solo.bank, t.Tuned (pin l) r i c (B i) ((L i).line v)
  pays (i) : ∀ v ∈ Solo.bank, t.Pays (pin l) r ((L i).line v) v
  sync (i) : ∀ v ∈ Solo.bank, ∃ leaf, t.Synced u r i v c ((L i).line v) leaf

variable {u : Coupon (pin l)} {V : u.View} {Ω : Avg.Port} {t : Play y.menu}
variable {w : ℝ} {r : Site} {c : Solo.Scene}
variable {B : Index y.menu → Solo.Band Part} {L : Index y.menu → Solo.Lane Part}

theorem Cast.plays [ArcTheory] [Tree.Theory] (h : t.Cast u r c B L)
    (P : t.Palette (pin l) w) (hv : V.Valid Ω) (hr : r.Lit (pin l) Ω)
    {v} (hb : v ∈ Solo.bank) :
    t.Plays (pin l) r V v := by
  obtain ⟨g, a⟩ := h.booth
  obtain ⟨b, fee, frame⟩ := hr.valid
  have e : r.Focus (pin l) g b := ⟨a, fee, frame⟩
  refine ⟨Part, inferInstance, inferInstance, c, Press.left,
    fun i => t.cue (pin l) r i (B i) ((L i).line v), {
    staged := ⟨e.slit_good,
      fun i => (h.tune i v hb).good P h.room e (h.taper hr.canvas), h.ink v hb,
      by dsimp only [Site.slit, swatch]; penfee []⟩
    b_price := P.bprice
    b := fun _ => rfl
    node := fun _ => rfl
    coef := fun i => (h.tune i v hb).coef a h.room (h.pays i v hb)
    exact := fun i _ _ o => ?_ }⟩
  obtain ⟨_, k⟩ := h.sync i v hb
  exact k.exact hv hr e rfl h.room (h.tune i v hb).line o

variable [ArcTheory] [Tree.Theory] [Solo.Theory]

theorem Cast.poster (h : t.Cast u r c B L) (yr : InYear (pin l).k y)
    (P : t.Palette (pin l) w) (hv : V.Valid Ω) :
    Poster y w t r V Ω where
  mask := h.mask
  booth := h.booth
  wage := lift_wage (h.lane 0) h.room.here (h.window 0) (h.pays 0)
  plays hr _ hb := h.plays P hv hr hb
  local_price v hb := by
    obtain ⟨_, a⟩ := h.booth
    exact ⟨stack_vac yr P a h.room (h.ink v hb) (fun i => h.sync i v hb),
      fun _ hp => stack_bare yr P a h.room (h.ink v hb) (fun i => h.sync i v hb) hp⟩

end Play

variable [Press] [Chief]

/-- Criterion for packet playback: at a posed site, exhibit
a cast of microscopic lines for all lanes, identifying slot charges
and sampling geometry. Neither the view nor its solution of the optical
problem needs to be used here. -/
def Casting : Prop :=
  ∀ {y : Year} {l : Slip (Print.staff y.menu)} {u : Coupon (pin l)}
    {t : Play y.menu} {w} {r : Site},
    u.Good → t.Palette (pin l) w → r.Posed (pin l) → ∃ c B L, t.Cast u r c B L

theorem Casting.reading [ArcTheory] [Tree.Theory] [Solo.Theory]
    [IntegrationTheory] [GenericTheory] [Cameo.KnotTheory] [Pole.Theory]
    (h : Casting)
    (y : Year) {l : Slip (Print.staff y.menu)} {u : Coupon l} {V : u.View}
    {Ω : Avg.Port} {t : Play y.menu} {w}
    (yr : InYear l.k y) (hu : u.Good) (hv : V.Valid Ω) (hr : t.Runs l w) :
    Play.Reading y w t V Ω := by
  obtain ⟨l', rfl⟩ : ∃ l', l = pin l' :=
    ⟨l, congrArg₂ (fun a b => {l with solo := a, neg := b}) hr.txn hr.plus⟩
  have e : t.Palette (pin l') w := ⟨hr, hu.ready.fine⟩
  apply Play.Poster.reading yr hr hu hv
  intro r ha
  obtain ⟨_, _, _, g⟩ := h hu e ha
  exact g.poster yr e hv

end

section

open ZoomCalc Pen WZ
open scoped Matrix

variable [Zoom]

/-!
# Cast

Finish the palette calculation at a posed snapshot. The Digit
criterion supplies a reading through pose geometry. We use the site
as its seat. Mask criterion: the blank ink leaves only samples on the
selected lanes to contribute. Ticket billing for one of these lanes:
uncharged play ink and explicit rate.

* `Runs.mask`.
* `Palette.relay`: the stamp conditions across lanes.
* `Palette.pays`: across lanes the wage doesn't change, giving the
  same wage coefficients to the different nodes.
* `Palette.tuned`: identifies the frequency and gauge control.
* `Palette.synced`: actual charges in slot and track through the
  chamber.
-/

section

variable {s : Staff}

/-- The lane wage doesn't depend on the lane within a transaction
palette when the matrix knob is held fixed. -/
theorem swap_wage {p : Snap s K} {i j : s.Lane}
    (hs : s.solo i = s.solo j) (hm : (p.mill.paint i).D = (p.mill.paint j).D)
    (e z a v neg ink) :
    Solo.wage p e i (Solo.plot i z a v) neg ink =
      Solo.wage p e j (Solo.plot j z a v) neg ink := by
  have hz : (Solo.plot i z a v).z = (Solo.plot j z a v).z := rfl
  have ha : (Solo.plot i z a v).a = (Solo.plot j z a v).a := rfl
  have b : p.badge e i (Solo.plot i z a v) = p.badge e j (Solo.plot j z a v) := by
    simp only [Snap.badge, Badge.read, Spot.t, Spot.z, Spot.l, Spot.a, Solo.plot, Solo.bell,
      add_sub_cancel_left]
  unfold Solo.wage Solo.bill Snap.mix Solo.glow Solo.tint Solo.reg Snap.record Snap.sample Spot.l
  rw [hs, hm, b, hz, ha]

end

namespace Play.Palette

variable [Request] [Design] [Forecast] [Press]
variable {m : Menu} {l : Slip (Print.staff m)} {t : Play m} {w : ℝ}
variable (h : t.Palette l w)
include h

theorem matrix (i) : (t.paint l i).D = 0 := by rw [h.formula]; rfl

theorem solver (i j) : (t.paint l i).solve = (t.paint l j).solve := by
  rw [h.formula i, h.formula j]
  rfl

theorem optic (i) : (t.paint l i).optic = true := by rw [h.formula]; rfl

theorem earn (r : Site) (i : Index m) (v : K) :
    Solo.wage l.snap r.e (t.lane l i) (Solo.plot (t.lane l i) r.z r.a v) false (t.ink r.e) =
      t.wage l r v :=
  swap_wage (by rw [solo_lane, solo_lane]) ((h.matrix i).trans (h.matrix 0).symm) ..

end Play.Palette

namespace Site

variable {s : Staff} {l : Slip s} {r : Site}

theorem Posed.domain (h : r.Posed l) : r.poleAxis ∈ (r.chart l).domain l.k :=
  ⟨by rw [poleAxis, PoseChart.trans_axis]; exact High.zero, h.face.canvas⟩

theorem Posed.booth {g} (h : r.Posed l)
    (e : (r.chart l).Porch l.k g l.snap r.e (l.k.w 400000)) :
    r.Booth l g :=
  ⟨e.built.aligned, e.built.legal.nominal, e.valid, e.lit h.face.canvas⟩

theorem taper_eq (h : 1/2 ≤ (l.snap.wing r.e).canvas r.a) :
    (r.chart l).taper r.poleAxis = 1 := by
  rw [PoseChart.taper, poleAxis, PoseChart.a_axis]
  exact Wing.fringe_eq_one (le_trans (by norm_num) h)

end Site

open Site (ι)

theorem gauge_eq (m : Armor.Moment) (G : Pen.Mat K) {p : Prop} (h : ¬ p) :
    ι ∘ m.gauge G p = SW.Rosen.gauge (ι m.a)⁻¹ := by
  rw [Armor.Moment.gauge, ite_eq_right h]
  funext i
  fin_cases i
  · exact map_inv₀ ι m.a
  all_goals exact map_zero ι

/-! ## Site as a seat -/

namespace Site

/-- No endpoint prescription needed. -/
def seat (r : Site) : Solo.Seat :=
  ⟨r.e, r.z, r.a.1, r.a.2, fun _ => 0⟩

variable {s : Staff} {l : Slip s} {r : Site}

theorem room_disc :
    (r.slit l).room ⊆ disc (l.k.w 105000) r.poleAxis :=
  room_parent.trans (parent_disc.trans (disc_anti (by penfee [])))

/-- A digit track suffices to see through a peel: use the actual
spot over the axis as retouch base. -/
theorem image {t : Solo.Ticket s} {u : Coupon l} {v}
    (batch : s.batch t.i = l.book)
    (h : t.Track r.seat u v)
    (scope : (r.slit l).room ⊆ (r.seat.chart l.snap).domain l.k) :
    Image l r (r.seat.cm l.snap t.i v) (t.line r.seat u v) := by
  by_cases b : l.snap.live r.seat.e t.i (r.seat.anchor t.i v)
  · right
    let q := r.seat.actual l.snap t.i v
    have x : r.poleAxis ∈ (r.seat.chart l.snap).domain l.k :=
      scope (r.slit l).center
    exact ⟨_, q r.poleAxis, q,
      batch, (h.live x).mpr b, h.clkT _,
      (h.hol x).mono room_disc, fun _ hz => h.close x (room_disc hz),
      fun _ => h.retouch _ _, fun _ => (h.hit _).symm, fun _ => h.clkM _,
      fun _ => (h.ratio b x _).mono room_disc⟩
  · exact Or.inl fun _ hx => (h.present (scope hx)).not.mpr b

end Site

variable [Request] [Design] [Forecast]

namespace Play

variable {m : Menu} {l : Slip (Print.staff m)} {r : Site}

theorem room (pose : r.Posed l) (range : r.seat.Range l) :
    Room l r (r.seat.stage l) where
  scene := range.scene
  w := rfl
  h := rfl
  N := rfl
  here := pose.domain
  bg _ := rfl
  Γ := congrArg KC.cmat (r.screen_axis l)
  G := congrArg KC.cmat (congrArg Inv.inv (r.screen_axis l))
  pol := congrArg KC.cmat (r.pol_axis l)
  amp := rfl

def ticket (t : Play m) (l : Slip (Print.staff m)) (r : Site)
    (i : Index m) : Solo.Ticket (Print.staff m) where
  i := t.lane l i
  rate _ := t.rate l i r.e
  code _ := t.ink r.e

variable [Press] {t : Play m} {w : ℝ}

theorem Runs.fits (h : t.Runs l w) (pose : r.Posed l) : r.seat.Fits l :=
  ⟨pose.face, pose.tile, h.lambda, h.venue⟩

theorem Runs.mask (h : t.Runs l w) (pose : r.Posed l) (range : r.seat.Range l) :
    t.Mask l r := by
  intro A R _ _ _ _ _ _ _ _ _ f lifts period shows
  rw [wash_eq]
  apply range.mask pose.domain period lifts
  intro _ hf
  change ∃ i ∈ _, ∃ e, l.snap.hardFoot e i ((r.chart l).hit r.poleAxis) _ _
  rw [Site.hit_axis]
  exact h.live (shows _ hf)

theorem Palette.relay (h : t.Palette l w) :
    Solo.Relay (swatch l.k) l (t.ticket l r) where
  txn := h.txn
  code _ _ := rfl
  velocity i j := (h.velocity i).trans (h.velocity j).symm
  solve := h.solver
  D i j := (h.matrix i).trans (h.matrix j).symm
  optic i j := (h.optic i).trans (h.optic j).symm
  pol i j := (h.pol i).trans (h.pol j).symm
  wt := h.cyan _ (swatch_x l.k) (by dsimp only [Solo.Swatch.step, swatch]; penfee [])

/-! ## Ticket terms -/

namespace Palette

variable {u : Coupon (pin l)} {i : Index m} {v : K} (h : t.Palette (pin l) w)
include h

local notation "a" => r.seat
local notation "Tk" => t.ticket (pin l) r

theorem issue (i) : (Tk i).Issued a (pin l) where
  batch := h.batch i
  drum j := h.drum i _ j
  ink := ⟨h.rate_ne i _, h.write i _, h.lifts _, fun x => h.period _ x, h.ink _⟩
  muted e := Bool.false_ne_true ((pin l).muted_solo e) |>.elim

theorem word (i) : (Tk i).word (pin l) = t.pol := h.pol i

theorem pays (tr : (Tk i).Track a u v) :
    t.Pays (pin l) r ((Tk i).line a u v) v := by
  have e := tr.pay_tx rfl r.a.2
  rw [h.word] at e
  exact e.trans (h.earn r i v)

theorem tuned (ln : ((Tk i).line a u v).Good (r.seat.stage (pin l)) ((Tk i).band a (pin l))) :
    t.Tuned (pin l) r i (r.seat.stage (pin l)) ((Tk i).band a (pin l)) ((Tk i).line a u v) where
  line := ln
  leaf j := by rw [Solo.Ticket.input, h.word, Pi.single_eq_same]
  v := by rw [← h.velocity i]; rfl
  freq := by
    funext j
    change ι ((↑(1 : ℤ) : K) * _) = _
    rw [Int.cast_one, one_mul]; rfl
  gauge nh x := gauge_eq _ _ (fun b => nh b.2)

theorem synced (rm : Room (pin l) r (r.seat.stage (pin l))) (tr : (Tk i).Track a u v) :
    t.Synced u r i v (r.seat.stage (pin l)) ((Tk i).line a u v) ((Tk i).fee a (pin l)) := by
  -- Pin definitionally equal clock and chart representatives first, so that
  -- even deep inside the upper-metric operation they match syntactically.
  have clk : t.clock (pin l) r i v = (a).cm (pin l).snap (Tk i).i v := rfl
  have chart : r.chart (pin l) = (a).chart (pin l).snap := rfl
  constructor
  · rw [clk, density, Site.boost, ← Site.hit_axis, chart]
    exact tr.charge rm.here Finset.univ
  · intro I z hx
    rw [clk]
    apply ham_upper
    rw [chart]
    exact tr.upper (rm.room hx) I
  · rw [← Solo.Ticket.cost, Solo.Ticket.cost_tx _ _ rfl]
    exact h.toRuns.rate i _
  · rw [clk]
    exact Site.image (h.batch i) tr rm.room

end Palette

end Play

/-! ## Finish -/

variable [Press] [Chief] [Solo.DigitTheory] [Armor.PorchTheory]

theorem casting : Casting := by
  intro y l u t w r hu h pose
  have fit := h.fits pose
  have range := Solo.DigitTheory.range fit hu.ready
  have rm := Play.room pose range
  have cr i := Solo.DigitTheory.credit fit hu (h.issue i)
  obtain ⟨_, built⟩ := hu.ready.built
  exact ⟨_, _, _, {
    booth := ⟨_, pose.booth (fit.porch built)⟩
    room := rm
    taper := fun h => (congrArg Site.ι (Site.taper_eq h)).trans (map_one _)
    mask := h.mask pose range
    lane := fun i => (cr i).rich.good
    window := fun _ => Set.Subset.rfl
    ink := Solo.DigitTheory.relay fit hu (fun i => h.issue i) h.relay
    tune := fun i _ hv => h.tuned ((cr i).rich.good.good hv)
    pays := fun i _ hv => h.pays ((cr i).track hv)
    sync := fun i _ hv => ⟨_, h.synced rm ((cr i).track hv)⟩ }⟩

omit [Zoom] in
public theorem makeLaneTheory [ArcTheory] [Tree.Theory] [Solo.Theory]
    [IntegrationTheory] [GenericTheory] [Cameo.KnotTheory] [Pole.Theory] :
    LaneTheory where
  play y := casting.reading y

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pole.makeLaneTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole
