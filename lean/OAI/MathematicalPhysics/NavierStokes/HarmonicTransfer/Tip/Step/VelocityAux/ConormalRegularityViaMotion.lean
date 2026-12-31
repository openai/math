module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CoLocal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.VelocityAux.LowFrequencyField
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.Tropical.Matrix

/-! # Conormal regularity via motion on both sides of a kernel

On the box based at a mark, take an elementary motion: a one-letter flow
along a conormal generator. Fields with conormal bounds depend analytically
along such motions; conversely this upgrades bounds to conormal bounds.
For near annuli we want this property of dependence on the target. Key points:

* Motion has small, Lipschitz displacement in box units; and on long
  axes it's just translation linear in time.
* Given a target motion we can find a **linked** motion in a source box,
  adjusting time by a unit so as to exactly align these translations.
  Of course it's crucial that all contributing source boxes share
  length scales with the target!
* For linked motions we show that the variation in the kernel argument
  is under control (including all frame effects): `Link.gap`.
* Localize the shell integral to atoms. Using linked motions we prove that
  each atom and hence the kernel output has the desired analyticity.
* Thus we obtain conormal estimates: `co_near` and `co_potential`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Step.VelocityAux

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology FastCol

variable [Scale]

open Metric

variable [Params]

namespace World

variable {M : World}

omit [Params] in
theorem coord_sub (a u v) : coord a u - coord a v = Sinv a (u - v) := by
  rw [coord, coord, ← map_sub, sub_sub_sub_cancel_right]

theorem Peer.Sinv_eq {x y} (h : M.Peer x y) (v) :
    ‖Sinv y v‖ = ‖Sinv x v‖ := by rw [norm_Sinv, norm_Sinv, h.l, h.k]

section Motion

/-- Flow motion in a marked box. -/
structure Move (M : World) where
  x : AsymptoticVector3
  mark : M.s.mark x
  j : Fin 3
  tangent : Prop
  safe : tangent → ¬ M.s.cap x
  scale : 𝓡
  unit : ‖scale‖ = 1

namespace Move

variable (m : Move M)

open Classical in
def field : AsymptoticVector3 → AsymptoticVector3 :=
  if m.tangent then fun v => ts (-1) • (M.s.patch m.x).tg m.j v
  else fun _ => fineAxis • asymptoticUnitVec m.j

open Classical in
def coeff : 𝓡 :=
  if m.tangent then ts (-1) else fineAxis

theorem spot : Spot m.x := M.good.box m.mark

theorem member : m.field ∈ M.s.fields m.x := by
  unfold field
  split
  next ht => exact Mask.tg (m := M.s.mask m.x) (m.safe ht) m.j
  exact Mask.fin (M.s.mask m.x) m.j

theorem field_long {i} (hi : shortLen m.x < ‖len m.x i‖) (v) :
    m.field v i = m.coeff * asymptoticUnitVec m.j i := by
  by_cases ht : m.tangent
  · have h : i ≠ (M.s.patch m.x).i := by
      rintro rfl; exact hi.ne (M.good.pivot m.mark (m.safe ht)).symm
    simp [coeff, field, ht, Patch.tg, asymptoticUnitVec, Pi.single_eq_of_ne h]
  · rw [coeff, ite_eq_right ht, field, ite_eq_right ht]; rfl

theorem time {z : 𝓡} (hz : ‖z‖ < 1) : ‖m.scale * z‖ < 1 := by
  simpa [m.unit] using hz

/-- Elementary flow in label coordinates, on cell of base mark. -/
def T (z : 𝓡) (y : AsymptoticVector3) : AsymptoticVector3 :=
  pos m.x (coFlow m.field (m.scale * z) (coord m.x y))

def d (y : AsymptoticVector3) (z : 𝓡) := m.T z y - y

variable [FarApart]

theorem chart : CoChart (M.s.fields m.x) small 1 :=
  M.good.coChart m.mark

theorem flow_mem {z v} (hz : ‖z‖ < 1) (hv : v ∈ small) :
    coFlow m.field z v ∈ small :=
  (m.chart.bijOn m.member hz).mapsTo hv

theorem T_mem {z y} (hz : ‖z‖ < 1) (hy : y ∈ cell m.x) :
    m.T z y ∈ cell m.x :=
  m.spot.pos_mem_cell.mpr (mem_small.mp (m.flow_mem (m.time hz) (mem_small.mpr hy)))

omit [FarApart] in
theorem T_zero (y) : m.T 0 y = y := by
  rw [T, mul_zero, coFlow_zero, m.spot.pos_coord]

theorem flow_small {z v} (hz : ‖z‖ < 1) (hv : v ∈ small) :
    ‖coFlow m.field z v - v‖ ≤ te (-1) := by
  refine (m.chart.norm_move' m.member hv hz
    (fun _ hv => (M.good.field_co m.mark m.member (mem_small.mp hv)).le)).trans ?_
  trop [hz]

/-- We want a displacement Lipschitz constant `≪ 1` even compared
to pose losses. This follows from the Lipschitz bound on the
scaled generator, by the ODE. -/
theorem flow_lip {z v w} (hz : ‖z‖ < 1) (hv : v ∈ small) (hw : w ∈ small) :
    ‖(coFlow m.field z v - v) - (coFlow m.field z w - w)‖ ≤ te (-1) * ‖v - w‖ := by
  refine (m.chart.lip_move' m.member hv hw hz (D := te (-1)) (by trop [])
    ?_ (fun _ hv => M.good.field_diff m.mark m.member (mem_small.mp hv))).trans (by trop [hz])
  simp only [mul_one]
  exact fun _ hv => (M.good.field_co m.mark m.member (mem_small.mp hv)).le

theorem flow_long {i} (hi : shortLen m.x < ‖len m.x i‖)
    {z v} (hz : ‖z‖ < 1) (hv : v ∈ small) :
    (coFlow m.field z v - v) i = z * (m.coeff * asymptoticUnitVec m.j i) := by
  have h := m.chart.traj m.member hv hz
  have hn := (m.chart.reg _ m.member).ni.comp h.ni fun t ht =>
    m.flow_mem ((dc_norm_step ht).trans_lt hz) hv
  have e := intervalIntegral_clm hn (ContinuousLinearMap.proj i)
  rw [intervalIntegral_eq_sub h.ni h.deriv, coFlow_zero] at e
  simp only [ContinuousLinearMap.proj_apply, m.field_long hi,
    intervalIntegral_const, sub_zero, smul_eq_mul] at e
  exact e.symm

omit [FarApart] in
theorem move (z y) :
    Sinv m.x (m.d y z) =
      coFlow m.field (m.scale * z) (coord m.x y) - coord m.x y := by
  rw [d, ← coord_sub, T, m.spot.coord_pos]

/-- Driving long displacement. Among **long** coordinates:
if j long, it advances at a fixed speed; any others stay fixed. -/
def speed : AsymptoticVector3 :=
  (len m.x m.j * m.scale * m.coeff) • asymptoticUnitVec m.j

theorem long {i} (hi : shortLen m.x < ‖len m.x i‖)
    {z y} (hz : ‖z‖ < 1) (hy : y ∈ cell m.x) :
    m.d y z i = z * m.speed i := by
  rw [← m.spot.S_Sinv (m.d y z), m.move, S_apply,
    m.flow_long hi (m.time hz) (mem_small.mpr hy), speed, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = m.j
  · subst i; ring
  · simp [asymptoticUnitVec, Pi.single_eq_of_ne h]

omit [FarApart] in
theorem retarget {a} (ha : M.s.mark a) (hp : M.Peer m.x a) :
    ∃ n : Move M, n.x = a ∧ n.speed = m.speed := by
  have hn := ((M.good.box ha).len_pos m.j).ne'
  let p := len m.x m.j * m.scale / len a m.j
  have he : ‖p‖ = 1 := by
    rw [show p = _ from rfl, norm_div, norm_mul, m.unit, mul_one, ← hp.len_eq]
    exact div_self (norm_ne_zero_iff.mpr hn)
  let n : Move M := ⟨a, ha, m.j, m.tangent, fun t h => m.safe t (hp.cap.mp h), p, he⟩
  refine ⟨n, rfl, ?_⟩
  have e : len n.x n.j * n.scale = len m.x m.j * m.scale :=
    mul_div_cancel₀ _ hn
  rw [speed, speed, e]; rfl

theorem small_step {z y} (hz : ‖z‖ < 1) (hy : y ∈ cell m.x) :
    ‖Sinv m.x (m.d y z)‖ ≤ te (-1) := by
  rw [m.move]
  exact m.flow_small (m.time hz) (mem_small.mpr hy)

theorem disc {y} (hy : y ∈ cell m.x) :
    Disc fun z => m.T z y := by
  have h := m.chart.disc_flow m.member
    (fun _ hv => M.good.field_co m.mark m.member (mem_small.mp hv)) (mem_small.mpr hy)
  have g := h.compose_open ((Disc.const _).mul .id) (fun _ => m.time)
  exact (Disc.const _).add (g.map (S m.x))

theorem read {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : AsymptoticVector3 → Y} {A} (hf : M.s.Co m.x f A)
    {y} (hy : y ∈ cell m.x) :
    Disc fun z => f (m.T z y) := by
  have h := m.chart.disc hf.reg (fun _ hv => hf.jets (mem_small.mp hv)) m.member
    (mem_small.mpr hy)
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  exact h.compose_open ((Disc.const _).mul .id) (fun _ => m.time)

theorem regOn {z} (hz : ‖z‖ < 1) {r} (hr : r < 1)
    {D : Set AsymptoticVector3} (hD : ∀ y ∈ D, ‖coord m.x y‖ ≤ r) :
    RegularOn (m.T z) D := by
  have h := m.chart.regularOn_ball m.member (mem_small.mpr (by simp : ‖(0 : AsymptoticVector3)‖ < 1))
    (m.time hz) hr
  exact (regular_pos _).after (h.comp ((regular_coord _).mono (subset_univ _))
    (fun y hy => mem_closedBall_zero_iff.mpr (hD y hy)))

theorem regAt {z y} (hz : ‖z‖ < 1) (hy : y ∈ cell m.x) :
    RegularAt (m.T z) y :=
  (regular_pos _).atPoint.comp
    ((m.chart.regAt m.member (mem_small.mpr hy) (m.time hz)).comp
      (regular_coord _).atPoint)

theorem disc_jac {y} (hy : y ∈ cell m.x) :
    Disc fun z => jacobianWithin univ (m.T z) y :=
  Disc.cjac (by
    filter_upwards [(isOpen_cell _).mem_nhds hy] with y' hy'
    exact m.disc hy') (fun _ hz => m.regAt hz hy)

theorem positive {z y} (hz : ‖z‖ < 1) (hy : y ∈ cell m.x) :
    0 < (jacobianWithin univ (m.T z) y).det := by
  have c := ((regular_coord m.x).atPoint (x := y)).diff
  have f := (m.chart.regAt m.member (mem_small.mpr hy) (m.time hz)).diff
  have p (v) := ((regular_pos m.x).atPoint (x := v)).diff
  have e (v) : jacobianWithin univ (pos m.x) v = jacobianWithin univ (pos m.x) (coord m.x y) := by
    ext
    simp only [jacobianWithin_apply, dirDerivWithin_univ, fderiv_pos]
  change 0 < (jacobianWithin univ (pos m.x ∘ coFlow m.field _ ∘ coord m.x) y).det
  rw [jacobianWithin_comp (p _) (f.comp y c),
    jacobianWithin_comp f c, e, Matrix.det_mul, Matrix.det_mul,
    mul_left_comm, ← Matrix.det_mul, ← jacobianWithin_comp (p _) c,
    show pos m.x ∘ coord m.x = id from funext m.spot.pos_coord,
    jacobianWithin_id, Matrix.det_one, mul_one]
  exact MatRules.det_pos
    ((m.chart.jacobian_move m.member (mem_small.mpr hy) (m.time hz)).trans_lt (m.time hz))

theorem inverse {z y} (hz : ‖z‖ < 1) (hy : y ∈ cell m.x) :
    m.T (-z) (m.T z y) = y := by
  rw [T, T, m.spot.coord_pos, mul_neg, m.chart.inverse m.member (mem_small.mpr hy) (m.time hz),
    m.spot.pos_coord]

omit [FarApart] in
theorem of_field {x} (hx : M.s.mark x) {w} (hw : w ∈ M.s.fields x) :
    ∃ m : Move M, m.x = x ∧ m.field = w ∧ m.scale = 1 := by
  rcases Mask.cases_fields (m := M.s.mask x) hw with ⟨j, rfl⟩ | ⟨hc, j, rfl⟩
  · exact ⟨⟨x, hx, j, False, False.elim, 1, norm_one⟩, rfl, by simp [field], rfl⟩
  · exact ⟨⟨x, hx, j, True, fun _ => hc, 1, norm_one⟩, rfl, by simp [field, Shape.mask], rfl⟩

end Move

variable [FarApart]

/-- Conormal converse via analytic flow tests. -/
theorem co {x} (hx : M.s.mark x) {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f)
    {A} (hb : ∀ y ∈ cell x, ‖f y‖ ≤ A)
    (hd : ∀ m : Move M, m.x = x → ∀ y ∈ cell x, Disc fun z => f (m.T z y)) :
    M.s.Co x f A := by
  have hr := (hf.after (regular_pos x)).mono (subset_univ small)
  refine ⟨hr, fun v hv => (M.good.coChart hx).of_disc ?_ hr ?_ ?_ (mem_small.mpr hv)⟩
  · exact fun w hw => ⟨_, fun _ hy => M.good.field_co hx hw (mem_small.mp hy)⟩
  · exact fun _ hy => hb _ ((M.good.box hx).pos_mem_cell.mpr (mem_small.mp hy))
  · intro w hw y hy
    obtain ⟨m, rfl, rfl, hs⟩ := Move.of_field hx hw
    simpa only [Move.T, m.spot.coord_pos, hs, one_mul] using
      hd m rfl _ (m.spot.pos_mem_cell.mpr (mem_small.mp hy))

end Motion

/-! ## Conormal boxes and radial estimates for charts -/

variable {x a y : AsymptoticVector3}

theorem rad_cell (M : World) (hx : M.s.mark x) (hy : y ∈ cell x) :
    M.rad y = M.rad x := by
  unfold rad
  rw [M.clip hx, M.clip (M.good.mark_cell hx hy), (M.peer_cell hx hy).long]

theorem jet_Φ (M : World) (hx : M.s.mark x) :
    JetBound (box (M.rad x)) M.Φ x 1 := by
  have h := M.good.norm_le hx
  refine (PositiveOrderJetBound.of_jacobianWithin_ball M.chart.reg.atPoint (M.chart.jet x h) ?_).cjet
    ((M.chart.unit x).2 h)
  rw [M.clip hx]
  trop [M.rates.one_le, M.rates.fromPose, (M.good.box hx).long_pos, (M.good.box hx).long_le]

variable [FarApart]

theorem co_Φ (M : World) (hx : M.s.mark x) : M.s.Co x M.Φ 1 :=
  M.rates.via_clip M.good hx M.chart.reg (fun _ _ => M.jet_Φ)

theorem co_J (M : World) (hx : M.s.mark x) : M.s.Co x M.J M.r :=
  M.chart.jac_co M.good M.rates hx

namespace Move

variable (m : Move M)

section
omit [FarApart]
theorem peer_to (hy : y ∈ cell m.x) : M.Peer m.x y :=
  M.peer_cell m.mark hy

theorem marked (hy : y ∈ cell m.x) : M.s.mark y :=
  M.good.mark_cell m.mark hy

theorem unit_le (hy : y ∈ cell m.x) : ‖y‖ ≤ 1 :=
  M.good.norm_le (m.marked hy)

end

/-! ## Linking motions: the separation estimate

Aim: a difference in physical space varies *no more than*
its norm, despite the pose costs. Dilate both label displacements;
use Schwarz to recover a small factor.
-/
abbrev boost := ts 0.5

def line (x : AsymptoticVector3) (z t : 𝓡) : AsymptoticVector3 :=
  x + t • boost • m.d x z

theorem line_mem (hx : x ∈ cell m.x) {z} (hz : ‖z‖ < 1) {t} (ht : ‖t‖ < 1) :
    m.line x z t ∈ cell m.x := by
  change ‖coord m.x (m.line x z t)‖ < 1
  rw [← sub_add_cancel (coord m.x (m.line x z t)) (coord m.x x), coord_sub, line,
    add_sub_cancel_left, map_smul, map_smul]
  trop [show ‖coord m.x x‖ < 1 from hx, ht, m.small_step hz hx]

theorem line_disc (hx : x ∈ cell m.x) {z} (hz : ‖z‖ < 1) :
    Disc (fun t => M.Φ (m.line x z t)) := by
  have hj y (hy : y ∈ cell m.x) : JetBound (box (M.rad m.x)) M.Φ y 1 := by
    rw [← M.rad_cell m.mark hy]
    exact M.jet_Φ (m.marked hy)
  refine (BDisc.of_cjet_line (isOpen_cell _) (M.chart.reg.mono (subset_univ _)) hj ?_
    (fun t ht => m.line_mem hx hz ht)).disc
  show ‖boost • m.d x z‖ ≤ M.rad m.x
  rw [rad, M.clip m.mark]
  have hv := (S m.x).le_opNorm (Sinv m.x (m.d x z))
  rw [m.spot.S_Sinv] at hv
  trop [hv, m.small_step hz hx, norm_S_le m.x, m.spot.long_pos,
    M.rates.frame, M.rates.fromPose, M.rates.one_le]

/-- Motion at the source aligned with the target motion. -/
structure Link (n : Move M) : Prop where
  peer : M.Peer m.x n.x
  speed : n.speed = m.speed
  same : n.x ∈ cell m.x → n = m

variable {m} {n : Move M}

/-- In box coordinates the pair estimate is local (if distant,
only use displacement bounds). -/
theorem Link.step_box (h : Link m n) (hx : x ∈ cell m.x) (hy : y ∈ cell n.x)
    {z} (hz : ‖z‖ < 1) :
    ‖Sinv m.x (m.d x z - n.d y z)‖ ≤ te (-1) * ‖Sinv m.x (x - y)‖ := by
  rw [map_sub]
  rcases le_or_gt 1 ‖Sinv m.x (x - y)‖ with hxy | hxy
  · trop [m.small_step hz hx, n.small_step hz hy, h.peer.Sinv_eq (n.d y z), hxy]
  have hm : y ∈ cell m.x := by
    change ‖coord m.x y‖ < 1
    rw [← coord_sub] at hxy
    trop [hxy, show ‖coord m.x x‖ < 1 from hx]
  have e := h.same (m.spot.cell_add hm (n.spot.cell_symm hy))
  subst n
  rw [m.move, m.move, ← coord_sub]
  exact m.flow_lip (m.time hz) (mem_small.mpr hx) (mem_small.mpr hy)

/-- And then in ambient coordinates, thanks to long-axis alignment. -/
theorem Link.step (h : Link m n) (hx : x ∈ cell m.x) (hy : y ∈ cell n.x)
    {z} (hz : ‖z‖ < 1) :
    ‖m.d x z - n.d y z‖ ≤ ‖x - y‖ * te (-1) := by
  have ha : 0 ≤ ‖x - y‖ * te (-1) := by trop
  refine (pi_norm_le_iff_of_nonneg ha).mpr fun i => ?_
  rcases le_or_gt ‖len m.x i‖ (shortLen m.x) with hi | hi
  · let v := m.d x z - n.d y z
    rw [← m.spot.S_Sinv (m.d x z - n.d y z), S_apply]
    trop [hi, h.step_box hx hy hz, norm_le_pi_norm (Sinv m.x v) i,
      m.spot.short_pos, m.spot.norm_Sinv_le, (Sinv m.x).le_opNorm (x - y)]
  · have hi' : shortLen n.x < ‖len n.x i‖ := by rwa [h.peer.short, h.peer.len_eq]
    rwa [Pi.sub_apply, n.long hi' hz hy, m.long hi hz hx, h.speed, sub_self, norm_zero]

theorem Link.gap (h : Link m n) (hx : x ∈ cell m.x) (hy : y ∈ cell n.x)
    {z} (hz : ‖z‖ < 1) :
    ‖(M.Φ (m.T z x) - M.Φ (n.T z y)) - (M.Φ x - M.Φ y)‖ ≤ ‖M.Φ x - M.Φ y‖ := by
  have hd := (m.line_disc hx hz).sub (n.line_disc hy hz)
  have bd t (ht : ‖t‖ < 1) :
      ‖M.Φ (m.line x z t) - M.Φ (n.line y z t)‖ ≤ M.r * ‖x - y‖ := by
    refine (M.chart.lip _ _ (m.unit_le (m.line_mem hx hz ht))
      (n.unit_le (n.line_mem hy hz ht))).trans ?_
    rw [line, line, add_sub_add_comm, ← smul_sub, ← smul_sub]
    trop [h.step hx hy hz, ht, M.rates.one_le]
  have ht : ‖(boost)⁻¹‖ < 1 := by trop
  have he := (hd.bdisc bd).norm_sub_le ht (by simp : ‖(0 : 𝓡)‖ < 1)
  have hb : boost ≠ 0 := norm_pos_iff.mp (by trop)
  simp only [line, d, inv_smul_smul₀ hb, add_sub_cancel, zero_smul, add_zero] at he
  trop [he, M.rates.pose, M.rates.one_le, M.chart.back x y (m.unit_le hx) (n.unit_le hy)]

omit [FarApart] in
theorem link_exists (hy : M.s.mark y) (hp : M.Peer m.x y) :
    ∃ n, Link m n ∧ y ∈ cell n.x := by
  by_cases h : y ∈ cell m.x
  · exact ⟨m, ⟨m.peer_to (mem_cell_self _), rfl, fun _ => rfl⟩, h⟩
  obtain ⟨n, rfl, hn⟩ := m.retarget hy hp
  exact ⟨n, ⟨hp, hn, fun hc => (h hc).elim⟩, mem_cell_self _⟩

/-! ## Localizing integrals to anisotropic atoms -/

variable {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

/-- Local change of variables on one atom in a box. Here it's enough
for the atom to be supported in a slightly smaller box. -/
theorem disc_atom (hf : ∀ z, ‖z‖ < 1 → Regular (f z))
    {r : ℝ} (hr : r < 1)
    (hs : ∀ z, ‖z‖ < 1 → ∀ y, f z y ≠ 0 → ‖coord n.x y‖ ≤ r)
    (hd : ∀ y ∈ cell n.x, Disc fun z => f z (n.T z y)) :
    Disc (fun z => spaceIntegral (f z)) := by
  obtain ⟨R, hR, hR'⟩ := exists_between (max_lt hr (show te (-1) < 1 by trop))
  obtain ⟨K, hK, hk, hk'⟩ := exists_kSet_between_balls (0 : AsymptoticVector3) hR
  let U := coord n.x ⁻¹' Metric.ball 0 R
  have hu : OpenRep U := (OpenRep.ball ..).preimage (regular_coord _).ni
  have sub : U ⊆ cell n.x := fun _ hy => lt_trans (mem_ball_zero_iff.mp hy) hR'
  suffices h : NearlyInternal.KernelChart U n.T f by
    simpa using h.disc_test (fun _ _ => NearlyInternalOn.const 1) (fun _ _ _ => Disc.const _)
  refine ⟨fun z hz => ?_, fun z hz => ?_, hf, fun _ hy => hd _ (sub hy), ?_⟩
  · refine ⟨hu, n.regOn hz hR' (fun _ hy => (mem_ball_zero_iff.mp hy).le), ?_,
      fun _ hy => (n.positive hz (sub hy)).ne'⟩
    exact LeftInvOn.injOn (f₁' := n.T (-z)) fun _ hy => n.inverse hz (sub hy)
  · refine ⟨_, hK.image ((regular_pos n.x).ni.mono (subset_univ _)), ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [show U = _ from rfl, mem_preimage, n.spot.coord_pos]
      exact hk' hv
    intro y hy
    have h := hs z hz y hy
    have hz' : ‖-z‖ < 1 := by rwa [norm_neg]
    refine ⟨_, ?_, by simpa using n.inverse hz' (h.trans_lt hr)⟩
    refine ⟨_, hk (mem_closedBall_zero_iff.mpr ?_), n.spot.pos_coord _⟩
    rw [← sub_add_cancel (coord n.x _) (coord n.x y), coord_sub]
    exact um_add (le_max_of_le_right (n.small_step hz' (h.trans_lt hr))) (le_max_of_le_left h)
  · exact fun _ hy => (n.disc_jac (sub hy)).det.congr fun z hz =>
      (abs_of_pos (n.positive hz (sub hy))).symm

/-- For a family supported on peer boxes: to show disc dependence of
the integral, suffice to show it after moving any point by a linked
motion. We localize at a scale given by the common box lengths. No
internality needed for the *choice* of motions. -/
theorem via_links
    (hf : ∀ z, ‖z‖ < 1 → Regular (f z))
    (hc : ∀ z, ‖z‖ < 1 → Spaceable (f z))
    (hs : ∀ z, ‖z‖ < 1 → ∀ y, f z y ≠ 0 → M.s.mark y ∧ M.Peer m.x y)
    (hd : ∀ n : Move M, Link m n → ∀ y ∈ cell n.x, Disc fun z => f z (n.T z y)) :
    Disc (fun z => spaceIntegral (f z)) := by
  let r := te (-1)
  have hr : 0 < r := Real.exp_pos _
  obtain ⟨c, mask⟩ := exists_ballMask (0 : AsymptoticVector3) hr
  let χ y := c (Sinv m.x y)
  have regχ : Regular χ := mask.reg.after (RegularOn.id.clm _)
  have suppχ y (hy : χ y ≠ 0) : ‖Sinv m.x y‖ ≤ r :=
    mask.size hy
  have spχ : Spaceable χ := by
    refine ⟨regχ.ni, ‖S m.x‖ * r, fun y hy => not_ne_iff.mp fun h => hy.not_ge ?_⟩
    rw [← m.spot.S_Sinv y]
    exact ((S m.x).le_opNorm _).trans (by gcongr; exact suppχ y h)
  have hn : 0 < spaceIntegral χ :=
    spaceIntegral_pos spχ (fun _ => mask.nonneg _) ⟨0, by simp [χ, mask.one (y := 0) (by simpa)]⟩
  -- Recover integral as average of atoms over centers a.
  have avg z hz := spaceIntegral_smul_both (hc z hz) spχ
  refine ((Disc.const (spaceIntegral χ)⁻¹).smul (Disc.spaceIntegral ?_
    (fun z hz => (avg z hz).1))).congr (fun z hz => by rw [(avg z hz).2, inv_smul_smul₀ hn.ne'])
  intro a
  by_cases h : ∀ z, ‖z‖ < 1 → ∀ y, χ (-y + a) • f z y = 0
  · exact (Disc.const 0).congr fun z hz => by rw [funext (h z hz), spaceIntegral_zero]

  -- If this atom contributes, we know at least one peer in it.
  push Not at h
  obtain ⟨z, hz, y, hy⟩ := h
  obtain ⟨hm, hp⟩ := hs z hz y (right_ne_zero_of_smul hy)
  obtain ⟨n, g, hyn⟩ := link_exists hm hp
  refine disc_atom (n := n) (fun z hz =>
    (regχ.after (by fun_prop)).smul (hf z hz))
    (max_lt (show ‖coord n.x y‖ < 1 from hyn) (show r < 1 by trop)) ?_ ?_
  · -- Everything contributing is close to y by the choice of atom scale.
    intro _ _ v hv
    rw [← sub_add_cancel (coord n.x v) (coord n.x y), coord_sub]
    refine um_add (le_max_of_le_right ?_) (le_max_left ..)
    rw [g.peer.Sinv_eq, show v - y = (-y + a) - (-v + a) by abel, map_sub]
    exact um_sub (suppχ _ (left_ne_zero_of_smul hy)) (suppχ _ (left_ne_zero_of_smul hv))
  · -- Motion keeps atom weights analytic, by displacement bound.
    intro v hv
    have d : Disc fun z => c (Sinv m.x (-n.T z v + a)) := by
      refine (((n.disc hv).neg.add (.const a)).map (Sinv m.x)).compose_cjet hr ?_
        (mask.reg.mono (subset_univ _)) (fun _ _ => mask.jetNorm _)
      intro z hz
      rw [n.T_zero, ← map_sub, ← g.peer.Sinv_eq, add_sub_add_right_eq_sub, neg_sub_neg]
      rw [← neg_sub, map_neg, norm_neg]
      exact n.small_step hz hv
    exact d.smul (hd n g v hv)

/-! ## Motion through a near annulus -/

/-- A near radius parameter on a disc of motions. -/
structure Radius (m : Move M) (h : 𝓡 → 𝓡) : Prop where
  disc : Disc h
  pos : ∀ z, ‖z‖ < 1 → 0 < h z
  bound : ∀ z, ‖z‖ < 1 → ‖h z‖ ≤ ‖h 0‖
  near : ‖h 0‖ < longLen m.x

omit [FarApart] in
theorem Radius.mul {k} (h : Radius m k) {t} (ht : t ∈ Ioc 0 1) :
    Radius m (fun z => t * k z) where
  disc := (Disc.const _).mul h.disc
  pos _ hz := mul_pos ht.1 (h.pos _ hz)
  bound z hz := by trop [h.bound z hz]
  near := by trop [h.near, norm_mono ht.1.le ht.2]

/-- Disc dependence for shells whose source annulus is near. -/
theorem disc_shell (hx : x ∈ cell m.x) {k} (hk : Radius m k)
    (vs : List AsymptoticVector3) (i) :
    Disc (fun z => NearlyInternal.cShell vs (fun y => M.w y i) (M.Φ (m.T z x)) (k z)) := by
  let g z y := cds univ vs (NearlyInternal.cAnn (k z)) (M.Φ (m.T z x) - y)
  have rg z (hz : ‖z‖ < 1) : Regular (g z) :=
    ((NearlyInternal.regular_cAnn (hk.pos z hz)).cds uniqueDiffOn_univ vs).after
      ((RegularOn.const _).sub RegularOn.id)
  refine ((via_links (m := m)
    (fun z hz => M.regular_density (rg z hz))
    (fun z hz => M.spaceable_density (rg z hz)) ?_ ?_).apply i).congr
    (fun z hz => (M.test_eq (rg z hz).ni i).symm)

  · intro z hz y he
    have hy : M.s.mark y := by
      by_contra h
      exact he (by simp [density, M.splits.supp h])
    have hk' : ‖M.Φ (m.T z x) - M.Φ y‖ = ‖k z‖ :=
      not_ne_iff.mp fun h =>
        he (by simp only [density, g, NearlyInternal.cds_cAnn_zero vs (hk.pos z hz) h, zero_smul])
    have ht := m.T_mem hz hx
    refine ⟨hy, (m.peer_to ht).trans (M.pack (m.marked ht) hy ?_).1⟩
    rw [hk', (m.peer_to ht).long]
    exact (hk.bound z hz).trans_lt hk.near
  · intro n h y hy
    have d := (m.read (M.co_Φ m.mark) hx).sub (n.read (M.co_Φ n.mark) hy)
    refine (NearlyInternal.disc_cds_cAnn vs hk.disc hk.pos hk.bound d ?_).smul
      ((n.read (M.co_J n.mark) hy).mulVec (n.read (M.splits.co n.mark) hy))
    intro z hz
    rw [m.T_zero, n.T_zero]
    exact le_max_of_le_right (h.gap hx hy hz)

variable [NearlyInternal.ColKernelTheory]

theorem disc_hi (hx : x ∈ cell m.x) {k} (hk : Radius m k) (vs : List AsymptoticVector3) (i) :
    Disc (fun z => cds univ vs (fun y => NearlyInternal.vHi (k z) M.w y i) (M.Φ (m.T z x))) :=
  NearlyInternal.disc_cds_cHi_via_shell hk.pos (fun _ _ => M.source.reg.apply i)
    (fun _ _ => M.source.compact.apply i) (fun _ ht => disc_shell hx (hk.mul ht) vs i)

theorem disc_vel (hx : x ∈ cell m.x) {k} (hk : Radius m k) :
    Disc (fun z => M.nearVel (k z) (M.Φ (m.T z x))) := by
  refine Disc.pi fun i =>
    ((disc_hi hx hk [asymptoticUnitVec (i + 1)] (i + 2)).sub
      (disc_hi hx hk [asymptoticUnitVec (i + 2)] (i + 1))).congr ?_
  intro z hz
  have hp := hk.pos z hz
  have r := ((NearlyInternal.regular_vHi hp M.source.reg M.source.compact).atPoint
    (x := M.Φ (m.T z x))).cdr
  rw [← M.curl_hi hp, ccurl_apply, r.cds_apply, r.cds_apply]
  rfl

end Move

theorem co_cut (M : World) (hx : M.s.mark x) :
    M.s.Co x (cut M.s) ‖cut M.s x‖ := by
  refine M.rates.via_clip M.good hx (cut_regular M.good) (fun y hy hm => ?_)
  rw [← M.cut_peer hx hm (M.peer_cell hx hy)]
  refine (jet_cut M.good (M.good.norm_le hm)).mono_set (box_mono ?_)
  rw [M.clip hm, ← M.good.reach hm]
  trop [M.rates.fromPose, M.rates.one_le, (M.good.box hm).long_pos]

theorem cut_radius {m : Move M} (hx : x ∈ cell m.x) :
    m.Radius (fun z => cut M.s (m.T z x)) := by
  have e z (hz : ‖z‖ < 1) :=
    M.cut_peer m.mark (m.marked (m.T_mem hz hx)) (m.peer_to (m.T_mem hz hx))
  refine ⟨m.read (M.co_cut m.mark) hx, fun _ _ => cut_pos M.good _,
    fun z hz => by rw [e z hz, e 0 (by simp)], ?_⟩
  rw [e 0 (by simp)]
  exact M.cut_lt m.mark

variable (M)

/-- Velocity after removing the far part, as a function of label,
components still in physical coordinates. -/
def G (x) := NearlyInternal.cBs M.w (M.Φ x) - M.tail x

omit [FarApart] in
theorem G_eq (x) : M.G x = M.nearVel (cut M.s x) (M.Φ x) := rfl

variable [NearlyInternal.ColKernelTheory]

omit [FarApart] in
theorem regular_G : Regular M.G :=
  (M.regular_BS.after M.chart.reg).sub M.tail_regular

theorem co_near (hx : M.s.mark x) :
    M.s.Co x M.G (‖L x‖ * shortLen x * M.cost x) := by
  refine co hx M.regular_G ?_ ?_
  · intro y hy
    have hp := M.peer_cell hx hy
    have he : M.cost y = M.cost x := by classical exact if_congr hp.cap rfl rfl
    rw [M.G_eq, ← hp.short, ← hp.l, ← he]
    exact M.near_high (M.good.mark_cell hx hy)
  · rintro m rfl y hy
    simp only [M.G_eq]
    exact Move.disc_vel hy (cut_radius hy)

theorem co_potential (hx : M.s.mark x) (hc : ¬ M.s.cap x)
    {h} (hh : 0 < h) (hr : ‖h‖ < shortLen x) :
    M.s.Co x (fun y => NearlyInternal.vHi h M.w (M.Φ y)) (‖L x‖ * shortLen x ^ 2 * de (-1.8)) := by
  refine co hx ((NearlyInternal.regular_vHi hh M.source.reg M.source.compact).after M.chart.reg) ?_ ?_
  · intro y hy
    have hp := M.peer_cell hx hy
    rw [← hp.short, ← hp.l]
    exact M.potential (M.good.mark_cell hx hy) (mt hp.cap.mp hc) hh (by rwa [hp.short])
  · rintro m rfl y hy
    have hk : m.Radius (fun _ => h) :=
      ⟨.const _, fun _ _ => hh, fun _ _ => le_rfl, hr.trans_le (shortLen_le _)⟩
    exact Disc.pi fun i => Move.disc_hi hy hk [] i

end World
end HarmonicTransfer.Tip.Step.VelocityAux

end

end OAI.MathematicalPhysics.NavierStokes
