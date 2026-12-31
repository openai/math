module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationPlot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box.BlocksStageMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cut

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.LoopRoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.Spherical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSPathCourseBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRoundProof

/-!
# Obtaining the stationary loop

* The aperture and stability tools
* The spherical reference stages (satisfying aperture)
* Recording all the properties in the final cabinet

Together with playback in `Room` and the shaping argument this supplies
the stationary loops needed for the host.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone

set_option autoImplicit false
noncomputable section

section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-!
# Aperture and paired chamber transfer

The width and roundness tests hold on the axes, by the diagonal metric in
axes-normalized coordinates. As the common coordinate speed is exponentially
small we demand a correspondingly small velocity aperture; the actual tube
radius can be smaller still. Near-axis sectors use the exact spherical
meridians: the incidence aiming chart and the past label chart have no
angular error for launches from center, hence fulfill the angular tests
on small tubes by continuity. The rules here are constant; spread follows
immediately.

All of this is first checked at the reference (spherical) stages. At fixed
radius and period it all transfers via course and sector machinery.
-/

section

open Bichar Geometry Geometry.Sheet PRS Ultra
open Cyl hiding face

namespace Room
open SmoothBranching.Extensions

local notation "R" => Sector.R

/-! ## Restriction to the inner shell -/

lemma annulus : R ∈ Icc 0.112 0.14 := by norm_num [Sector.R]

lemma sub : shell 0 R ⊆ shell 0 Flight.radius :=
  fun _ h => ⟨h.1, h.2.trans (by norm_num [Sector.R, Flight.radius])⟩

variable {r : ℝ} {g : Fabric}

lemma face_diff (hb : Course.Basic 0 1 g) (b) : ContDiffOn ℝ 5 (face b g) X :=
  fun _ hx => (contDiffAt_face (by decide) hx
    (hb.cd.contDiffAt (turn_mem.mpr hx))).contDiffWithinAt

lemma arena (hb : Course.Basic 0 1 g) (b) :
    (Flight.sheet g b).Arena (gi (face b g)) (Cyl.shift (1 : ℕ)) R (hb.pace b) :=
  let h := hb.ha b
  ⟨{ h.setting with
      inside := fun s x => ⟨(h.setting.inside s x).1,
        (hb.small b s x).trans ((show (0.11 : ℝ) < 0.112 by norm_num).trans_le annulus.1)⟩
      setup := (hb.base b).setup_i ((face_diff hb b).of_le (by decide)) annulus
      cd := fun _ hx => h.setting.cd _ (sub hx) },
    h.gentle, fun s e he => h.only s e (fun t => (he t).mono sub)⟩

lemma rail (h : Course.Bare 0 1 g) (b) :
    (Flight.sheet g b).Rail (gi (face b g)) R 0 := fun s =>
  let v := (h.track b).rail s
  { v with
    lens := fun p hp t hn ht => v.lens p hp t hn (ht.mono sub)
    no_self := fun p hp t hn ht => v.no_self p hp t hn (ht.mono sub)
    crossing := fun p hp t ht => v.crossing p hp t (ht.mono sub) }

/-! ## Monotonicity -/

lemma choosePoint (hr : 0 < r) (y : V 3) :
    ∃ x : V 3, rad x ∈ Ioo 0 (r - 0) ∧ x ≠ y := by
  let x := (r / 2) • angle (0 : V 3)
  have hx : rad x ∈ Ioo 0 (r - 0) := by
    rw [rad_smul, rad_angle, mul_one, abs_of_pos (half_pos hr), sub_zero]
    exact ⟨half_pos hr, half_lt_self hr⟩
  by_cases h : x = y
  · exact ⟨-x, (rad_neg x).symm ▸ hx, fun e =>
      rad_pos_iff.mp hx.1 (neg_eq_self.mp (e.trans h.symm))⟩
  exact ⟨x, hx, h⟩

lemma singleton {x x' : V 3} (hx : rad (x' - x) ≤ 0) : x' = x :=
  sub_eq_zero.mp (rad_eq_zero.mp (hx.antisymm (rad_nonneg _)))

lemma spread (hr : 0 < r) (h : Sheet) (f : Met) :
    Sector.Spread r (fun _ _ => 1) h f 0 where
  finite _ _ y _ _ := by
    obtain ⟨x, hx, hn⟩ := choosePoint hr (sp y)
    refine ⟨x, fun x' hx' => ?_⟩
    rw [singleton hx']
    refine ⟨hx, fun s p hi => ⟨one_pos, abs_pos.mpr (sub_ne_zero.mpr fun he => ?_)⟩⟩
    exact hn (by simpa [he, ray_self] using hi.pos)
  infinite _ _ _ := by
    obtain ⟨x, hx, _⟩ := choosePoint hr 0
    exact ⟨x, fun _ hx' => ⟨singleton hx' ▸ hx, fun _ _ _ _ _ => one_pos⟩⟩

lemma aperture_mono {f : Fabric} {h : Sheet} (w : Aperture r f h) {r'}
    (hp : 0 < r') (hle : r' ≤ r) : Aperture r' f h :=
  ⟨fun z hz => w.1 z (le_trans hz hle),
    fun z hz => w.2.1 z ⟨hz.1, le_trans hz.2 hle⟩,
    fun x hx => w.2.2.rail x (hx.trans hle),
    fun z hz => w.2.2.outgoing z (hz.trans hle),
    fun s x hx => w.2.2.incoming s x (hx.trans hle),
    spread hp _ _⟩

/-! ## Transfer with both stages -/

section

open PRS.Flight

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI] [Sector.API]

lemma aperture_transfer (h : Room r g) {g' : Hy Fabric} (q : Calm 5 0 1 g' g) (b) :
    Ev (Aperture r (face b g') (sheet g' b)) := by
  obtain ⟨hw, hr, hi⟩ := h.sectors b
  have hb : Sector.Base r (fun _ _ => 1) ∅ :=
    ⟨h.pos, h.tiny.trans (by norm_num), continuous_const, fun _ _ _ _ _ _ => one_pos,
      isCompact_empty, fun _ hx => hx.elim⟩
  have he := q.matching.target
  have hd : Ev (Sector.Round r (face b g')) :=
    Sector.transfer_round_fixed hb.small one_pos
      (he.mono fun y => ⟨y.base b, y.echo.face b⟩) (q.basic.base b) hr
      (tendsCOn_met ((tendsCOn_face (by decide) q.tends b).of_le zero_le))
  have tw := q.matching.tw b
  have e : ArenaWindow R (sheet g' b) (gi (face b g')) Corr.unit 0 (sheet g b)
      (gi (face b g)) :=
    ⟨⟨⟨_, sub.trans (shell_eq_disk ▸ disk_subset), tw.toWindow⟩, tw.tracks⟩,
      _, _, arena q.basic b⟩
  have hu := Sector.transfer_I_fixed (h.tiny.le.trans (by norm_num)) hb
    (he.mono fun y => ⟨_, arena y b, rfl⟩) e hw hi
  filter_upwards [hu, hd] with _ hw hr
  exact ⟨hw.1, hr, hw.2⟩

variable [ChangeAPI] [LensAPI] [LabelAPI]

lemma transfer (h : Room r g) {g' : Hy Fabric} (q : Calm 5 0 1 g' g) :
    Ev (Room r g') := by
  filter_upwards [q.bare h.bare, eventually_all.mpr (aperture_transfer h q)]
    with _ hc hs using ⟨hc, h.pos, h.tiny, hs⟩

public theorem assembly : API where
  mono h _ hp hle :=
    ⟨h.bare, hp, hle.trans_lt h.tiny, fun b => aperture_mono (h.sectors b) hp hle⟩
  stable h := by
    obtain ⟨ε, he, hh⟩ := Course.robust_if h.bare.toBasic (fun q => transfer h q)
    exact ⟨ε, he, fun g' h1 h2 => hh g' h2 h1⟩
  cd h := face_diff h.bare.toBasic
  only h b := (arena h.bare.toBasic b).only

end

/-! ## Spherical stages -/

lemma near_angle {Z : Set (V 4)} {y : V 3} (f : V 3 → V 4 → V 3) (hn : y ≠ 0)
    (hc : ContinuousWithinAt (fun v => f v.1 v.2) (univ ×ˢ Z) (0, tx 0 y))
    (ht : Tendsto (fun v : V 3 × V 3 => (v.1, tx 0 v.2)) (𝓝 (0, y))
      (𝓝[univ ×ˢ Z] (0, tx 0 y)))
    (he : angle y = -f 0 (tx 0 y)) :
    ∀ᶠ v in 𝓝 ((0 : V 3), y), rad (angle v.2 + f v.1 (tx 0 v.2)) < 0.000001 := by
  have ha : Tendsto (fun v => angle v.2) (𝓝 ((0 : V 3), y)) (𝓝 (angle y)) :=
    (contDiffAt_angle (k := 1) hn).continuousAt.tendsto.comp continuousAt_snd
  exact ((continuous_rad.tendsto _).comp (ha.add (hc.tendsto.comp ht))).eventually (gt_mem_nhds
    (show rad (angle y + f 0 (tx 0 y)) < 0.000001 by rw [he]; norm_num))

open PRS.Flight
open scoped _root_.Matrix

variable {S : PRS.Box} (w : S.High 20) (b : Bool)

local notation "F" => face b S.g
local notation "M" => gi F

lemma velocity : 1e-50 < Box.speed := by
  have h : (7:ℝ)/8 ≤ Real.exp (-1/8) :=
    le_trans (by norm_num) (Real.add_one_le_exp _)
  have h' : (1:ℝ)/3 ≤ Real.exp (-1) :=
    calc
      _ ≤ ((7:ℝ)/8)^8 := by norm_num
      _ ≤ Real.exp (-1/8)^8 := pow_le_pow_left₀ (by norm_num) h _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ < ((1:ℝ)/3)^100 := by norm_num
    _ ≤ Real.exp (-1)^100 := pow_le_pow_left₀ (by norm_num) h' _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num [Box.speed]

include w

lemma steady (s) : Bichar.shift s M = M := (Eye.chamber w b).steady s

lemma center (u v : V 4) :
    bil (M (tx 0 0)) u v =
      S.C b ^ 2 * (-(u 0 * v 0) + Box.speed⁻¹ ^ 2 * (sp u ⬝ᵥ sp v)) :=
  Eye.center w b 0 u v

lemma diagonal :
    M (tx 0 0) = Matrix.diagonal (fun i => if i = 0 then -(S.C b ^ 2)
      else S.C b ^ 2 * Box.speed⁻¹ ^ 2) := by
  ext i j
  rw [← bil_single (M (tx 0 0)) i j, center w, Matrix.diagonal_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [← tx_single_zero, ← tx_single_succ, tx_zero, sp_tx] <;> simp
  · exact fun h => False.elim (Fin.succ_ne_zero _ h.symm)
  · split
    · next h => simp [h]
    · next h => simp [Pi.single_eq_of_ne (Ne.symm h)]

lemma central_round :
    IsRound (met F (ofI (tx 0 0))) (tx 1 0) (10⁻¹ ^ 10) := by
  have hf : frame .i (tx 0 0) = 1 := Matrix.ext_of_mulVec_single fun _ => by
    rw [inside_frame (inside_117 (by norm_num)), sp_tx, smul_zero, sub_zero, tx_sp,
      Matrix.one_mulVec]
  have he : M (tx 0 0) = met F (ofI (tx 0 0)) := by rw [gi, back, hf, pull_one]
  rw [← he, diagonal w]
  have hc := sq_pos_of_pos (w.C_pos b)
  exact isRound_diagonal hc
    (mul_pos hc (sq_pos_of_pos (inv_pos.mpr Box.speed_pos))) one_pos (by positivity)

lemma central_time (v : V 3) (hv : rad v ≤ 1e-50) :
    bil (M (tx 0 0)) (tx 1 v) (tx 1 v) < 0 := by
  rw [center w, tx_zero, sp_tx, ← rad_sq, one_mul]
  refine mul_neg_of_pos_of_neg (sq_pos_of_pos (w.C_pos b)) ?_
  rw [neg_add_neg_iff, inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos Box.speed_pos), mul_one]
  exact pow_lt_pow_left₀ (hv.trans_lt velocity) (rad_nonneg _) (by decide)

lemma near_round :
    ∀ᶠ x in 𝓝 (0 : V 3), ∀ t, IsRound (met F (ofI (tx t x))) (tx 1 0) (10⁻¹ ^ 10) := by
  have hc : ContinuousAt (fun x => met F (ofI (tx 0 x))) 0 :=
    (contDiffAt_met (Eye.face_cd w b _ (ofI_ne _))).continuousAt.comp
      (f := fun x => ofI (tx 0 x)) ((contDiff_place .i).continuous.continuousAt.comp
        (f := tx 0) (continuousAt_const.tx continuousAt_id))
  filter_upwards [(hc.prodMk_nhds tendsto_const_nhds).eventually (central_round w b).eventually]
    with x hx t
  change IsRound (met F (place .i (tx t x))) _ _
  rw [show tx t x = tx 0 x + tx t 0 by rw [← tx_add, zero_add, add_zero],
    place_shift, met, face_smul_coord b _ (Real.exp_pos _), funext (w.css (Real.exp_pos _))]
  exact hx (met_symm _ _)

lemma near_time :
    ∀ᶠ x in 𝓝 (0 : V 3), ∀ v ∈ {v | rad v ≤ 1e-50}, ∀ t,
      (Cone.ofSlice (M (tx t x))).time (tx 1 v) := by
  refine (isCompact_rad_le _).eventually_forall_of_forall_eventually fun v hv => ?_
  have hc : ContinuousAt (fun p => M (tx 0 p.1)) (0, v) :=
    (Eye.g_cd w b).continuous.continuousAt.comp (continuousAt_const.tx continuousAt_fst)
  have hd : ContinuousAt (fun p => tx 1 p.2) ((0 : V 3), v) := continuousAt_const.tx continuousAt_snd
  filter_upwards [(hc.bil hd hd).eventually (gt_mem_nhds (central_time w b v hv))] with p hp t
  have he := congrFun (steady w b t) (tx 0 p.1)
  rw [Bichar.shift, ← tx_add, zero_add, add_zero] at he
  rw [he]
  exact ⟨hp, by simp⟩

/-! ## Meridian readings and aiming -/

lemma meridian {y p : V 3} (hy : rad y = 0.1) {s}
    (hi : Incidence M R 1 (tx s 0) p (tx 0 y)) : angle y = -p := by
  have hz := hi.pos
  have ht := hi.through.mono (sub.trans Eye.widen)
  rw [tx_zero, sp_tx, tx_zero] at ht hz
  rw [sp_tx] at hz
  have hs := Eye.future w ht (hz.symm ▸ hy)
  obtain ⟨hn, hd, _⟩ := Eye.meridian w ht hs.ne'
  change (ray (Eye.G S.g b) _ _ _).1 = y at hz
  rw [← hz, angle_eq_dir hn, hd, Eye.side, ite_eq_left hs, one_smul]
  simp [dir, hi.unit]

local notation "H" => sheet S.g b
variable [BasinAPI] [RayAPI] [CSSAPI]

lemma horizon : H = Eye.round := canonical_sheet (Eye.arena w b)

omit w [BasinAPI] [RayAPI] [CSSAPI] in
lemma recv (y) (hy : rad y < R) : tx 0 y ∈ (H).recvRegion R 1 :=
  ⟨⟨rad_nonneg _, by simpa using hy.le⟩, fun he => False.elim ((by norm_num : (1:ℝ) ≠ -1) he)⟩

variable (hb : Course.Bare 0 1 S.g)
include hb

lemma incoming [LabelAPI] :
    ∀ᶠ x in 𝓝 0, ∀ p ∈ {p | rad p = 1}, ∀ t,
      rad ((H).label M t (x, p) - p) < 0.000001 := by
  refine (isCompact_rad_eq _).eventually_forall_of_forall_eventually fun p hp => ?_
  change rad p = 1 at hp
  have hn : p ≠ 0 := rad_pos_iff.mp (hp.symm ▸ one_pos)
  have ha := arena hb.toBasic b
  have hc := (ha.labeling.label_cd (ha.approaches 0 (e := (0, p))
    (by norm_num [Sector.R]) hn)).continuousAt
  have hd : ContinuousAt (fun e => rad ((H).label M 0 e - e.2)) (0, p) :=
    continuous_rad.continuousAt.comp (f := fun e => (H).label M 0 e - e.2)
      ((hc.comp (f := fun e => (0, e)) (continuousAt_const.prodMk continuousAt_id)).sub continuousAt_snd)
  have he : rad ((H).label M 0 (0, p) - p) < 0.000001 := by
    rw [horizon w, show M = Eye.G S.g b from rfl, Eye.label_center w hn]
    norm_num [dir, hp]
  filter_upwards [hd.eventually (gt_mem_nhds he)] with e hx t
  have h := (H).label_shift M t 0 e
  have eq : (H).shift t = H := by rw [horizon w]; rfl
  rw [zero_add, eq, steady w] at h
  rw [Prod.eta, ← h]
  exact hx

variable [ArenaAPI]

omit [BasinAPI] [RayAPI] [CSSAPI] in
lemma aiming :
    ∀ᶠ x in 𝓝 0, ∀ y ∈ {y | rad y = 0.1},
      rad (angle y + aim M R 1 x (tx 0 y)) < 0.000001 := by
  have ha := arena hb.toBasic b
  have hr := rail hb b
  refine (isCompact_rad_eq _).eventually_forall_of_forall_eventually fun y hy => ?_
  change rad y = 0.1 at hy
  have hl : rad y < R := by rw [hy]; norm_num [Sector.R]
  have hn : y ≠ 0 := rad_pos_iff.mp (by rw [hy]; norm_num)
  have hv := recv (S := S) b y hl
  have he := meridian w b hy (ha.incidence (.inl rfl) hr hv)
  have hc := (ha.emit_cd 0 (fun z hz => (ha.setting.cd z hz).of_le (by decide))
    (.inl rfl) hr hv (by simpa)).continuousWithinAt.snd
  have ht : Tendsto (fun v : V 3 × V 3 => (v.1, tx 0 v.2)) (𝓝 (0, y))
      (𝓝[univ ×ˢ (H).recvRegion R 1] (0, tx 0 y)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨continuousAt_fst.prodMk (continuousAt_const.tx continuousAt_snd), ?_⟩
    have hr : ContinuousAt (fun v : V 3 × V 3 => rad v.2) (0, y) :=
      (continuous_rad.comp continuous_snd).continuousAt
    filter_upwards [hr.eventually (gt_mem_nhds hl)] with v hv using ⟨trivial, recv b _ hv⟩
  exact near_angle (aim M R 1) hn hc ht he

omit w [BasinAPI] [RayAPI] [CSSAPI] in
lemma near_rail : ∀ᶠ x in 𝓝 0, (H).Rail M R x :=
  (arena hb.toBasic b).rail_open.mem_nhds (rail hb b)

lemma outgoing : ∀ᶠ x in 𝓝 0, ∀ s p y, Incidence M R 1 (tx s x) p y →
    (H).gap y = 0 → rad (angle (sp y) + p) < 0.000001 := by
  filter_upwards [aiming w b hb, near_rail b hb] with x hx hr s p y hi hg
  have hi' : Incidence M R 1 (tx (s - y 0) x) p (tx 0 (sp y)) := by
    rw [← steady w b (y 0), incidence_shift, ← tx_add, ← tx_add]
    simpa
  have hy : rad (sp y) = 0.1 := by
    rw [horizon w, ← tx_sp y, Eye.gap] at hg
    exact sub_eq_zero.mp hg
  have hz : (H).gap (tx 0 (sp y)) = 0 := by rw [horizon w, Eye.gap, hy, sub_self]
  have he := (arena hb.toBasic b).aim_eq (.inl rfl) (by simpa) hi'
    (fun h => (hr (s - y 0)).gap.ne (h ▸ hz))
  rw [← he, sp_tx]
  exact hx _ hy

variable [LabelAPI]

lemma small :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Aperture r F H := by
  obtain ⟨ε, he, h⟩ := Metric.eventually_nhds_iff.mp
    ((near_time w b).and <| (near_round w b).and <| (near_rail b hb).and <|
      (outgoing w b hb).and (incoming w b hb))
  filter_upwards [Ioo_mem_nhdsGT he] with r hr
  have key (x) (hx : rad x ≤ r) := h (y := x)
    (by rw [dist_zero_right]; exact (norm_le_rad x).trans_lt (hx.trans_lt hr.2))
  refine ⟨fun z hz v hv => ?_, fun z hz => ?_,
    fun x hx => (key x hx).2.2.1,
    fun z hz => ?_, fun s x hx p hp => (key x hx).2.2.2.2 p hp s, spread hr.1 _ _⟩
  · simpa using (key _ hz).1 v hv (z 0)
  · simpa [ofI_toI hz.1] using (key _ hz.2).2.1 (toI z 0)
  · simpa using (key _ hz).2.2.2.1 (z 0)

public theorem high : ∃ r, Room r S.g := by
  obtain ⟨r, hs, hr⟩ := ((eventually_all.mpr fun b => small w b hb).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0 : ℝ) < 1e-60 by norm_num)))).exists
  exact ⟨r, hb, hr.1, hr.2, hs⟩

end Room

end

/-!
# Hall supply from a late staircase

Use the paired staircase: readiness gives both regular admissibility
and (via joint steering) rank. Translate the signed responses to
tangents using the wave-solution witness and stress correspondence.
Late rates are small and their ordering alternates.

For each required regularity separately, move far enough into the
staircase and read a whole tail.
-/

section

namespace Bed

open Render Sphere Sphere.Steer
open PRS.Steer.Tune
open PRS.Steer (Stencil pedestal)
open Readings

open Geometry Geometry.Sheet Cyl Bichar PRS

variable {n : ℕ}

/-! ## From response to tangent -/

def line (f : ℝ → Box) : Bed where
  y s := (f s).seed
  β b s := (f s).p.κ b

lemma emits [Wrap.FlashAPI] [Motor.API]
    {f : ℝ → Box} {p : ℝ} (w : (f p).High 20)
    (hg : Damping.Gentle 20 (f p).g)
    (hn : 8 ≤ n) {b A} (h : Response n (f p) b A) :
    ∃ e, (line f).Emits n p (fun _ : ℝ => (e, b)) 0 A := by
  obtain ⟨hb, T, m, ht, hm, hr⟩ := h
  obtain ⟨e, ⟨r, mem⟩, css, hs, he⟩ := Wrap.FlashAPI.probe hn w hg hb ht hm
  have reg : SeedAt 1 n (fun _ : ℝ => e) 0 :=
    ⟨.const mem.1.1 css.fst, .const mem.2.2.1 css.snd⟩
  have phase : PhaseAt 2 8 (fun _ : ℝ => pedestal ^ 2 * b) 0 :=
    .const (hb.phase_pedestal_sq_mul.of_le (by decide)) hb.css_pedestal_sq_mul
  refine ⟨e, ⟨⟨reg, hb, ?_⟩, ?_⟩, hr e.1 ?_ he⟩
  · exact fun x v hx => ((hb.cd hx).of_le (Stage.nat_le_top n)).comp
      (f := Prod.snd) ((0 : ℝ), x, v) contDiffAt_snd
  · intro x hx
    have u := Motor.API.line (w.seedAt.of_le (by decide)) (reg.of_le hn) phase
      (hg.of_le (by decide)) hx.1
    rw [hs, show (f p).seed.1 = (f p).g from rfl, sub_self] at u
    exact u
  · exact fun x hx => (reg.fst.of_le (by omega : 3 ≤ n)).isCd.contDiffAt hx

/-! ## Rate menu -/

lemma pitch_tail {B : Pair → Box} {test} {G} (hb : Box.Maker B)
    (h : Pair.Stair test G) (T : ℝ) :
    Pitch (line (fun p => B (G (T+p^2)))).β := by
  simp only [line, hb.pair]
  have e : Continuous (fun p => T+p^2) := continuous_const.add (continuous_id'.pow 2)
  have rt {t} (ht : T ≤ t) : T + √(t-T) ^ 2 = t := by
    rw [Real.sq_sqrt (sub_nonneg.mpr ht), add_sub_cancel]
  refine ⟨fun b => ?_, fun b p => (h.valid _).κ_pos _, ?_, fun b => ?_⟩
  · have c : Continuous (fun t => (G t).κ b) :=
      continuous_iff_continuousAt.mpr fun t => ((h.smooth t).κ b).continuousAt
    exact c.comp e
  · intro ε he
    obtain ⟨t, ht, lt⟩ := ((eventually_ge_atTop T).and (eventually_all.mpr
      fun b => (h.slow b).eventually (eventually_gt_atTop ε⁻¹))).exists
    refine ⟨√(t-T), fun b => ?_⟩
    rw [rt ht]
    exact (inv_lt_inv₀ he ((h.valid t).κ_pos b)).mp (lt b)
  · obtain ⟨t, ht, lt⟩ := h.alternate (!b) T
    rw [Bool.not_not] at lt
    refine ⟨√(t-T), ?_⟩
    rw [rt ht]
    exact (inv_lt_inv₀ ((h.valid t).κ_pos _) ((h.valid t).κ_pos _)).mp lt

/-! ## Hall from a ready line -/

variable [BasinAPI] [RayAPI] [CSSAPI] [ArenaAPI] [LabelAPI]
    [Wrap.FlashAPI] [Motor.API] [PRS.Steer.Tune.API] [PRS.Steer.API]

lemma hall_line {f : ℝ → Box} {N test} (hn : 100 ≤ n) (hN : n + 200 ≤ N)
    (hp : Pitch (line f).β) (hs : Spec.Sound test)
    (r : ∀ p, Wrap.Ready test N 0 (f p))
    (u : ∀ p, Wrap.Node (n+150) 0 (f p).seed)
    (a : ∀ p, SeedAt 1 n (line f).y p) : (line f).Hall n := by
  have w (p) : (f p).High 20 := (r p).high.of_le (by omega) (by decide)
  have ge (p) : Damping.Gentle 20 (f p).g := (u p).gas.gentle.of_le (by omega)
  have k (p) := PRS.Steer.Tune.API.steer hn hs ((r p).high.of_le hN (by omega))
    (u p).gas.gentle (r p).spread (r p).late
  exact {
    baseAt := a
    reg p := (u p).gas.reg.plot
    gentle p := (u p).gas.gentle.of_le (by omega)
    crown p := Eye.crown (w p)
    tangent p g b _ hx := Eye.tangent _ _ _ hx
    dark p := by
      rw [mul_comm]
      exact PRS.Steer.API.dark (f p) ((r p).high.of_le (by omega) (by decide))
    designable p m := by
      obtain ⟨b, resp⟩ := (k p).full m
      obtain ⟨e, ht⟩ := emits (w p) (ge p) (by omega) resp
      exact ⟨_, ht⟩
    flat p := by
      obtain ⟨v, resp⟩ := (k p).one
      obtain ⟨e, ht⟩ := emits (w p) (ge p) (by omega) resp
      exact ⟨v, _, ht, rfl⟩
    pitch := hp
    css p b := (Eye.wheel (w p) b).css
    still p b := funext (Eye.wheel (w p) b).wind
    grav p b x _ := (Eye.wheel (w p) b).grav x
    room p := Room.high (w p) (u p).bare
    lit p := (u p).lit
    station p := (u p).gas.reg }

public theorem hallAPI [Spec.Spectral] [Boxes] [Wrap.API] : HallAPI where
  hall := by
    obtain ⟨test, sound, -, G, h⟩ := Spec.Spectral.stair
    obtain ⟨B, hb⟩ := Boxes.exists_maker
    filter_upwards [eventually_ge_atTop 100] with n hn
    obtain ⟨N, hN, hp⟩ := ((eventually_ge_atTop (n+200)).and (Wrap.API.play (n+150))).exists
    obtain ⟨_, play⟩ := hp test sound
    obtain ⟨T, ht⟩ := eventually_atTop.mp (Wrap.ready h hb N 0 (by omega))
    let t (p : ℝ) := T+p^2
    let f := B ∘ G
    have r (p) : Wrap.Ready test N 0 (f (t p)) := ht _ (le_add_of_nonneg_right (sq_nonneg _))
    refine ⟨line (f ∘ t), hall_line hn hN (pitch_tail hb h T) sound r
      (fun p => (play.station 0 _ (r p)).1) (fun p => ?_)⟩
    have reg := (hb.smooth h.valid h.smooth (t p)).seedAt
      (.of_forall fun x => (hb.valid (h.valid x)).toScene) (r p).high
    exact (reg.of_le (by omega : n ≤ N)).comp (m := t) (contDiffAt_const.add (contDiffAt_id.pow 2))

end Bed

end

/-!
# Recording the solution

Recover all cabinet properties after shaping.

* On exact seed solutions, station admissibility persists by
  retraction. Use openness also for the remaining optical,
  chronological and quantitative tests.
* Persistence of horizons gives the needed continuity and identifies
  the two canonicalizations (persistent and arena).
-/

section

namespace Bed

open Geometry Geometry.Sheet Cyl Bichar PRS
open Render Sphere Sphere.Steer
open Cabinet

/-! ## Gas and room -/

abbrev level (k : ℕ) := max (coreLevel + loss 1) (max 5 k)

variable {L : Bed} {n k : ℕ} {c : Cabinet} {p : ℝ} {v : Console}

lemma stress_zero {y} (h : ExactSeed 2 y) : stressOp y = 0 :=
  Cap.eq_zero_two h (by simp [stressOp, Render.grav])

open Damping.TransferAPI in
lemma persist_gentle [Damping.TransferAPI] {g} (he : Echo 1 g) (hc : IsCd 2 g)
    (h : Damping.Gentle k g) :
    ∀ᶠ f in (cdGauge 2).around g, Damping.Gentle k f :=
  (cdGauge_valid _).around_uf_iff.mpr fun _ ht =>
    ev_gentle (of_cdGauge stableGentle h one_pos he hc
      ((cdGauge_valid _).evValid.little_one.mp ht))

structure Floor (c : Cabinet) (k : ℕ) (r : ℝ) (u : Console) : Prop where
  cont : (seedC (gasMode 2) k).Tendsto c.seed (𝓝 u) (c.seed u)
  gas : Vacuum.MacroSeed k (c.seed u)
  lit : Vacuum.Lit (c.g u)
  room : Room r (c.g u)

lemma ground [Cone.Station.API] [Damping.TransferAPI] [Room.API] [Vacuum.LitAPI]
    (h : L.Hall n) (hn : gasBudget (level k) ≤ n)
    (he : c.seed v = L.y p) (hs : SeedAt 1 (level k) c.seed v)
    (hx : ∀ᶠ u in 𝓝 v, ExactSeed 2 (c.seed u)) :
    ∃ r > 0, ∀ᶠ u in 𝓝 v, Floor c k r u := by
  have b : Cone.GasGood 1 (c.seed v) := he ▸ h.station p
  have gent : Damping.Gentle (gasBudget (level k)) (c.seed v).1 := he ▸ (h.gentle p).of_le hn
  obtain ⟨ε, ep, C, -, P, hP⟩ := Cone.Station.API.gas (le_max_left ..) b gent hs.seed_mem
  have l₂ : 2 ≤ level k := by unfold level; omega
  have l₅ : 5 ≤ level k := by unfold level; omega
  have lk : k ≤ level k := by unfold level; omega
  have u₂ := hs.fst.of_le l₂
  have cd : IsCd 2 (c.seed v).1 := u₂.isCd
  have pe := persist_gentle b.echo cd gent
  obtain ⟨δ, dp, lit⟩ := Vacuum.LitAPI.stable b.good b.echo cd (he ▸ h.lit p)
  obtain ⟨r, hr⟩ : ∃ r, Room r (c.seed v).1 := he ▸ h.room p
  obtain ⟨s, sp, stable⟩ := Room.stable hr
  refine ⟨r, hr.pos, ?_⟩
  filter_upwards [hx, hs.eventually one_ne_zero, hs.seed_tendsto (α := 2) ε ep,
    u₂.tendsto.around.eventually pe, u₂.tendsto δ dp, (hs.fst.of_le l₅).tendsto s sp]
    with u ex reg close g dl st
  have low := reg.of_le lk
  obtain ⟨good, -, -, fixes, -⟩ := hP reg.css close
  rw [fixes (stress_zero ex)] at good
  exact ⟨low.seed_tendsto,
    ⟨good, reg.css, g.of_le (lk.trans (le_gasBudget _)), low.seed_mem⟩,
    lit _ dl, stable _ good.echo st⟩

/-! ## Identification with the arena sheet -/

lemma band {g : Console → Met} (h : Sky.Smooth 2 g v) (e : Sky.sky (g v) = roundI) :
    ∀ᶠ u in 𝓝 v, Cadence.IBand (Sky.sky (g u)) := by
  have k : IsCompact {x : V 3 | rad x = 1} :=
    (isCompact_rad_le 1).of_isClosed_subset
      (isClosed_eq continuous_rad continuous_const) (fun _ hx => le_of_eq hx)
  have a : ∀ᶠ u in 𝓝 v, ∀ x, rad x = 1 → (Sky.sky (g u)).r 0 x ∈ Ioo 0.0995 0.104 := by
    refine k.eventually_forall_of_forall_eventually fun x hx => ?_
    have c : ContinuousAt (fun y => (Sky.sky (g y.1)).r 0 y.2) (v, x) :=
      (((h.horizon.self_of_nhds.2 0 x hx).comp
        (f := fun y : Console × V 3 => (y.1, (0 : ℝ), y.2)) (v, x)
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).fst).continuousAt
    exact c (isOpen_Ioo.mem_nhds <| by
      dsimp only
      rw [e]
      change (0.1 : ℝ) ∈ Ioo 0.0995 0.104
      constructor <;> norm_num)
  filter_upwards [a, h.horizon] with u au hu s x
  have v := congrArg (fun f : Sheet => f.r 0 (angle x)) (hu.1.static s)
  simp only [Sheet.r, Sheet.shift, zero_add, hu.1.valid.canonical s x] at v
  rw [Sheet.r, v]
  exact au _ (rad_angle x)

structure Heard (c : Cabinet) (u : Console) (b : Bool) : Prop where
  eq : Flight.sheet (c.g u) b = Sky.sky (Eye.G (c.g u) b)
  held : Cadence.Held (Eye.G (c.g u) b) (Flight.sheet (c.g u) b)
  tends : TendsCOn 1 (𝓝 u) (fun z => (Flight.sheet (c.g z) b).state)
    (Flight.sheet (c.g u) b).state {y | rad y.2 = 1}

lemma heard [Room.API] {r : ℝ} (hr : ∀ᶠ u in 𝓝 v, Room r (c.g u)) (b)
    (h : Sky.Smooth 2 (fun z => Eye.G (c.g z) b) v) (e : Sky.sky (Eye.G (c.g v) b) = roundI) :
    ∀ᶠ u in 𝓝 v, Heard c u b := by
  have m := band h e
  have eq : ∀ᶠ u in 𝓝 v, Flight.sheet (c.g u) b = Sky.sky (Eye.G (c.g u) b) := by
    filter_upwards [hr, h.horizon, m] with u hu hv hm
    exact Flight.unique_sheet (hu.bare.ha b) hv.1.valid (fun s x =>
      (hm s x).2.le.trans (by norm_num [Flight.radius]))
  filter_upwards [hr, h.horizon, m, eq.eventually_nhds] with u hu hv hm he
  have a := (hu.bare.ha b).setting
  refine ⟨he.self_of_nhds, ⟨a.valid, a.facing, he.self_of_nhds ▸ hm, hu.only b⟩, fun y hy => ?_⟩
  have cd : ContDiffAt ℝ 1 (fun z => (Flight.sheet (c.g z.1) b).state z.2) (u, y) := by
    apply ((hv.2 y.1 y.2 hy).of_le (by decide)).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (u, y)).eventually he] with z hz
    rw [hz]
  exact ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).post cd

/-! ## Finishing -/

variable [Cone.Station.API] [Damping.TransferAPI] [Room.API] [Vacuum.LitAPI]
    [ParameterAPI] [RayAPI] [CSSAPI]

lemma recording (h : L.Hall n) (hn : gasBudget (level k) ≤ n)
    (sh : L.Shaped (level k) c) : c.Valid k := by
  refine ⟨sh.1 ▸ h.pitch, sh.2.1, fun p d hd => ?_⟩
  let v : Console := ((p, 0), d)
  obtain ⟨e, hs, hw⟩ := sh.2.2 p d hd
  obtain ⟨r, hr, f⟩ := ground h hn e hs (hw.mono fun _ u => u.1)
  have g : c.g v = _ := congrArg Prod.fst e
  have m := (hs.of_le (by unfold level; omega : 2+3 ≤ level k)).fst
  have a : ∀ᶠ u in 𝓝 v, ∀ b, Heard c u b :=
    eventually_all.mpr fun b => heard (f.mono fun _ u => u.room) b
      (h.smooth le_rfl m g b) (by rw [g]; exact h.sky p b)
  have tiny : ∀ᶠ u in 𝓝 v, u.1.2 < r :=
    (continuous_fst.snd.tendsto v).eventually (gt_mem_nhds hr)
  filter_upwards [hw, f, a, tiny] with u w f a lt hp
  exact ⟨f.cont, f.gas, f.lit, f.room.mono hp lt.le, fun b => (a b).held,
    fun b => by rw [(a b).eq]; exact w.2 hp b, fun b => (a b).tends⟩

public theorem cabinetAPI [ShapeAPI] [HallAPI] : Cabinet.API where
  make k := by
    obtain ⟨n, hn, shape, L, h⟩ := ((eventually_ge_atTop (gasBudget (level k))).and
      ((ShapeAPI.make (level k) (by unfold level; omega)).and HallAPI.hall)).exists
    obtain ⟨c, sh⟩ := shape L h.toRich h.toOpening
    exact ⟨c, recording h hn sh⟩

end Bed

end

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.TwoTone.Room.assembly
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.TwoTone.Bed.hallAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.TwoTone.Bed.cabinetAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone
