module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Wizard.Work.Return
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Album.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Archway.EntryProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.ExtensionWeather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Music
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Rim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith

/-!
# Expanding annulus and Wizard assembly

The second exterior continuation is in the actual expanding chamber;
we again recut our base field *inside* the ghost region to leave a clean
apron where two descriptions apply. We choose the deck height so that

* the active layer is exactly the open expanding chamber,
* the shop (ghost, projection) is exactly `shopE`,
* a forward switch is regular through the apron.

Finally we check the campaign inputs and obtain `Wizard.API`.

### Where this fits: choosing the rim and preparing the background

Compare Hn3.1 and Xo1.2 (also Ah3.1): exterior WKB on an annulus
*enlarged toward I*, spacelike inflow and outflow. This folder
(`Core`, `Return`, `Annulus`) treats the background conditions for
that continuation: at the reference and for its slow columns. Not
yet the WKB data, phases under perturbation, or solution estimates.

Here the exterior continuation is staged:

* Continue from the filled cap through a bounded-passage band **in
  shrinking coordinates** — up to and a little beyond the usual
  chamber edge `0.133`. Thus the usual switch overlap remains
  available. The cap is a sublevel of a mold; if its function is
  `f`, the shrinking deck starts at height `3f = -2`, with collar
  including through `3f = 0`. There is no feedback in this band.
* The second deck can thus use the **actual expanding chamber** (no
  rim enlargement). It accommodates feedback. Trapping need not be
  excluded globally. Both decks get the beam geometry (in particular
  the increasing-age condition *on the beam*, from the choice of
  laser rays; compare the longer-range optics in Ah3.1).

How to find the checks:

* `Wizard` gives the two deck configurations, with contract
  `Wizard.Ready` (see `Deck.Firm` within `Equipped`).
* Internal hypotheses: `Start` (geometry, regularity, rays), `Page`
  (variation), `Echo` (periodicity), in `Core`. Extraction at the
  end of this file: the shrinking checks take place sufficiently far
  out to exclude both the red ray and the collision neighborhoods.
  The source lies on the I sheet, collisions are under it, and the
  whole shrinking band of interest here has positive sheet gap, by
  the margin property of the new mold from Fill.
* Shrinking deck in `Return`. Switch **back** for the continuation
  beyond the edge; exact agreement via pairing. No new PDE solves:
  the equation (also linearized) follows by injectivity of the
  forward residual change off actuator supports. Pull back the beam
  geometry too: the radial temporal condition settles the direction
  even though time-increments switch sign at fixed space. Stability,
  in the form of trivial ancient kernel, follows simply by finite
  propagation using a causal lifetime bound.
* Expanding deck below. Choose radial height so the active band
  for the equation matches the original open annulus (and inner
  shadow and canonical extension conventions are preserved).
  Thus even with feedback we can use the guard on that chamber
  rather directly. `rated` checks the thermal setting, with room
  through the requested reserve. `test` identifies the two
  homogeneous equations in stability tests (chamber vs deck);
  together with the weather lemmas on persistence of geometry
  and damping, this lets us restore a full guard at perturbations
  once deck stability is known.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Wizard.Work

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open Ha EAlg WJ Ultra Ground Set Filter
open scoped Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
variable {θ : Turf} {s : Run θ} {m : Wedge.Mold} {b : Beam} {d : Deck} {ε : ℝ} {x : Sp}

open World

namespace EastDeck
open scoped ContDiff

def level (θ : Turf) := 2 * fuel (East.target θ)

/-! ## The height -/

def r (x : Sp) := (1 - brim 0.05 0.1 x) * rad (sp x)
def f (ε : ℝ) (x : Sp) := (r x - 0.130) / ε

lemma r_le : r x ≤ rad (sp x) :=
  mul_le_of_le_one_left (rad_nonneg _) (sub_le_self _ (Real.smoothTransition.nonneg _))

lemma r_eq (h : 0.1 ≤ rad (sp x)) : r x = rad (sp x) := by
  rw [r, brim_zero (by norm_num) h, sub_zero, one_mul]

lemma r_cd : ContDiff ℝ ∞ r := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases h : rad (sp x) < 0.05
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [rad_sp.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [r, brim_one (by norm_num) hy.le, sub_self, zero_mul]
  · exact (contDiffAt_const.sub
      (brim_cd (by norm_num) (by norm_num)).contDiffAt).mul
      ((contDiffAt_rad (rad_pos_iff.mp (by linarith))).comp x contDiff_sp.contDiffAt)

lemma f_neg (pos : 0 < ε) : f ε x < 0 ↔ rad (sp x) < 0.130 := by
  rw [f, div_lt_iff₀ pos, zero_mul, sub_neg]
  refine ⟨fun h => ?_, r_le.trans_lt⟩
  by_contra! hx
  exact h.not_ge ((r_eq (x := x) (by linarith)).symm ▸ hx)

structure Layout (s : Run θ) (m : Wedge.Mold) (b : Beam) (d : Deck) (ε : ℝ) : Prop where
  start : Start s m b
  pos : 0 < ε
  small : ε < 0.001
  radius : d.R = s.cap
  depth : d.depth = 0.007 / ε
  height : Height d s.P (f ε)
  portal {x : Sp} (hx : rad (sp x) ∈ Icc (0.123 - ε) 0.133) :
    Portal x (s.u.uncurry (switch x))

namespace Layout
variable (l : Layout s m b d ε)
include l

lemma deep : 2 ≤ d.depth := by rw [l.depth, le_div_iff₀ l.pos]; linarith [l.small]

lemma cap : d.R ∈ Icc 0.193 0.202 := l.radius ▸ l.start.east.radius

lemma h_scale (hx : rad (sp x) ≤ d.R) :
    d.h x * ε = r x - 0.130 := by rw [l.height.core hx, f, div_mul_cancel₀ _ l.pos.ne']

lemma depth_scale : d.depth * ε = 0.007 := by rw [l.depth, div_mul_cancel₀ _ l.pos.ne']

lemma shadow (hx : x ∈ d.field) : d.h x < 0 ↔ rad (sp x) < 0.130 := by
  rw [l.height.core (le_of_lt hx), f_neg l.pos]

lemma start_active (hx : rad (sp x) ≤ d.R) :
    -d.depth < d.h x ↔ 0.123 < rad (sp x) := by
  rw [← mul_lt_mul_iff_left₀ l.pos, neg_mul, l.depth_scale, l.h_scale hx]
  refine ⟨fun h => by linarith [r_le (x := x)], fun h => ?_⟩
  rw [r_eq (by linarith)]
  linarith

lemma zone : d.active = East.zone s.cap := by
  rw [← l.radius]
  ext z
  exact ⟨fun h => ⟨(l.start_active (le_of_lt h.1)).mp h.2, h.1⟩,
    fun h => ⟨h.2, (l.start_active h.2.le).mpr h.1⟩⟩

lemma closure_active : closure d.active = sp ⁻¹' ke s.cap := by
  have o : IsOpenMap (sp : Sp → V 3) :=
    isOpenMap_snd.comp (txCLE 3).symm.toHomeomorph.isOpenMap
  rw [l.zone]
  change closure (sp ⁻¹' {x | rad x ∈ Ioo _ _}) = _
  rw [← o.preimage_closure_eq_closure_preimage continuous_sp,
    closure_rad_ring (by norm_num) (by linarith [l.start.east.radius.1])]
  rfl

lemma high (hx : sp x ∈ ke s.cap) : -d.depth ≤ d.h x := by
  have rx : rad (sp x) ∈ Icc 0.123 d.R := l.radius ▸ hx
  rw [← mul_le_mul_iff_left₀ l.pos, neg_mul, l.depth_scale, l.h_scale rx.2,
    r_eq (by linarith [rx.1])]
  linarith [rx.1]

lemma shell : d.shell ⊆ sp ⁻¹' ke s.cap :=
  fun _ hx => ⟨((l.start_active hx.1).mp (by linarith [hx.2, l.deep])).le, l.radius ▸ hx.1⟩

lemma shop : d.shop = shopE s.cap := by
  rw [← l.radius, Deck.shop, shopE]
  congr 1
  funext t
  apply l.height.copies t
  intro z
  rw [f_neg l.pos, sp_tx]
  exact ⟨fun (hz : rad z < _) => ⟨by linarith [l.cap.1], hz⟩, And.right⟩

lemma band (hx : rad (sp x) ≤ d.R) (hd : d.h x ∈ Icc (-d.depth - 1) 3) :
    rad (sp x) ∈ Icc (0.123 - ε) (0.130 + 3 * ε) := by
  have lo := mul_le_mul_of_nonneg_right hd.1 l.pos.le
  rw [sub_mul, neg_mul, l.depth_scale, l.h_scale hx] at lo
  have rx := r_le (x := x)
  refine ⟨by linarith, ?_⟩
  rw [← r_eq (by linarith [l.small])]
  linarith [mul_le_mul_of_nonneg_right hd.2 l.pos.le, l.h_scale hx]

lemma apron (hx : x ∈ closure d.apron) :
    rad (sp x) ∈ Ioo 0.122 0.133 ∧ Sliced (switched s.u x) := by
  have cl := (isClosed_le rad_sp (continuous_const (y := d.R))).inter
    ((isClosed_Icc (a := -d.depth - 1) (b := 3)).preimage l.height.cd.continuous)
  have hd := closure_minimal (s := d.apron)
    (by exact fun z h => ⟨show rad (sp z) ≤ _ from le_of_lt h.1, Ioo_subset_Icc_self h.2⟩) cl hx
  have r := l.band hd.1 hd.2
  have u : rad (sp x) < 0.133 := by linarith [r.2, l.small]
  exact ⟨⟨by linarith [r.1, l.small], u⟩, (l.portal ⟨r.1, u.le⟩).sliced⟩

lemma rim (hx : x ∈ d.field) (hd : |d.h x| ≤ 1) :
    rad (sp x) ∈ Icc 0.123 0.140 := by
  have hp := abs_le.mp hd
  have hr := le_of_lt (show rad (sp x) < d.R from hx)
  refine ⟨((l.start_active hr).mp (by linarith [hp.1, l.deep])).le, ?_⟩
  exact (l.band hr ⟨by linarith [hp.1, l.deep], by linarith [hp.2]⟩).2.trans
    (by linarith [l.small])

lemma grad_h (hx : x ∈ d.field) (hd : |d.h x| ≤ 1) :
    grad d.h x = ε⁻¹ • normal x := by
  have n : d.h =ᶠ[𝓝 x] fun y => ε⁻¹ • ((rad ∘ sp) y - 0.130) := by
    have lo : 0.1 < rad (sp x) := by linarith [(l.rim hx hd).1]
    filter_upwards [rad_sp.continuousAt.eventually (Icc_mem_nhds lo hx)] with y hy
    rw [l.height.core hy.2, f, r_eq hy.1, div_eq_inv_mul]
    rfl
  rw [grad_congr n, grad_const_smul]
  unfold normal grad pd
  rw [fderiv_sub_const]

omit l in
lemma sp_normal (hx : sp x ≠ 0) : sp (normal x) = dir (sp x) := by
  funext i
  change fderiv ℝ (rad ∘ ⇑(spCLM 3)) x (Pi.single i.succ 1) = _
  rw [fderiv_comp (f := ⇑(spCLM 3)) _ (differentiableAt_rad hx) (spCLM 3).differentiableAt,
    (spCLM 3).fderiv]
  change fderiv ℝ rad (sp x) (sp (Pi.single i.succ 1)) = _
  rw [sp_single_succ, fderiv_rad hx, dotProduct_single_one]

lemma normal_ne (hx : x ∈ d.field) (hd : |d.h x| ≤ 1) :
    sp (grad d.h x) ≠ 0 := by
  have hr : 0 < rad (sp x) := by linarith [(l.rim hx hd).1]
  have ne := rad_pos_iff.mp hr
  rw [l.grad_h hx hd, sp_smul, sp_normal ne]
  exact smul_ne_zero (inv_ne_zero l.pos.ne') (smul_ne_zero (inv_ne_zero hr.ne') ne)

lemma locus : s.east.locus ⊆ {x | x ∈ d.field ∧ 2 ≤ d.h x} := by
  intro x hx
  have hr : rad (sp x) ∈ Ioo 0.138 0.184 := l.start.east.setup.supp hx
  have sm : rad (sp x) < d.R := by linarith [hr.2, l.cap.1]
  refine ⟨sm, ?_⟩
  rw [← mul_le_mul_iff_left₀ l.pos, l.h_scale sm.le, r_eq (by linarith [hr.1])]
  linarith [hr.1, l.small]

end Layout

/-! ## Cutting the expanding field -/

def forward (s : Run θ) (x : Sp) : Ten ℝ :=
  pass x (s.u.uncurry (switch x))

/-- Recut, before projection. -/
def cloth (s : Run θ) (d : Deck) (x : Sp) : Ten ℝ :=
  if rad (sp x) < 0.130 then d.hem x • forward s x else s.v.uncurry x

namespace Layout
variable (l : Layout s m b d ε)
include l

lemma cloth_echo : Function.Periodic (cloth s d) (tx s.P 0) := by
  intro x
  have e : sp (x + tx s.P 0) = sp x := by simp [sp_add]
  have hu := echoed l.start.per_u x
  dsimp only at hu
  simp only [cloth, e, forward, pass_congr e, hu, Deck.hem, l.height.echo _,
    echo_uncurry l.start.per_v x]

lemma agree (hx : 0.123 ≤ rad (sp x)) : cloth s d x = s.v.uncurry x := by
  unfold cloth
  split_ifs with h
  · have hy : sp x ∈ ke s.cap := ⟨hx, by linarith [l.start.east.radius.1]⟩
    rw [hem_one (l.high hy), one_smul, l.start.rim ⟨hx, by linarith⟩]
    rfl
  · rfl

lemma hem_zero (hx : rad (sp x) < 0.123 - ε) : d.hem x = 0 := by
  apply Real.smoothTransition.zero_iff_nonpos.mpr
  have hd := l.h_scale (x := x) (by linarith [l.cap.1, l.pos])
  have low : d.h x + d.depth ≤ -1 := by
    rw [← mul_le_mul_iff_left₀ l.pos, add_mul, hd, l.depth_scale]
    linarith [r_le (x := x)]
  linarith

lemma cloth_cd {k : ℕ} (hk : k + 1 ≤ Q θ) (x : Sp) : ContDiffAt ℝ k (cloth s d) x := by
  rcases lt_or_ge 0.123 (rad (sp x)) with hr|hr
  · exact (l.start.cd_v hk).contDiffAt.congr_of_eventuallyEq
      ((rad_sp.continuousAt.eventually (lt_mem_nhds hr)).mono fun _ hy => l.agree hy.le)
  rcases lt_or_ge (rad (sp x)) (0.123 - ε) with hs|hs
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [rad_sp.continuousAt.eventually (gt_mem_nhds hs)] with y hy
    change rad (sp y) < _ at hy
    rw [cloth, ite_eq_left (by linarith [l.pos]), l.hem_zero hy, zero_smul]
  have le : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ _ from le_top)
  have fw : ContDiffAt ℝ k ((fun p : Sp × Ten ℝ => pass p.1 p.2) ∘
      fun x => (x, (s.u.uncurry ∘ switch) x)) x :=
    ((l.portal ⟨hs, by linarith⟩).pass_cd.of_le le).comp x (contDiffAt_id.prodMk
      ((l.start.cd_u hk).contDiffAt.comp x (contDiff_switch.of_le le).contDiffAt))
  change ContDiffAt ℝ k (forward s) x at fw
  refine ((l.height.hem (n := k)).contDiffAt.smul fw).congr_of_eventuallyEq ?_
  have hi : rad (sp x) < 0.130 := by linarith
  filter_upwards [rad_sp.continuousAt.eventually (gt_mem_nhds hi)] with y hy
  exact ite_eq_left hy

end Layout
end EastDeck

open EastDeck

structure EastDeck (s : Run θ) (m : Wedge.Mold) (b : Beam) (d : Deck) (ε : ℝ) : Prop
    extends Layout s m b d ε where
  period : d.P = s.P
  setup : d.setup = s.east
  rate : d.rate = 1
  dial : d.ξ = s.xi
  beam : d.beam = Ray.swap b
  dressed : Dressed d s.P (level θ) (cloth s d)
  ready_v : Ha.Ready d.γ (ke s.cap) s.v

lemma Start.east_deck [PanelAPI] [ClipAPI] (h : Start s m b) : ∃ d ε, EastDeck s m b d ε := by
  obtain ⟨ε, ⟨g, pos⟩, small⟩ :=
    (((h.margin.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).and
      ((gt_mem_nhds (by norm_num : (0:ℝ) < 0.001)).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < ε at pos
  change ε < 0.001 at small
  have hp : 0 < s.P := by linarith [h.period]
  obtain ⟨γ, hγ⟩ := (ClipAPI.eventually_ready (isCompact_ke _)
    (h.cd_v h.least.room).continuous hp h.per_v h.east.good).exists
  let pre : Deck := ⟨s.cap, tiled s.cap 0.4 5 (f ε), 0.007 / ε, s.P,
    Ray.swap b, s.east, 1, γ, s.xi, 0⟩
  let d := {pre with u := dress s.cap 0.3 (cloth s pre)}
  have cap : d.R ∈ Icc 0.193 0.202 := h.east.radius
  have height : Height d s.P (f ε) := by
    refine tiled_height ⟨by linarith [cap.1], by linarith [cap.2]⟩
      ((r_cd.sub contDiff_const).div_const _) ?_ ?_ rfl
    · intro x; simp [f, r, brim, sp_add]
    · intro x hx
      rw [f, r_eq (by linarith [cap.1]), le_div_iff₀ pos]
      linarith [cap.1]
  have l : Layout s m b d ε := ⟨h, pos, small, rfl, rfl, height,
    fun hx => (g _ ⟨hx.1, by linarith [hx.2]⟩).1⟩
  exact ⟨d, ε, l, rfl, rfl, rfl, rfl, rfl,
    dressed hp height.radius (by linarith [cap.2] : d.R < 0.3) (by norm_num)
      (fun _ _ => l.cloth_cd h.least.room _) l.cloth_echo rfl, hγ⟩

namespace EastDeck
variable (e : EastDeck s m b d ε)
include e

lemma scene (ξ : Dial) : d.scene ξ = s.east.expand ξ := by
  rw [Deck.scene, e.rate, e.setup]
  rfl

lemma reference (hx : sp x ∈ ke s.cap) : d.u.uncurry x = s.v.uncurry x :=
  (e.dressed.core (hx.2.trans e.radius.ge)).trans (e.toLayout.agree hx.1)

lemma in_ke (hx : x ∈ closure d.active) : sp x ∈ ke s.cap :=
  show x ∈ sp ⁻¹' ke s.cap from e.toLayout.closure_active ▸ hx

lemma active : EqOn d.u.uncurry s.v.uncurry d.active :=
  fun _ hx => e.reference (e.in_ke (subset_closure hx))

lemma slice (t : ℝ) {z : V 3} (hz : z ∈ ke s.cap) : d.u t z = s.v t z := by
  simpa using e.reference (x := tx t z) (by simpa)

lemma switched (hx : x ∈ d.shadow) :
    d.u.uncurry x = d.hem x • (across s.u).uncurry x := by
  rw [e.dressed.core (show rad (sp x) ≤ d.R from le_of_lt hx.1), cloth,
    ite_eq_left ((e.toLayout.shadow hx.1).mp hx.2), Ground.uncurry, across, tx_sp]
  rfl

lemma ready : Ha.Ready d.γ (ke s.cap) d.u :=
  fun _ _ hz => (e.slice _ hz) ▸ (e.ready_v _ _ hz)

lemma safe (hx : x ∈ closure d.active) : Safe d.γ (d.u.uncurry x) :=
  e.ready _ _ (e.in_ke hx)

lemma met_eq (hx : sp x ∈ ke s.cap) : met d.u x = met s.v x :=
  congrArg _ (e.reference hx)

lemma studio : StudioE s.east s.xi s.cap d.u ⊤ s.P := by
  have h := e.start.east
  refine ⟨h.setup, h.valid, h.radius, fun t _ hz => (e.slice t hz) ▸ h.good t _ hz, ?_, ?_⟩
  · intro x hx
    rw [e.met_eq ⟨hx.1, by linarith [hx.2, h.radius.1]⟩]
    exact h.rim x hx
  · intro x hx
    rw [e.met_eq ⟨by linarith [hx.1], hx.2⟩]
    exact h.edge x hx

lemma outflow : d.Outflow (met d.u) := by
  constructor
  · intro x hx
    rw [e.radius] at hx
    exact e.studio.edge x ⟨by linarith [e.studio.radius.1], hx.le⟩
  · intro x hx hd
    rw [e.toLayout.grad_h hx hd]
    exact (e.studio.rim x (e.toLayout.rim hx hd)).smul (inv_pos.mpr e.pos)

lemma swap_per : Ray.BeamPer d.beam d.P := by
  rw [e.beam, e.period]
  exact e.start.rays_per.east

lemma rays : d.beam.Valid d.active d.baseA d.P (level θ) := by
  refine valid_ray e.swap_per ((Nat.le_add_right ..).trans e.start.least.room)
    (fun _ hx => e.studio.good _ _ (e.in_ke hx)) ?_
  intro x hx
  rw [e.beam]
  have hz := e.in_ke hx
  exact at_congr (e.start.east_ray hz) (e.met_eq hz)

lemma base_guard [Extension.Stability] (per : s.v.Per univ) :
    Guard θ s.east s.xi s.cap d.u s.P := by
  have sf : Extension.Safe θ s.cap s.P (level θ) s.east s.xi s.v := by
    have y := e.start.east
    refine ⟨{ y with setup := { y.setup with smooth := y.setup.smooth.of_le le_top } },
      e.start.guarded, ?_, per, e.start.per_v⟩
    obtain ⟨_, h⟩ := e.start.iso_v
    exact ⟨_, Iso_of_le h ((Nat.le_add_right ..).trans e.start.least.room)⟩
  exact (Extension.Stability.congr
    ((by decide : 100 ≤ 100*W).trans e.start.least.large) sf
    e.dressed.ext.iso e.dressed.ext.per e.dressed.periodic
    (fun t _ hz => (e.slice t hz).symm)).guard

lemma sensors : s.east.sensors ⊆ d.active := fun _ hx =>
  let h := e.toLayout.locus (Or.inl hx)
  ⟨h.1, by linarith [h.2, e.toLayout.deep]⟩

lemma clip_match [ClipAPI] {u : State} (ξ : Dial) (h : Ha.Ready d.γ (ke s.cap) u) :
    MatchClip d.γ (s.east.expand ξ) u :=
  ClipAPI.match_ready h fun _ hx => e.in_ke (subset_closure (e.sensors hx))

/-!
## Equations

No switching argument required here: in the active layer the state equals
the original expanding field; the probes for the feedback read only there.
-/

lemma jets (hx : x ∈ d.active) : d.u.j2.uncurry x = s.v.j2.uncurry x := by
  rw [uncurry_j2, uncurry_j2]
  exact j2_congr ((e.height.open_active.eventually_mem hx).mono fun _ hy => e.active hy)

lemma probes (n : ℤ) :
    EqOn d.u.j1.uncurry s.v.j1.uncurry ((s.east.expand s.xi).probe n) :=
  fun _ hx => congrArg Prod.fst (e.jets (e.sensors ((s.east.expand_sensors s.xi) ▸ hx.2)))

lemma state (D : Doctrine) (hx : x ∈ d.active) :
    (D.state (s.east.expand s.xi) d.u).uncurry x =
      (D.state (s.east.expand s.xi) s.v).uncurry x := by
  have he : D.env (s.east.expand s.xi) d.u = D.env (s.east.expand s.xi) s.v := by
    unfold Doctrine.env
    rw [Signals.at_ext (fun n => D.signals_congr (e.probes n))]
  exact Prod.ext (congrArg (fun u => Ground.uncurry u x) he) (e.jets hx)

lemma linear (D : Doctrine) (v : State) (η : Dial) (hx : x ∈ d.active) :
    (D.devalξ (s.east.expand s.xi) d.u v η).uncurry x =
      (D.devalξ (s.east.expand s.xi) s.v v η).uncurry x := by
  have t := e.state D hx
  unfold Ground.uncurry at t ⊢
  unfold Doctrine.devalξ Doctrine.denvξ
  rw [t, Signals.at_ext (fun n =>
    D.dsignalsξ_congr (e.probes n) (v := v) (fun _ _ => rfl) (ξ := η) rfl)]

lemma equation [ClipAPI] : EqOn (d.F d.ξ d.u).uncurry 0 d.active := by
  intro x hx
  have hz := e.in_ke (subset_closure hx)
  rw [Deck.F, e.scene, e.dial]
  refine (congrArg _ (e.state (clip d.γ) hx)).trans ?_
  exact ((e.clip_match s.xi e.ready_v).eval (e.ready_v _ _ hz)).trans
    (e.start.pairing.solves _ _ hz)

lemma plays [ClipAPI] : Plays s d (East.target θ) eastCol := by
  constructor
  · intro a p
    have room := e.start.least.room
    have hk : fuel (East.target θ) + 1 ≤ Q θ := by omega
    refine ⟨p.dial, fun x _ => jet_iso p.v hk x, ?_⟩
    filter_upwards [p.east] with i h
    intro x hx
    have hz := e.in_ke (subset_closure hx)
    rw [Deck.dF, e.scene, e.dial, e.linear _ _ _ hx]
    exact ((e.clip_match s.xi e.ready_v).deval (e.ready_v _ _ hz)).trans (h.solves _ _ hz)
  · intro a p
    rw [e.period]
    exact fun x _ => echo_uncurry p.2 x

/-! ## Climate: transfer the guard bounds to the clipped equation -/

open Gear Bichar

omit e in
lemma rate_congr {I : Type} [Fintype I] [DecidableEq I] {l l' : Ground (LC I ℝ)}
    {P v : ℝ} {K : Set (V 3)} {g : Met} (h : Rated P K g l v)
    (per : Function.Periodic l' P) (ct : Continuous l'.uncurry)
    (f : EqOn l'.uncurry l.uncurry (sp ⁻¹' K)) : Rated P K g l' v := by
  refine ⟨fun x hx => (congrArg _ (f hx)).trans (h.principal x hx), per, ?_⟩
  obtain ⟨C, bound⟩ := h.thermal
  refine ⟨C, fun a t p le path => ?_⟩
  have n {x : V 4} (hx : x ∈ sp ⁻¹' interior K) : l.uncurry =ᶠ[𝓝 x] l'.uncurry :=
    ((isOpen_interior.preimage continuous_sp).eventually_mem hx).mono
      fun _ hy => (f (show sp _ ∈ K from interior_subset hy)).symm
  have arc : LC.Along l'.uncurry a p t :=
    path.mono fun _ _ => ct.snd.fst.continuousAt
  rw [← (arc.transport_congr (fun _ hu => n (path.mem _ hu))).2.2.1]
  refine bound a t p le (path.congr (fun x hx => ?_)).1
  exact (n hx).mono fun _ hy => by rw [LC.met, LC.met, hy]

variable {ξ : Dial} {u : State} {k : ℕ}

omit e in
lemma lower (st : StudioE s.east ξ s.cap u ⊤ s.P) : StudioE s.east ξ s.cap u k s.P :=
  { st with setup := { st.setup with smooth := st.setup.smooth.of_le le_top } }

lemma arch : Archway.East d.γ s.cap s.P s.east s.xi d.u (level θ) :=
  ⟨lower e.studio, e.ready, le_trans (by decide) e.start.least.large,
    e.dressed.ext.iso, e.dressed.ext.per, e.dressed.periodic⟩

lemma pos_S : 0 < θ.S := by upar at e.start.valid.tower

lemma room : 9 * (East.reserve θ + W) < 10 * θ.S := by
  unfold East.reserve Turf.pitch Turf.sound Turf.cash W
  upar at e.start.valid.tower

lemma season : Season (s.east.expand s.xi) s.P d.u (ke s.cap) :=
  ⟨(e.studio.setup.shape _).of_le le_top, e.studio.setup.periodic.expand e.studio.valid,
    e.arch.cd, e.arch.periodic, isCompact_ke _⟩

variable [ClipAPI]

lemma rated [ThermostatAPI] [ThermalLaw] (guard : Guard θ s.east s.xi s.cap d.u s.P) :
    d.Rated (East.reserve θ) := by
  obtain ⟨_, hv, z⟩ := guard.zephyr
  have w := z.mono hv.le
  have j : (1:ℝ) ≤ θ.S := by exact_mod_cast e.pos_S
  have hz : (0.9:ℝ) / θ.S ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  unfold Deck.Rated Deck.lc
  rw [e.scene, e.period, e.dial]
  refine ⟨_, _, -1, e.toLayout.shell, e.toLayout.closure_active.ge, w, ?_, by positivity, ?_⟩
  · have hp : (s.east.expand s.xi).paint = Paint.basic (- -1) := by rw [neg_neg]; rfl
    refine rate_congr (e.season.rates guard.damped.dry hp w hz le_rfl (by norm_num)).1
      (e.season.period.lc _ e.arch.periodic) ?_
      (fun _ hx => (e.clip_match _ e.ready).lc (e.ready _ _ hx))
    exact (ClipAPI.lin_cd d.γ).continuous.comp
      ((e.arch.shape1.env (k := 0) _ _).cd.continuous.prodMk (Archway.ct (e.arch.cd.j2 (k := 0))))
  · have room : (9:ℝ) * (East.reserve θ + W : ℝ) < 10 * θ.S := by exact_mod_cast e.room
    rw [div_mul_eq_mul_div]
    rw [add_comm, ← sub_eq_add_neg, sub_neg, div_lt_one (by linarith)]
    linarith

/-!
## Stability

The two ancient-wave uniqueness tests agree. This uses the exact
identification of inner regions. Tests on the ball vs. tests on the
expanding annulus are equivalent by inner vanishing, locality there (the
actuator avoids the inner collar), and clip matching: see `East.zero_iff`.
-/

lemma test (h : Archway.East d.γ s.cap s.P s.east ξ u k) {w : State}
    (hw : (Wave 32 (Iic 0)).mem w) (cw : w.Class 2 (Iic 0)) (fit : (shopE s.cap).FitsOn (Iic 0) w) :
    (∀ t ≤ 0, ∀ x ∈ d.center, d.dF ξ u w 0 t x = 0) ↔
      (∀ t ≤ 0, ∀ x ∈ ke s.cap, (s.east.expand ξ).dF u w t x = 0) := by
  have scr := Archway.screen_of_wave Archway.past_span hw cw
  have clear : Archway.Clear 0.123 w (Iic 0) :=
    Archway.clear_of_safe cw (by norm_num) fun _ ht _ hx =>
      (fit _ ht).1.2 _ (ball_mono (by norm_num : (0.123 : ℝ) ≤ 0.130) hx)
  unfold Deck.center Deck.dF
  rw [e.radius, e.scene]
  refine Iff.trans ?_ (h.zero_iff scr clear)
  constructor
  · rintro f t ht x ⟨z, hz⟩
    rw [← (h.deval scr ht).per x z]
    exact f _ ht _ hz
  · exact fun f _ ht _ hx => f _ ht _ (subset_copies _ hx)

lemma stable (g : Guard θ s.east s.xi s.cap d.u s.P) : d.Stable d.ξ d.u := by
  rw [e.dial, Deck.Stable, e.toLayout.shop]
  exact fun w hw cw fit f => g.zero w hw cw fit ((e.test e.arch hw cw fit).mp f)

variable [ThermostatAPI] [Wiring.API] [Gear.ZephyrAPI]

lemma guarded (g : Guard θ s.east s.xi s.cap d.u s.P)
    (ξ : Hy Dial) (u : Hy State) (f : d.Forecast W ξ u) (st : Ev (d.Stable ξ u)) :
    Ev (StudioE s.east ξ s.cap u ⊤ s.P ∧ Guard θ s.east ξ s.cap u s.P) := by
  have v := f.valid
  have x := f.close.dial
  have p := f.per
  rw [e.setup, e.period] at v
  rw [e.dial] at x
  rw [e.period] at p
  have c : Ev (u.Class 2 univ) := by
    filter_upwards [f.ext] with i h
    exact Reactor.iso_cd h.iso (by decide)
  have sky := e.arch.weather (Archway.fair g) e.pos_S
    (Archway.nearby_fixed e.arch.studio.setup v x) c p f.close.state
  filter_upwards [sky, st, f.ext, p] with i hi hs he hp
  obtain ⟨studio, ready, fair⟩ := hi
  have su := {studio with setup := e.studio.setup}
  have a := Archway.East.mk (lower su) ready (by decide : 20 ≤ W) he.iso he.per hp
  rw [Deck.Stable, e.toLayout.shop] at hs
  exact ⟨su, fair.damped, fair.zephyr,
    fun w hw cw ft z => hs w hw cw ft ((e.test a hw cw ft).mpr z)⟩

/-! ## License -/

lemma expanding [ThermalLaw] [PanelAPI] (g : Guard θ s.east s.xi s.cap d.u s.P) :
    Expanding s b d := by
  have l := e.toLayout
  have y := e.start.east
  have firm : d.Firm (level θ) (East.reserve θ) := {
    large := e.start.least.large
    levels := e.start.least.le
    period := e.period ▸ e.start.period
    radius := e.height.radius
    deep := l.deep
    height := e.height.profile
    echo := e.period ▸ e.height.echo
    inside := e.height.inside
    normal := fun _ => l.normal_ne
    stencil := by
      rw [l.shop]
      exact ⟨_, PanelAPI.acceptsE ⟨by linarith [y.radius.1], by linarith [y.radius.2]⟩⟩
    smooth := e.setup ▸ y.setup.smooth.of_le le_top
    periodic := e.setup ▸ e.period ▸ y.setup.periodic
    timed := e.setup ▸ y.setup.timed
    valid := by rw [e.setup, e.period, e.dial]; exact y.valid
    locus := e.setup ▸ l.locus
    ext := e.dressed.ext
    base_per := e.period ▸ e.dressed.periodic
    safe := fun _ => e.safe
    equation := e.equation
    outflow := e.outflow
    rays := e.rays
    stable := e.stable g
    climate := .inr (e.rated g) }
  exact ⟨⟨e.start.least.base, firm⟩, e.radius, e.period, e.beam, e.rate, e.dial, e.setup, l.zone,
    fun _ => l.shadow, fun _ => l.apron, e.active, fun _ => e.switched, e.guarded g⟩

end EastDeck

lemma Start.expanding [ClipAPI] [PanelAPI] [Extension.Stability] [ThermostatAPI]
    [Gear.ThermalLaw] [Wiring.API] [Gear.ZephyrAPI] (h : Start s m b) (per : s.v.Per univ) :
    ∃ d, Expanding s b d ∧ Plays s d (East.target θ) eastCol := by
  obtain ⟨d, _, e⟩ := h.east_deck
  exact ⟨d, e.expanding (e.base_guard per), e.plays⟩

end

/-!
## Licenses at the campaign data

We assemble `Wizard`. In particular we check that the exterior shrinking
region excludes source ray and collision patches; hence the jacket from
laser design works there.
-/

open Cal
open Port.Control.Base (show0)
open Ray.Layout

variable {e : Env} {s : Show e.θ} {m : Wedge.Mold} {b : Beam}
variable [SiteCore] [SiteData] [Cusp.Engine]

lemma start [HeaderFace] (deck : Decking e false s)
    (built : m.Built s.ref)
    (locus : s.setup.locus ⊆ m.cap (-2))
    {n : ℕ} {f : Ray.Fleet n}
    (safe : Ray.Safe f e.farm s.site.shell b (Q e.θ) 0.196)
    (g : f.g = s.ref.g) (p : f.P = s.P) (r : f.radI = 0.134) :
    Start s.toRun m b := by
  have u := deck.duet.union
  have st := deck.duet.story
  have pl := deck.duet.play
  have ref : Mantle s.toRun m s.ref :=
    ⟨rfl, rfl, fun _ hx => st.mantle.i _ hx, built⟩
  refine ⟨pl.valid, pl.one, u.cipher, ?_, pl.studio.good, pl.studio.out, u.studio, u.pairing,
    deck.duet.shielded.east.guard, ?_, ?_, pl.toLive.period, u.period, ⟨_, ref⟩,
    locus, p ▸ safe.jacket.toBeamPer, ?_, ?_⟩
  · intro t x hx
    have z := pl.zero t hx
    rwa [Take.F, deck.cues.k, He.Damp.op_off, add_zero, pl.shrink] at z
  · obtain ⟨_, h⟩ := pl.sound
    exact ⟨_, Iso_of_le h (by unfold Q Turf.sound; upar at pl.valid.tower)⟩
  · obtain ⟨_, h⟩ := u.iso
    exact ⟨_, Iso_of_le h (by unfold Q Turf.pitch Turf.sound Turf.cash; upar at pl.valid.tower)⟩
  · intro x rx hf
    have h := st.posture.header
    have gap : 0 < s.site.shell.sheet.gap x := by
      obtain ⟨_, pos, k⟩ := built.margin
      exact pos.trans (lt_of_not_ge fun h => by linarith [k x h])
    have ext : x ∈ f.exterior := by
      refine safe.full.exterior_of fun hc => ?_
      have rad := (safe.tube (subset_closure hc)).trans h.farm.rho_lt
      have lo := (h.front.band (x 0) (angle (sp x))).1
      exact (sub_pos.mp gap).not_gt ((rad.trans (by norm_num : (1e-3 : ℝ) < 0.0995)).trans lo)
    have off : x ∉ Ray.source s.site.shell := by
      intro src
      change sp x = (s.site.shell.red (x 0)).1 at src
      rw [← tx_sp x, src] at gap
      exact gap.ne' (h.setting.valid.gap_pt _ _)
    have field : x ∈ f.field := rx.trans (by rw [r]; norm_num)
    exact at_congr (safe.jacket.west field ext off) (g ▸ (ref.ref rx.le).symm)
  · intro x hx
    exact at_congr (safe.jacket.east ⟨(by norm_num : (0.114 : ℝ) ≤ 0.123).trans hx.1,
      hx.2.trans st.cap.le⟩) (st.mantle.e _ hx).symm

lemma page (deck : Decking e false s) {a : Hy (Album e.θ)}
    (tone : Fill.Tone s.toTake a.band) (steady : Album.Steady a)
    (east : Ev (s.Eastward a.band.u a.v a.xi)) :
    Page s.toRun a := by
  refine ⟨tone.field.iso_of_le (by unfold Q; omega),
    steady.v.iso_of_le (by unfold Q Turf.xt; omega), steady.xi, ?_, ?_⟩
  · filter_upwards [tone.eqn] with i h
    rw [Take.dF, deck.cues.k, He.Damp.op_off, add_zero, deck.duet.play.shrink] at h
    intro t x hx
    have z := h (x := tx t x) (by simpa)
    rwa [uncurry_tx] at z
  · filter_upwards [east] with i h using h.variation

omit [SiteCore] [SiteData] [Cusp.Engine] in
lemma echo [Tracks] {a : Album e.θ} (h : s.Loop a.band.tape a.band.song)
    (film : Album.Scene s.toRun a) :
    Echo s.toRun a := by
  refine ⟨fun t => ?_, film.periodic⟩
  have z := congrArg (fun y => Song.u y t) h.2.1
  change a.band.u (t + (↑(1:ℤ) : ℝ) * s.P) = a.band.u t at z
  rwa [Int.cast_one, one_mul] at z

variable [Port.Control.Base] [Suit] [Fill.Rim]

open Album.Base

public def GoodWest (e : Env) (d : Deck) :=
  Shrinking (show0 e).toRun (Fill.rim e) (Suit.beam e) d (returnCol (show0 e).toRun) ∧
  Plays (show0 e).toRun d (West.target e.θ) (westCol (returnCol (show0 e).toRun))

public def GoodEast (e : Env) (d : Deck) :=
  Expanding (show0 e).toRun (Suit.beam e) d ∧
  Plays (show0 e).toRun d (East.target e.θ) eastCol

@[instance_reducible, expose]
public def makeWizard : Wizard where
  wand e := returnCol (show0 e).toRun
  west e := Classical.epsilon (GoodWest e)
  east e := Classical.epsilon (GoodEast e)

variable [Tracks] [Keys] [Album.Base] [Requested] [Ray.Layout]

public theorem makeAPI [Stage] [StoryAPI] [LatchAPI] [Port.Control.RenderBaseAPI]
    [Plan] [Aperture.Data] [Fill.Data] [Fill.Aux] [Fill.API] [Album.Film] [Album.Media]
    [HeaderFace] [Optics.Threats] [World] [ConvertAPI] [ClipAPI] [PanelAPI]
    [Wedge.MoldAPI] [Wedge.MoldStencilAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]
    [Extension.Stability] [ThermostatAPI] [Gear.ThermalLaw] [Wiring.API] [Gear.ZephyrAPI] :
    @Wizard.API _ _ _ _ _ makeWizard _ := by
  let := makeWizard
  constructor
  intro e he
  have d := (Port.Control.RenderBaseAPI.rendered he).bare.deck
  have pic := Album.pictures he
  have col {d' n M} (h : Plays (show0 e).toRun d' n M) : Columns e d' n M := by
    constructor
    · intro p hp
      exact h.column (page d (Fill.API.beam he p hp) (pic.real p hp)
        (.of_forall (pic.scene _).east))
    · intro p hp
      filter_upwards [((Album.good he).real p hp).loop] with i l
        using h.shifts (echo l (pic.scene _))
    · intro z hz i w hw
      refine h.column (page d (Fill.API.echo he z hz i w hw) (pic.nil z hz i w hw) ?_)
      filter_upwards [hz] with _ h using (pic.reel _ h i).east _
  have grow := Fill.grown he
  have h := start d grow.built (fun _ hx => (grow.locus hx).1) (World.valid he).safe rfl rfl rfl
  have w : GoodWest e (west e) := Classical.epsilon_spec h.shrinking
  have a : GoodEast e (east e) := Classical.epsilon_spec (h.expanding d.duet.union.per)
  exact ⟨w.1, a.1, col w.2, col a.2⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Next.Wizard.Work.makeWizard
  SmoothBranching.Stab.Laser.Next.Wizard.Work.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Wizard.Work
