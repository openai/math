module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Wizard.Work.Return
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Album.Film
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway.EntryProof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ExtensionWeather
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Music
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Rim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVPairGradient
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Wizard.Work

open scoped Names

open_stabilization_methods

/-!
# Expanding deck and Wizard assembly

In this model on the full cylinder (including the opposite pole), the directional
outflow on the apron makes sense with the smooth depth `radF` (whose level sets
in that region are ordinary spheres); no outer edge is needed on E. The beam geometry
on the slightly extended shrinking rim comes directly from the fleet jacket. In E
it is age-limited (long-flight estimate input in `LitSky`).

The second exterior continuation is in the actual expanding chamber;
we again recut our base field *inside* the ghost region to leave a clean
apron where two descriptions apply. We choose the deck height so that

* the active layer is exactly the open expanding chamber,
* the shop (ghost, projection) is exactly `shopE`,
* a forward switch is regular through the apron.

Finally we check the campaign inputs and obtain `Wizard.API`.

### Where this fits: choosing the rim and preparing the background

Compare IV's Hn (`iv:N2`: choosing a fixed spacelike rim; `iv:Hn3`:
outgoing waves near the receiving horizon), and I's Xo1.2 and Ah3.1.
The manuscript strategy is exterior WKB on a chamber *enlarged
toward the interior*, with spacelike inflow (and, for cut geometries
as in I, outflow). Here we handle the extra band separately
rather than adapting expanding coordinates to a new rim. This folder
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
  laser rays; compare the long-flight optics in `iv:Hn3`).

How to find the checks:

* `Wizard` gives the two deck configurations, with contract
  `Wizard.Ready` (see `Deck.Firm` within `Equipped`).
* Internal hypotheses: `Start` (geometry and regularity), `Page`
  (variation), `Echo` (periodicity), in `Core`. Extraction at the
  end of this file: the shrinking checks take place sufficiently far
  out to exclude both the red ray and the collision neighborhoods.
  The source lies on the I sheet, collisions are under it, and the
  whole shrinking band of interest here has positive sheet gap, by
  the margin property of the new mold from Fill.
* Shrinking deck in `Return`. Switch **back** for the continuation
  beyond the edge; exact agreement via pairing. No new PDE solves:
  the equation (also linearized) follows by injectivity of the
  forward residual change off actuator supports. Stability,
  in the form of trivial ancient kernel, follows simply by finite
  propagation using a causal lifetime bound.
* Expanding deck below. Choose radial height so the active band
  for the equation matches the original open chamber (and inner
  shadow and canonical extension conventions are preserved).
  Thus even with feedback we can use the guard on that chamber
  rather directly. `rated` checks the thermal setting, with room
  through the requested reserve. `test` identifies the two
  homogeneous equations in stability tests (chamber vs deck);
  together with the weather lemmas on persistence of geometry
  and damping, this lets us restore a full guard at perturbations
  once deck stability is known.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Set Filter
open scoped Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

section
variable {θ : Turf} {s : Run θ} {m : Wedge.Mold} {b : Beam} {d : Deck} {ε : ℝ} {x : Sp}

open SmoothBranching.World

namespace EastDeck

open scoped ContDiff

def level (θ : Turf) := 2 * fuel (East.target θ)

/-! ## The height -/

def r : Scalar := tiled 0.3 0.4 0 (fun x => radF (sp x))
def f (ε : ℝ) (x : Sp) := (r x - 0.130) / ε

lemma r_le : r x ≤ torRadF (sp x) := by
  unfold r tiled PDE.periodize4
  dsimp only
  rw [zero_add, sub_zero, smul_eq_mul]
  refine (mul_le_of_le_one_left (radF_pos _).le (Real.smoothTransition.le_one _)).trans
    ((le_torRadF _).trans ?_)
  obtain ⟨k, e⟩ := PDE.exists_reduce4 x
  rw [e, PDE.sp_add_latt4]
  exact (torRadF_per (sp x) k).le

lemma r_eq (h : rad (sp x) ≤ 0.3) : r x = radF (sp x) :=
  tiled_eq (by norm_num) (by norm_num) h

lemma r_per (t : ℝ) : ∀ z k, r (tx t (z + Micro.grid k)) = r (tx t z) :=
  PDE.perOn_periodize4 _ t (mem_univ _)

lemma r_cd : ContDiff ℝ ∞ r :=
  tiled_cd (by norm_num) (by norm_num) (by norm_num)
    fun _ _ => (contDiff_radF.comp contDiff_sp).contDiffAt

lemma small_rad {z : V 3} (hz : 0.123 ≤ radF z) : rad z ≤ 0.128 :=
  ((le_radF_iff (by norm_num) (by norm_num)).mp hz).trans (by norm_num [rflip])

structure Layout (s : Run θ) (m : Wedge.Mold) (d : Deck) (ε : ℝ) : Prop where
  start : Start s m
  pos : 0 < ε
  small : ε < 0.001
  radius : d.R = s.cap
  depth : d.depth = 0.007 / ε
  height_def : d.h = f ε
  rate : d.rate = 1
  portal {x : Sp} (hx : radF (sp x) ∈ Icc (0.123 - ε) 0.133) :
    Portal x (s.u.uncurry (switchF x))

namespace Layout

variable (l : Layout s m d ε)
include l

lemma deep : 2 ≤ d.depth := by rw [l.depth, le_div_iff₀ l.pos]; linarith [l.small]

lemma cap : d.R ∈ Icc 0.193 0.202 := l.radius ▸ l.start.east.radius

lemma capped {y : V 3} (hx : 0.123 ≤ radF y) : rad y < d.R :=
  (small_rad hx).trans_lt (by linarith [l.cap.1])

lemma upper : radF (sp x) < s.cap :=
  (radF_lt _).trans (by linarith [l.start.east.radius.1])

lemma height : Height d s.P (f ε) := by
  refine ⟨⟨by linarith [l.cap.1], by linarith [l.cap.2]⟩, ?_, ?_, fun _ => by rw [l.height_def]⟩
  · rw [l.height_def]
    constructor
    · rw [uncurry_curry]; exact (r_cd.sub contDiff_const).div_const _
    · intro t z k; rw [Ground.curry, Ground.curry, f, f, r_per]
  · intro x
    have echo : Function.Periodic r (tx s.P 0) :=
      tiled_echo (by intro y; simp [sp_add])
    rw [l.height_def, f, f, echo]

lemma h_scale' (hx : rad (sp x) ≤ 0.3) :
    d.h x * ε = radF (sp x) - 0.130 := by
  rw [l.height_def, f, r_eq hx, div_mul_cancel₀ _ l.pos.ne']

lemma h_scale (hx : rad (sp x) ≤ d.R) :
    d.h x * ε = radF (sp x) - 0.130 := l.h_scale' (by linarith [l.cap.2])

lemma depth_scale : d.depth * ε = 0.007 := by rw [l.depth, div_mul_cancel₀ _ l.pos.ne']

lemma shadow (hx : x ∈ d.field) : d.h x < 0 ↔ radF (sp x) < 0.130 := by
  rw [← mul_lt_mul_iff_left₀ l.pos, l.h_scale (le_of_lt hx), zero_mul, sub_neg]

lemma start_active (hx : rad (sp x) ≤ d.R) :
    -d.depth < d.h x ↔ 0.123 < radF (sp x) := by
  rw [← mul_lt_mul_iff_left₀ l.pos, neg_mul, l.depth_scale, l.h_scale hx]
  constructor <;> intro <;> linarith

lemma zone : d.active = East.zone s.cap := by
  ext z
  exact ⟨fun h => ⟨(l.start_active (le_of_lt h.1)).mp h.2, l.upper⟩,
    fun h => ⟨l.capped h.1.le, (l.start_active (l.capped h.1.le).le).mpr h.1⟩⟩

lemma closure_active : closure d.active = sp ⁻¹' ke s.cap := by
  have o : IsOpenMap (sp : Sp → V 3) :=
    isOpenMap_snd.comp (txCLE 3).symm.toHomeomorph.isOpenMap
  rw [l.zone]
  change closure (sp ⁻¹' {x | radF x ∈ Ioo _ _}) = _
  rw [← o.preimage_closure_eq_closure_preimage continuous_sp,
    closure_radF_ring_full (by norm_num) (by norm_num) (by linarith [l.start.east.radius.1])]
  rfl

lemma high (hx : sp x ∈ ke s.cap) : -d.depth ≤ d.h x := by
  rw [← mul_le_mul_iff_left₀ l.pos, neg_mul, l.depth_scale, l.h_scale (l.capped hx.1).le]
  linarith [hx.1]

lemma shell : d.shell ⊆ sp ⁻¹' ke s.cap :=
  fun _ hx => ⟨((l.start_active hx.1).mp (by linarith [hx.2, l.deep])).le, l.upper.le⟩

lemma shop : d.shop = shopE s.cap := by
  rw [Deck.shop, Deck.vault, ite_eq_right (by rw [l.rate]; norm_num), shopE]
  congr 1
  funext t
  ext z
  change d.h (tx t z) < 0 ↔ torRadF z < 0.130
  rw [l.height_def, f, div_lt_iff₀ l.pos, zero_mul, sub_neg]
  constructor
  · intro hz
    by_contra! h
    obtain ⟨k, -, e⟩ := torRadF_cube z
    rw [← r_per t z k, r_eq] at hz
    · rw [sp_tx, ← e] at hz
      exact hz.not_ge h
    · rw [sp_tx]
      exact (small_rad (by rw [← e]; linarith)).trans (by norm_num)
  · intro hz
    exact r_le.trans_lt (by simpa)

lemma contained (x : Sp) (hx : -d.depth ≤ d.h x) : sp x ∈ ball (d.R - 0.01) := by
  rw [l.height_def, f, le_div_iff₀ l.pos, neg_mul, l.depth_scale] at hx
  obtain ⟨k, -, e⟩ := torRadF_cube (sp x)
  have hr : 0.123 ≤ r x := by linarith
  exact ⟨k, (small_rad (by rw [← e]; exact hr.trans r_le)).trans_lt
    (by linarith [l.cap.1])⟩

lemma band (hx : rad (sp x) ≤ d.R) (hd : d.h x ∈ Icc (-d.depth - 1) 3) :
    radF (sp x) ∈ Icc (0.123 - ε) (0.130 + 3 * ε) := by
  have lo := mul_le_mul_of_nonneg_right hd.1 l.pos.le
  rw [sub_mul, neg_mul, l.depth_scale, l.h_scale hx] at lo
  refine ⟨by linarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_right hd.2 l.pos.le, l.h_scale hx]

lemma apron (hx : x ∈ closure d.apron) :
    radF (sp x) ∈ Ioo 0.122 0.133 ∧ Sliced (Ha.switched s.u x) := by
  have cl := (isClosed_le rad_sp (continuous_const (y := d.R))).inter
    ((isClosed_Icc (a := -d.depth - 1) (b := 3)).preimage l.height.cd.continuous)
  have hd := closure_minimal (s := d.apron)
    (by exact fun z h => ⟨show rad (sp z) ≤ _ from le_of_lt h.1, Ioo_subset_Icc_self h.2⟩) cl hx
  have r := l.band hd.1 hd.2
  have u : radF (sp x) < 0.133 := by linarith [r.2, l.small]
  exact ⟨⟨by linarith [r.1, l.small], u⟩, (l.portal ⟨r.1, u.le⟩).sliced⟩

lemma rim (hx : x ∈ d.field) (hd : |d.h x| ≤ 1) :
    radF (sp x) ∈ Icc 0.123 0.140 := by
  have hp := abs_le.mp hd
  have hr := le_of_lt (show rad (sp x) < d.R from hx)
  refine ⟨((l.start_active hr).mp (by linarith [hp.1, l.deep])).le, ?_⟩
  exact (l.band hr ⟨by linarith [hp.1, l.deep], by linarith [hp.2]⟩).2.trans
    (by linarith [l.small])

lemma grad_h (hx : x ∈ d.field) :
    grad d.h x = ε⁻¹ • grad (fun y => radF (sp y)) x := by
  have n : d.h =ᶠ[𝓝 x] fun y => ε⁻¹ • (radF (sp y) - 0.130) := by
    filter_upwards [rad_sp.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    rw [← l.h_scale hy.le, smul_eq_mul, inv_mul_eq_div, mul_div_cancel_right₀ _ l.pos.ne']
  rw [grad_congr n, grad_const_smul]
  unfold grad pd
  rw [fderiv_sub_const]

omit l in
lemma sp_normal (hx : sp x ≠ 0) : sp (grad (fun y => rad (sp y)) x) = dir (sp x) := by
  funext i
  change fderiv ℝ (rad ∘ ⇑(spCLM 3)) x (Pi.single i.succ 1) = _
  rw [fderiv_comp (f := ⇑(spCLM 3)) _ (differentiableAt_rad hx) (spCLM 3).differentiableAt,
    (spCLM 3).fderiv]
  change fderiv ℝ rad (sp x) (sp (Pi.single i.succ 1)) = _
  rw [sp_single_succ, fderiv_rad hx, dotProduct_single_one]

lemma normal_ne (hx : x ∈ d.field) (hd : |d.h x| ≤ 1) :
    sp (grad d.h x) ≠ 0 := by
  have hf := (l.rim hx hd).2.trans (by norm_num : (0.140 : ℝ) ≤ 0.175)
  have hr : 0 < rad (sp x) := by linarith [le_rad_of_radF_le hf]
  have ne := rad_pos_iff.mp hr
  rw [l.grad_h hx, grad_radF hf, sp_smul, sp_smul, sp_normal ne]
  exact smul_ne_zero (inv_ne_zero l.pos.ne') (smul_ne_zero (neg_ne_zero.mpr (by positivity))
    (smul_ne_zero (inv_ne_zero hr.ne') ne))

lemma locus : s.east.locus ⊆ {x | x ∈ d.field ∧ 2 ≤ d.h x} := by
  intro x hx
  have hr : radF (sp x) ∈ Ioo 0.138 0.184 := l.start.east.setup.supp hx
  have sm : rad (sp x) < d.R := l.capped (by linarith [hr.1])
  refine ⟨sm, ?_⟩
  rw [← mul_le_mul_iff_left₀ l.pos, l.h_scale sm.le]
  linarith [hr.1, l.small]

end Layout

/-! ## Cutting the expanding field -/

def forward (s : Run θ) (x : Sp) : Ten ℝ :=
  pass x (s.u.uncurry (switchF x))

/-- Recut, before projection. -/
def cloth (s : Run θ) (d : Deck) (x : Sp) : Ten ℝ :=
  if radF (sp x) < 0.130 then d.hem x • forward s x else s.v.uncurry x

namespace Layout

variable (l : Layout s m d ε)
include l

lemma cloth_echo : Function.Periodic (cloth s d) (tx s.P 0) := by
  intro x
  have e : sp (x + tx s.P 0) = sp x := by simp [sp_add]
  have hu := echoed l.start.per_u x
  dsimp only at hu
  simp only [cloth, e, forward, pass_congr e, hu, Deck.hem, l.height.echo _,
    echo_uncurry l.start.per_v x]

lemma agree (hx : 0.123 ≤ radF (sp x)) : cloth s d x = s.v.uncurry x := by
  unfold cloth
  split_ifs with h
  · have hy : sp x ∈ ke s.cap := ⟨hx, by linarith [l.start.east.radius.1]⟩
    rw [hem_one (l.high hy), one_smul, l.start.rim ⟨hx, by linarith⟩]
    rfl
  · rfl

lemma hem_zero (h : rad (sp x) ≤ 0.3) (hx : radF (sp x) < 0.123 - ε) : d.hem x = 0 := by
  apply Real.smoothTransition.zero_iff_nonpos.mpr
  have hd := l.h_scale' h
  have low : d.h x + d.depth ≤ -1 := by
    rw [← mul_le_mul_iff_left₀ l.pos, add_mul, hd, l.depth_scale]
    linarith
  linarith

lemma cloth_cd {k : ℕ} (hk : k + 1 ≤ Q θ) (hx : rad (sp x) ≤ 0.25) :
    ContDiffAt ℝ k (cloth s d) x := by
  rcases lt_or_ge 0.123 (radF (sp x)) with hr|hr
  · exact (l.start.cd_v hk).contDiffAt.congr_of_eventuallyEq
      ((radF_sp.continuousAt.eventually (lt_mem_nhds hr)).mono fun _ hy => l.agree hy.le)
  rcases lt_or_ge (radF (sp x)) (0.123 - ε) with hs|hs
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    have hx : rad (sp x) < 0.3 := by linarith
    filter_upwards [radF_sp.continuousAt.eventually (gt_mem_nhds hs),
      rad_sp.continuousAt.eventually (gt_mem_nhds hx)] with y hy h
    change radF (sp y) < _ at hy
    rw [cloth, ite_eq_left (by linarith [l.pos]), l.hem_zero h.le hy, zero_smul]
  have le : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ _ from le_top)
  have fw : ContDiffAt ℝ k ((fun p : Sp × Ten ℝ => pass p.1 p.2) ∘
      fun x => (x, (s.u.uncurry ∘ switchF) x)) x :=
    ((l.portal ⟨hs, by linarith⟩).pass_cd.of_le le).comp x (contDiffAt_id.prodMk
      ((l.start.cd_u hk).contDiffAt.comp x (contDiff_switchF.of_le le).contDiffAt))
  change ContDiffAt ℝ k (forward s) x at fw
  refine ((l.height.hem (n := k)).contDiffAt.smul fw).congr_of_eventuallyEq ?_
  have hi : radF (sp x) < 0.130 := by linarith
  filter_upwards [radF_sp.continuousAt.eventually (gt_mem_nhds hi)] with y hy
  exact ite_eq_left hy

end Layout
end EastDeck

open EastDeck

structure EastDeck (s : Run θ) (m : Wedge.Mold) (b : Beam) (d : Deck) (ε : ℝ) : Prop
    extends Layout s m d ε where
  period : d.P = s.P
  setup : d.setup = s.east
  dial : d.ξ = s.xi
  beam : d.beam = b
  dressed : Dressed d s.P (level θ) (cloth s d)
  ready_v : Ha.Ready d.γ (ke s.cap) s.v

lemma Start.east_deck [PanelAPI] [ClipAPI] (h : Start s m) : ∃ d ε, EastDeck s m b d ε := by
  obtain ⟨ε, ⟨g, pos⟩, small⟩ :=
    (((h.margin.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).and
      ((gt_mem_nhds (by norm_num : (0:ℝ) < 0.001)).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < ε at pos
  change ε < 0.001 at small
  have hp : 0 < s.P := by linarith [h.period]
  obtain ⟨γ, hγ⟩ := (ClipAPI.eventually_ready (isCompact_ke _)
    (h.cd_v h.least.room).continuous hp h.per_v h.east.good).exists
  let pre : Deck := ⟨s.cap, f ε, 0.007 / ε, s.P, b, s.east, 1, γ, s.xi, 0⟩
  let d := {pre with u := dress s.cap 0.25 (cloth s pre)}
  have l : Layout s m d ε := ⟨h, pos, small, rfl, rfl, rfl, rfl,
    fun hx => (g _ ⟨hx.1, by linarith [hx.2]⟩).1⟩
  exact ⟨d, ε, l, rfl, rfl, rfl, rfl,
    dressed hp l.height.radius (by linarith [l.cap.2] : d.R < 0.25) (by norm_num)
      (fun _ => l.cloth_cd h.least.room) l.cloth_echo rfl, hγ⟩

namespace EastDeck

variable (e : EastDeck s m b d ε)
include e

lemma scene (ξ : Dial) : d.scene ξ = s.east.expand ξ := by
  rw [Deck.scene, e.rate, e.setup]
  rfl

lemma reference (hx : sp x ∈ ke s.cap) : d.u.uncurry x = s.v.uncurry x :=
  (e.dressed.core (e.capped hx.1).le).trans (e.toLayout.agree hx.1)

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
  · intro w; rw [e.rate] at w; norm_num at w
  · intro x hx hd
    rw [e.toLayout.grad_h hx]
    exact (e.studio.rim x (e.toLayout.rim hx hd)).smul (inv_pos.mpr e.pos)

omit e in
def EastLight (s : Run θ) (b : Beam) :=
  ∃ (site : Cal.Site) (w : Beam),
    EqOn site.e (met s.v) (sp ⁻¹' ke s.cap) ∧
    Ray.LitSky (θ := θ) ⟨s, site⟩ w b

lemma rays (light : EastLight s b) :
    d.beam.Road d.active d.plusCollar d.baseA d.P (level θ) (Tiny (level θ)) := by
  obtain ⟨_, _, mantle, sky⟩ := light
  have hi : level θ ≤ θ.L ^ 2 := by
    unfold level East.target fuel W
    upar at e.start.valid.tower
  have sub : d.plusCollar ⊆ d.apron :=
    fun _ hx => ⟨hx.1.1, by linarith [hx.1.2], hx.2⟩
  rw [e.beam, e.period]
  refine sky.road ((by decide : 10^9 ≤ 100*W).trans e.start.least.large) hi
    (fun _ hx => le_trans (by norm_num) (e.in_ke hx).1) (fun _ hx => hx.1)
    (fun _ hx => (e.apron (closure_mono sub hx)).1.2.trans (by norm_num)) ?_
  intro x hx
  have k := e.in_ke hx
  rw [Ray.beamSymbol, mantle k, ← e.met_eq k]
  exact Reduced.psym_decode _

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
  refine (congrArg _ (e.state (Ha.clip d.γ) hx)).trans ?_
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

open Branching.Gear SmoothBranching.Gear SmoothBranching.Bichar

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

lemma room : 1001 * (East.reserve θ + W) < 1000 * θ.S := by
  unfold East.reserve Turf.pitch Turf.sound Turf.cash W
  upar at e.start.valid.tower

variable [ClipAPI]

lemma rated [ThermostatAPI] [ThermalLaw] (guard : Guard θ s.east s.xi s.cap d.u s.P) :
    d.Rated (East.reserve θ) := by
  obtain ⟨_, hv, z⟩ := guard.zephyr
  have w := z.mono hv.le
  have j : (2:ℝ) ≤ θ.S := by exact_mod_cast (show 2 ≤ θ.S by upar at e.start.valid.tower)
  have hz : (1.001:ℝ) / θ.S ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  unfold Deck.Rated Deck.lc
  rw [e.scene, e.period, e.dial]
  refine ⟨_, _, -1, e.toLayout.shell, e.toLayout.closure_active.ge, w, ?_,
    le_rfl, by positivity, ?_⟩
  · have hp : (s.east.expand s.xi).paint = Paint.basic (- -1) := by rw [neg_neg]; rfl
    refine rate_congr (e.arch.season.rates guard.damped.dry hp w hz le_rfl (by norm_num)).1
      (e.arch.season.period.lc _ e.arch.periodic) ?_
      (fun _ hx => (e.clip_match _ e.ready).lc (e.ready _ _ hx))
    exact (ClipAPI.lin_cd d.γ).continuous.comp
      ((e.arch.shape1.env (k := 0) _ _).cd.continuous.prodMk (Archway.ct (e.arch.cd.j2 (k := 0))))
  · have room : (1001:ℝ) * (East.reserve θ + W : ℝ) < 1000 * θ.S := by exact_mod_cast e.room
    rw [div_mul_eq_mul_div]
    rw [add_comm, ← sub_eq_add_neg, sub_neg, div_lt_one (by linarith)]
    linarith

/-!
## Stability

The two ancient-wave uniqueness tests agree. This uses the exact
identification of inner regions. Tests on the ball vs. tests on the
expanding chamber are equivalent by inner vanishing, locality there (the
actuator avoids the inner collar), and clip matching: see `East.zero_iff`.
-/

lemma test (h : Archway.East d.γ s.cap s.P s.east ξ u k) {w : State}
    (hw : (Wave 32 (Iic 0)).mem w) (cw : w.Class 2 (Iic 0)) (fit : (shopE s.cap).FitsOn (Iic 0) w) :
    (∀ t ≤ 0, ∀ x ∈ d.center, d.dF ξ u w 0 t x = 0) ↔
      (∀ t ≤ 0, ∀ x ∈ ke s.cap, (s.east.expand ξ).dF u w t x = 0) := by
  have scr := Archway.screen_of_wave Archway.past_span hw cw
  unfold Deck.dF
  rw [e.scene]
  constructor
  · intro f t ht y hy
    exact (h.core.matchClip.deval (h.ready _ _ hy)).symm.trans (f t ht _ (e.capped hy.1))
  · have clear : Archway.Clear 0.123 w (Iic 0) :=
      Archway.clear_of_safe cw ⟨by norm_num, by norm_num⟩ fun _ ht _ hx =>
        (fit _ ht).1.2 _ (ballE_mono (by norm_num : (0.123 : ℝ) ≤ 0.130) hx)
    exact fun f _ ht _ _ => (h.zero_iff scr clear).mpr f _ ht _ trivial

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

lemma expanding [ThermalLaw] [PanelAPI] (light : EastLight s b)
    (g : Guard θ s.east s.xi s.cap d.u s.P) :
    Expanding s d := by
  have pos : 0 < d.rate := e.rate ▸ zero_lt_one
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
    contained := fun _ => l.contained
    inside := fun h => False.elim (pos.not_ge h)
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
    road := e.rays light
    west_valid := fun h => False.elim (pos.not_ge h)
    stable := e.stable g
    climate := .inr (e.rated g) }
  exact ⟨⟨e.start.least.base, firm⟩, e.radius, e.period, e.rate, e.dial, e.setup, l.zone,
    fun _ => l.shadow, fun _ => l.apron, e.active, fun _ => e.switched, e.guarded g⟩

end EastDeck

lemma Start.expanding [ClipAPI] [PanelAPI] [Extension.Stability] [ThermostatAPI]
    [Gear.ThermalLaw] [Wiring.API] [Gear.ZephyrAPI] (h : Start s m)
    (light : EastLight s b) (per : s.v.Per univ) :
    ∃ d, Expanding s d ∧ d.beam = b ∧ Plays s d (East.target θ) eastCol := by
  obtain ⟨d, _, e⟩ := h.east_deck (b := b)
  exact ⟨d, e.expanding light (e.base_guard per), e.beam, e.plays⟩

/-- On the extended rim the cylinder covers both sides of the switch,
so the symbol input to WKB still agrees with that of the fleet. -/
lemma WestSymbol.eq {a : Sp → Mat 4 4} (sym : WestSymbol s m a x) {site : Cal.Site}
    (i : EqOn site.i (met s.u) (sp ⁻¹' ki))
    (e : EqOn site.e (met s.v) (sp ⁻¹' ke s.cap)) (cap : 0.193 ≤ s.cap) :
    a x = Ray.beamSymbol site.i x := by
  rcases le_or_gt (rad (sp x)) 0.133 with hx|hx
  · rw [sym.inner hx, Ray.beamSymbol, i hx]
    exact Reduced.psym_decode _
  obtain ⟨p, ax⟩ := sym.outer (by linarith)
  have hb : OnBelt (rad (sp x)) := ⟨by linarith, by linarith [sym.rim]⟩
  have hy : switchI x ∈ sp ⁻¹' ke s.cap := by
    change radF (sp (switchI x)) ∈ Icc _ _
    rw [radF_switchI hb]
    exact ⟨by linarith, by linarith [sym.rim]⟩
  have ge := Cyl.ge_eqP site.shell.g (x := switchI x) (by rwa [radF_switchI hb])
  rw [switchF_switchI hb, ← neg_mul] at ge
  have eq := p.switchMat_repass.trans ((e hy).symm.trans ge)
  have det := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr p.det_jac)
  have un : Reduced.decode (back s x) = site.i x :=
    ((Matrix.isUnit_transpose _).mpr det).mul_right_inj.mp
      (det.mul_left_inj.mp (smul_right_injective _ (Real.exp_ne_zero _) eq))
  rw [ax, Reduced.psym_decode, un]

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

variable {e : Env} {s : Show e.θ} {m : Wedge.Mold} {b : Next.Beam}
variable [SiteCore] [SiteData] [Cusp.Engine]

lemma start (deck : Decking e false s)
    (built : m.Built s.ref)
    (locus : s.setup.locus ⊆ m.cap (-2)) :
    Start s.toRun m := by
  have u := deck.duet.union
  have st := deck.duet.story
  have pl := deck.duet.play
  have ref : Mantle s.toRun m s.ref :=
    ⟨rfl, rfl, fun _ hx => st.mantle.i _ hx, built⟩
  refine ⟨pl.valid, pl.one, u.cipher, ?_, pl.studio.good, pl.studio.out, u.studio, u.pairing,
    deck.duet.shielded.east.guard, ?_, ?_, pl.toLive.period, u.period, ⟨_, ref⟩,
    locus⟩
  · intro t x hx
    have z := pl.zero t hx
    rwa [Take.F, deck.cues.k, He.Damp.op_off, add_zero, pl.shrink] at z
  · obtain ⟨_, h⟩ := pl.sound
    exact ⟨_, Iso_of_le h (by unfold Q Turf.sound; upar at pl.valid.tower)⟩
  · obtain ⟨_, h⟩ := u.iso
    exact ⟨_, Iso_of_le h (by unfold Q Turf.pitch Turf.sound Turf.cash; upar at pl.valid.tower)⟩

lemma light [HeaderFace] (deck : Decking e false s)
    (built : m.Built s.ref)
    {n : ℕ} {f : Ray.Fleet n}
    (safe : Ray.Safe f e.farm s.site.shell b (Q e.θ))
    (g : f.g = s.site.i) (p : f.P = s.P) (r : f.radI = 0.134) :
    WestLight s.toRun m b := by
  have st := deck.duet.story
  intro q hq A B a rep sub sym
  rw [← p] at rep ⊢
  refine safe.jacket.west_road hq rep sub ?_ ?_
  · intro x hx
    have hf := (sym x hx).away
    have h := st.posture.header
    have gap : 0 < s.site.shell.sheet.gap x := by
      obtain ⟨_, pos, k⟩ := built.margin
      exact pos.trans (lt_of_not_ge fun h => by linarith [k x h])
    have ext : x ∈ f.exterior := by
      refine safe.full.exterior_of fun hc => ?_
      have rad := (safe.tube (subset_closure hc)).trans h.farm.rho_lt
      have lo := (h.front.band (x 0) (SmoothBranching.angle (sp x))).1
      exact (sub_pos.mp gap).not_gt ((rad.trans (by norm_num : (1e-3 : ℝ) < 0.0995)).trans lo)
    have off : x ∉ Ray.source s.site.shell := by
      intro src
      change sp x = (s.site.shell.red (x 0)).1 at src
      rw [← tx_sp x, src] at gap
      exact gap.ne' (h.setting.valid.gap_pt _ _)
    exact ⟨show rad (sp x) < f.radI by rw [r]; exact (sym x hx).rim, ext, off⟩
  · intro x hx
    rw [g]
    exact (sym x hx).eq (fun _ hx => st.mantle.i _ hx) (fun _ hx => st.mantle.e _ hx)
      deck.duet.union.studio.radius.1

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
  Expanding (show0 e).toRun d ∧ d.beam = Ray.eastSky (show0 e) (Suit.beam e) ∧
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
  have r := World.valid he
  have h := start d grow.built (fun _ hx => (grow.locus hx).1)
  have w : GoodWest e (west e) :=
    Classical.epsilon_spec (h.shrinking (light d grow.built r.safe rfl rfl rfl))
  have a : GoodEast e (east e) :=
    Classical.epsilon_spec (h.expanding
      ⟨_, _, fun _ hx => d.duet.story.mantle.e _ hx, r.sky⟩ d.duet.union.per)
  refine ⟨w.1, a.1, ?_, col w.2, col a.2.2⟩
  rw [w.1.beam, a.2.1]
  exact r.sky

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.Wizard.Work.makeWizard
  Stabilization.Branching.Stab.Laser.Next.Wizard.Work.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Wizard.Work
