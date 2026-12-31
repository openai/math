module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Actual
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Mist
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

open scoped Names

open_stabilization_methods

/-!
# Physical haze bookkeeping and nested masks

Compare Ho2–Ho5. Moving from the optics on the lab (the covered
interior away from collisions) and the exterior estimates,
we have enough to split layer-wise wherever there's single-beam
optics. This includes the transition region for the new fake:
there we use a definite, echo-compatible choice of layer from the
lab splitting, on the overlap with two fixed nested masks.
Their supports are between collision on one side and the old dirt, port,
and requested reserve on the other.
Thus the cases on the `lens` (open vacuum stage) reduce to
the slow or single-cutoff criteria.

The fake co-varies with the actual tuned station on the old dirt,
using the strong bare estimates there. These are available on
both sides: via projected west lab estimates and, in a rear neighborhood
in the expanding chamber, via exact agreement with the slow trace used
for the firewall. The resulting header keeps the reservations for the reach
arcs. `Crossings` (imported here) reads such a header and finishes
the geometry.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open _root_.Filter _root_.Set Branching.Ultra SmoothBranching.Ultra
open Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.EAlg SmoothBranching.EAlg Port.Control Port.Control.Base
open Album.Base (zero beam venue)
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances

open Cal Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

section
open scoped SmoothBranching.Ultra.Grow
variable {x : V 4} {y : Hy (V 4)} {u : Hy Fabric} {n : ℕ}

lemma Lull.puff (h : Lull n u y) : Puff n 1 u y :=
  Puff.iff.mpr ⟨h.cd, by ugrow [h.bound, pulse.σ_sub, pulse.a_sub]⟩

lemma columns_puff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {L : P →ₗ[ℝ] Fabric} {p : Hy P} {q}
    (h : ∀ v, ContDiff ℝ n (L v)) (hy : Near (𝓝 x) y) (hq : Near (𝓝 q) p) :
    Puff n 1 (pulse.σ • L p) y := by
  have joint : ContDiff ℝ n (fun z : V 4 × P => L z.2 z.1) := by
    let b := Module.finBasis ℝ P
    have r (v : P) (y : V 4) :
        ∑ j, b.coord j v • L (b j) y = L v y := by
      simpa only [map_sum, map_smul, Finset.sum_apply] using! congrFun (congrArg L (b.sum_repr v)) y
    conv => arg 3; intro z; rw [← r]
    exact ContDiff.sum fun j _ =>
      ((b.coord j).toContinuousLinearMap.contDiff.comp contDiff_snd).smul ((h _).comp contDiff_fst)
  have j : JetAt pulse.sub n 1 (L p) y :=
    ((JetAt.of_near contDiffAt_id hy).prodMk
      (JetAt.const (JetAt.of_near (k := 0) contDiffAt_id hq).val)).comp_left
      (JetAt.of_near joint.contDiffAt (hy.prodMk hq)) (.const _)
  exact ⟨_, by ugrow [pulse.σ_sub, pulse.a_sub], j.const_smul (c := pulse.σ) .rfl⟩

lemma exterior_layer {U : Set (V 4)} {v : Hy Fabric} {w : Fabric}
    (hg : Next.Haze U n (u - w)) (hn : 60 ≤ n) (hx : U ∈ 𝓝 x)
    (hc : ContDiff ℝ 60 w) (hp : ∀ y : Hy (V 4), Near (𝓝 x) y → Puff 60 1 (v-u) y)
    (hv : Ev (ContDiff ℝ 60 v)) :
    ∃ l : Hy Fabric, ∀ y : Hy (V 4), Near (𝓝 x) y → Mild x y w l v := by
  obtain ⟨g, hg⟩ := hg.split
  use v - (u-w-g)
  intro y hy
  obtain ⟨cd, pg, po⟩ := hg y (hy.mem hx)
  refine ⟨⟨hy, hc.contDiffAt, ?_⟩, ?_, hv.mono fun h => h.contDiffAt⟩
  · have : Puff n 1 g y := Puff.iff.mpr ⟨cd.mono fun h => h.2, pg⟩
    refine ((hp y hy).add (this.of_le hn)).congr (.of_forall ?_)
    intro
    refine Filter.EventuallyEq.of_eq ?_
    change v - (u - w - g) - w = v - u + g
    abel!
  simp only [sub_sub_cancel]
  refine Puff.of_le (Puff.iff.mpr ⟨?_, po⟩) hn
  filter_upwards [cd] with i cd
  change ContDiffAt ℝ n ((u-w-g) ∘ fun z : V 4 => y + pulse.K⁻¹ • z) 0
  refine ContDiffAt.comp 0 ?_ (contDiffAt_const.add
    (show ContDiffAt ℝ n ((fun _ : V 4 => pulse.K⁻¹) • (id : V 4 → V 4)) 0 from
      contDiffAt_const.smul contDiffAt_id))
  rw [smul_zero, add_zero]
  exact cd.1.sub cd.2
end

/-! ## Local physical placement of a layer -/

def plate (c : Ch) (z : V 4 × Ten ℝ) :=
  ten (pull (Reduced.decode z.2) (frame c z.1)⁻¹)

lemma plate_cd (c) : ContDiff ℝ ∞ (plate c) := by
  have hi := (contDiff_frame c).matrix_inv (frame_det c)
  exact ten.contDiff.comp ((contDiff_iff_contDiffAt.mpr fun _ => Reduced.decode_cd
    contDiff_snd.contDiffAt).pull (hi.comp contDiff_fst))

def image (c : Ch) (u : Fabric) : Fabric :=
  fun z => plate c (coords c z, u (coords c z))

lemma image_eq {c u x} (hx : x ∈ dom c) {g : Fabric}
    (he : back c g (coords c x) = Reduced.decode (u (coords c x))) :
    image c u x = g x := by
  simp only [image, plate, ← he, back, place_coords hx, pull_pull_inv _ (frame_det _ _), met, ten_mat]

section
variable {c : Ch} {x : V 4} {y : Hy (V 4)}
    {g₀ u₀ : Fabric} {l g u : Hy Fabric}

/-- Chart relation in a neighborhood. -/
structure Aimed (c : Ch) (x : V 4) (g₀ u₀ : Fabric) (g u : Hy Fabric) : Prop where
  chart : x ∈ dom c
  frame : ∃ U ∈ 𝓝 x, EqOn g₀ (image c u₀) U ∧ Ev (EqOn g (image c u) U)

namespace Aimed

variable (h : Aimed c x g₀ u₀ g u)
include h

lemma base : g₀ =ᶠ[𝓝 x] image c u₀ :=
  let ⟨_, hx, he, _⟩ := h.frame
  Eventually.mono hx fun _ hz => he hz

lemma played (hy : Near (𝓝 x) y) : Ev (g =ᶠ[𝓝 y] image c u) :=
  let ⟨_, hx, _, he⟩ := h.frame
  (he.and (hy.ev (eventually_eventually_nhds.mpr hx))).mono fun h => h.2.mono fun _ hz => h.1 hz

lemma mild (hy : Near (𝓝 x) y)
    (hm : Mild (coords c x) (coords c y) u₀ l u) :
    Mild x y g₀ (image c l) g :=
  (((Mild.of_slow (SlowAt.refl contDiffAt_id hm.slow.near)).prodMk hm |>.post
    (((plate_cd c).of_le (by decide)).contDiffAt) |>.pull
    ((contDiffAt_coords h.chart).of_le (by decide)) hy)).congr h.base (.of_forall .rfl) (h.played hy)

lemma slower {n} (hy : Near (𝓝 x) y)
    (hm : SlowAt n (coords c x) (coords c y) u₀ l) :
    SlowAt n x y g₀ (image c l) :=
  (((SlowAt.refl contDiffAt_id hm.near).prodMk hm |>.post
    (((plate_cd c).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) |>.pull
    ((contDiffAt_coords h.chart).of_le (WithTop.coe_le_coe.mpr le_top)) hy)).congr h.base (.of_forall .rfl)

end Aimed
end

def lens := X
lemma lens_open : IsOpen lens := isOpen_X

lemma local_lat {x} (hx : x ∈ domI ∧ rad (sp (toI x)) < 0.196) :
    lat x < cut 0.196 := by
  by_contra! he
  exact hx.2.not_ge ((le_lat_ofI (radiusAt_half.le.trans (by norm_num))).mp (by rwa [ofI_toI hx.1]))

lemma tunnel_vac [GeometryAPI] {g : Fabric} (hv : Render.Vac (cutAll 0.196) g)
    (hg : Cyl.Base g) (hc : IsCd 2 g) {x} (hx : x ∈ lens) :
    Coord.ricci (met g) =ᶠ[𝓝 x] 0 := by
  filter_upwards [lens_open.mem_nhds hx] with z hz
  have h : z ∈ X := hz
  have he := hv z ⟨h, Render.lat_lt_full (cutAll_pos _) hz⟩
  rw [Render.grav, puncture_eq _ h, Render.rj2, ein_scale_zero] at he
  have hh := (ein_zero (hc.contDiffAt h) (hg.good z h).det_ne _).mp
    (smul_eq_zero.mp he |>.resolve_left (pow_ne_zero _ (rad_pos_iff.mpr h).ne'))
  rw [zero_smul] at hh
  exact hh

/-! ## Nested masks (in I coordinates) -/

section
variable [Base] [Layout]

def refuge (e : Env) :=
  {x | rad (sp x) < e.farm.rho} \ ((baseShell e).dirty ∪ port e)

structure Masks (e : Env) (α β : V 4 → ℝ) : Prop where
  cα : ContDiff ℝ ∞ α
  cβ : ContDiff ℝ ∞ β
  pα : Function.Periodic α (tx (baseShell e).P 0)
  pβ : Function.Periodic β (tx (baseShell e).P 0)
  hot : smoke e ⊆ lit β
  nested : tsupport β ⊆ lit α
  safe : tsupport α ⊆ refuge e

omit [Port.Control.Base] [Layout] in
lemma Masks.lit_mem {α x} (hx : x ∈ lit α) : x ∈ tsupport α :=
  subset_closure (Function.mem_support.mpr (by rw [(lit_one hx).self_of_nhds]; exact one_ne_zero))

lemma Masks.core {e α β} (m : Masks e α β) :
    tsupport β ⊆ tsupport α :=
  fun _ hx => subset_closure (Function.mem_support.mpr
    (by rw [(lit_one (m.nested hx)).self_of_nhds]; exact one_ne_zero))

end

/-! ## Physical masks and their echoes -/

open Classical in
def tag (α : V 4 → ℝ) (x : V 4) := if x ∈ domI then α (toI x) else 0

lemma tag_eq {x} (α) (hx : x ∈ domI) : tag α x = α (toI x) := ite_eq_left hx

lemma tag_cd {x} {α} (hc : ContDiff ℝ ∞ α) (hx : x ∈ domI) :
    ContDiffAt ℝ ∞ (tag α) x :=
  (hc.contDiffAt.comp x (contDiffAt_toI hx)).congr_of_eventuallyEq
    ((isOpen_domI.eventually_mem hx).mono fun _ hx => tag_eq α hx)

lemma tag_near {α r} {x} (hx : x ∈ domI) (h : α =ᶠ[𝓝 (toI x)] r) :
    tag α =ᶠ[𝓝 x] (r ∘ toI) :=
  ((isOpen_domI.eventually_mem hx).and
    ((contDiffAt_toI hx).continuousAt.eventually h)).mono fun _ h => (tag_eq α h.1).trans h.2

lemma dy_interior (p : ℤ) {x} (hx : x ∈ domI) :
    dy (-p) x ∈ domI ∧ toI (dy (-p) x) = toI x + tx (Cyl.shift p) 0 := by
  have he := place_shift .i (toI x) (Cyl.shift p)
  simp only [place, ofI_toI hx, Ch.sgn, neg_mul, one_mul, ← shift_neg, exp_shift] at he
  change _ = dy (-p) x at he
  rw [← he]
  exact ⟨ofI_mem _, toI_ofI _⟩

lemma tag_back {p : ℤ} {α} (hp : Function.Periodic α (tx (Cyl.shift p) 0)) (x) :
    tag α (dy (-p) x) = tag α x := by
  by_cases hx : x ∈ domI
  · have ⟨hd, he⟩ := dy_interior p hx
    rw [tag_eq α hx, tag_eq α hd, he, hp]
  have hd : dy (-p) x ∉ domI := fun he => hx (dy_neg_dy (-p) x ▸ (dy_interior (-p) he).1)
  simp [tag, hd, hx]

lemma tag_lit {x : V 4} {y : Hy (V 4)} {χ} (hd : x ∈ domI) (hx : toI x ∈ lit χ) (hy : Near (𝓝 x) y) :
    Ev (tag χ =ᶠ[𝓝 y] 1) :=
  hy.ev (eventually_eventually_nhds.mpr (tag_near hd (lit_one hx)))

/-! ## Survey: layers -/

variable [Cal.SiteCore] [Cal.SiteData] [Cusp.Engine] [Base] [Layout] [Layout.Suit]
    [Booth] [Keys] [Keys.Index] [Album.Base]
    [Piano] [Fill.Rim] [Fill.Data] [Next.West] [Tracks] [CutD] [FixM] [Next.East] [Door] {e : Cal.Env}
namespace Survey
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.UPar

variable {a : AirRoll e} {p : Hy (Cue e)} (h : Survey e a p)
include h
local notation "act" => actual e p
local notation "s₀" => baseShell e
local notation "sh" => show0 e
local notation "d" => run e p
set_option quotPrecheck false in
local notation "u₀" => (sh).u.uncurry
set_option quotPrecheck false in
local notation "v₀" => (sh).v.uncurry
set_option quotPrecheck false in
local notation "u₁" => (d).u.uncurry
set_option quotPrecheck false in
local notation "v₁" => (d).v.uncurry
local notation "lab₀" => lab e (Fill.rim e)
local notation "j₀" => e.farm.j

lemma js : 60 ≤ j₀ := by unfold Farm.j; upar at h.play.valid.tower

lemma display_hi : j₀ ≤ e.θ.display := by
  unfold Farm.j Turf.display Turf.xt; upar at h.play.valid.tower

lemma js_depth : j₀ ≤ depth e :=
  h.display_hi.trans (by unfold Turf.display depth; omega)

lemma depth_lo : 60 ≤ depth e := h.js.trans h.js_depth

lemma haze_hi : 60 ≤ e.θ.L - 50 := by upar at h.play.valid.tower

lemma view : (60 : ℕ∞ω) ≤ e.θ.display := le_trans (by decide) h.display_lo

lemma haze_e {x} (hx : Next.East.zone (sh).cap ∈ 𝓝 x) :
    ∃ l : Hy Fabric, ∀ y : Hy (V 4), Near (𝓝 x) y → Mild x y v₀ l v₁ := by
  refine exterior_layer (u := v₁) (h.scope.haze _ h.disk) h.haze_hi hx (h.cd₀v.of_le h.view)
    (fun _ _ => ?_) (h.cd_v.mono fun hc => hc.of_le h.view)
  simp; exact Puff.zero (.of_forall zero_lt_one)

lemma haze_w {x} (hx : Next.West.zone (Fill.rim e) ∈ 𝓝 x) :
    ∃ l : Hy Fabric, ∀ y : Hy (V 4), Near (𝓝 x) y → Mild x y u₀ l u₁ := by
  obtain ⟨_, g⟩ := h.film
  have hp := h.tilt.lt _ h.disk
  refine exterior_layer (u := ((Next.West.arc e).fn ((post e).fn p)).u.uncurry)
    (g.west.scope.haze _ hp) h.haze_hi hx (h.cd₀u.of_le h.view)
    (fun y hy => ?_) (h.cd_u.mono fun hc => hc.of_le h.view)
  refine ((shadow_lull (h.fixed.base _ h.disk) h.level y).puff.of_le h.depth_lo).congr ?_
  filter_upwards [g.piano.fn _ hp, hy.ev (eventually_eventually_nhds.mpr hx)] with i he hz
  exact hz.mono fun z hz => congrArg (_ - ·) (he.u hz.1.le).symm

def shade : Hy Fabric := u₁ - h.projected.choose.1 p

variable {x : V 4} {y : Hy (V 4)}

lemma backing_slow (hy : Near (𝓝 x) y) :
    SlowAt (depth e) x y u₀ ((preview (post e) (leader e)).1 p) := by
  obtain ⟨_, hp⟩ := Disk.near (h.tilt.lt _ h.disk)
  refine ⟨hy, h.base_cd.contDiffAt, ?_⟩
  rw [h.leader_eq]
  simpa only [preview, backing, add_sub_cancel_left] using columns_puff h.columns_cd hy hp

lemma shade_slow (hy : Near (𝓝 x) y) (hx : Ev (y ∈ lab₀)) :
    SlowAt (depth e) x y u₀ h.shade := by
  refine (h.backing_slow hy).close
    ((h.projected.choose_spec.split.clean h.disk hx).val.puff.congr (.of_forall ?_))
  intro
  exact Filter.EventuallyEq.of_eq (sub_right_comm _ _ _)

lemma shade_mild (hx : x ∈ lab₀) (hy : Near (𝓝 x) y) :
    Mild x y u₀ h.shade u₁ := by
  have hx := hy.mem (h.stock.open_lab.mem_nhds hx)
  refine ⟨(h.shade_slow hy hx).of_le h.depth_lo, ?_,
    h.cd_u.mono fun hc => (hc.of_le h.view).contDiffAt⟩
  simpa only [shade, sub_sub_cancel] using h.projected.choose_spec.split.wisp h.disk hx

lemma shade_echo :
    Ev (∀ x ∈ lab₀, h.shade (x + tx (s₀).P 0) = h.shade x) := by
  filter_upwards [h.projected.choose_spec.split.shift h.disk, h.playfield.per h.disk] with i he hp x hx
  rw [← h.period_eq]
  exact congrArg₂ (· - ·) (hp x) (he x hx)

lemma bare (hx : x ∈ lab₀) (hl : x ∉ closure (lanes e)) (hy : Near (𝓝 x) y) :
    SlowAt 60 x y u₀ u₁ := by
  refine (h.shade_mild hx hy).slow.congr .rfl ?_
  have hx := hy.mem (h.stock.open_lab.mem_nhds hx)
  exact ((h.projected.choose_spec.split.snooze h.disk hx).resolve_right
    (fun he => hl (he.shadow hy))).mono fun he => he.mono fun z hz =>
      (sub_eq_self.mpr hz.1).symm

lemma inner_cap [HeaderFace] (hx : rad (sp x) < e.farm.rho) :
    x ∈ (Fill.rim e).cap 0 := by
  have hs : (sheet e).gap x ≤ 0 :=
    sub_nonpos.mpr (((hx.trans h.rho_lt).le.trans (by norm_num)).trans
      (h.header.front.band _ _).1.le)
  obtain ⟨_, hp, hm⟩ := h.stock.built.margin
  exact (hm _ (hs.trans hp.le)).trans (by norm_num)

attribute [local instance] makeThreats

lemma dirty_lab [HeaderFace] (hx : x ∈ (s₀).dirty) : x ∈ lab₀ :=
  ⟨h.inner_cap (h.header.clean hx), h.layout.safe.clean_collision.symm.notMem_of_mem_left hx⟩

lemma dirty_slow [HeaderFace] (hx : x ∈ (s₀).dirty) (hy : Near (𝓝 x) y) :
    SlowAt 60 x y u₀ u₁ :=
  h.bare (h.dirty_lab hx) (h.layout.safe.clean.symm.notMem_of_mem_left hx) hy

/-! ## Split on the physical chart -/

lemma i_aim (hx : x ∈ dome) : Aimed .i x (s₀).g u₀ act u₁ where
  chart := hx.1
  frame := ⟨dome, open_dome.mem_nhds hx,
    fun _ hz => Eq.symm (image_eq hz.1 (h.mantle.i _ hz.2.le)),
    h.mantle_air.mono fun h _ hz => Eq.symm (image_eq hz.1 (h.i _ hz.2.le))⟩

lemma e_aim (hd : x ∈ domD)
    (hx : Next.East.zone (sh).cap ∈ 𝓝 (toF x)) :
    Aimed .f x (s₀).g v₀ act v₁ where
  chart := hd
  frame := ⟨domD ∩ toF ⁻¹' Next.East.zone (sh).cap,
    inter_mem (isOpen_domD.mem_nhds hd) ((contDiffAt_toF hd).continuousAt hx),
    fun _ hz => (image_eq hz.1 (h.mantle.e _ ⟨hz.2.1.le, hz.2.2.le⟩)).symm,
    h.mantle_air.mono fun h _ hz => (image_eq hz.1 (h.e _ ⟨hz.2.1.le, hz.2.2.le⟩)).symm⟩

lemma bare_image [HeaderFace] (hd : x ∈ domI) (hx : toI x ∈ (s₀).dirty) (hy : Near (𝓝 x) y) :
    SlowAt 60 x y (s₀).g act := by
  have hi : x ∈ dome := ⟨hd, (show rad (sp (toI x)) < _ from h.header.clean hx).trans
    (h.rho_lt.trans (by norm_num))⟩
  exact ((h.i_aim hi).slower hy
    (h.dirty_slow hx (hy.map_nhds (contDiffAt_toI hd).continuousAt))).congr .rfl
    ((h.i_aim hi).played hy)

section

lemma depth_east : 60 ≤ Firewall.depth e := by
  unfold Firewall.depth; upar at h.play.valid.tower

variable [HeaderWorld] [HeaderFace]

lemma east_clean (hx : rad (sp x) < 0.001) (hy : Near (𝓝 x) y) :
    SlowAt 60 x y v₀ v₁ := by
  obtain ⟨q, hq⟩ := Disk.near (h.tilt.lt _ h.disk)
  obtain ⟨g, l, eq⟩ := h.slow (h.scope.fn _ h.disk)
  have safe [UIdx] (hm : 0 < margin) {z} (hz : rad (sp z) < 0.001) :
      z ∈ Firewall.clean s₀ margin := by
    refine sub_nonpos.mpr ?_ |>.trans_lt hm
    rw [sp_revT]
    exact hz.le.trans ((by norm_num : (0.001:ℝ) ≤ _).trans (h.header.rev.front.band _ _).1.le)
  have hy' := (continuous_rad.comp continuous_sp).continuousAt (gt_mem_nhds hx)
  have hi := l y ((hy.mem hy').mono fun h =>
    (lt_radF_iff (by norm_num) (by norm_num)).mpr (lt_trans h (by norm_num [rflip])))
  let L : Cue e →ₗ[ℝ] Fabric :=
    { toFun := fun q => (eCols e q).uncurry
      map_add' := fun x y => congrArg Ground.uncurry (map_add (eCols e) x y)
      map_smul' := fun r x => congrArg Ground.uncurry (map_smul (eCols e) r x) }
  have hc (v) : ContDiff ℝ (60:ℕ) (L v) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      (h.east_cols v).2.of_le h.depth_east z trivial
  refine ⟨hy, (h.cd₀v.of_le h.view).contDiffAt,
    ((hi.of_le h.depth_east).puff.add (columns_puff hc hy hq)).congr ?_⟩
  filter_upwards [eq, margin_pos, hy.ev (eventually_eventually_nhds.mpr hy')] with i he hm hz
  rw [← h.base_v]
  exact hz.mono fun z hz => sub_eq_iff_eq_add.mp <| by
    rw [Pi.sub_apply, sub_sub]
    exact he (safe hm hz)

lemma east_recovery (hx : 0.123 < radF (sp x)) (hd : ¬ (s₀).g =ᶠ[𝓝 (ofF x)] (s₀).f)
    (hy : Near (𝓝 x) y) :
    SlowAt 60 x y v₀ v₁ := by
  refine h.east_clean ?_ hy
  by_contra! hlo
  have hx' : rad (sp (revT x)) ≤ 0.211 := by
    rw [sp_revT]
    exact ((lt_radF_iff (by norm_num) (by norm_num)).mp hx).le.trans (by norm_num [rflip])
  have hn : revT x ∉ (s₀).rev.dirty :=
    h.header.rev.notMem_dirty (by rw [sp_revT]; exact h.rho_lt.le.trans hlo)
  have hn := Shell.eq_off hx' hn
  have hx : ofF x ∈ X := ofF_ne _
  have ht := PRS.contDiffAt_turn true hx
  have ht' := ht.continuousAt.tendsto
  rw [show PRS.turn true (ofF x) = ofI (revT x) from PRS.turn_turn _ _] at ht'
  apply hd
  rw [← PRS.face_face true (s₀).g, ← PRS.face_face true (s₀).f]
  filter_upwards [ht'.eventually hn, isOpen_X.eventually_mem hx] with z he hz
  rw [PRS.face_apply true _ hz, PRS.face_apply true _ hz]
  exact congrArg (fun v => ten (pull (mat v) (jacmat (PRS.turn true) z))) he

/-- Off the collisions, either the slow estimate holds, or there is no
pre-existing dirt here and we have single-beam optics. -/
lemma mixed (hx : x ∈ lens) (hs : x ∈ dome → toI x ∉ smoke e) :
    (∀ y : Hy (V 4), Near (𝓝 x) y → SlowAt 60 x y (s₀).g act) ∨
      ((s₀).g =ᶠ[𝓝 x] (s₀).f ∧ ∃ l : Hy Fabric, ∀ y : Hy (V 4), Near (𝓝 x) y →
        Mild x y (s₀).g l act) := by
  rcases pair_cover hx (show 0.126 ≤ (0.127:ℝ) by norm_num) (by norm_num) with
    ⟨hd, hi⟩ | ⟨hd, hi⟩
  · have dome : x ∈ dome := ⟨hd, hi.trans_lt (by norm_num)⟩
    by_cases hd' : toI x ∈ (s₀).dirty
    · exact .inl fun _ => h.bare_image hd hd'
    refine .inr ⟨(Shell.notMem_dirty_physical hd (hi.trans (by norm_num))).mp hd', ?_⟩
    have hs := hs dome
    have hi := dome.2
    have hs' : ∃ l : Hy Fabric, ∀ y : Hy (V 4), Near (𝓝 (toI x)) y →
        Mild (toI x) y u₀ l u₁ := by
      by_cases hc : (Fill.rim e).f (toI x) < 0
      · exact ⟨_, fun _ => h.shade_mild ⟨hc, hs⟩⟩
      exact h.haze_w (inter_mem ((continuous_rad.comp continuous_sp).continuousAt (gt_mem_nhds hi))
        (h.stock.built.smooth.continuous.continuousAt (lt_mem_nhds ((by norm_num : (-2/3 : ℝ)<0).trans_le
          (le_of_not_gt hc)))))
    obtain ⟨l, hl⟩ := hs'
    exact ⟨_, fun _ hy => (h.i_aim dome).mild hy
      (hl _ (hy.map_nhds (contDiffAt_toI hd).continuousAt))⟩
  have hz := (by norm_num : (0.123:ℝ) < 0.127).trans_le hi
  have he : Next.East.zone (sh).cap ∈ 𝓝 (toF x) :=
    ((continuous_radF.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hz)).mono
      fun _ => h.zone
  by_cases ht : (s₀).g =ᶠ[𝓝 x] (s₀).f
  · obtain ⟨l, hl⟩ := h.haze_e he
    exact .inr ⟨ht, _, fun _ hy => (h.e_aim hd he).mild hy
      (hl _ (hy.map_nhds (contDiffAt_toF hd).continuousAt))⟩
  left
  intro y hy
  have ha := h.e_aim hd he
  exact (ha.slower hy (h.east_recovery hz (by rwa [coords_f, ofF_toF hd])
    (hy.map_nhds (contDiffAt_toF hd).continuousAt))).congr .rfl (ha.played hy)

end

/-! ## Fixed masks -/

private lemma mask {W} (ho : IsOpen W) (he : EchoSet (s₀).P W) (hs : smoke e ⊆ W) :
    ∃ α, ContDiff ℝ ∞ α ∧ Function.Periodic α (tx (s₀).P 0) ∧
      smoke e ⊆ lit α ∧ tsupport α ⊆ W := by
  obtain ⟨α, hc, hp, -, hz, hw⟩ := echo_separate h.header.P_pos ho.isClosed_compl he.compl
    isClosed_closure (h.period_eq ▸ smoke_echo e)
    (disjoint_left.mpr fun _ hx hy => hx (hs hy))
  exact ⟨_, hc, hp, fun x hx => mem_interior_iff_mem_nhds.mpr (hw x hx),
    fun x hx => by_contra fun hn => notMem_tsupport_iff_eventuallyEq.mpr (hz x hn) hx⟩

lemma port_reserve : Reserve e (Optics.port e) := by
  refine ⟨h.web.closed, ?_, h.collision_port.symm, h.web.clean⟩
  rw [show (sh).P = (s₀).P from h.period_eq]
  exact h.web.periodic

lemma masks {W} (hw : Reserve e W) :
    ∃ α β, Masks e α β ∧ Disjoint (tsupport α) W := by
  have ho : IsOpen (refuge e) :=
    (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const).sdiff
      ((s₀).isClosed_dirty.union h.web.closed)
  have he : EchoSet (s₀).P (refuge e) := by
    intro x hx k
    constructor
    · change rad (sp _) < _
      rw [sp_add, sp_tx, add_zero]
      exact hx.1
    · rintro (h1|h2)
      · exact hx.2 (.inl ((periodic_shift h.header.periodic_dirty _ _).mp h1))
      · exact hx.2 (.inr ((periodic_shift h.web.periodic _ _).mp h2))
  have ee : EchoSet (s₀).P (refuge e \ W) := by
    intro x hx k
    have per := hw.periodic
    rw [show (sh).P = (s₀).P from h.period_eq] at per
    exact ⟨he hx.1 k, fun hn => hx.2 ((periodic_shift per _ _).mp hn)⟩
  obtain ⟨α, hc, hp, hot, ha⟩ := h.mask (ho.sdiff hw.closed) ee fun _ hx => ⟨
    ⟨h.smoke_tube hx, fun hm => hm.elim (h.layout.safe.clean_collision.notMem_of_mem_left hx)
      (h.collision_port.notMem_of_mem_left hx)⟩, hw.clears.symm.notMem_of_mem_left hx⟩
  have he : EchoSet (s₀).P (lit α) := .interiorSet fun _ hx _ => (periodic_shift hp _ _).trans hx
  obtain ⟨β, hc', hp', hw', hb⟩ := h.mask isOpen_interior he hot
  exact ⟨_, _, ⟨hc, hc', hp, hp', hw', hb, fun _ hx => (ha hx).1⟩,
    disjoint_left.mpr (fun _ hx => (ha hx).2)⟩

/-! ## Two-layer fake -/

def veil : Hy Fabric := image .i h.shade

local notation "g₀" => Shell.g s₀
local notation "f₀" => Shell.f s₀
set_option quotPrecheck false in
local notation "l₁" => h.veil

def fake (α β : V 4 → ℝ) : Hy Fabric :=
  fun x => f₀ x + (1 - tag α x) • (act x - g₀ x) + (tag α x - tag β x) • (l₁ x - g₀ x)

variable {α β : V 4 → ℝ} (m : Masks e α β)
include m
set_option quotPrecheck false in
local notation "f₁" => h.fake α β

lemma tag_off (hx : x ∈ X) (ha : x ∈ domI → toI x ∉ tsupport α) :
    tag α =ᶠ[𝓝 x] 0 ∧ tag β =ᶠ[𝓝 x] 0 := by
  by_cases hd : x ∈ domI
  · exact ⟨tag_near hd (notMem_tsupport_iff_eventuallyEq.mp (ha hd)),
      tag_near hd (notMem_tsupport_iff_eventuallyEq.mp (fun hy => ha hd (m.core hy)))⟩
  have hc : cut 0.196 < lat x := lt_of_not_ge fun he =>
    hd (mem_domI_of_lat hx (he.trans_lt (cut_lt_one (by norm_num))))
  have hu : ∀ᶠ y in 𝓝 x, tag α y = 0 ∧ tag β y = 0 := by
    filter_upwards [(contDiffAt_lat (k := 0) hx).continuousAt (lt_mem_nhds hc)]
      with y hy
    by_cases hd : y ∈ domI
    · have he : toI y ∉ tsupport α := fun he =>
        (show cut 0.196 < lat y from hy).not_ge (local_lat
          ⟨hd, (show rad (sp (toI y)) < _ from (m.safe he).1).trans
            (h.rho_lt.trans (by norm_num))⟩).le
      rw [tag_eq α hd, tag_eq β hd]
      exact ⟨(notMem_tsupport_iff_eventuallyEq.mp he).self_of_nhds,
        (notMem_tsupport_iff_eventuallyEq.mp (fun hb => he (m.core hb))).self_of_nhds⟩
    simp [tag, hd]
  exact eventually_and.mp hu

lemma off [UIdx] (hx : x ∈ X) (ha : x ∈ domI → toI x ∉ tsupport α) :
    f₁ =ᶠ[𝓝 x] f₀ + (act - g₀) := by
  obtain ⟨ha, hb⟩ := h.tag_off m hx ha
  filter_upwards [ha, hb] with z ha hb
  simp [fake, ha, hb]

lemma masks_lab [HeaderFace] (ha : x ∈ tsupport α) (hb : x ∉ lit β) : x ∈ lab₀ :=
  ⟨h.inner_cap (m.safe ha).1, fun hs => hb (m.hot hs)⟩

lemma reach [HeaderFace] (hx : tag α x ≠ tag β x) : x ∈ domI ∧ toI x ∈ lab₀ := by
  have hd : x ∈ domI := by by_contra he; simp [tag, he] at hx
  rw [tag_eq α hd, tag_eq β hd] at hx
  refine ⟨hd, h.masks_lab m ?_ ?_⟩
  · by_contra ha
    exact hx ((notMem_tsupport_iff_eventuallyEq.mp ha).self_of_nhds.trans
      (notMem_tsupport_iff_eventuallyEq.mp (fun hb => ha (m.core hb))).self_of_nhds.symm)
  · intro hb
    have ha := m.nested (Masks.lit_mem hb)
    exact hx ((lit_one ha).self_of_nhds.trans (lit_one hb).self_of_nhds.symm)

lemma echo_fake [HeaderFace] : Ev (Echo (s₀).p f₁) := by
  filter_upwards [h.echo_act, h.shade_echo] with i he hs x₀
  suffices he : ∀ x, f₁ (dy (-(s₀).p : ℤ) x) = f₁ x by
    simpa only [dy_neg_dy] using (he (dy (s₀).p x₀)).symm
  intro x
  rw [fake, fake, tag_back m.pα, tag_back m.pβ, h.header.echo_f.neg, he.neg, h.header.echo.neg]
  by_cases hx : tag α x = tag β x
  · rw [hx, sub_self, zero_smul, zero_smul]
  have hh := h.reach m hx
  have eq : l₁ (dy (-(s₀).p : ℤ) x) = l₁ x := by
    simp only [veil, image, plate, coords, (dy_interior _ hh.1).2, frame_shift]
    rw [hs _ hh.2]
  rw [eq]

lemma away_near (hx : x ∈ X) (ha : x ∈ domI → toI x ∉ tsupport α) (hy : Near (𝓝 x) y) :
    Ev (f₁ =ᶠ[𝓝 y] f₀ + (act - g₀)) := by
  obtain ⟨ha, hb⟩ := h.tag_off m hx ha
  filter_upwards [hy.ev (eventually_eventually_nhds.mpr (ha.and hb))] with i he
  exact he.mono fun z he => by simp [fake, he]

lemma inner_near (hd : x ∈ domI) (hx : toI x ∈ lit β) (hy : Near (𝓝 x) y) :
    Ev (f₁ =ᶠ[𝓝 y] f₀) := by
  filter_upwards [tag_lit hd hx hy, tag_lit hd (m.nested (Masks.lit_mem hx)) hy]
    with i hb ha
  filter_upwards [ha, hb] with z ha hb using by simp [fake, ha, hb]

lemma pocket (hd : x ∈ domI) (ha : toI x ∈ tsupport α) :
    x ∈ dome ∧ g₀ =ᶠ[𝓝 x] f₀ := by
  have hl := (show rad (sp (toI x)) < _ from (m.safe ha).1).trans h.rho_lt
  exact ⟨⟨hd, hl.trans (by norm_num)⟩,
    (Shell.notMem_dirty_physical hd (hl.le.trans (by norm_num))).mp (fun he => (m.safe ha).2 (.inl he))⟩

lemma veil_slow [HeaderFace] (hd : x ∈ domI) (ha : toI x ∈ tsupport α)
    (hb : toI x ∉ lit β) (hy : Near (𝓝 x) y) :
    SlowAt j₀ x y g₀ l₁ := by
  have ht := hy.map_nhds (contDiffAt_toI hd).continuousAt
  exact (h.i_aim (h.pocket m hd ha).1).slower hy
    ((h.shade_slow ht (ht.mem (h.stock.open_lab.mem_nhds (h.masks_lab m ha hb)))).of_le h.js_depth)

lemma fake_near [HeaderFace] (hx : x ∈ X) (hy : Near (𝓝 x) y) :
    Ev (ContDiffAt ℝ j₀ f₁ y) ∧ Near (𝓝 (f₀ x)) (f₁ y) := by
  have a : SlowAt j₀ x y f₀ f₀ := .refl (h.header.isCd_f.contDiffAt hx) hy
  have b : SlowAt j₀ x y g₀ g₀ := .refl (h.header.isCd.contDiffAt hx) hy
  have hc : Ev (ContDiffAt ℝ j₀ act y) :=
    (h.cd_act.and (hy.mem (isOpen_X.mem_nhds hx))).mono fun hh =>
      (hh.1.contDiffAt hh.2).of_le (by exact_mod_cast h.display_hi)
  have he : Near (𝓝 (g₀ x)) (act y) := (h.tends_zero _ hx).tendsto_apply hy.tendsto
  by_cases ho : x ∈ domI → toI x ∉ tsupport α
  · have ho := h.away_near m hx ho hy
    constructor
    · filter_upwards [a.jet.cd, b.jet.cd, hc, ho] with i ha hb hc he
      exact (ha.add (hc.sub hb)).congr_of_eventuallyEq he
    simpa using (a.limit.add (he.sub b.limit)).congr (ho.mono fun he => he.self_of_nhds.symm)
  push Not at ho
  obtain ⟨hd, ha⟩ := ho
  by_cases hb : toI x ∈ lit β
  · have hs := a.congr .rfl (h.inner_near m hd hb hy)
    exact ⟨hs.jet.cd, hs.limit⟩
  have l := h.veil_slow m hd ha hb hy
  have aa := SlowAt.refl (n := j₀)
    ((tag_cd m.cα hd).of_le (WithTop.coe_le_coe.mpr le_top)) hy
  have bb := SlowAt.refl (n := j₀)
    ((tag_cd m.cβ hd).of_le (WithTop.coe_le_coe.mpr le_top)) hy
  constructor
  · filter_upwards [a.jet.cd, b.jet.cd, hc, l.jet.cd, aa.jet.cd, bb.jet.cd]
      with i ha hb hc hl hi hj
    exact (ha.add ((contDiffAt_const.sub hi).smul (hc.sub hb))).add ((hi.sub hj).smul (hl.sub hb))
  simpa [fake] using (a.limit.add (((Near.const 1).sub aa.limit).smul (he.sub b.limit))).add
    ((aa.limit.sub bb.limit).smul (l.limit.sub b.limit))

lemma tends_fake [HeaderFace] : TendsCOn 0 uf (fun _ => f₁) f₀ X := by
  intro x hx
  refine .of_near_jet ((h.header.isCd_f.contDiffAt hx).of_le (by simp)) fun y hy => ?_
  obtain ⟨hc, hl⟩ := h.fake_near m hx hy
  refine ⟨hc.mono fun hc => hc.of_le (by simp), fun n hn => ?_⟩
  simp at hn
  subst n
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  exact hl.map_nhds ((continuousMultilinearCurryFin0 ℝ (V 4) (Ten ℝ)).symm.continuous.continuousAt)

lemma cd_fake [HeaderFace] : Ev (IsCd j₀ f₁) := by
  have hb : Ev (∀ y ∈ band 0 (0 + (s₀).P), ContDiffAt ℝ j₀ f₁ y) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨x, hx, hy⟩ := (isCompact_band ..).exists_near hy
    exact (h.fake_near m hx.1 hy).1
  filter_upwards [hb, h.echo_fake m, h.cd_act] with i hb he hc
  constructor
  · have : (0 : V 4) ∉ domI := fun hh => domI_subset_X hh rfl
    simp [fake, tag, this, hc.at_zero, h.header.isCd.at_zero, h.header.isCd_f.at_zero]
  · intro x hx
    obtain ⟨k, hk⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr h.header.p_pos)
    exact ((hb _ hk).comp x (contDiff_dy _).contDiffAt).congr_of_eventuallyEq
      (.of_forall fun _ => (he.int_mul _ _).symm)

def studio (α β : V 4 → ℝ) : Hy Shell := ⟨(s₀).p, act, h.fake α β⟩

lemma dirty_studio [UIdx] : (h.studio α β).dirty ⊆ (s₀).dirty ∪ tsupport α := by
  intro z hz
  by_contra hn
  have hd := ofI_mem z
  have ha : toI (ofI z) ∉ tsupport α := by
    rw [toI_ofI]; exact fun ha => hn (.inr ha)
  have he := Shell.eq_off (s := s₀) (z := z) hz.1 (fun hx => hn (.inl hx))
  have he' : toI (ofI z) ∉ (h.studio α β).dirty := by
    refine (Shell.notMem_dirty_physical hd (by rw [toI_ofI]; exact hz.1)).mpr ?_
    filter_upwards [h.off m (domI_subset_X hd) (fun _ => ha), he] with y ho he
    change act y = f₁ y
    rw [ho, Pi.add_apply, Pi.sub_apply, ← he, add_sub_cancel]
  rw [toI_ofI] at he'
  exact he' hz

/-- Masking never changes the actual/fake difference on the other side. -/
lemma conserves [UIdx] : Firewall.Conserves s₀ (h.studio α β) := by
  intro z hz
  let p := PRS.into true z
  have ha (hd : p ∈ domI) : toI p ∉ tsupport α := by
    intro hb
    have he := (PRS.other_le_dual (show (0:ℝ) < 0.211 by norm_num) false (toI p)).mp
      (by
        rw [show PRS.into false (toI p) = PRS.into true z from ofI_toI hd]
        exact ⟨PRS.into_mem _ _, by simpa using hz⟩)
    exact he.not_gt ((show rad (sp (toI p)) < _ from (m.safe hb).1).trans
      (h.rho_lt.trans (lt_trans (by norm_num) PRS.Mirror.dual_rear)))
  have hu := h.off m (show p ∈ X from PRS.into_ne _ _) ha
  have hf : act - f₁ =ᶠ[𝓝 p] g₀ - f₀ := by
    filter_upwards [hu] with _ he
    simp only [Pi.sub_apply, he, Pi.add_apply]
    abel
  change back .i (PRS.face true act) - back .i (PRS.face true f₁) =ᶠ[𝓝 z]
    back .i (PRS.face true g₀) - back .i (PRS.face true f₀)
  rw [← back_sub, ← back_sub, ← PRS.face_sub, ← PRS.face_sub]
  filter_upwards [(PRS.contDiff_into true).continuous.continuousAt.eventually hf] with y hy
  simp only [back, met, place, PRS.face_apply true _ (ofI_ne _)]
  rw [show PRS.turn true (ofI y) = PRS.into true y from rfl, hy]

lemma coats [HeaderFace] : Ev (Coated e.farm (h.studio α β)) := by
  filter_upwards [h.echo_act, h.echo_fake m, h.cd_act, h.cd_fake m] with i he hf hc hd
  exact ⟨he, hf, hc.of_le (by exact_mod_cast h.display_hi), hd,
    (h.dirty_studio m).trans (union_subset h.header.clean fun _ hx => (m.safe hx).1),
    (h.conserves m).dirty.symm ▸ h.header.clean_rev⟩

lemma reserves {W} (hw : Reserve e W) (hd : Disjoint (tsupport α) W) :
    Reserves (h.studio α β) W := by
  intro x hx y hy
  have ho := ((s₀).isClosed_dirty.union (isClosed_tsupport α)).isOpen_compl
  have hn : x ∉ (s₀).dirty ∪ tsupport α := fun hz => hz.elim
    (hw.clean.notMem_of_mem_left hx) (hd.symm.notMem_of_mem_left hx)
  exact (hy.mem (ho.mem_nhds hn)).mono fun hy hz => hy (h.dirty_studio m hz)

/-- Cases on the lens. The slow regime includes a whole
transition where we graduate from one slow metric to
another; in the low-amplitude regime, a *single* cutoff of the
oscillatory part remains, with the rest unmasked. -/
lemma regimes [HeaderWorld] [HeaderFace] (hx : x ∈ lens) :
    (∀ y : Hy (V 4), Near (𝓝 x) y → SlowAt 60 x y f₀ f₁) ∨
    (g₀ =ᶠ[𝓝 x] f₀ ∧ ∃ (l : Hy Fabric) (χ : V 4 → ℝ), ContDiffAt ℝ 60 χ x ∧
      ∀ y : Hy (V 4), Near (𝓝 x) y →
        Mild x y g₀ l act ∧ Ev (∀ᶠ z in 𝓝 y, f₁ z = l z + χ z • (act z - l z))) := by
  have hx' := hx
  have hc : ContDiffAt ℝ 60 f₀ x :=
    (h.header.isCd_f.contDiffAt hx').of_le (by exact_mod_cast h.js)
  by_cases ha : x ∈ domI ∧ toI x ∈ tsupport α
  · obtain ⟨hd, ha⟩ := ha
    by_cases hb : toI x ∈ lit β
    · exact .inl fun y hy => (SlowAt.refl hc hy).congr .rfl (h.inner_near m hd hb hy)
    by_cases hb' : toI x ∈ tsupport β
    · left
      intro y hy
      have hj := SlowAt.refl (n := 60)
        ((contDiffAt_const (c := (1 : ℝ))).sub ((tag_cd m.cβ hd).of_le (by decide))) hy
      obtain ⟨_, hl, hk⟩ := ((h.veil_slow m hd ha hb hy).of_le h.js).puff
      refine ⟨hy, hc, _, ?_, (hj.jet.smul hk (.const _)).congr ?_⟩
      · simpa using hl
      exact (tag_lit hd (m.nested hb') hy).mono fun he => he.mono fun z he => by simp [fake, he]
    obtain ⟨hi, he⟩ := h.pocket m hd ha
    right
    refine ⟨he, l₁, fun z => 1 - tag α z, contDiffAt_const.sub
      ((tag_cd m.cα hd).of_le (by decide)), fun y hy => ⟨?_, ?_⟩⟩
    · exact (h.i_aim hi).mild hy
        (h.shade_mild (h.masks_lab m ha hb) (hy.map_nhds (contDiffAt_toI hd).continuousAt))
    have hz : tag β =ᶠ[𝓝 x] 0 := tag_near hd (notMem_tsupport_iff_eventuallyEq.mp hb')
    exact (hy.ev (eventually_eventually_nhds.mpr (he.and hz))).mono fun he => he.mono fun z he => by
      rw [fake, ← he.1, he.2, Pi.zero_apply]
      module
  push Not at ha
  rcases h.mixed hx (fun hi hs => ha hi.1 (m.core (Masks.lit_mem (m.hot hs)))) with hslow | ⟨he, l, hl⟩
  · left
    intro y hy
    refine ⟨hy, hc, (hslow _ hy).puff.congr ?_⟩
    exact (h.away_near m hx' ha hy).mono fun he => he.mono fun z he => by simp [he]
  right
  refine ⟨he, l, 1, contDiffAt_const, fun y hy => ⟨hl y hy, ?_⟩⟩
  filter_upwards [h.away_near m hx' ha hy,
    hy.ev (eventually_eventually_nhds.mpr he)] with i ho he
  filter_upwards [ho, he] with z ho he using by simp [ho, he]

/-! ## Ignition -/

variable [HeaderWorld] [HeaderFace] [GeometryAPI] [SiteBridge] [Ha.BarrierAPI] [Ha.CureAPI]
    [Geometry.Kernel.API] [Geometry.Kernel.CutoffAPI]

lemma plus_fake : Plus uf (fun _ => met f₁) (fun _ => Corr.unit) (met f₀) lens := by
  refine Plus.of_local lens_open fun x hx => ?_
  have hx' := hx
  have hs := (isOpen_X.eventually_mem hx').mono fun z hz => h.header.base_f.good z hz
  rcases h.regimes m hx with hh | ⟨he, l, χ, hc, hh⟩
  · exact Lamp.ignite hs (fun _ _ => .of_forall ⟨met_symm .., met_symm ..⟩)
      (fun y hy => Spark.of_slow ((hh y hy).post mat.contDiff.contDiffAt))
  refine Lamp.ignite (l := met l) hs (fun _ _ => .of_forall ⟨met_symm .., met_symm ..⟩) fun y hy => ?_
  have hj : (2 : ℕ∞ω) ≤ e.θ.display := le_trans (by decide) h.display_lo
  have hs := h.header.base.good x hx'
  have vac := tunnel_vac h.vacuum₀ h.header.base (h.display.of_le hj) hx
  have hi := Spark.vacuum ((hh y hy).1.post mat.contDiff.contDiffAt)
    ⟨(h.live₀ _ hx').cd, .of_forall fun _ => met_symm .., hs.det_ne⟩
    (.of_forall (.of_forall fun _ => met_symm ..)) vac (by
      filter_upwards [h.vacuum_act, h.base_act, h.cd_act, hy.mem (lens_open.mem_nhds hx)]
        with i hv hb hc hy
      exact tunnel_vac hv hb (hc.of_le hj) hy)
  have hk := hi.cut (f := met f₁) hc hs.det_ne
    (.of_forall (.of_forall fun _ => ⟨met_symm .., met_symm ..⟩))
    ((hh y hy).2.mono fun he => he.mono fun z he => by simp [met, he])
  exact ⟨hk.toMild.congr (he.symm.mono fun _ => congrArg mat)
    (.of_forall .rfl) (.of_forall .rfl), hk.curved⟩

lemma weak : WeakShell e.farm (h.studio α β) Corr.unit s₀ where
  same := .of_forall rfl
  coated := h.coats m
  tends := h.tends_zero
  tends_f := h.tends_fake m
  corr_echo := .of_forall ⟨fun _ => rfl, fun _ => rfl⟩
  corr_regular := .of_forall fun _ _ => Corr.regular_unit _ _
  weak_f := (h.plus_fake m).toWeak

variable [HeaderWeak] [ChangeAPI] [Damping.TransferAPI]

lemma lands :
    ∃ c ci, Arrival e p (h.studio α β) c ci := by
  have hl := h.header.weakLimit (h.weak m) h.ma_act h.w14
  have hn : (Firewall.depth e : ℕ∞ω) ≤ e.θ.display := by
    exact_mod_cast (show Firewall.depth e ≤ e.θ.display by
      unfold Turf.display Turf.xt Firewall.depth
      upar at h.play.valid.tower)
  refine ⟨_, _, .of_forall rfl, hl, ?_, h.mantle_air, h.cd_act,
    h.reserves m h.port_reserve (disjoint_left.mpr (fun _ ha hz => (m.safe ha).2 (.inr hz))), h.lite_i⟩
  refine ⟨h.legit.depth, h.header, h.display.of_le hn, h.suitable,
    fun _ hx => h.mantle.e _ (h.east_band hx), hl.header, hl.same,
    h.cd_act.mono fun hc => hc.of_le hn, ?_, .of_forall (h.conserves m),
    h.mantle_air.mono fun ha _ hx => ha.e _ (h.east_band hx)⟩
  intro z hz
  refine tendsCAt_back (c := .f) (x := z) (by decide) (h.one_act (ofF_ne z) (fun hd => ?_))
  refine (show (0.001:ℝ) ≤ 0.123 by norm_num).trans (le_of_not_gt (fun hx => ?_))
  exact not_lt_of_ge hz ((F_other_lt (by constructor <;> norm_num)).mp ⟨hd, hx⟩)

end Survey

variable [HeaderWorld] [HeaderFace] [GeometryAPI] [SiteBridge] [Ha.BarrierAPI] [Ha.CureAPI]
    [Geometry.Kernel.API] [Geometry.Kernel.CutoffAPI]
variable [HeaderWeak] [ChangeAPI] [Damping.TransferAPI]

theorem makeLandingAPI [Requested] : LandingAPI where
  land _ h _ hw :=
    let ⟨_, _, m, d⟩ := h.masks hw
    let ⟨_, _, hs⟩ := h.lands m
    ⟨_, _, _, hs, h.reserves m hw d⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Optics.makeLandingAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
