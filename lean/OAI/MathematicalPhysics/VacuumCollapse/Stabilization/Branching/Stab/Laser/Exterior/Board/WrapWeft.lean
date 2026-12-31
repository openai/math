module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.WrapFold
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserSplice
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Locality
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Exterior station before filling diamonds

Here `sew` is the band representative, keeping the cusp and extending
the rest by the wedge dresser. For the acceleration we likewise extend the
(required-to-be-negligible) defect after clipping. This module develops
agreement, jet estimates and echo laws for this band and its variations.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.UPar

section
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf}

/-! ## Definition and agreement -/

section
variable (B : Board θ) (K d e : ℝ)
variable (r dr : Parade θ) (m dm : EnvFn) (q : TenField)

/-- Prospective remainder after playing back. -/
def web := B.cloth r.l (B.plain K d r)

def dweb := B.cloth r.l (B.dplain K d e r dr)

/-- The exterior station data. -/
def sew : Laser.Band θ :=
  let u := Ground.curry (B.web K d r + r.cusp)
  let f := Ground.curry (B.cloth r.l (B.miss K d r m))
  .mk f (r.pages 0) (.mk u r.l.slots)

/-- One channel of a variation. -/
def dsew : Laser.Band θ :=
  let u := Ground.curry (B.dweb K d e r dr + dr.cusp)
  let f := Ground.curry (B.cloth r.l (B.dmiss K d e r dr m dm q))
  .mk f (dr.pages 0) (.mk u dr.l.slots)

local notation "b" => B.sew K d r m
local notation "v" => B.dsew K d e r dr m dm q

lemma sew_u : (b).u.uncurry = B.web K d r + r.cusp :=
  Ground.uncurry_curry (B.web K d r + r.cusp)

lemma sew_source : (b).source.uncurry = B.cloth r.l (B.miss K d r m) :=
  Ground.uncurry_curry _

lemma dsew_u : (v).u.uncurry = B.dweb K d e r dr + dr.cusp :=
  Ground.uncurry_curry (B.dweb K d e r dr + dr.cusp)

lemma dsew_source : (v).source.uncurry = B.cloth r.l (B.dmiss K d e r dr m dm q) :=
  Ground.uncurry_curry _

variable {B K d e r dr m dm q}
variable [MoldAPI] [MoldStencilAPI] (h : B.Axle) (hf : B.Fitted r.l)
include h hf

lemma Axle.sew_front : EqOn (b).u.uncurry (B.fresh K d r) (B.front r.l) := by
  rw [sew_u]
  intro x hx
  simp only [Pi.add_apply, web, h.cloth_front hf _ hx]; rfl

lemma Axle.dsew_front : EqOn (v).u.uncurry (B.dfresh K d e r dr) (B.front r.l) := by
  rw [dsew_u]
  intro x hx
  simp only [Pi.add_apply, dweb, h.cloth_front hf _ hx]; rfl

end

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [Cusp.Engine]
variable {B : Board θ}
variable {φ : Scalar} {U : Set P} {r : Hy (P → Parade θ)} {m : Hy (P → EnvFn)}
variable {z : Hy ℂ} {dr : Hy (P → Duo (Parade θ))}
variable {dm : Hy (P → Duo EnvFn)} {q : Hy (P → Duo TenField)} {d e : Hy ℝ}
variable (h : B.Pleat φ U r m d)
variable (g : B.PleatD z U r m d dr dm q e)
variable {p : Hy P} {x : Hy Sp} (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E))
variable (hc : 1 ≲ ‖B.tag.coord x‖)

local notation "β" => B.ω.poly
local notation "K" => B.ω.K
local notation "px" => (p, x)
local notation "py" => (p, Lilt.Y (Scroll.l (Parade.toScroll (r p))) x)
local notation "fareX" => B.fee z x
local notation "b(" t ")" => B.sew K d (r t) (m t)
local notation "v(" t "," i ")" => B.dsew K d e (r t) (dr t i) (m t) (dm t i) (q t i)

variable {y : Hy Sp}

/-! ## Estimates -/

namespace Pleat

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.PleatD.steady (g : B.PleatD z U r m d dr dm q e) :
    Steady (fare B.P z) :=
  .exp (rate_bound _ g.unit)

include h hp

lemma slots (t : Hy ℝ) :
    AllJetAt β 1 (fun a => b(a.1).slots a.2) (p, t) :=
  (h.cut.ready.slots p hp t).mono_budget (Budget.base_le _)

lemma page (x : Hy (V 3)) :
    AllJetAt β 1 (fun a => b(a.1).page a.2) (p, x) := by
  have hg := ((h.roll.lilt.pages p hp 0 x).mono_budget (Budget.base_le _)).add
    (h.trim.pages p hp 0 x)
  simpa [fare] using! hg

end Pleat

namespace PleatD

include g hp

lemma slots (i : Bool) (t : Hy ℝ) :
    AllJetAt β (fare B.P z t) (fun a => v(a.1, i).slots a.2) (p, t) := by
  simpa using! (((g.roll.lilt i).slots p hp t).mono_budget (Budget.base_le β))

lemma page (i : Bool) (x : Hy (V 3)) :
    AllJetAt β 1 (fun a => v(a.1, i).page a.2) (p, x) := by
  have hg := (((g.roll.lilt i).pages p hp 0 x).mono_budget (Budget.base_le _)).add
    (g.trim.pages i p hp 0 x)
  simpa [fare] using! hg

end PleatD

def weftOrder (θ : Turf) := θ.prominence - 40

omit [Cusp.Engine] in
lemma safe_length (hθ : θ.Valid) :
    2 ≤ θ.S - 40 ∧ θ.S - 40 ≤ weftOrder θ ∧ weftOrder θ + 27 ≤ θ.prominence := by
  unfold weftOrder
  have h₁ : 1000 ≤ θ.S := by upar at hθ.tower
  have h₂ : θ.S ≤ θ.prominence := Nat.le_add_right _ _
  omega

local notation "lo" => (θ.S - 40 : ℕ)
local notation "hi" => weftOrder θ

section
variable [FiniteDimensional ℝ P] [Capsule.ForwardAPI] [Capsule.ClipAPI]

namespace Pleat

include h hp

lemma fresh_jet (hy : Ev (y ∈ B.now (r p).l)) :
    JetAt β lo 1 (fun a => B.fresh K d (r a.1) a.2) (p, y) :=
  (h.grain_plain (k := lo) (by have := safe_length h.valid; omega) p hp y hy).add (h.cusp hp y)

include g in
lemma dfresh_jet (i : Bool) (hy : Ev (y ∈ B.now (r p).l)) :
    JetAt β lo (B.fee z y) (fun a => B.dfresh K d e (r a.1) (dr a.1 i) a.2) (p, y) :=
  (h.grain_dplain (k := lo) g (by have := safe_length h.valid; omega) i p hp y hy).add
    (h.dcusp g hp i y)

omit hp

lemma fresh_cd : Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l, ContDiffAt ℝ 2 (B.fresh K d (r p)) y) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have hh := (h.fresh_jet hp hy).of_le (.of_forall (safe_length h.valid).1)
  exact hh.cd.mono fun c => c.comp y (f := fun y => (p, y)) (contDiffAt_const.prodMk contDiffAt_id)

include g in
lemma dfresh_cd (i : Bool) : Ev (∀ p ∈ U, ∀ y ∈ B.now (r p).l,
    ContDiffAt ℝ 2 (B.dfresh K d e (r p) (dr p i)) y) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have hh := (h.dfresh_jet g hp i hy).of_le (.of_forall (safe_length h.valid).1)
  exact hh.cd.mono fun c => c.comp y (f := fun y => (p, y)) (contDiffAt_const.prodMk contDiffAt_id)

variable [MoldAPI] [MoldStencilAPI]
include hp

lemma web_jet (y : Hy Sp) :
    JetAt β hi 1 (fun a => B.web K d (r a.1) a.2) (p, y) :=
  h.axle.grain_cloth (h.motion _) .one
    (h.grain_plain (by have := safe_length h.valid; omega)) p hp y (.of_forall trivial)

lemma field (y : Hy Sp) :
    JetAt β lo 1 (fun a => b(a.1).u.uncurry a.2) (p, y) := by
  simp only [sew_u]
  exact ((h.web_jet hp y).of_le (.of_forall (safe_length h.valid).2.1)).add (h.cusp hp y)

lemma field_high (hs : Ev (‖sp y‖ ≤ 0.5)) (he : 1 ≲ ‖y - (B.full (r p)).i.tip (y 0)‖) :
    JetAt β hi 1 (fun a => b(a.1).u.uncurry a.2) (p, y) := by
  simp only [sew_u]
  exact (h.web_jet hp y).add (h.cusp_away hp hs he _)

omit [Capsule.ForwardAPI] in
lemma source (y : Hy Sp) :
    Frail β hi 1 (fun a => b(a.1).source.uncurry a.2) (p, y) := by
  obtain ⟨c, hc, hc', hm⟩ :=
    h.grain_miss (k := hi + 16) (by have := safe_length h.valid; omega)
  simp only [sew_source]
  refine Frail.of_jet (h.axle.grain_cloth (h.motion _) (Steady.one.mul hc') hm
    p hp y (.of_forall trivial)) ?_
  simpa using hc

include g

lemma dweb_jet (i : Bool) (y : Hy Sp) :
    JetAt β hi (B.fee z y) (fun a => B.dweb K d e (r a.1) (dr a.1 i) a.2) (p, y) :=
  h.axle.grain_cloth (h.motion _) g.steady
    (h.grain_dplain g (by have := safe_length h.valid; omega) i) p hp y (.of_forall trivial)

lemma dfield (i : Bool) (y : Hy Sp) :
    JetAt β lo (B.fee z y) (fun a => v(a.1, i).u.uncurry a.2) (p, y) := by
  simp only [dsew_u]
  exact ((h.dweb_jet g hp i y).of_le (.of_forall (safe_length h.valid).2.1)).add (h.dcusp g hp i y)

lemma dfield_high (i : Bool) (hs : Ev (‖sp y‖ ≤ 0.5))
    (he : 1 ≲ ‖y - (B.full (r p)).i.tip (y 0)‖) :
    JetAt β hi (B.fee z y) (fun a => v(a.1, i).u.uncurry a.2) (p, y) := by
  simp only [dsew_u]
  exact (h.dweb_jet g hp i y).add (h.dcusp_away g hp i hs he _)

lemma dsource (i : Bool) (y : Hy Sp) :
    Frail β hi (B.fee z y) (fun a => v(a.1, i).source.uncurry a.2) (p, y) := by
  obtain ⟨c, hc, hc', hm⟩ := h.grain_dmiss (k := hi + 16) g
    (by have := safe_length h.valid; omega) i
  simp only [dsew_source]
  refine Frail.of_jet (h.axle.grain_cloth (h.motion _) (g.steady.mul hc') hm
    p hp y (.of_forall trivial)) ?_
  change c * B.fee z y ≺[β] _

  ugrow [hc, B.feePos z y]

omit hp g

/-! ## Echoes -/

omit [FiniteDimensional ℝ P] [Capsule.ClipAPI] [Capsule.ForwardAPI] in
lemma echo_field : Ev (∀ p ∈ U, Function.Periodic b(p).u.uncurry (tx B.P 0)) := by
  filter_upwards [h.showtime] with _ hh p hp
  rw [sew_u]
  have he : Repeats 1 (tx B.P 0) univ (fun _ => B.web K d (r p) + (r p).cusp) :=
    (h.axle.repeats_cloth (hh p hp).scroll.lilt
      (h.axle.echo_plain (hh p hp))).add (hh p hp).echo_cusp
  exact fun x => repeats_one_diag.mp he x trivial

lemma echo_source : Ev (∀ p ∈ U, Function.Periodic b(p).source.uncurry (tx B.P 0)) := by
  filter_upwards [h.showtime, h.miss_echo h.fresh_cd] with _ hh hm p hp
  rw [sew_source]
  exact h.axle.cloth_echo (hh p hp).scroll.lilt (hm p hp)

include g

omit [FiniteDimensional ℝ P] [Capsule.ClipAPI] [Capsule.ForwardAPI] in
lemma echo_dfield : Ev (∀ p ∈ U, Repeats z (tx B.P 0) univ (fun i => v(p, i).u.uncurry)) := by
  filter_upwards [h.showtime, g.showtime] with _ hh hg p hp
  simp only [dsew_u]
  exact (h.axle.repeats_cloth (hh p hp).scroll.lilt
    (h.axle.echo_dplain (hh p hp) (hg p hp))).add (hg p hp).echo_cusp

lemma echo_dsource : Ev (∀ p ∈ U, Repeats z (tx B.P 0) univ
    (fun i => v(p, i).source.uncurry)) := by
  have hm := h.dmiss_echo g h.fresh_cd (by
    filter_upwards [h.dfresh_cd g false, h.dfresh_cd g true] with _ a b p hp i
    cases i
    · exact a p hp
    · exact b p hp)
  filter_upwards [h.showtime, hm] with _ hh hm p hp
  simp only [dsew_source]
  exact h.axle.repeats_cloth (hh p hp).scroll.lilt (hm p hp)

end Pleat
end

/-! ## Playback

The whole lower sector lies in the clear exterior and retains exactly the
smooth understudy. Our extension need not have any special form at the
ray itself: by continuity, equality throughout this open sector forces
exact agreement of the required jets there.
-/

namespace Axle
open SmoothBranching.Extensions

variable (a : B.Axle) {l : Lilt θ}
include a

omit [Cusp.Engine]

lemma sector_face : B.sector ⊆ B.face :=
  fun _ hs => ⟨(a.sector_sub hs).1, a.chip_isClear (a.sector_chip hs)⟩

lemma sector_front (hf : B.Fitted l) {z : Sp} (hz : z ∈ B.S.domain) :
    l.Y (B.X z) ∈ B.front l :=
  (a.Y_face hf _).mpr (a.sector_face ⟨z, hz, rfl⟩)

/-- Tip-jet agreement from the lower sector. -/
lemma jet_from_lower (hf : B.Fitted l) (ht : B.S.time = univ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Sp → E} {n : ℕ} (cf : ContDiff ℝ n f) (cg : ContDiff ℝ n g)
    (he : EqOn (f ∘ l.Y ∘ B.X) (g ∘ l.Y ∘ B.X) B.S.lower)
    (t : ℝ) : EqJet n f g ((B.stem l).tip t) := by
  have eq : (B.stem l).tip t = l.Y (B.X (tx t 0)) := by
    rw [a.Y_box hf (by rw [sp_tx]; exact a.zero_box), Frame.chart_tx]; rfl
  rw [eq]
  refine ⟨cf.contDiffAt, cg.contDiffAt, fun k hk => ?_⟩
  let c := fun v : ℝ => l.Y (B.X (tx t (tx v 0)))
  have tend : Tendsto c (𝓝[<] 0) (𝓝 (l.Y (B.X (tx t 0)))) := by
    have cc : Continuous c :=
      (a.Y_cd hf).continuous.comp (a.X_cd.continuous.comp
        (continuous_const.tx (continuous_id.tx continuous_const)))
    simpa [ContinuousWithinAt, c] using cc.continuousWithinAt (s := Iio 0) (x := 0)
  have hle : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  refine tendsto_nhds_unique_of_eventuallyEq
    ((cf.continuous_iteratedFDeriv hle).continuousAt.tendsto.comp tend)
    ((cg.continuous_iteratedFDeriv hle).continuousAt.tendsto.comp tend) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds a.sector_valid.bot_neg)] with v hv hv'
  have hz : tx t (tx v 0) ∈ B.S.lower := by
    simp [Sector.lower, Sector.lowerSpace, ht, Sector.ρ,
      a.sector_valid.R_pos, show v < 0 from hv, show B.S.bot < v from hv']
  have h : f =ᶠ[𝓝 (c v)] g := a.eventually_at_Y_X hf
    ((a.sector_valid.isOpen_lower.eventually_mem hz).mono fun _ hz => he hz)
  exact (h.iteratedFDeriv ℝ k).eq_of_nhds

end Axle

variable [MoldAPI] [MoldStencilAPI]

namespace Pleat

include h

lemma collar : Ev (∀ p ∈ U, ∀ z ∈ B.collar,
    b(p).u.uncurry ((r p).l.Y (B.X z)) = (r p).l.g ((r p).l.Y (B.X z))) := by
  filter_upwards [h.showtime, h.roll.shine (s := 2) (by norm_num)]
    with _ hh hw p hp z hz
  have hf := (hh p hp).scroll.lilt.fit
  rw [h.axle.sew_front hf (h.axle.sector_front hf (h.axle.collar_sub hz)),
    h.axle.fresh_collar (hh p hp) (hw p hp) hz]
  exact ((hh p hp).u_collar h.axle (hw p hp) hz _).self_of_nhds

include g in
lemma dcollar : Ev (∀ p ∈ U, ∀ i, ∀ a ∈ B.collar,
    v(p, i).u.uncurry ((r p).l.Y (B.X a)) = (dr p i).l.g ((r p).l.Y (B.X a))) := by
  filter_upwards [h.showtime, g.showtime, h.roll.shine (s := 2) (by norm_num),
    g.roll.shine (s := 2) (by norm_num)] with _ hh hg hw hd p hp i a ha
  have hf := (hh p hp).scroll.lilt.fit
  rw [h.axle.dsew_front hf (h.axle.sector_front hf (h.axle.collar_sub ha)),
    h.axle.dfresh_collar (hh p hp) (hw p hp) (hg p hp) (hd p hp i) ha]
  exact ((hh p hp).du_collar h.axle (hw p hp) (hg p hp) (hd p hp i) ha _).self_of_nhds

lemma lower : Ev (∀ p ∈ U, ∀ z ∈ B.S.lower,
    b(p).u.uncurry ((r p).l.Y (B.X z)) = (r p).l.under ((r p).l.Y (B.X z))) :=
  (h.collar.and h.roll.lilt.g.lower).mono fun hh p hp z hz =>
    (hh.1 p hp z (.inl hz)).trans (hh.2 p hp hz)

include g in
lemma dlower (i : Bool) : Ev (∀ p ∈ U, ∀ a ∈ B.S.lower,
    v(p, i).u.uncurry ((r p).l.Y (B.X a)) = (dr p i).l.under ((r p).l.Y (B.X a))) := by
  filter_upwards [h.fit, h.dcollar g, h.roll.lilt.g.lower, (g.roll.lilt i).g.lower]
    with _ hf he hu hd p hp a ha
  have hg : (r p).l.g =ᶠ[𝓝 ((r p).l.Y (B.X a))] (r p).l.under :=
    h.axle.eventually_at_Y_X (hf p hp)
      ((h.axle.sector_valid.isOpen_lower.eventually_mem ha).mono fun _ hx => hu p hp hx)
  have hd' : (r p).l.follow (dr p i).l (r p).l.g (dr p i).l.g (B.X a) =
      (r p).l.follow (dr p i).l (r p).l.under (dr p i).l.under (B.X a) := hd p hp ha
  rw [he p hp i a (.inl ha)]
  simpa [Lilt.follow, along, hg.fderiv_eq] using hd'

end Pleat

open Branching.Cusp SmoothBranching.Cusp

omit [Cusp.Engine] [MoldAPI] [MoldStencilAPI] in
lemma buffer_bound (hh : θ.Valid) : buffer θ ≤ lo := by
  unfold buffer N
  upar at hh.tower

omit [Cusp.Engine] [MoldAPI] [MoldStencilAPI] in
private lemma cd_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (P → Sp → E)} {p : Hy P} {b : Budget} {a : Hy (Sp → ℝ)}
    (hh : θ.Valid) (hj : ∀ y : Hy Sp, JetAt b lo (a y) (Function.uncurry f) (p, y)) :
    Ev (ContDiff ℝ (buffer θ) (f p)) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun y => ((hj y).of_le (.of_forall (buffer_bound hh))).cd.mono fun hc =>
    hc.comp y (f := fun y => (p, y)) (contDiffAt_const.prodMk contDiffAt_id)

variable [FiniteDimensional ℝ P] [Capsule.ForwardAPI] [Capsule.ClipAPI]

namespace Pleat

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "j₀" => Take.tip (Laser.Band.take (B.sew B.ω.K d (r p) (m p)) B.τ)
local notation "i₀" => Capsule.Packet.i (B.full (r p))

include h hp

lemma twin :
    Ev (Input.Twin (i₀).tip j₀ i₀ ∧ (j₀).Reg B.τ.cut univ) := by
  have hs : Ev (ContDiff ℝ (buffer θ) (i₀).s.uncurry) :=
    cd_slice (f := fun p => (B.full (r p)).i.s.uncurry) (a := fun _ => 1) h.valid
      (fun y => h.cut.ready.settings p hp y (.of_forall trivial) _)
  have hu : Ev (ContDiff ℝ (buffer θ) (i₀).u.uncurry) :=
    cd_slice (f := fun p => (B.full (r p)).i.u.uncurry) (a := fun _ => 1) h.valid
      (fun y => h.cut.ready.stem p hp y (.of_forall trivial) _)
  have hf := cd_slice (f := fun p => b(p).u.uncurry) (a := fun _ => 1) h.valid (h.field hp)
  filter_upwards [hp, h.fit, h.lower, h.cut.ready.well, hs, hu, hf] with _ hp he hl hw hs hu hf
  have ht : Input.Twin (i₀).tip j₀ i₀ := by
    refine ⟨rfl, rfl, fun t => (EqJet.refl hs.contDiffAt).prodMk
      (h.axle.jet_from_lower (he p hp) h.cut.ready.time hf hu ?_ t)⟩
    intro z hz
    exact (hl p hp z hz).trans (congrFun (B.packet_stem _ _).symm _)
  exact ⟨ht, ht.well (hw p hp), fun _ _ _ => hs.contDiffAt, fun _ _ _ => hf.contDiffAt⟩

include g in
lemma dtwin (i : Bool) :
    Ev (Input.Twin (i₀).tip v(p, i).beat (B.fullVar (dr p i)).i) := by
  have hu : Ev (ContDiff ℝ (buffer θ) (B.fullVar (dr p i)).i.u.uncurry) :=
    cd_slice (f := fun p => (B.fullVar (dr p i)).i.u.uncurry)
      (a := fun x => B.fee z x) h.valid
        (fun y => (g.cut i).variation.stem p hp y (.of_forall trivial) _)
  have hf := cd_slice (f := fun p => v(p, i).u.uncurry) (a := fun x => B.fee z x)
    h.valid (h.dfield g hp i)
  filter_upwards [hp, h.fit, h.dlower g i, hu, hf] with _ hp he hl hu hf
  refine ⟨rfl, rfl, fun t => (EqJet.refl contDiffAt_const).prodMk
    (h.axle.jet_from_lower (he p hp) h.cut.ready.time hf hu ?_ t)⟩
  intro a ha
  exact (hl p hp a ha).trans (congrFun (B.pvar_stem _ _).symm _)

lemma law [LocatorAPI] : Ev ((j₀).Law univ) :=
  filter_all _ => (¡(h.twin hp)).1.law ((¡(h.cut.ready.law)) _ ¡hp)

include g in
lemma dlaw [LocatorAPI] (i : Bool) : Ev ((j₀).DLaw v(p, i).beat univ) :=
  filter_all _ => (¡(h.twin hp)).1.dlaw (¡(h.dtwin g hp i)) h.valid
    ((¡((g.cut i).variation.law)) _ ¡hp)

section
omit [FiniteDimensional ℝ P] [Capsule.ForwardAPI] [Capsule.ClipAPI]
  [MoldAPI] [MoldStencilAPI]

lemma tape : Ev ((fun _ : ℤ => b(p).tape) = (B.full (r p)).tape) := by
  filter_upwards [h.showtime, hp] with _ hh hp
  have hh := hh p hp
  have he : Repeats 1 1 univ (fun _ => (r p).pages) :=
    hh.scroll.lilt.echo.pages.add hh.echo.pages
  funext n
  have he' := congrFun (congrFun (he.loop one_ne_zero) false) n
  simp [Duo.loop, zMix] at he'
  exact congrArg (Page.long θ) he'

omit h
include g

lemma dtape (i : Bool) :
    Ev (Laser.Band.whirl z (Duo.cx (fun j => v(p, j))) (Duo.key i) =
      (B.fullVar (dr p i)).tape) := by
  have hz : Ev (z ≠ 0) := by simpa using (show Ev (‖z‖ ≠ 0) from by ugrow [g.unit])
  filter_upwards [g.showtime, hp, hz] with _ hh hp hz
  have hh := hh p hp
  have he : Repeats z 1 univ (fun i => (B.fullVar (dr p i)).tape) :=
    (hh.scroll.lilt.echo.pages.add hh.echo.pages).map (Page.long θ).toLinearMap
  funext n
  rw [Laser.Band.whirl, Duo.cx_apply, map_sub, map_smul, map_smul]
  exact congrFun (congrFun (he.loop hz) i) n

end

variable [EmitAPI]

lemma playback : Ev ((b(p).take B.τ).cusp.uncurry = (r p).cusp) := by
  filter_upwards [h.twin hp, h.tape hp, hp, h.play] with _ ht he hp hc
  change ((j₀).play _ _ (fun _ => b(p).tape)).uncurry = _
  rw [ht.1.play, he]
  exact hc p hp

lemma rem : Ev ((b(p).take B.τ).rem.uncurry = B.web K d (r p)) :=
  (h.playback hp).mono fun he => by
    change b(p).u.uncurry - (b(p).take B.τ).cusp.uncurry = _
    rw [sew_u, he, add_sub_cancel_right]

include g

lemma dplayback (i : Bool) :
    Ev ((v(p, i).dcusp (b(p).take B.τ)
      (Laser.Band.whirl z (Duo.cx (fun j => v(p, j))) (Duo.key i))).uncurry =
      (dr p i).cusp) := by
  filter_upwards [h.twin hp, h.dtwin g hp i, h.tape hp, g.play, hp,
    dtape g hp i, h.cut.ready.well] with _ ht hv he hc hp hd hw
  change ((j₀).dplay _ B.capsule.cut B.P (fun _ => b(p).tape) _).uncurry = _
  rw [ht.1.dplay hv h.valid h.axle.P_pos (hw p hp), he, hd]
  exact hc p hp i

lemma drem (i : Bool) :
    Ev ((v(p, i).drem (b(p).take B.τ)
      (Laser.Band.whirl z (Duo.cx (fun j => v(p, j))) (Duo.key i))).uncurry =
      B.dweb K d e (r p) (dr p i)) :=
  (h.dplayback g hp i).mono fun he => by
    change v(p, i).u.uncurry - (v(p, i).dcusp _ _).uncurry = _
    rw [dsew_u, he, add_sub_cancel_right]

omit g

lemma rem_hi (y : Hy Sp) :
    JetAt β hi 1 (fun a => (b(a.1).take B.τ).rem.uncurry a.2) (p, y) := by
  have he : Ev (∀ p ∈ U, (b(p).take B.τ).rem.uncurry = B.web K d (r p)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hp => h.rem hp
  exact (h.web_jet hp y).congr (filter_all _ =>
    (continuousAt_fst.eventually (h.openU.eventually_mem ¡hp)).mono
      fun _ ha => congrFun ((¡he) _ ha) _)

section
omit [FiniteDimensional ℝ P] [Capsule.ForwardAPI] [Capsule.ClipAPI]

lemma per : Ev (b(p).u.Per univ ∧ b(p).source.Per univ) := by
  filter_upwards [h.play, hp, h.cut.ready.well] with _ hc hp hw
  have hc' : (Ground.curry (r p).cusp).Per univ := by
    rw [← hc p hp, Capsule.cusp, Ground.curry_uncurry]
    exact (EmitAPI.foot h.valid h.axle.P_pos (hw p hp) 0 _ 0).1.per
  exact ⟨fun t ht x k => congrArg₂ (· + ·)
      (h.axle.cloth_per (r p).l (B.plain K d (r p)) t ht x k) (hc' t ht x k),
    h.axle.cloth_per _ _⟩

include g in
lemma dper (i : Bool) : Ev (v(p, i).u.Per univ ∧ v(p, i).source.Per univ) := by
  filter_upwards [g.play, hp, h.cut.ready.well] with _ hc hp hw
  have hc' : (Ground.curry (dr p i).cusp).Per univ := by
    rw [← hc p hp i, Capsule.dcusp, Ground.curry_uncurry]
    exact (EmitAPI.foot h.valid h.axle.P_pos (hw p hp) _ _ _).2.per
  exact ⟨fun t ht x k => congrArg₂ (· + ·)
      (h.axle.cloth_per (r p).l (B.dplain K d e (r p) (dr p i)) t ht x k) (hc' t ht x k),
    h.axle.cloth_per _ _⟩

end
end Pleat
end

/-!
# Feedback and response equations for the dressed exterior

Since neither the clip nor the dressing changes the field on the open set
through the sensors, the source equation with feedback holds on the front.
For responses we also pass from the two channels to arbitrary probes.
-/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf}

open Branching.EAlg SmoothBranching.EAlg Aperture.Locality
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## Feedback -/

/-- A fixed open through the sensors. -/
def panel (B : Board θ) := B.face \ B.chip

structure Socket (B : Board θ) [Cusp.Engine] : Prop where
  on_air : B.τ.On
  off : B.τ.k = 0
  locus : B.τ.setup.locus ⊆ B.fleet.clear

section
variable {B : Board θ} (h : B.Axle) {l : Lilt θ} (hf : B.Fitted l)
include h

lemma Axle.panel_open : IsOpen B.panel :=
  h.face_open.sdiff h.closed

include hf in
lemma Axle.panel_sub : B.panel ⊆ B.front l := by
  intro x hx
  rw [← h.Y_off hf hx.2, h.Y_face hf]
  exact hx.1

lemma Axle.panel_locus [Cusp.Engine] (s : B.Socket) : B.τ.setup.locus ⊆ B.panel :=
  fun _ hx => ⟨⟨(h.locus hx).1.1, s.locus hx⟩, fun hc => disjoint_left.mp h.chip_off hc hx⟩

end

namespace Socket

variable [Cusp.Engine] {B : Board θ} (s : B.Socket) (h : B.Axle)

include s

lemma stage : SetUp B.τ :=
  ⟨s.off, s.on_air.shrink, s.on_air.studio.periodic⟩

section
variable {b v : Laser.Band θ} {f g : TenField}
variable (hb : EqOn b.u.uncurry f B.panel) (hv : EqOn v.u.uncurry g B.panel)
include h hb

private def demo (_ : Board θ) (f : TenField) : Laser.Band θ :=
  .mk 0 0 (.mk (Ground.curry f) 0)

omit s h [Cusp.Engine] in
private lemma panel_demo : EqOn b.u.uncurry (demo B f).u.uncurry B.panel :=
  Ground.uncurry_curry f ▸ hb

lemma hold_env : B.τ.scene.env b.u = B.τ.scene.env (Ground.curry f) :=
  s.stage.env_congr (b := b) (b' := demo B f) h.panel_open (h.panel_locus s) (panel_demo hb)

include hv in
lemma hold_denv : B.τ.scene.denv b.u v.u =
    B.τ.scene.denv (Ground.curry f) (Ground.curry g) :=
  s.stage.denv_congr (b := b) (b' := demo B f) (c := v) (c' := demo B g)
    h.panel_open (h.panel_locus s) (panel_demo hb) (panel_demo hv)

end
end Socket

section
variable [MoldAPI] [MoldStencilAPI]
variable {B : Board θ} (h : B.Axle) {K d e : ℝ}
variable {r dr : Parade θ} {m dm : EnvFn} {q : TenField}
local notation "b" => B.sew K d r m
local notation "v" => B.dsew K d e r dr m dm q

include h

lemma Axle.panel_field (hf : B.Fitted r.l) (hd : 0 < d) :
    EqOn (b).u.uncurry (r.u K) B.panel := by
  intro x hx
  rw [h.sew_front hf (h.panel_sub hf hx), ← h.Y_off hf hx.2,
    h.fresh_off hf hd (h.tuckOff_chip hx.2)]

lemma Axle.panel_dfield (hr : B.Showtime r) (hd : 0 < d) (he : 0 < e) :
    EqOn (v).u.uncurry (r.du dr K) B.panel := by
  intro x hx
  have hf := hr.scroll.lilt.fit
  rw [h.dsew_front hf (h.panel_sub hf hx), ← h.Y_off hf hx.2,
    h.dfresh_off hr (h.face_sub hx.1) hd he _ (h.tuckOff_chip hx.2)]
  exact (h.closed.isOpen_compl.eventually_mem hx.2).mono fun _ => h.tuckOff_chip

end

section
variable {τ : Take θ} (ht : τ.k = 0) (b v : Laser.Band θ)
include ht

private lemma eqF :
    (b.take τ).F.uncurry = ress (τ.scene.env b.u).uncurry b.u.uncurry := by
  change (τ.scene.F b.u + τ.damp.op τ.k _).uncurry = _
  rw [ht, He.Damp.op_off, add_zero]
  funext x
  rw [ress, ← Ground.uncurry_j2]
  simp only [Ground.uncurry_apply]
  rfl

private lemma eqDF (a : ℝ) (w : Wired) :
    ((b.take τ).dF v.u + a • (b.take τ).extra w).uncurry =
    dRess (τ.scene.env b.u).uncurry ((τ.scene.denv b.u v.u).uncurry + a • w.uncurry)
      b.u.uncurry v.u.uncurry := by
  change ((τ.scene.dF b.u v.u + τ.damp.op τ.k _) + _).uncurry = _
  rw [ht, He.Damp.op_off, add_zero]
  funext x
  rw [dRess, ← Ground.uncurry_j2, ← Ground.uncurry_j2]
  simp only [Pi.add_apply, Pi.smul_apply, Ground.uncurry_apply]
  have h {E F : Type} [AddCommMonoid E] [AddCommMonoid F] [Module ℝ E] [Module ℝ F]
      (x y : E) (z : F) : (x + a • y, z) = (x, z) + a • (y, 0) := by ext <;> simp
  rw [h]
  rw [map_add, map_smul]
  rfl

end

/-! ## Equation on the front -/

section
variable [Cusp.Engine] [MoldAPI] [MoldStencilAPI]
variable {B : Board θ} (s : B.Socket) (h : B.Axle)
variable {K d e : ℝ} {r dr : Parade θ} {m dm : EnvFn} {q : TenField}
local notation "b" => B.sew K d r m
local notation "v" => B.dsew K d e r dr m dm q

namespace Socket

include s h

variable (hr : B.Showtime r) (hd : 0 < d) (he : 0 < e)
  (hm : (B.τ.scene.env (Ground.curry (r.u K))).uncurry = m)

include hr hd hm

lemma env :
    (B.τ.scene.env (b).u).uncurry = m := by
  rw [s.hold_env h (h.panel_field hr.scroll.lilt.fit hd), hm]

lemma eqn :
    EqOn ((b).take B.τ).F.uncurry (b).source.uncurry (B.front r.l) := by
  have hf := hr.scroll.lilt.fit
  rw [eqF s.off, s.env h hr hd hm, sew_source]
  intro x hx
  rw [h.cloth_front hf _ hx, ress, miss, ress, WJ.j2_congr
    ((h.sew_front hf).eventuallyEq_of_mem ((h.front_open hf).mem_nhds hx))]

variable {a : ℝ} {w : Wired}
  (hn : (B.τ.scene.denv (Ground.curry (r.u K)) (Ground.curry (r.du dr K))).uncurry +
    a • w.uncurry = dm)
include he hn

omit hm in
lemma denv : (B.τ.scene.denv (b).u (v).u).uncurry + a • w.uncurry = dm := by
  rw [s.hold_denv h (h.panel_field hr.scroll.lilt.fit hd) (h.panel_dfield hr hd he), hn]

lemma deqn {f : Aperture.Locality.Field} (hq : a • f.uncurry = q) :
    EqOn (((b).take B.τ).dF (v).u + a • ((b).take B.τ).extra w).uncurry
      ((v).source + a • f).uncurry (B.front r.l) := by
  have hf := hr.scroll.lilt.fit
  change EqOn _ ((v).source.uncurry + a • f.uncurry) _
  rw [eqDF s.off, s.env h hr hd hm, s.denv h hr hd he hn, dsew_source, hq]
  intro x hx
  have hu := (h.front_open hf).mem_nhds hx
  rw [Pi.add_apply, h.cloth_front hf _ hx, dmiss, Pi.sub_apply, sub_add_cancel, dRess, dRess,
    WJ.j2_congr ((h.sew_front hf).eventuallyEq_of_mem hu),
    WJ.j2_congr ((h.dsew_front hf).eventuallyEq_of_mem hu)]

end Socket
end

/-! ## Real linearity for the probes -/

private abbrev Force := Ground (Ten ℝ)

section
variable [Cusp.Engine] {τ : Take θ} (onair : τ.On) (quiet : τ.k = 0)
variable {b : Laser.Band θ} (hb : b.u.Class 1 univ)
  (hsafe : ∀ x ∈ τ.setup.locus, Reduced.Good (b.u.uncurry x))

include onair quiet hb hsafe in
private lemma mixDF (r s : ℝ) {v w : Force}
    (hv : v.Class 2 univ) (hw : w.Class 2 univ) :
    (b.take τ).dF (r • v + s • w) = r • (b.take τ).dF v + s • (b.take τ).dF w := by
  have h : Ha.Shape 1 τ.scene :=
    let p := onair.studio
    Ha.Shape.of_le ⟨⟨p.setup.smooth, p.paint⟩, p.timed, p.periodic.setup.span_pos⟩ le_top
  have hg : Ha.orthodox.ListenOK τ.scene b.u (τ.scene.region univ) := by
    refine ⟨τ.scene.oneNear hb, fun x hx => Reduced.C_cd contDiffAt_id ?_⟩
    have hx := hx.1
    rw [onair.shrink, τ.setup.shrink_sensors] at hx
    rw [Ground.uncurry_j1]
    exact hsafe _ (τ.setup.sensors_subset hx)
  have he (x : Force) : (b.take τ).dF x = Ha.orthodox.deval τ.scene b.u x := by
    change _ + τ.damp.op τ.k _ = _
    rw [quiet, He.Damp.op_off, add_zero]
    rfl
  simp only [he, ← Ha.Doctrine.deval_smul]
  funext t
  exact (hg.feed h.smooth).deval_add h .univ (hv.smul r) (hw.smul s) trivial

omit [Cusp.Engine] in
private lemma mixExtra (τ : Take θ) (r s : ℝ) (m n : Wired) :
    τ.extra (r • m + s • n) = r • τ.extra m + s • τ.extra n := by
  funext t x
  simp only [Take.extra, Pi.add_apply, Pi.smul_apply, ← map_smul, ← map_add, Prod.smul_mk,
    smul_zero, Prod.mk_add_mk, add_zero]

omit [Cusp.Engine] in
lemma twist_repr {E : Type} [AddCommGroup E] [Module ℝ E] (c : Cx E) (w : ℂ) :
    c w = w.re • c (Duo.key false) + (-w.im) • c (Duo.key true) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp [Duo.key, Complex.real_smul]

include onair quiet hb hsafe

lemma probe_eqn {Z : Set Sp} {d : Cx (Laser.Band θ)}
    {a : ℝ} {m : Cx Wired} {q : Cx (Ground (Ten ℝ))}
    (reg : ∀ i, (d (Duo.key i)).u.Class 2 univ)
    (h : ∀ i, EqOn ((b.take τ).dF (d (Duo.key i)).u +
        a • (b.take τ).extra (m (Duo.key i))).uncurry
      ((d (Duo.key i)).source + a • q (Duo.key i)).uncurry Z)
    (w : ℂ) :
    EqOn ((b.take τ).dF (d w).u + a • (b.take τ).extra (m w)).uncurry
      ((d w).source + a • q w).uncurry Z := by
  rw [twist_repr d w, twist_repr m w, twist_repr q w]

  have lin (x y z u : Ground (Ten ℝ)) :
      w.re • x + (-w.im) • y + a • (w.re • z + (-w.im) • u) =
        w.re • (x + a • z) + (-w.im) • (y + a • u) := by
    rw [smul_add, smul_add, smul_add, smul_comm a, smul_comm a (-w.im), add_add_add_comm]
  simp only [map_add, map_smul, mixExtra, mixDF onair quiet hb hsafe _ _ (reg _) (reg _), lin]
  intro x hx
  exact congrArg₂ (fun v u => w.re • v + (-w.im) • u) (h false hx) (h true hx)

end

/-! ## Exact copy at the origin -/

section

variable {B : Board θ} {K d : ℝ}
variable {φ : Scalar} {l : Lilt θ} {b₀ : Laser.Band θ}
variable {r : Parade θ} {m : EnvFn}

lemma Root.Y {p₀ : Page} (rt : B.Root p₀ l) : l.Y = id := by rw [Lilt.Y, rt.ξ, add_zero]

lemma Root.Z {p₀ : Page} (rt : B.Root p₀ l) : l.Z = id := by rw [Lilt.Z, rt.ζ, add_zero]

local notation "b" => B.sew K d r m

variable [Cusp.Engine] [MoldAPI] [MoldStencilAPI]

lemma Socket.copy (s : B.Socket) (h : B.Axle) (hd : 0 < d)
    (cap : B.D ⊆ sp ⁻¹' Ha.ki)
    (hr : B.Showtime r)
    (hm : (B.τ.scene.env (Ground.curry (r.u K))).uncurry = m)
    (base : b₀.take B.τ = B.τ)
    (rt : B.Root b₀.page l) (orig : B.Start φ l r.toScroll)
    (hq : B.Quiet r.plus) :
    Laser.Band.Copy (b) b₀ (B.front r.l) := by
  have hf := hr.scroll.lilt.fit
  have hu : b₀.u = B.τ.u := congrArg Take.u base
  rw [← orig.slow] at rt
  have enow : B.now r.l = B.E := by rw [now, rt.Y, image_id]
  have hg : EqOn (r.u K) r.l.g (B.now r.l) := by
    rw [enow]
    intro x hx
    simp only [Parade.u, Pi.add_apply, Wave.fast, Pi.smul_apply, Function.comp_apply,
      orig.amp (show WJ.angle r.w.φ K⁻¹ x ∈ padded B.E from hx), hq.wing hx,
      Pi.zero_apply, smul_zero, add_zero]

  have hr' : EqOn (B.fresh K d r) b₀.u.uncurry (B.now r.l) := by
    refine ((h.fresh_quiet hf hg (by rw [Parade.cusp, hq.cusp, add_zero])).trans hg).trans ?_
    rw [hu, enow]
    exact rt.field
  have eq : EqOn (b).u.uncurry b₀.u.uncurry (B.front r.l) :=
    (h.sew_front hf).trans (hr'.mono (h.front_sub hf))
  refine ⟨?_, ?_, rt.slots.trans (congrArg Take.slots base).symm, eq⟩
  · have he : (B.τ.scene.env b₀.u).uncurry = m := by
      rw [← s.env h hr hd hm]
      exact congrArg Ground.uncurry (s.stage.env_congr h.panel_open (h.panel_locus s)
        (eq.symm.mono (h.panel_sub hf)))
    have hz : EqOn (B.miss K d r m) 0 (B.now r.l) := by
      intro x hx
      calc
        _ = ress (B.τ.scene.env b₀.u).uncurry b₀.u.uncurry x := by
          rw [he, miss, ress, ress, WJ.j2_congr
            (hr'.eventuallyEq_of_mem ((enow.symm ▸ h.isOpen_E).mem_nhds hx))]
        _ = 0 := by
          rw [← eqF s.off, base, Ground.uncurry_apply]
          exact s.on_air.eqn _ (cap ((enow ▸ hx : x ∈ B.E).1))
    change Ground.curry (B.cloth r.l (B.miss K d r m)) = _
    rw [h.cloth_zero hz]
    rfl
  · change r.pages 0 = _
    rw [Parade.pages, hq.pages, add_zero, rt.pages]

end

/-! ## From pointwise jets to gauges -/

open scoped SmoothBranching.Weyl.Fast

variable {n : ℕ}

private lemma page_size {R : ℝ} {β : Budget} {f : Hy Page}
    (box : Ev (Function.support f ⊆ Page.box R))
    (hf : ∀ x : Hy (V 3), JetAt β n 1 f x) :
    f ≲g[β, Page.gauge n] 1 := by
  obtain ⟨c, hc, pos, hl⟩ := GRel.uniform (fun _ : V 3 => True)
    (jnorm n f) (fun _ => 1) fun x _ => (hf x).bound
  have hm : 1 ≤ max 1 R := le_max_left ..
  refine ⟨(max 1 R) ^ n * c, ?_, by simpa using (β.of_bound (Bound.const _)).mul hc⟩
  filter_upwards [box, pos, hl] with _ box pos hl
  refine Weyl.size_le (by positivity) fun i hi j hj x => ?_
  by_cases hx : x ∈ Page.box R
  · refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _)
      ((Page.norm_le_of_mem_box hx).trans (le_max_right ..)) i).trans
        (pow_le_pow_right₀ hm hi)) ?_ (norm_nonneg _) (by positivity)
    exact (iteratedFDeriv_le_jnorm hj).trans ((le_abs_self _).trans (by simpa using hl x trivial))
  · have hz : ⇑f =ᶠ[𝓝 x] 0 := ((Page.isClosed_box _).isOpen_compl.eventually_mem hx).mono
      fun _ hx => of_not_not (mt (@box _) hx)
    rw [(hz.iteratedFDeriv ℝ j).self_of_nhds]
    simp; positivity

private lemma slots_size {T S : Set ℝ} (h : T ⊆ S) (cv : Convex ℝ S) (ho : IsOpen S)
    {β : Budget} {f : Hy (ℝ → Cusp.Slots θ)}
    (hf : ∀ t : Hy ℝ, Ev (t ∈ S) → JetAt β n 1 f t) :
    f ≲g[β, Gauge.ofNorm.cube n T] 1 := by
  obtain ⟨c, hc, pos, hl⟩ := GRel.uniform (fun t : ℝ => t ∈ S)
    (jnorm n f) (fun _ => 1) fun t ht => (hf t ht).bound
  have hd : Ev (∀ t ∈ S, ContDiffAt ℝ n f t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (hf t ht).cd
  refine ⟨c, ?_, hc⟩
  filter_upwards [pos, hl, hd] with _ pos hl hd
  exact Gauge.cube_mono ((Ground.cube_jnorm_open_iff cv ho
    (fun t ht => (hd t ht).contDiffWithinAt)).mpr
      ⟨pos.le, fun t ht => (le_abs_self _).trans (by simpa using hl t ht)⟩) h

open Aperture.Paint
open Aperture (order)

local notation "lo" => (θ.S - 40 : ℕ)
local notation "hi" => weftOrder θ

lemma suborder (hθ : θ.Valid) :
    order θ + 20 ≤ hi ∧ θ.sound ≤ lo ∧ 2 ≤ lo := by
  refine ⟨?_, ?_, (safe_length hθ).1⟩
  · unfold Aperture.order weftOrder Turf.prominence
    upar at hθ.tower
  · unfold Turf.sound
    upar at hθ.tower

/-- Pointwise version of the Ringing estimates; a time envelope is
allowed here to include responses with non-unit twists. -/
structure Knit (β : Budget) (R : ℝ) (a : Hy (ℝ → ℝ)) (b : Hy (Laser.Band θ)) : Prop where
  valid : θ.Valid
  per : Ev (b.u.Per univ ∧ b.source.Per univ)
  box : Ev (Function.support b.page ⊆ Page.box R)
  page (x : Hy (V 3)) : AllJetAt β 1 b.page x
  slots (t : Hy ℝ) : JetAt β θ.pitch (a t) b.slots t
  field (y : Hy Sp) : JetAt β lo (a (y 0)) b.u.uncurry y
  source (y : Hy Sp) : Frail β hi (a (y 0)) b.source.uncurry y

namespace Knit

variable {β : Budget} {R : ℝ} {a : Hy (ℝ → ℝ)} {b c : Hy (Laser.Band θ)}
variable (h : Knit β R a b) (g : Knit β R a c)
include h

lemma reg : Ev (b.u.Class lo univ) :=
  (show Ev (∀ y : Sp, ContDiffAt ℝ lo b.u.uncurry y) from
    ev_forall.mpr fun y => (h.field y).cd).mono fun h _ _ _ => h _

include g in
lemma add : Knit β R a (b + c) where
  valid := h.valid
  per := (h.per.and g.per).mono fun ⟨⟨f, m⟩, u, v⟩ =>
    ⟨fun t ht x k => congrArg₂ (· + ·) (f t ht x k) (u t ht x k),
     fun t ht x k => congrArg₂ (· + ·) (m t ht x k) (v t ht x k)⟩
  box := (h.box.and g.box).mono fun ⟨hx, hy⟩ => (Page.supported _).add_mem hx hy
  page x := (h.page x).add (g.page x)
  slots t := (h.slots t).add (g.slots t)
  field y := (h.field y).add (g.field y)
  source y := (h.source y).add (g.source y)

lemma smul {r : Hy ℝ} (hr : r ≲[β] 1) : Knit β R a (r • b) where
  valid := h.valid
  per := h.per.mono fun ⟨f, m⟩ =>
    ⟨fun t ht x k => congrArg (r • ·) (f t ht x k), fun t ht x k => congrArg (r • ·) (m t ht x k)⟩
  box := h.box.mono fun hx => (Page.supported _).smul_mem _ hx
  page x n := by simpa only [one_mul] using! (h.page x n).const_smul hr
  slots t := by simpa only [one_mul] using! (h.slots t).const_smul hr
  field y := by simpa only [one_mul] using! (h.field y).const_smul hr
  source y := by
    obtain ⟨_, ha, hs⟩ := (h.source y).smaller
    exact Frail.of_jet (hs.const_smul hr) (by simpa using ha)

lemma field_coat (y : Hy Sp) (ha : a (y 0) ≲ 1) :
    Coat β.Bound θ.sound b.u.uncurry y :=
  .big (((h.field y).of_le (.of_forall (suborder h.valid).2.1)).mono (β.of_bound ha))

lemma source_coat (y : Hy Sp) (ha : a (y 0) ≲ 1) :
    Coat β.Little (order θ) b.source.uncurry y :=
  let l := ((h.source y).of_le ((Nat.le_add_right ..).trans (suborder h.valid).1)).mono
    (β.of_bound ha)
  ⟨l.1, l.2.little⟩

lemma ringing (he : β = pulse.poly) (ha : ∀ t : Hy ℝ, a t ≲ 1) :
    Laser.Band.Ringing R (order θ) b := by
  subst β
  exact
    { per := h.per.mono fun p => p.1
      per_source := h.per.mono fun p => p.2
      box := h.box
      page := fun n => page_size h.box fun x => h.page x n
      slots := slots_size (T := univ) subset_rfl (convex_univ) isOpen_univ fun t _ =>
        (h.slots t).mono (Budget.of_bound _ (ha t))
      u := Coat.iso_univ fun x => h.field_coat x (ha _)
      source := Coat.iso_univ fun x => h.source_coat x (ha _) }

end Knit

variable [Cusp.Engine]

/-- Pointwise response regularity for one probe value. -/
structure KnitD (β : Budget) (R : ℝ) (a : Hy (ℝ → ℝ)) (τ : Hy (Take θ))
    (v : Hy (Laser.Band θ)) (k : Hy (ℤ → Page)) : Prop extends Knit β R a v where
  law : Ev (τ.tip.DLaw v.beat univ)
  rem (x : Hy Sp) : JetAt β hi (a (x 0)) (v.drem τ k).uncurry x

namespace KnitD

section
variable (τ : Take θ) (x y : Laser.Band θ) (k l : ℤ → Page) (r : ℝ)

omit [Cusp.Engine] in
private lemma beat_add : (x + y).beat = x.beat + y.beat :=
  Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)

omit [Cusp.Engine] in
private lemma beat_smul : (r • x).beat = r • x.beat :=
  Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl)

private lemma drem_add :
    (x + y).drem τ (k + l) = x.drem τ k + y.drem τ l := by
  simp only [Laser.Band.drem, Laser.Band.dcusp, beat_add, Cusp.Input.dplay, map_add,
    LinearMap.add_apply]
  abel

private lemma drem_smul : (r • x).drem τ (r • k) = r • x.drem τ k := by
  simp only [Laser.Band.drem, Laser.Band.dcusp, beat_smul, Cusp.Input.dplay, map_smul,
    LinearMap.smul_apply, smul_sub, smul_add]

end

variable {β : Budget} {R : ℝ} {a : Hy (ℝ → ℝ)} {τ : Hy (Take θ)}
variable {v w : Hy (Laser.Band θ)} {k l : Hy (ℤ → Page)}
variable (h : KnitD β R a τ v k)
include h

lemma add (g : KnitD β R a τ w l) : KnitD β R a τ (v + w) (k + l) where
  toKnit := h.toKnit.add g.toKnit
  law := (h.law.and g.law).mono fun ⟨h, g⟩ => by rw [beat_add]; exact h.add g
  rem x := by simp only [drem_add]; exact (h.rem x).add (g.rem x)

lemma smul {r : Hy ℝ} (hr : r ≲[β] 1) : KnitD β R a τ (r • v) (r • k) where
  toKnit := h.toKnit.smul hr
  law := h.law.mono fun h => by rw [beat_smul]; exact h.smul _
  rem x := by
    simp only [drem_smul]
    simpa only [one_mul] using! (h.rem x).const_smul hr

omit h

private def whirlMap (z : ℂ) (c : Cx (Laser.Band θ)) : Cx (ℤ → Page) where
  toFun := Laser.Band.whirl z c
  map_add' w u := by ext; simp [Laser.Band.whirl, add_mul]
  map_smul' r w := by
    funext i
    rw [Laser.Band.whirl, smul_mul_assoc, map_smul, map_smul]
    rfl

omit [Cusp.Engine] in
lemma re_bound {s : Hy ℂ} (hs : ‖s‖ ≲ 1) : s.re ≲ 1 :=
  .trans (.of_abs_le (.of_forall ((Complex.abs_re_le_norm _).trans (le_abs_self _)))) hs

omit [Cusp.Engine] in
lemma im_bound {s : Hy ℂ} (hs : ‖s‖ ≲ 1) : -s.im ≲ 1 :=
  .trans (.of_abs_le (.of_forall
    ((abs_neg _).le.trans ((Complex.abs_im_le_norm _).trans (le_abs_self _))))) hs

lemma probe {z : Hy ℂ} {D : Hy (Cx (Laser.Band θ))}
    (h : ∀ i, KnitD β R a τ (D (Duo.key i)) (Laser.Band.whirl z D (Duo.key i)))
    {s : Hy ℂ} (hs : ‖s‖ ≲ 1) :
    KnitD β R a τ (D s) (Laser.Band.whirl z D s) := by
  change KnitD β R a τ (D s) (whirlMap z D s)
  conv => arg 5; ext; rw [twist_repr D s]
  conv => arg 6; ext; rw [twist_repr (whirlMap z D) s]
  exact ((h false).smul (β.of_bound (re_bound hs))).add
    ((h true).smul (β.of_bound (im_bound hs)))

include h

lemma rem_coat (x : Hy Sp) (ha : a (x 0) ≲ 1) :
    Coat β.Bound (order θ) (v.drem τ k).uncurry x :=
  .big (((h.rem x).mono (β.of_bound ha)).of_le (.of_forall (by have := suborder h.valid; omega)))

lemma follow (he : β = pulse.poly) (ha : ∀ t : Hy ℝ, a t ≲ 1) :
    Laser.Band.Follow τ R (order θ) v k ∅ := by
  subst β
  exact { h.toKnit.ringing rfl ha with
    law := h.law
    rem := Coat.iso_univ fun x => h.rem_coat x (ha _)
    eqn := .of_forall (fun hx => False.elim hx) }

lemma stint (he : β = pulse.poly)
    (ha : ∀ t : Hy ℝ, (∃ M : ℝ, Ev (|t| ≤ M)) → a t ≲ 1) :
    Laser.Band.Stint τ R (order θ) v k ∅ := by
  subst β

  refine
    { per := h.per.mono fun p => p.1
      per_source := h.per.mono fun p => p.2
      box := h.box
      page := fun n => page_size h.box fun x => h.page x n
      source := Coat.iso_stint fun x hx => h.toKnit.source_coat x (ha _ hx)
      u := Coat.iso_stint fun x hx => h.toKnit.field_coat x (ha _ hx)
      slots := ?_
      reg := h.toKnit.reg.mono fun c => c.of_le ((Nat.sub_le ..).trans (suborder h.valid).2.1)
      law := h.law
      rem := Coat.iso_stint fun x hx => h.rem_coat x (ha _ hx)
      eqn := .of_forall (fun hx => False.elim hx) }
  intro M
  refine slots_size (S := Ioo (-(M + 1)) (M + 1)) ?_ (convex_Ioo ..) isOpen_Ioo ?_
  · intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    exact (h.slots t).mono (Budget.of_bound _ (ha t
      ⟨_, ht.mono fun h => abs_le.mpr ⟨h.1.le, h.2.le⟩⟩))

end KnitD

/-! ## Application to the dressed band -/

section
omit [Cusp.Engine]
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {β : Budget} {a : Hy ℝ} {f : Hy (E × F → G)} {p : Hy E} {x : Hy F}

lemma fix_jet (hf : JetAt β n a f (p, x)) : JetAt β n a (fun x => f (p, x)) x := by
  have h : JetAt β n 1 (fun z => z - x) x :=
    (JetAt.id (x := (0 : Hy F)) (by simpa using β.of_bound (Bound.const 0))).slide
      (v := x) (.of_forall (sub_self _)) (.of_forall (.of_forall fun _ => rfl))
  exact hf.comp_centered (f := fun z => (p, z)) ((JetAt.zero.prodMk h).congr
    (.of_forall (.of_forall fun _ => Prod.ext (sub_self _) rfl))) (.const _)

lemma fix_frail (hf : Frail β n a f (p, x)) : Frail β n a (fun x => f (p, x)) x :=
  let ⟨_, h, hj⟩ := hf.smaller
  .of_jet (fix_jet hj) h
end

omit [Cusp.Engine] in
private lemma pages_box (B : Board θ) (hv : 0 < B.venue) {u v : Page}
    (hu : Function.support u ⊆ Page.box B.venue)
    (hv' : Function.support v ⊆ Page.box (B.venue + 2)) :
    Function.support (u + v) ⊆ Page.box (B.venue + 4) :=
  (Page.supported _).add_mem (hu.trans (Page.box_mono hv (by linarith)))
    (hv'.trans (Page.box_mono (by linarith) (by linarith)))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {B : Board θ}
variable {φ : Scalar} {U : Set P} {r : Hy (P → Parade θ)} {m : Hy (P → EnvFn)}
variable {z : Hy ℂ} {dr : Hy (P → Duo (Parade θ))}
variable {dm : Hy (P → Duo EnvFn)} {q : Hy (P → Duo TenField)} {d e : Hy ℝ}
variable (h : B.Pleat φ U r m d)
variable (g : B.PleatD z U r m d dr dm q e)
variable {p : Hy P} (hp : Ev (p ∈ U))

local notation "β" => B.ω.poly
local notation "K" => B.ω.K
local notation "b(" t ")" => B.sew K d (r t) (m t)
local notation "v(" t ", " i ")" => B.dsew K d e (r t) (dr t i) (m t) (dm t i) (q t i)
local notation "cx(" t ")" => Duo.cx (fun i => v(t, i))
local notation "t(" p ")" => Laser.Band.take b(p) B.τ
local notation "R" => (B.venue + 4)

namespace Pleat

variable (hv : 0 < B.venue) (hw : B.ω.poly = pulse.poly)

include h hp

lemma sew_box (hv : 0 < B.venue) :
    Ev (Function.support b(p).page ⊆ Page.box R) :=
  filter_all _ => pages_box B hv (((¡h.showtime) p ¡hp).scroll.lilt.lit.pages 0)
    (((¡h.trim.gleam) p ¡hp).pages 0)

lemma tape_time :
    Ev (Function.Periodic b(p).slots B.P) :=
  filter_all _ => fun t =>
    repeats_one_diag.mp ((¡h.showtime) p ¡hp).scroll.lilt.echo.slots t trivial

variable [FiniteDimensional ℝ P] [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]

omit [Capsule.ForwardAPI] in
lemma good : Ev (∀ x ∈ B.front (r p).l, Reduced.Good (b(p).u.uncurry x)) := by
  filter_upwards [hp, h.safe, h.fit] with _ hp hs hf x hx
  rw [h.axle.sew_front (hf p hp) hx]
  exact hs p hp _ (h.axle.front_sub (hf p hp) hx)

omit h hp [FiniteDimensional ℝ P] [Cusp.Engine] [Capsule.ForwardAPI] [Capsule.ClipAPI]
  [MoldAPI] [MoldStencilAPI] in
private lemma period_field {y : Ground (Ten ℝ)}
    (hy : Function.Periodic y.uncurry (tx B.P 0)) : Function.Periodic y B.P := by
  intro t
  funext x
  simpa [← tx_add] using hy (tx t x)

lemma sew_time : Ev (Laser.Band.Time B.P b(p)) :=
  filter_all _ => ⟨period_field ((¡h.echo_source) p ¡hp), period_field ((¡h.echo_field) p ¡hp),
    ¡(h.tape_time hp)⟩

variable [Cusp.EmitAPI]

include hv in
lemma knit : Knit β R 1 b(p) where
  valid := h.valid
  per := h.per hp
  box := h.sew_box hp hv
  page x n := fix_jet (h.page hp x n)
  slots t := fix_jet (h.slots hp t _)
  field x := fix_jet (h.field hp x)
  source x := fix_frail (h.source hp x)

variable [Cusp.LocatorAPI]

include hv hw in
lemma chair (s : B.Socket)
    (hm : Ev ((B.τ.scene.env (Ground.curry ((r p).u K))).uncurry = m p)) :
    Laser.Band.Chair B.τ R (order θ) b(p) (B.front (r p).l) where
  toRinging := (h.knit hp hv).ringing hw fun _ => .rfl
  reg := (h.twin hp).mono fun a => a.2
  law := h.law hp
  foot := by
    filter_upwards [h.twin hp, hp, h.medium.foot] with _ ht hp hf t _
    rw [ht.1.footprint]
    exact hf p hp t trivial
  rem := by
    rw [← hw]
    exact Coat.iso_univ fun x => .big ((fix_jet (h.rem_hi hp x)).of_le
      (.of_forall (show order θ ≤ hi by have := suborder h.valid; omega)))
  eqn := filter_all _ => s.eqn h.axle ((¡h.showtime) p ¡hp) ¡h.pos ¡hm

include hv g

lemma dknit (i : Bool) :
    KnitD β R (fare B.P z) t(p) v(p, i) (Laser.Band.whirl z cx(p) (Duo.key i)) where
  valid := h.valid
  per := h.dper g hp i
  box := filter_all _ => pages_box B hv
    ((((¡g.showtime) p ¡hp).scroll.lilt.lit i).pages 0)
    (((¡g.trim.gleam) p ¡hp i).pages 0)
  page x n := fix_jet (g.page hp i x n)
  slots t := fix_jet (g.slots hp i t _)
  field x := fix_jet (h.dfield g hp i x)
  source x := fix_frail (h.dsource g hp i x)
  law := h.dlaw g hp i
  rem x := (fix_jet (h.dweb_jet g hp i x)).congr ((h.drem g hp i).mono fun he =>
    .of_forall (congrFun he))

lemma probe {w : Hy ℂ} (hw : ‖w‖ ≲ 1) :
    KnitD β R (fare B.P z) t(p) (cx(p) w) (Laser.Band.whirl z cx(p) w) :=
  KnitD.probe (fun i => by simp only [Duo.cx_key]; exact h.dknit g hp hv i) hw

omit hv [Cusp.LocatorAPI] [Cusp.EmitAPI] in
lemma twist : Ev (Laser.Band.Twist B.P z cx(p)) := by
  filter_upwards [h.echo_dfield g, h.echo_dsource g, g.showtime, hp] with _ hu hs hl hp
  constructor
  · intro w t
    funext x
    have he := hs p hp (tx t x) trivial
    simp only [← tx_add, add_zero, Ground.uncurry_tx] at he
    exact he.probe w
  · intro w t
    funext x
    have he := hu p hp (tx t x) trivial
    simp only [← tx_add, add_zero, Ground.uncurry_tx] at he
    exact he.probe w
  · intro w t
    exact ((hl p hp).scroll.lilt.echo.slots t trivial).probe w

omit h hp hv [FiniteDimensional ℝ P] [Capsule.ForwardAPI] [Capsule.ClipAPI]
  [MoldAPI] [MoldStencilAPI] [Cusp.EmitAPI] [Cusp.LocatorAPI] in
lemma fare_bound (t : Hy ℝ) (ht : ∃ M : ℝ, Ev (|t| ≤ M)) : fare B.P z t ≲ 1 := by
  obtain ⟨M, hM⟩ := ht
  have hb : t ≲ 1 :=
    .trans (.of_abs_le (hM.mono fun h => h.trans (le_abs_self _))) (.const M)
  exact (g.steady.ratio t 0 (by simpa using hb)).trans (by simp [fare]; exact .rfl)

include hw

lemma answer (s : B.Socket) (hm : Ev ((B.τ.scene.env (Ground.curry ((r p).u K))).uncurry = m p))
    {k : GlobalK.Kind} {f : Hy (Cx (Ground (Ten ℝ)))} {a : Hy (Cx Wired)}
    (hn : Ev (∀ i, (B.τ.scene.denv (Ground.curry ((r p).u K))
      (Ground.curry ((r p).du (dr p i) K))).uncurry +
        pulse.a ^ 4 • (a (Duo.key i)).uncurry = dm p i))
    (hq : Ev (∀ i, pulse.a ^ 4 • (f (Duo.key i)).uncurry = q p i))
    (unit : k ≠ .pin → Ev (‖z‖ = 1))
    (page : k = .pin → Ev (∀ i, (dr p i).pages = 0)) :
    Aperture.Answer t(p) R (B.front (r p).l) k z f a cx(p) where
  twist := h.twist g hp
  page hk := by
    filter_upwards [page hk] with _ hz w
    rw [Duo.cx_apply, map_sub, map_smul, map_smul]
    change _ • (dr p false).pages 0 - _ • (dr p true).pages 0 = _
    simp [hz]
  follow _ hw' hk := (h.probe g hp hv hw').follow hw fun t =>
    .of_ev_eq ((unit hk).mono fun hz => fare_of_unit _ hz _)
  stint _ hw' _ := (h.probe g hp hv hw').stint hw (fare_bound g)
  eqn w _ := by

    have k2 := (suborder h.valid).2.2
    filter_upwards [hp, h.showtime, h.pos, g.pos, hm, hn, hq, h.good hp, (h.knit hp hv).reg,
      (h.dknit g hp hv false).toKnit.reg, (h.dknit g hp hv true).toKnit.reg]
      with _ hp hr hd he hm hn hq hg hb hv hw
    refine probe_eqn s.on_air s.off (hb.of_le (by omega)) ?_ ?_ ?_ w
    · intro x hx
      exact hg _ (h.axle.panel_sub (hr p hp).scroll.lilt.fit (h.axle.panel_locus s hx))
    · intro i
      rw [Duo.cx_key]
      cases i
      · exact hv.of_le k2
      · exact hw.of_le k2
    · intro i
      rw [Duo.cx_key]
      exact s.deqn h.axle (hr p hp) hd he hm (hn i) (hq i)

omit hv hw [Cusp.EmitAPI] [Cusp.LocatorAPI] in
lemma probe_high {w : Hy ℂ} (hw : ‖w‖ ≲ 1)
    {y : Hy Sp} (hs : Ev (‖sp y‖ ≤ 0.5))
    (he : 1 ≲ ‖y - (B.full (r p)).i.tip (y 0)‖) :
    JetAt β hi (fare B.P z (y 0)) (cx(p) w).u.uncurry y := by
  conv => arg 4; ext; rw [twist_repr _ w, Duo.cx_key, Duo.cx_key]
  simpa only [one_mul] using! ((fix_jet (h.dfield_high g hp false hs he)).const_smul
    ((β).of_bound (KnitD.re_bound hw))).add
    ((fix_jet (h.dfield_high g hp true hs he)).const_smul ((β).of_bound (KnitD.im_bound hw)))

end Pleat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
