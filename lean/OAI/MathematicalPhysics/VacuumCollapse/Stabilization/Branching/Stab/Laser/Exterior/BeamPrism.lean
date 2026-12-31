module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.WrIn
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamSleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Lenses on the lanes

Jet estimates in board lenses can equally well be made in ray coordinates
on sleeves (fundamental or echo). The rates in these estimates involve
a power of the lens radius; this is comparable to the corresponding
power of the exponential ray scale.

This equivalence is by changes of charts:
* Away from the tip, all coordinate changes cost nothing. (Control
  through endpoints of sleeves follows by our clearance conditions.)
* Near the tip, we are on an incoming lane. We pass from label
  coordinates to comoving by `Tail`, then to the board lens by scaling.

We also prove the jacket estimates of `Silver` here.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

attribute [local irreducible] AllJetAt

/-!
## Pointed changes of chart

We'll relate jet estimates in different lenses. We package the
transitions in terms of pointed maps which are bounded in all positive
derivatives at the point.
-/

section

variable {X Y Z M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : Hy X} {y : Hy Y} {z : Hy Z} {β : Budget} {a : Hy ℝ}

structure JetRoute (f : Hy (X → Y)) (x : Hy X) (y : Hy Y) : Prop where
  val : Ev (f x = y)
  jet : AllJetAt .base 1 (fun v => f v - y) x

namespace JetRoute

variable {f : Hy (X → Y)}

lemma source {x' : Hy X} (h : JetRoute f x y) (he : Ev (x' = x)) : JetRoute f x' y :=
  ⟨(he.and h.val).mono fun ⟨e,v⟩ => by rwa [e],
   h.jet.congr_point (he.mono Eq.symm)⟩

lemma target {y' : Hy Y} (h : JetRoute f x y) (he : Ev (y = y')) : JetRoute f x y' :=
  ⟨(h.val.and he).mono fun ⟨v,e⟩ => v.trans e,
   h.jet.congr (he.mono fun e => by rw [e])⟩

lemma congr {g : Hy (X → Y)} (h : JetRoute f x y) (he : Ev (g =ᶠ[𝓝 x] f)) :
    JetRoute g x y :=
  ⟨(he.and h.val).mono fun ⟨e,v⟩ => e.eq_of_nhds.trans v,
   h.jet.congr (he.mono fun e => e.sub .rfl)⟩

lemma centered (h : JetRoute f x y) :
    AllJetAt β 1 (fun v => f v - f x) x :=
  (h.target (h.val.mono Eq.symm)).jet.mono_budget β.base_le

lemma pull (h : JetRoute f x y) {g : Hy (Y → Z)} (hg : AllJetAt β a g y) :
    AllJetAt β a (g ∘ f) x :=
  .comp_centered (g := g) (f := f) (hg.congr_point (h.val.mono Eq.symm)) h.centered

lemma tendsto (h : JetRoute f x y) : Ev (Tendsto f (𝓝 x) (𝓝 y)) := by
  filter_upwards [all_cd h.jet 1, h.val] with _ cd v
  simpa only [sub_add_cancel, v] using (cd.continuousAt.add_const y).tendsto

lemma trans {g : Hy (Y → Z)} (h : JetRoute f x y) (k : JetRoute g y z) :
    JetRoute (g ∘ f) x z :=
  ⟨(h.val.and k.val).mono fun ⟨e,v⟩ => by rw [Function.comp_apply, e, v], h.pull k.jet⟩

lemma of_jet (hf : AllJetAt .base 1 f x) : JetRoute f x (f x) :=
  ⟨.of_forall rfl, hf.sub (.const hf.val)⟩

lemma id : JetRoute (fun v => v) x x :=
  ⟨.of_forall rfl, Ride.centered_id⟩

lemma prodMk {g : Hy (X → Z)} (hf : JetRoute f x y) (hg : JetRoute g x z) :
    JetRoute (fun v => (f v, g v)) x (y,z) :=
  ⟨(hf.val.and hg.val).mono fun ⟨e,v⟩ => congrArg₂ Prod.mk e v, hf.jet.prodMk hg.jet⟩

lemma fst : JetRoute Prod.fst (x,y) x :=
  ⟨.of_forall rfl, (id (x := (x,y))).jet.fst⟩

lemma snd : JetRoute Prod.snd (x,y) y :=
  ⟨.of_forall rfl, (id (x := (x,y))).jet.snd⟩

lemma withLeft (hf : JetRoute f x y) (z : Hy Z) :
    JetRoute (fun v => (v.1, f v.2)) (z,x) (z,y) :=
  fst.prodMk (snd.trans hf)

lemma withRight (hf : JetRoute f x y) (z : Hy Z) :
    JetRoute (fun v => (f v.1, v.2)) (x,z) (y,z) :=
  (fst.trans hf).prodMk snd

lemma plus (hf : JetRoute f x y) (t : Hy Y) :
    JetRoute (fun v => f v + t) x (y + t) :=
  ⟨hf.val.mono fun e => by rw [e], by simpa using hf.jet⟩

lemma clm_hy {L : Hy (X →L[ℝ] Y)} (h : ‖L‖ ≲ 1) : JetRoute L x (L x) := by
  refine ⟨.of_forall rfl, ?_⟩
  have hc : AllJetAt .base 1 (fun _ => L) x := .const (Budget.base.of_bound h)
  simpa only [one_mul, map_sub] using hc.clm_apply (id (x := x)).jet

lemma clm (L : X →L[ℝ] Y) : JetRoute L x (L x) :=
  clm_hy (.const _)

lemma const : JetRoute (fun _ => y) x y :=
  ⟨.of_forall rfl, .const (by simp only [sub_self]; exact .const _)⟩

end JetRoute

/-- A way to pass between charts: a pointed transition both ways,
commuting as germs. Thus jet tests on a field can equally well be made
in either chart. -/
structure Portal (f : Hy (X → M)) (x : Hy X) (g : Hy (Y → M)) (y : Hy Y) : Prop where
  forth : ∃ u : Hy (X → Y), JetRoute u x y ∧ Ev (f =ᶠ[𝓝 x] g ∘ u)
  back : ∃ v : Hy (Y → X), JetRoute v y x ∧ Ev (g =ᶠ[𝓝 y] f ∘ v)

namespace Portal

variable {f : Hy (X → M)} {g : Hy (Y → M)}

lemma symm (h : Portal f x g y) : Portal g y f x :=
  ⟨h.back, h.forth⟩

private lemma join {q : Hy (Z → M)}
    (h : Portal f x g y) (k : Portal g y q z) :
    ∃ u : Hy (X → Z), JetRoute u x z ∧ Ev (f =ᶠ[𝓝 x] q ∘ u) := by
  obtain ⟨u, hu, eu⟩ := h.forth
  obtain ⟨v, hv, ev⟩ := k.forth
  refine ⟨_, hu.trans hv, ?_⟩
  filter_upwards [eu, ev, hu.tendsto] with _ eu ev t
  exact eu.trans (ev.comp_tendsto t)

lemma trans {q : Hy (Z → M)}
    (h : Portal f x g y) (k : Portal g y q z) :
    Portal f x q z :=
  ⟨join h k, join k.symm h.symm⟩

lemma eq {x' : Hy X} {g : Hy (X → M)}
    (e : Ev (x = x' ∧ f = g)) : Portal f x g x' := by
  constructor
  · exact ⟨_, JetRoute.id.target e.left, e.right.mono fun e => by rw [e]; exact .rfl⟩
  · exact ⟨_, JetRoute.id.source (e.left.mono Eq.symm),
      e.right.mono fun e => by rw [e]; exact .rfl⟩

lemma translate {x' : Hy X} {g : Hy (X → M)}
    (t : Hy X) (hx : Ev (x' = x + t)) (e : Ev (∀ u, f u = g (u + t))) :
    Portal f x g x' := by
  refine ⟨⟨_, (JetRoute.id.plus t).target (hx.mono Eq.symm), e.mono (.of_forall ·)⟩,
    ⟨_, (JetRoute.id.plus (-t)).target (hx.mono fun e => by simp [e]), ?_⟩⟩
  exact e.mono fun e => .of_forall fun v => by simp [e]

lemma pull (h : Portal f x g y) {q : Hy (M → Z)} (hg : AllJetAt β a (q ∘ g) y) :
    AllJetAt β a (q ∘ f) x := by
  obtain ⟨_, r, e⟩ := h.forth
  exact (r.pull hg).congr (e.mono fun e => e.fun_comp q)

lemma iff (h : Portal f x g y) (q : Hy (M → Z)) :
    AllJetAt β a (q ∘ f) x ↔ AllJetAt β a (q ∘ g) y :=
  ⟨h.symm.pull, h.pull⟩

lemma post {N : Type} (h : Portal f x g y) (q : Hy (M → N)) :
    Portal (q ∘ f) x (q ∘ g) y := by
  constructor
  · obtain ⟨_, r, e⟩ := h.forth
    exact ⟨_, r, e.mono fun e => e.fun_comp q⟩
  · obtain ⟨_, r, e⟩ := h.back
    exact ⟨_, r, e.mono fun e => e.fun_comp q⟩

lemma withLeft (h : Portal f x g y) (z : Hy Z) :
    Portal (Prod.map id f) (z, x) (Prod.map id g) (z, y) := by
  constructor
  · obtain ⟨_, r, e⟩ := h.forth
    exact ⟨_, r.withLeft z, e.mono fun e =>
      ((continuous_snd.tendsto (z,x)).eventually e).mono fun _ e => Prod.ext rfl e⟩
  · obtain ⟨_, r, e⟩ := h.back
    exact ⟨_, r.withLeft z, e.mono fun e =>
      ((continuous_snd.tendsto (z,y)).eventually e).mono fun _ e => Prod.ext rfl e⟩

lemma withRight (h : Portal f x g y) (z : Hy Z) :
    Portal (Prod.map f id) (x, z) (Prod.map g id) (y, z) := by
  constructor
  · obtain ⟨_, r, e⟩ := h.forth
    exact ⟨_, r.withRight z, e.mono fun e =>
      ((continuous_fst.tendsto (x,z)).eventually e).mono fun _ e => Prod.ext e rfl⟩
  · obtain ⟨_, r, e⟩ := h.back
    exact ⟨_, r.withRight z, e.mono fun e =>
      ((continuous_fst.tendsto (y,z)).eventually e).mono fun _ e => Prod.ext e rfl⟩

end Portal
end

/-! ## Lenses on sleeves -/

namespace Board

open Branching.Wedge SmoothBranching.Wedge

variable {θ : Turf} {B : Board θ} {ℓ : Hy Lens}

namespace Globe

variable (G : B.Globe)
include G

lemma route_cam (hℓ : Ev (B.Uses ℓ)) : JetRoute ℓ.cam ℓ.dot ℓ.x :=
  ⟨.of_forall rfl, (G.cam_ride (w := 1) hℓ).centered.base⟩

/-! ### Off the tip: through a plain board lens -/

private lemma unzoom_route {c : Hy Sp} (hc : Ev (c ∈ B.S.band)) (hr : B.S.ρ (sp c) ≐ 1) :
    JetRoute (B.S.unzoom c) c 0 := by
  have hp := hc.mono fun h => G.sector_valid.ρ_pos h
  have n : ‖B.S.r.scaleL (B.S.ρ (sp c))⁻¹‖ ≲ 1 := by
    refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      (show (B.S.ρ (sp c))⁻¹ ≲ 1 by simpa using hr.inv.1)
    filter_upwards [hc, hp] with _ hc hp
    exact (G.sector_valid.weights.norm_scaleL (inv_pos.mpr hp)).trans
      (max_le le_rfl ((one_le_inv₀ hp).mpr (G.sector_valid.ρ_lt_one_band hc).le))
  simpa only [add_neg_cancel, map_zero] using!
    ((JetRoute.id (x := c)).plus (-c)).trans (JetRoute.clm_hy n)

private lemma portal_plain_focus {c : Hy Sp}
    (hc : Ev (c ∈ B.S.band)) (hr : B.S.ρ (sp c) ≐ 1) :
    Portal (B.cam c) 0 id (B.focus c).x := by
  constructor
  · exact ⟨_, G.route_cam (hc.mono uses_focus), .of_forall .rfl⟩
  simp only [focus_x]
  have rx : JetRoute B.unX (B.X c) (B.unX (B.X c)) :=
    ⟨.of_forall rfl, G.unX_jet _ (hc.mono fun hc => G.E_sp (G.band_sub ⟨_, hc, rfl⟩))⟩
  simp only [G.unX_X] at rx
  exact ⟨_, rx.trans (G.unzoom_route hc hr), hc.mono fun hc =>
    .of_forall fun v => by simp [cam, G.sector_valid.zoom_unzoom hc, G.X_unX]⟩

lemma portal_plain (hℓ : Ev (B.Uses ℓ)) (hr : ℓ.r ≐ 1) :
    Portal ℓ.cam ℓ.dot id ℓ.x := by
  rcases split_uses hℓ with (⟨x, -, e⟩|⟨c, hc, e⟩)
  · exact .eq (e.mono fun e => by rw [e]; exact ⟨rfl,rfl⟩)
  have hr' : B.S.ρ (sp c) ≐ 1 := SameOrder.trans
    (.of_ev_eq (e.mono fun e => by rw [e]; rfl)) hr
  refine Portal.trans (.eq ?_) ((G.portal_plain_focus hc hr').trans (.eq ?_)) <;>
    exact e.mono fun e => by rw [e]; exact ⟨rfl,rfl⟩

variable {y : Hy Sp} {i : Fin B.count} {s : Half} {w : ℝ}

lemma portal_large (hw : w < 16) (hy : Ev (y ∈ B.sleeve i s w))
    (h : ¬ B.rayD y ≺ 1) (k : Hy ℤ) :
    Portal (B.deploy i k) y id (B.deploy i k y) := by
  obtain ⟨a,b⟩ := G.map_jets hy hw h
  refine ⟨⟨_, (JetRoute.of_jet a).plus (B.fleet.step k), .of_forall .rfl⟩, ?_⟩
  have shift : JetRoute (fun v => v - B.fleet.step k) (B.deploy i k y) (B.fleet.map i y) :=
    (JetRoute.id.plus (-B.fleet.step k)).target (.of_forall (by simp [deploy]))
  refine ⟨B.gather k, (shift.trans (JetRoute.of_jet b)).target ?_, ?_⟩
  · exact hy.mono fun hy => G.fleet_core.inv_map hy.2.1
  · exact hy.mono fun hy => (G.germ_deploy_gather hy k).symm

/-! ### Through the comoving chart

At echo k we work with comoving coordinates scaled about time kP.
-/

lemma frame_step (t : ℝ) (k : ℤ) :
    B.frame (t + k * B.fleet.P) = B.frame t := by
  rw [G.period]
  simpa using G.frame_per.zsmul k t

lemma X_step (z : Sp) (k) : B.X (z + B.fleet.step k) = B.X z + B.fleet.step k := by
  simp only [X, Frame.chart, Pi.add_apply, Fleet.step_time, sp_add, Fleet.sp_step, add_zero,
    G.frame_step]
  rw [Fleet.step, ← tx_add, add_zero]

lemma tag_step (x : Sp) (k) :
    B.tag.coord (x + B.fleet.step k) = B.tag.coord x := by
  obtain ⟨z,rfl⟩ : ∃ z, B.X z = x := ⟨_, G.X_unX x⟩
  rw [← G.X_step, G.tag_X, G.tag_X, sp_add, Fleet.sp_step, add_zero]

end Globe

variable (B)

/-- Chart from a comoving lens to board points. -/
def cabin (k : ℤ) : Sp → Sp := B.X ∘ B.S.r.roll (k * B.fleet.P)

def aboard (i : Fin B.count) (k : ℤ) (y : Sp) :=
  B.fleet.A B.τ i y + B.fleet.step k

lemma roll_step (z : Sp) (k : ℤ) :
    B.S.r.roll (k * B.fleet.P) (z + B.fleet.step k) =
      B.S.r.roll 0 z + B.fleet.step k := by
  simp only [Frame.Rates.roll, Pi.add_apply, Fleet.step_time, sp_add, Fleet.sp_step, add_zero,
    add_sub_cancel_right, sub_zero]
  rw [Fleet.step, ← tx_add, add_zero]

lemma aboard_time (i k y) :
    B.aboard i k y 0 = y 0 + k * B.fleet.P := rfl

lemma d_step (y : Sp) (k : ℤ) :
    B.S.r.d (k * B.fleet.P) (y 0 + k * B.fleet.P) = B.rayD y := by
  simp [rayD, Frame.Rates.d]
  rfl

variable {B}

namespace Globe

variable (G : B.Globe)
include G

lemma cabin_cd (k) : ContDiff ℝ ∞ (B.cabin k) :=
  G.X_cd.comp (Frame.Rates.contDiff_roll ..)

lemma cabin_aboard (i k y) :
    B.cabin k (B.aboard i k y) = B.deploy i k y := by
  rw [cabin, Function.comp_apply, aboard, B.roll_step, G.X_step]
  change B.X (B.S.r.roll 0 (B.S.r.unroll 0 (B.unX _))) + _ = _
  rw [Frame.Rates.roll_unroll, G.X_unX, deploy]

lemma gather_cabin (k z) :
    B.gather k (B.cabin k z) = B.fleet.B B.τ (z - B.fleet.step k) := by
  obtain ⟨w,rfl⟩ : ∃ w, w + B.fleet.step k = z := ⟨_, sub_add_cancel ..⟩
  rw [gather, cabin, Function.comp_apply, B.roll_step, G.X_step, add_sub_cancel_right,
    add_sub_cancel_right]
  rfl

variable {y : Hy Sp} {i : Fin B.count} {s : Half} {w : ℝ}

omit G in
private lemma via_space {f : Hy (Sp → Sp)}
    (ht : Ev (∀ v, f v 0 = v 0))
    (hs : AllJetAt .base 1 (sp ∘ f) y) :
    JetRoute f y (f y) := by
  refine ⟨.of_forall rfl, AllJetAt.pi ?_⟩
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact ((JetRoute.id (x := y)).jet.apply 0).congr <| ht.mono fun h =>
      .of_forall fun v => by simp [h]
  · exact (JetRoute.of_jet hs).jet.apply j

lemma gather_cabin_route (hy : Ev (y ∈ B.sleeve i s w)) (ht : B.rayD y ≺ 1)
    (k : Hy ℤ) :
    JetRoute (B.gather k ∘ B.cabin k) (B.aboard i k y) y := by
  have t := G.rayD_trip hy ht
  have v := (via_space (.of_forall fun _ => rfl) (f := B.fleet.B B.τ) t.jet_B).target t.B_eq
  have shift : JetRoute (fun z => z - B.fleet.step k) (B.aboard i k y) (B.fleet.A B.τ i y) :=
    (JetRoute.id.plus (-B.fleet.step k)).target (.of_forall (by simp [aboard]))
  exact (shift.trans v).congr (.of_forall (.of_forall (G.gather_cabin k)))

lemma portal_cabin (hy : Ev (y ∈ B.sleeve i s w)) (ht : B.rayD y ≺ 1)
    (k : Hy ℤ) :
    Portal (B.deploy i k) y (B.cabin k) (B.aboard i k y) := by
  constructor
  · exact ⟨B.aboard i k,
      (via_space (.of_forall (B.fleet.A_time B.τ i)) (G.rayD_trip hy ht).jet_A).plus _,
      .of_forall (.of_forall fun v => (G.cabin_aboard ..).symm)⟩
  · refine ⟨_, G.gather_cabin_route hy ht k, hy.mono ?_⟩
    intro _ hy
    have t := (G.cabin_cd k).continuous.tendsto (B.aboard i k y)
    rw [G.cabin_aboard] at t
    exact (G.germ_deploy_gather hy k).symm.comp_tendsto t

lemma route_zoom {c : Hy Sp} (hc : Ev (c ∈ B.S.band)) {p : Hy ℝ}
    (hd : B.S.r.d p (c 0) ≐ B.S.ρ (sp c)) :
    JetRoute (B.S.r.unroll p ∘ B.S.zoom c) 0 (B.S.r.unroll p c) :=
  ⟨.of_forall (by simp), G.sector_valid.wvalid.zoomToRoll hc hd⟩

lemma portal_zoom {c : Hy Sp} (hc : Ev (c ∈ B.S.band)) {k : Hy ℤ}
    (hd : B.S.r.d (k * B.fleet.P) (c 0) ≐ B.S.ρ (sp c)) :
    Portal (B.cam c) 0 (B.cabin k) (B.S.r.unroll (k * B.fleet.P) c) := by
  constructor
  · exact ⟨_, G.route_zoom hc hd, .of_forall (.of_forall fun v => by simp [cam, cabin])⟩
  · exact ⟨_, (JetRoute.of_jet (G.sector_valid.wvalid.rollToZoom hc hd)).target (.of_forall (by simp)),
      hc.mono fun hc => .of_forall fun v =>
        by simp [cam, cabin, G.sector_valid.zoom_unzoom hc]⟩

/-! ### Which regime? Comparison of rates -/

lemma rayD_iff_coord (hy : Ev (y ∈ B.sleeve i s w)) {k : Hy ℤ} {x : Hy Sp}
    (ex : Ev (B.deploy i k y = x)) :
    B.rayD y ≺ 1 ↔ ‖B.tag.coord x‖ ≺ 1 := by
  obtain ⟨_, t⟩ := G.tail
  have h : ‖B.tag.coord (B.fleet.map i y)‖ ≺ 1 ↔ B.rayD y ≺ 1 :=
    t.tiny_iff (l := Label.unpack y) (h := s) (hy.mono fun hy => hy.2.1.on)
  have e : ‖B.tag.coord (B.fleet.map i y)‖ ≐ ‖B.tag.coord x‖ :=
    .of_ev_eq (ex.mono fun e => by rw [← e, deploy, G.tag_step])
  exact h.symm.trans ⟨fun h b => h (b.trans e.2), fun h b => h (b.trans e.1)⟩

lemma large_flat {x : Hy Sp} (hx : Ev (x ∈ B.flat ∩ B.fleet.lanes)) :
    ¬ ‖B.tag.coord x‖ ≺ 1 := by
  intro ht
  have hall := G.tiny_lower hx.left ht
  apply ev_const.mp
  filter_upwards [hx, hall] with _ hx h
  have := G.low h
  rw [G.X_unX] at this
  exact this hx.2

variable {k : Hy ℤ} {c : Hy Sp}

lemma focused (hy : Ev (y ∈ B.sleeve i s w)) (hℓ : Ev (B.Uses ℓ))
    (ex : Ev (B.deploy i k y = ℓ.x)) (ht : B.rayD y ≺ 1) :
    ∃ c : Hy Sp, Ev (c ∈ B.S.band) ∧ Ev (B.deploy i k y = B.X c) ∧ Ev (ℓ = B.focus c) := by
  rcases split_uses hℓ with (⟨x,hx,e⟩|⟨c,hc,e⟩)
  · apply False.elim
    refine G.large_flat ?_ ((G.rayD_iff_coord hy ex).mp ht)
    filter_upwards [e,hy,hx,ex] with _ e hy hx ex
    exact ⟨by rw [e]; exact hx, by rw [← ex]; exact (deploy_echo hy _).lanes⟩
  refine ⟨c, hc, ?_, e⟩
  filter_upwards [e,ex] with _ e ex
  rw [ex, e, focus_x]

lemma focus_scale (hy : Ev (y ∈ B.sleeve i s w))
    (ex : Ev (B.deploy i k y = B.X c)) (ht : B.rayD y ≺ 1) :
    B.rayD y ≐ B.S.ρ (sp c) := by
  have t := G.rayD_trip hy ht
  exact SameOrder.trans (y := B.τ.view.ρ (B.fleet.map i y)) ⟨t.scale, t.rho⟩
    (.of_ev_eq (ex.mono fun e => by
      rw [← G.tag_X, ← e, deploy, G.tag_step]
      rfl))

theorem scale (hy : Ev (y ∈ B.sleeve i s w)) (hℓ : Ev (B.Uses ℓ))
    (ex : Ev (B.deploy i k y = ℓ.x)) :
    B.rayD y ≐ ℓ.r := by
  by_cases ht : B.rayD y ≺ 1
  · obtain ⟨c, -, ec, e⟩ := G.focused hy hℓ ex ht
    exact (G.focus_scale hy ec ht).trans (.of_ev_eq (e.mono fun e => by rw [e]; rfl))
  have one : 1 ≲ ‖B.tag.coord ℓ.x‖ := by
    by_contra h
    exact ht ((G.rayD_iff_coord hy ex).mpr h)
  exact ⟨(G.rayD_bound hy).trans (G.r_lower hℓ one),
    (G.r_bound hℓ).trans (by by_contra he; exact ht he)⟩

omit G in
lemma focus_d {y c : Sp} {k}
    (e : B.deploy i k y = B.X c) :
    B.S.r.d (k * B.fleet.P) (c 0) = B.rayD y := by
  rw [← B.X_time c, ← e, B.deploy_time, B.d_step]

lemma focus_aboard {y c : Sp} {k}
    (e : B.deploy i k y = B.X c) :
    B.S.r.unroll (k * B.fleet.P) c = B.aboard i k y := by
  rw [← G.cabin_aboard] at e
  rw [← G.X_injective e, Frame.Rates.unroll_roll]

/-- Pass between the two charts at a lane point. -/
theorem portal (hw : w < 16) (hy : Ev (y ∈ B.sleeve i s w))
    (hℓ : Ev (B.Uses ℓ)) (ex : Ev (B.deploy i k y = ℓ.x)) :
    Portal (B.deploy i k) y ℓ.cam ℓ.dot := by
  by_cases ht : B.rayD y ≺ 1
  · obtain ⟨c, hc, ec, e⟩ := G.focused hy hℓ ex ht
    have hd := SameOrder.trans (.of_ev_eq (ec.mono fun e => focus_d e)) (G.focus_scale hy ec ht)
    refine (G.portal_cabin hy ht k).trans (Portal.symm ?_)
    refine Portal.trans (.eq ?_) ((G.portal_zoom hc hd).trans (.eq ?_))
    · exact e.mono fun e => by rw [e]; exact ⟨rfl,rfl⟩
    · exact ec.mono fun e => ⟨G.focus_aboard e, rfl⟩
  have hr : ℓ.r ≐ 1 := (G.scale hy hℓ ex).symm.trans
    ⟨G.rayD_bound hy, by by_contra he; exact ht he⟩
  refine (G.portal_large hw hy ht k).trans (Portal.trans (.eq ?_) (G.portal_plain hℓ hr).symm)
  exact ex.mono fun e => ⟨e, rfl⟩

theorem sleeve_lens (hw : w < 16) (hy : Ev (y ∈ B.sleeve i s w)) :
    ∃ ℓ : Hy Lens, Ev (B.Uses ℓ) ∧ Ev (B.fleet.map i y = ℓ.x) ∧
      B.rayD y ≐ ℓ.r ∧ Portal (B.fleet.map i) y ℓ.cam ℓ.dot := by
  obtain ⟨ℓ, hℓ, ex⟩ := exists_lens (hy.mono fun h => h.2.2)
  have e : B.deploy i 0 = B.fleet.map i := funext (B.deploy_zero i)
  have ex' : Ev (B.deploy i 0 y = ℓ.x) := ex.mono fun ex => by rw [e, ex]
  refine ⟨ℓ, hℓ, ex.mono Eq.symm, G.scale hy hℓ ex', ?_⟩
  rw [← e]
  exact G.portal hw hy hℓ ex'

end Globe
end Board

/-!
## Jacket estimates

The phase in the jacket is just the first spatial label on the rays
of interest, so can be read directly through the coordinate changes.
-/

namespace Board.Globe
open SmoothBranching.Extensions

variable {θ : Turf} {B : Board θ} {j : Beam} (G : B.Globe) (W : Wears B.fleet j)
include G W

variable {i : Fin B.count} {s : Half}

omit G W in
lemma route_unpack (y : Hy Sp) : JetRoute Label.unpack y (Label.unpack y) :=
  JetRoute.clm ⟨⟨⟨Label.unpack, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    (Label.cd_unpack (m := ∞)).continuous⟩

lemma phase_cd {x} (hx : x ∈ B.E) : ContDiffAt ℝ ∞ j.φ x :=
  (W.cd_core G.fleet_core hx.1 hx.2).2

lemma phase_deploy {w} (hw : w ≤ 13) {y} (hy : y ∈ B.sleeve i s w) (k) :
    j.φ (B.deploy i k y) = y 1 := by
  have hr := G.deploy_mem hy k
  have e := (W.low hr.2.1 ((show _ < w from hr.2.2).le.trans hw)).2
  rw [e, Fleet.phase, G.deploy_label hy]
  rfl

lemma phase_germ_deploy {w} (hw : w ≤ 13) {y} (hy : y ∈ B.sleeve i s w) (k) :
    j.φ ∘ B.deploy i k =ᶠ[𝓝 y] fun v => v 1 :=
  (G.isOpen_sleeve.eventually_mem hy).mono fun _ h => G.phase_deploy W hw h k

lemma phase_germ_gather {w} (hw : w ≤ 13) {y} (hy : y ∈ B.sleeve i s w) (k) :
    j.φ =ᶠ[𝓝 (B.deploy i k y)] fun x => B.gather k x 1 :=
  G.eventually_deploy hy k <|
    (G.isOpen_sleeve.eventually_mem hy).mono fun _ h => by
      simp only [G.gather_deploy h, G.phase_deploy W hw h]

private lemma bare {x} (hx : x ∈ B.E) (hn : x ∉ B.rays 15) :
    ∀ᶠ x in 𝓝 x, j.ρ x = 14 ∧ j.φ x = 0 := by
  by_cases hl : x ∈ B.fleet.lanes
  · have hc := ((B.fleet.cd_size (m := ∞)).contDiffAt.comp x
      (G.fleet_core.smoothD.label hl hx.1)).continuousAt
    have le : 15 ≤ B.fleet.size (B.fleet.label x) := not_lt.mp fun h => hn ⟨hx, hl, h⟩
    filter_upwards [hc.eventually (le_mem_nhds ((show (14:ℝ) < 15 by norm_num).trans_le le)),
      G.isOpen_E.eventually_mem hx] with _ h hx
    exact W.high (G.in_field hx) fun _ => h
  exact W.off G.fleet_core.toGeometry (G.in_field hx) (G.fleet_core.finite hx.1) hx.2 hl

lemma jacket_jet {ℓ : Hy Lens} (hℓ : Ev (B.Uses ℓ)) :
    AllJetAt .base 1 (j.ρ ∘ ℓ.cam) ℓ.dot ∧ AllJetAt .base 1 (j.φ ∘ ℓ.cam) ℓ.dot := by
  by_cases hr : Ev (ℓ.x ∈ B.rays 15)
  · obtain ⟨i, s, k, y, hy, ex⟩ := G.address_hy hr
    obtain ⟨l, -, nl⟩ := G.near_label hy
    let q := fun l : Label => (trim (B.fleet.size l), amp (B.fleet.size l) * l.1)
    have cd : ContDiff ℝ ∞ q :=
      (cd_trim.comp B.fleet.cd_size).prodMk ((cd_amp.comp B.fleet.cd_size).mul contDiff_fst)
    have aq := (route_unpack y).pull (β := .base) (AllJetAt.of_near cd.contDiffAt nl)
    let p := fun x => (j.ρ x, j.φ x)
    have jets : AllJetAt .base 1 (p ∘ ℓ.cam) ℓ.dot := by
      refine (G.portal (by norm_num) hy hℓ ex).symm.pull (aq.congr ?_)
      refine hy.mono fun h => (G.isOpen_sleeve.eventually_mem h).mono fun _ h => ?_
      obtain ⟨a,b⟩ := W.lane (deploy_echo h k).lanes
      simp only [Function.comp_apply, p, a, b, Fleet.phase, G.deploy_label h, q]
    exact ⟨jets.fst, jets.snd⟩
  have e : Ev (∀ᶠ v in 𝓝 ℓ.dot, j.ρ (ℓ.cam v) = 14 ∧ j.φ (ℓ.cam v) = 0) := by
    filter_upwards [hℓ, ev_not.mpr hr] with _ h n
    exact (G.cam_cd h).continuous.continuousAt.eventually (G.bare W (G.used h) n)
  exact ⟨(AllJetAt.const (.const ‖(14:ℝ)‖)).congr (e.mono fun h => h.mono fun _ h => h.1),
    AllJetAt.zero.congr (e.mono fun h => h.mono fun _ h => h.2)⟩

lemma jacket_bright : B.Bright j.ρ ∧ B.Bright j.φ :=
  ⟨⟨fun _ h => (G.jacket_jet W (h.mono uses_flat)).1,
    fun _ h => (G.jacket_jet W (h.mono uses_focus)).1⟩,
   ⟨fun _ h => (G.jacket_jet W (h.mono uses_flat)).2,
    fun _ h => (G.jacket_jet W (h.mono uses_focus)).2⟩⟩

lemma phase_grad_dot {w} (hw : w ≤ 13) {y} (hy : y ∈ B.sleeve i s w) (k) :
    grad j.φ (B.deploy i k y) ⬝ᵥ pd 1 (B.fleet.map i) y = 1 := by
  have e : pd 1 (B.deploy i k) y = pd 1 (B.fleet.map i) y := by
    unfold pd deploy
    rw [fderiv_add_const]
  rw [← e, grad_dot, ← pd_comp
    ((G.phase_cd W (G.deploy_mem hy k).1).differentiableAt (by simp))
    ((G.deploy_cd hy k).differentiableAt (by simp)),
    (G.phase_germ_deploy W hw hy k).pd_eq]
  simp [pd, (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) y).fderiv]

omit G W in
private lemma grad_visible {g p : Hy Sp} (h : Ev (g ⬝ᵥ p = 1)) (b : ‖p‖ ≲ 1) :
    1 ≲ ‖g‖ := by
  refine Bound.trans (SameOrder.of_ev_eq h).2 (Bound.sum ?_)
  intro i _
  have proj (v : Hy Sp) : v i ≲ ‖v‖ :=
    .of_abs_le (.of_forall (by intro; simpa using norm_le_pi_norm v i))
  simpa using (proj g).mul ((proj p).trans b)

lemma visible (x : Hy Sp) (hx : Ev (x ∈ B.flat ∩ B.rays 10)) : 1 ≲ ‖grad j.φ x‖ := by
  obtain ⟨i, s, k, y, hy, e⟩ := G.address_hy hx.right
  have nt := (G.rayD_iff_coord hy e).not.mpr
    (G.large_flat (hx.left.and (hx.right.right.left)))
  refine grad_visible ?_
    (Budget.bound_base.mp (((G.map_jets hy (by norm_num) nt).1.pd 1).val))
  filter_upwards [hy,e] with _ hy e
  rw [← e]
  exact G.phase_grad_dot W (by norm_num) hy k

lemma phase_cabin {w} (hw : w ≤ 13) {y} (hy : y ∈ B.sleeve i s w) (k) :
    pd 1 (j.φ ∘ B.cabin k) (B.aboard i k y) =
      pd 1 (B.fleet.B B.τ) (B.fleet.A B.τ i y) 1 := by
  have hg := G.phase_germ_gather W hw hy k
  rw [← G.cabin_aboard] at hg
  have hc := (G.cabin_cd k).contDiffAt (x := B.aboard i k y)
  have hc' := G.gather_cd hy k
  rw [← G.cabin_aboard] at hc'
  rw [(hg.comp_tendsto hc.continuousAt).pd_eq,
    show (fun x => B.gather k x 1) ∘ B.cabin k =
      (fun z => (B.gather k ∘ B.cabin k) z 1) from rfl,
    pd_apply ((hc'.comp _ hc).differentiableAt (by simp)),
    show B.gather k ∘ B.cabin k = (fun z => B.fleet.B B.τ (z - B.fleet.step k))
      from funext (G.gather_cabin k)]
  simp [pd, sub_eq_add_neg, fderiv_comp_add_right, aboard]

omit G W in
private lemma roll_pd (r : Frame.Rates) (p : ℝ) (z : Sp) :
    pd 1 (r.roll p) z = r.d p (z 0) • Pi.single 1 1 := by
  ext i
  rw [Frame.Rates.pd_roll]
  by_cases h : i = 1
  · subst i
    simp
    rfl
  · simp [h]

lemma phase_long {y c} {k} (hy : y ∈ B.sleeve i s 10) (ex : B.deploy i k y = B.X c) :
    pd 1 (B.fleet.B B.τ) (B.fleet.A B.τ i y) 1 =
      B.rayD y * pd 1 (j.φ ∘ B.X) c := by
  have hc := G.phase_cd W (G.deploy_mem hy k).1
  rw [ex] at hc
  have dr := G.X_injective ((G.cabin_aboard i k y).trans ex)
  rw [← G.phase_cabin W (by norm_num) hy k, cabin, ← Function.comp_assoc,
    pd_comp _ ((Frame.Rates.contDiff_roll ..).differentiable one_ne_zero _),
    dr, roll_pd, map_smul, aboard_time, d_step]
  · rfl
  · rw [dr]
    exact (hc.comp c G.X_cd.contDiffAt).differentiableAt (by simp)

theorem silver : B.Silver j where
  phase := (G.jacket_bright W).2
  mask := (G.jacket_bright W).1
  visible := G.visible W
  long c _ hx ht := by
    obtain ⟨i, s, k, y, hy, e⟩ := G.address_hy hx
    have ty : B.rayD y ≺ 1 := (G.rayD_iff_coord hy e).mpr (by simpa only [G.tag_X])
    exact (G.rayD_trip hy ty).lower.trans
      ((SameOrder.of_ev_eq ((hy.and e).mono fun ⟨h,q⟩ => G.phase_long W h q)).trans
        ((G.focus_scale hy e ty).mul .rfl)).1

end Board.Globe

/-! ## License -/

open Ray.Layout Optics
variable [Requested] [Keys] [Album.Base] [Port.Control.Base] [Layout] [Plan] [Mount]
variable [Plan.API] [Mount.API] [Layout.Wedges]

theorem globe {e} (he : Requested.valid e) : (board e).Globe where
  toAxle := Mount.API.axle he
  tail := ⟨_, Layout.Wedges.tail he⟩

theorem makeSilverAPI [Suit] [Threats] [Layout.World] : SilverAPI where
  silver he := (globe he).silver (Layout.World.valid he).safe.jacket.toWears

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeSilverAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
