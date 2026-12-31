module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail.Wing
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail

open scoped Names

open_stabilization_methods

/-!
# Extending to the rim

Starting at the filled cap, we have `brig` inputs to West (`Wing`).
Here we run the continuation. This is enough to extend the round
of the campaign all the way to the outer edge of the shrinking
chamber (`West`, `West.API`).

The only complication after running the continuation is to check
the splicing. The output agrees on the overlap extending to the
zero-height level of the cap; higher up it solves the equation with
a taper on the cap source. Thus:

* we can splice the solution with a mask supported above level
  -2 and one above level zero (extend the difference off the
  center ball using the same extension as in the continuation);
* we simply modify the source by multiplication.

We splice solutions and channels alike. The new regularity extends
slightly beyond the edge. We get portal data for the new region;
we keep open the relation with the continuation output on this region
for the sequel (`East`).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open scoped SmoothBranching.Ultra.Grow

open Deck Filter

/-! ## Reading the continuation equation -/

section

variable {d : Deck} {U V : Set Sp} {f g : TenField}

/-- overlap layer. -/
def overlap (d : Deck) := d.active ∩ d.shadow

theorem overlap_collar : overlap d ⊆ d.collar :=
  fun _ h => ⟨h.1, h.2.2.trans (by norm_num)⟩

theorem thru {j} {u v : State} (h : d.Patch j v u)
    (hv : EqOn v.uncurry f d.collar) :
    EqOn u.uncurry f (overlap d) :=
  fun _ hx => (sub_eq_zero.mp (h.vanishes.shadow hx.2)).trans (hv (overlap_collar hx))

/-- The equation imposed on the layer, with collar RHS.
The latter is only used on the collar so it can be read locally,
with baseline settings. -/
def Rub (d : Deck) (f g : TenField) :=
  EqOn f (d.veil • g) d.active

theorem Rub.rhs {g'} (h : Rub d f g) (he : EqOn g g' d.collar) : Rub d f g' := by
  intro x hx
  rw [h hx]
  change d.veil x • g x = d.veil x • g' x
  by_cases hlo : d.h x < 2
  · rw [he ⟨hx,hlo⟩]
  · rw [veil_zero ((show (1:ℝ) ≤ 2 from by norm_num).trans (not_lt.mp hlo)), zero_smul, zero_smul]

theorem Rub.rhs_zero (h : Rub d f g) (he : EqOn g 0 d.collar) :
    EqOn f 0 d.active := by
  intro x hx
  exact (h.rhs he hx).trans (smul_zero (d.veil x) (A := Ten ℝ))

abbrev oxygen (d : Deck) : Setting := (d.scene 0).envBase.uncurry

end

namespace Vessel.Run

variable [Keys] [Album.Base] [Procedure]
    {e : Cal.Env} {a : Vessel e} {b : ℕ} {t : Tack} {r : ℝ}
    (h : a.Run r b t) {p : Hy (Cue e)} {s : Lance e}
include h

theorem overlap_eq (hp : CueIn r p) :
    Ev (EqOn (a.arc.fn p).uncurry (a.raw.fn p) (overlap a.d)) :=
  ((h.atCue p hp).exact.and (h.pack.trace hp)).mono fun ⟨x,y⟩ => thru x.patch y

theorem overlap_lance (hp : CueIn r p) (hs : s.Safe) :
    Ev (EqOn (hit a.arc p s).uncurry (hit a.raw p s) (overlap a.d)) := by
  filter_upwards [h.lance hp hs, h.pack.trace_lance hp hs] with _ x y
  rw [a.input_hit] at x
  exact thru x.patch y

theorem reachable : W ≤ keepLevel b := by
  unfold keepLevel
  have hn : 1000 * W ≤ fuel a.n := h.equip.1.trans (fuel_le _)
  have := h.firm.levels
  omega

theorem forecast (hp : CueIn r p) :
    a.d.Forecast W (a.dial.fn p) (a.arc.fn p) where
  close := (h.atCue p hp).close
  valid := h.valid p hp
  ext := (h.atCue p hp).exact.mono fun x =>
    let ⟨⟨_, hb⟩, hp, hc⟩ := x.patch.ext
    ⟨⟨_, Iso_of_le hb h.reachable⟩, hp, hc⟩
  per := (h.atCue p hp).exact.mono fun x => x.per

variable [ClipAPI]

theorem green (hp : CueIn r p) : Ev (Green a.d (a.arc.fn p)) :=
  close_green h.firm (h.atCue p hp).close

variable (hi : Intake a.d b t r a.raw)
include hi

theorem trace_green (hp : CueIn r p) :
    Ev (∀ x ∈ a.d.collar, Safe a.d.γ ((a.trace.fn p).uncurry x)) := by
  obtain ⟨f, _, hf, _, hd⟩ := hi.near
  obtain ⟨B, hb, hh⟩ := hd p hp
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    near_safe h.firm (hx.mono fun h => subset_closure h.1) ?_
  have he : Ev (‖(a.trace.fn p).uncurry x - a.d.u.uncurry x‖ = ‖(a.raw.fn p - f) x‖) := by
    filter_upwards [hx, h.pack.trace hp] with _ hx he
    rw [he hx, ← hf (.inr hx)]
    change ‖_ - a.d.hem x • f x‖ = _
    rw [hem_one hx.1, one_smul]; rfl
  ugrow [he, (hh x (hx.mono fun h => swathe _ h)).val, hb]

theorem rub (hp : CueIn r p) :
    Ev (Rub a.d (a.d.F (a.dial.fn p) (a.arc.fn p)).uncurry
      (plain (oxygen a.d) (a.raw.fn p))) := by
  filter_upwards [(h.atCue p hp).exact, h.pack.trace hp, h.trace_green hi hp] with _ hh he hs
  have eq : Rub a.d _ (a.d.F (a.dial.fn p) (a.trace.fn p)).uncurry :=
    fun _ hx => sub_eq_zero.mp (hh.equation hx.1)
  refine eq.rhs fun x hx => ?_
  refine ((collar_quiet h.firm _ hx).clipped (hs x hx)).eval.trans ?_
  rw [plain, plain, j2_congr (near_eq h.firm.open_collar he hx)]

theorem rub_lance (hp : CueIn r p) (hs : s.Safe) :
    Ev (Rub a.d (a.d.dF (a.dial.fn p) (a.arc.fn p) (hit a.arc p s) (hit a.dial p s)).uncurry
      (slope (oxygen a.d) (a.raw.fn p) (hit a.raw p s))) := by
  filter_upwards [h.lance hp hs, h.pack.trace hp, h.pack.trace_lance hp hs,
    h.trace_green hi hp] with _ hh he he' hs
  rw [a.input_hit] at hh
  have eq : Rub a.d _ (a.d.dF (a.dial.fn p) (a.trace.fn p)
      (hit a.trace p s) (hit a.dial p s)).uncurry :=
    fun _ hx => sub_eq_zero.mp (hh.equation hx.1)
  refine eq.rhs fun x hx => ?_
  refine (((collar_quiet h.firm _ hx).clipped (hs x hx)).deval _ _).trans ?_
  rw [slope, slope, j2_congr (near_eq h.firm.open_collar he hx),
    j2_congr (near_eq h.firm.open_collar he' hx)]

end Vessel.Run

/-! ## Bounds and cutoffs for splicing -/

section

variable {d : Deck} {q b : ℕ} (hd : d.Firm q b)

def join (d : Deck) : Scalar :=
  fun x => Real.smoothTransition (1 + d.h x)

include hd

theorem join_inner {x} (hx : x ∈ d.field) (ha : x ∉ d.active) : join d x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    by_contra! hn; exact ha ⟨hx, by linarith only [hn, hd.deep]⟩)

omit hd in
theorem join_outer {x} (hx : 0 ≤ d.h x) : join d x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx])

theorem join_mask (k : ℕ) : Mask d k d.active (join d) := by
  have hp : Function.Periodic (join d) d.jump := by intro x; unfold join; rw [hd.echo]
  refine ⟨?_, fun x _ => hp x, fun x hx => ?_⟩
  · have hc : ContDiff ℝ (k : ℕ) (join d) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.add
        (hd.cd_height.of_le (WithTop.coe_le_coe.mpr le_top)))
    exact ((round_fold d (zero_lt_one.trans_le hd.period)).bound hp
      (fun _ _ => hc.contDiffAt)).restrict (field_round d)
  · rcases lt_or_ge (d.h x) (-1) with ha | ha
    · right
      exact ((hd.cd_height.continuous.tendsto x).eventually (gt_mem_nhds ha)).mono fun y hy =>
        Real.smoothTransition.zero_of_nonpos (by linarith only [hy])
    · exact .inl ⟨hx, by linarith only [ha, hd.deep]⟩

/-- Source multiplier. -/
def tide (d : Deck) : State →ₗ[ℝ] State where
  toFun := (d.taper • ·)
  map_add' := smul_add d.taper
  map_smul' c u := funext fun t => funext fun x => smul_comm (d.taper t x) c (u t x)

theorem taper_per (t) : Micro.TPer (d.taper t) :=
  fun x k => congrArg (fun y => Real.smoothTransition (1-y)) (hd.height.per t x k)

theorem taper_periodic : Function.Periodic d.taper d.P := by
  intro t
  funext x
  unfold Deck.taper
  rw [tx_jump, hd.echo]

theorem tide_per {u : State} (h : u.Per univ) : (tide d u).Per univ := by
  intro t ht x k
  change d.taper t _ • u t _ = d.taper t x • u t x
  rw [taper_per hd t x k, h t ht x k]

theorem tide_twist {u v : State} (h : ∀ t, u (t+d.P) = v t) (t) :
    tide d u (t+d.P) = tide d v t := by
  change d.taper _ • u _ = d.taper t • v t
  rw [taper_periodic hd t, h t]

theorem tide_cost {n k : ℕ} (le : n ≤ k) :
    ∃ C > 0, ∀ {u B}, Iso k univ u B → Iso n univ (tide d u) (B * C) := by
  have hp : Profile (n : ℕ) d.taper :=
    ⟨hd.veil_cd.of_le (WithTop.coe_le_coe.mpr le_top), taper_per hd⟩
  obtain ⟨A,hA⟩ := hp.iso (taper_periodic hd) (zero_lt_one.trans_le hd.period)
  have ha : 0 ≤ A := hA.1
  refine ⟨2^n * A + 1, by positivity, fun {u B} h => Iso_valid.mono (r := B * (2^n*A)) ?_ ?_⟩
  · rw [mul_comm B, mul_assoc]
    exact Gauge.ofNorm_valid.cube_smul (a := d.taper.uncurry) (y := u.uncurry) hA (Iso_of_le h le)
  · rw [mul_add, mul_one]
    exact le_add_of_nonneg_right h.1

end

section

theorem jets_iso_add {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {u v : P → State} {f g : P → P → State} {n k}
    (hu : Jets (Iso n univ) S u f) (hv : Jets (Iso k univ) S v g) (le : n ≤ k) :
    Jets (Iso n univ) S (fun p => u p + v p) (fun p x => f p x + g p x) :=
  (jets_pair Iso_valid Iso_valid hu hv).map_gauge
    (LinearMap.fst .. + LinearMap.snd ..) zero_lt_two fun h => by
      rw [mul_two]
      exact Iso_valid.add h.1 (Iso_of_le h.2 le)

theorem add_per {u v : State} (hu : u.Per univ) (hv : v.Per univ) :
    (u + v).Per univ := by
  intro t ht x k
  change u t _ + v t _ = _
  rw [hu t ht x k, hv t ht x k]; rfl

variable [Keys] {e : Cal.Env}

def minus (a b : Arc e TenField) : Arc e TenField where
  fn p := a.fn p - b.fn p
  vel p x := a.vel p x - b.vel p x
  nil p z i := a.nil p z i - b.nil p z i

theorem hit_minus (a b : Arc e TenField) (p : Hy (Cue e)) (s : Lance e) [UIdx] :
    hit (minus a b) p s = hit a p s - hit b p s := by cases s <;> rfl

variable {U : Set Sp} {z : Sp} {t : Tack} {k : ℕ} {r : ℝ}

omit [Keys] in
theorem Billed.sub {f g : Hy TenField} (hf : Billed k U f) (hg : Billed k U g) :
    Billed k U (f - g) :=
  fun _ hx => ((hf _ hx).sub (hg _ hx)).mono (by ugrow [])

theorem Flight.minus {a b : Arc e TenField}
    (ha : Flight k U z t r a) (hb : Flight k U z t r b) :
    Flight k U z t r (minus a b) where
  fn _ hp := (ha.fn _ hp).sub (hb.fn _ hp)
  lance _ hp _ hs := by
    simp only [hit_minus]
    exact (ha.lance _ hp _ hs).sub (hb.lance _ hp _ hs)
  echo _ hp := ((ha.echo _ hp).and (hb.echo _ hp)).mono fun ⟨x,y⟩ => x.sub y
  twist _ hp _ hs := by
    filter_upwards [ha.twist _ hp _ hs, hb.twist _ hp _ hs] with _ ha hb x hx
    rw [hit_minus, hit_minus, Pi.sub_apply, Pi.sub_apply, ha x hx, hb x hx]
  point _ hx := ((ha.point _ hx).and (hb.point _ hx)).mono fun ⟨x,y⟩ => jets_sub x y

omit [Keys] in
theorem Billed.poly {u : Hy State} {n} (le : k+1 ≤ n) (hu : u ≲g[pulse.poly, Iso n univ] 1) :
    Billed k U u.uncurry := by
  obtain ⟨B,hb,h⟩ := hu
  have j : JB univ k B u.uncurry := JB.of_iso ⟨B,hb.mono (fun h => Iso_of_le h le), .rfl⟩
  intro x _
  exact (relax _ (j x (.of_forall trivial))).mono h

theorem Vessel.Run.flight [Album.Base] [Procedure] {a : Vessel e} {b}
    (h : a.Run r b t) (le : k+1 ≤ keepLevel b) :
    Flight k U a.d.jump t r (a.arc.map Fill.flatten) where
  fn _ hp := Billed.poly le (h.atCue _ hp).poly
  lance _ hp _ hs := by simp only [hit_map]; exact Billed.poly le (h.lance_poly hp hs)
  echo _ hp := (h.forecast hp).per.mono fun h x _ => jump_periodic h x
  twist _ hp _ hs := by
    simp only [hit_map]
    exact (h.echo_lance hp hs.safe).mono fun h x _ => echo_at h x
  point x _ := h.jets.mono fun j => jets_eval j x

end

/-! ## Splice -/

def attach {θ : Turf} (d : Deck) : (Band θ × State) →ₗ[ℝ] Band θ :=
  let b : (Band θ × State) →ₗ[ℝ] Band θ := LinearMap.fst ..
  ((tide d).comp (Band.source.comp b)).prod <|
    (Band.page.comp b).prod (((Band.u.comp b) + LinearMap.snd ..).prod (Band.slots.comp b))

section
variable [Fill.Rim] {e : Cal.Env}
theorem from_cap : (Fill.rim e).cap 0 ⊆ (Fill.rim e).cap 2 :=
  fun _ hx => lt_trans hx (by norm_num : (0:ℝ) < 2)
end

open Ray.Layout
open Port.Control.Base (show0)
open Wizard Deck Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior Filter

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout]
  [Plan] [Aperture.Data] [Mount] [Suit] [Wrap.Data]
  [Fill.Rim] [Fill.Data] [Cusp.Engine] [Wizard]

variable [Procedure]

/-- Local correction, before extension. -/
def ballast (e : Cal.Env) : Arc e TenField :=
  (minus ((brig e).arc.map Fill.flatten) (cargo e)).map (wrap (join (west e)))

/-- Correction added to Fill. -/
def lift (e : Cal.Env) : Arc e State := (ballast e).map (west e).walk

/-- New band arc. -/
def ashore (e : Cal.Env) : Arc e (Band e.θ) where
  fn p := attach (west e) ((Fill.arc e).fn p, (lift e).fn p)
  vel p v := attach (west e) ((Fill.arc e).vel p v, (lift e).vel p v)
  nil p z i := Cx.ofLinear ((attach (west e)).comp
    (((Fill.arc e).nil p z i).toLinear.prod ((lift e).nil p z i).toLinear))

@[instance_reducible]
def makeWest : West := ⟨ashore⟩

structure Landing (e : Cal.Env) : Prop extends Admiral e where
  intake : Intake (west e) (West.reserve e.θ) .west 6 (cargo e)
  run : (brig e).Run 6 (West.reserve e.θ) .west
  rescue : Cruiser (west e) (West.order e.θ) .west 6 (ballast e) (lift e)

variable {e : Cal.Env}

omit [Port.Control.Base] [Ray.Layout] [Plan] [Aperture.Data] [Mount] [Suit]
  [Fill.Rim] [Cusp.Engine] in
theorem hit_ashore (p : Hy (Cue e)) (s : Lance e) [UIdx] :
    hit (ashore e) p s = attach (west e) (hit (Fill.arc e) p s, hit (lift e) p s) := by
  cases s <;> rfl

omit [Procedure] in
theorem Admiral.to_fill (h : Admiral e) : West.order e.θ + 100 ≤ Fill.order e.θ :=
  (h.through_keep.trans (Nat.sub_le ..)).trans (le_trans (Nat.le_add_right ..) h.through_fill)

theorem Admiral.land [Wedge.MoldAPI] [Reduced.ReducedAPI] [PanelAPI] [RegAPI]
    [Micro.ParaPhysAPI] [StageAPI] (h : Admiral e) : Landing e := by
  have hr := h.primed.run
  let k := West.order e.θ + 13
  have gap : k+1 ≤ West.order e.θ + 100 := by unfold k; omega
  have westward := hr.flight (U := (west e).active) (gap.trans h.through_keep)
  have orig := h.flight.trim ((Nat.le_succ k).trans (gap.trans h.to_fill)) h.active_shelf le_rfl
  exact ⟨h, h.intake, hr,
    ((westward.minus orig).mask (join_mask h.firm k)).cruiser h.firm.radius h.period⟩

/-- Agreement: on the whole lower cap, and whole active annulus.
The latter contains our continuation zone. -/
structure Landed (e : Cal.Env) (old new : Band e.θ) (u : State) : Prop where
  cap : West.Echo (Fill.rim e) new old
  active : EqOn new.u.uncurry u.uncurry (west e).active
  source : new.source = tide (west e) old.source

namespace Landing
open SmoothBranching.Extensions

variable (h : Landing e)
include h

theorem echo {b c : Band e.θ} {u} (hall : Landed e b c u) :
    EqOn c.source.uncurry b.source.uncurry ((Fill.rim e).cap 0) := by
  rw [hall.source]
  intro x hx
  change (west e).veil x • b.source.uncurry x = _
  rw [veil_shadow (h.cap_shadow hx).2.le, one_smul]

theorem agree {b : Band e.θ} {u v : State}
    (hov : EqOn u.uncurry b.u.uncurry (overlap (west e)))
    (hv : EqOn v.uncurry (join (west e) • (u.uncurry - b.u.uncurry)) (west e).field) :
    Landed e b (attach (west e) (b,v)) u := by
  have cap : ∀ x ∈ (west e).shadow, b.u.uncurry x + v.uncurry x = b.u.uncurry x := by
    intro x hx
    rw [hv hx.1]
    change _ + join (west e) x • (u.uncurry x - b.u.uncurry x) = _
    by_cases ha : x ∈ (west e).active
    · rw [hov ⟨ha,hx⟩, sub_self, smul_zero, add_zero]
    · rw [join_inner h.firm hx.1 ha, zero_smul, add_zero]
  refine ⟨⟨fun _ hx => cap _ (h.cap_shadow hx), rfl, rfl⟩, ?_, rfl⟩
  intro x hx
  rcases lt_or_ge ((west e).h x) 0 with hl|hl
  · have hs : x ∈ (west e).shadow := ⟨hx.1,hl⟩
    exact (cap x hs).trans (hov ⟨hx,hs⟩).symm
  · change _ + v.uncurry x = _
    rw [hv hx.1]
    change b.u.uncurry x + join (west e) x • (u.uncurry x - b.u.uncurry x) = _
    rw [join_outer hl, one_smul, add_sub_cancel]

variable {p : Hy (Cue e)} {s : Lance e}

theorem fn (hp : CueIn 6 p) :
    Ev (Landed e ((Fill.arc e).fn p) ((ashore e).fn p) ((brig e).arc.fn p)) :=
  ((h.run.overlap_eq hp).and (h.rescue.matchFn p hp)).mono fun ⟨a,b⟩ => h.agree a b

theorem lance (hp : CueIn 6 p) (hs : s.Safe) :
    Ev (Landed e (hit (Fill.arc e) p s) (hit (ashore e) p s) (hit (brig e).arc p s)) := by
  filter_upwards [h.run.overlap_lance hp hs, h.rescue.matchLance p hp s hs] with _ a b
  cases s <;> exact h.agree a b

theorem grad (hp : CueIn 6 p) {s : Sting e} (hs : s.Good) :
    Ev (Landed e ((Fill.arc e).grad p s) ((ashore e).grad p s) ((brig e).arc.grad p s)) := by
  simp only [← hit_point]
  exact h.lance hp (fair hs).safe

theorem either {x} (hx : x ∈ sp ⁻¹' ki) :
    x ∈ (Fill.rim e).cap 0 ∨ x ∈ (west e).active := by
  rcases lt_or_ge ((west e).h x) 0 with hl|hl
  · exact .inl (h.shadow_cap ⟨h.ki_field hx, hl⟩)
  · exact .inr ⟨h.ki_field hx, by rw [h.shrink.depth]; exact lt_of_lt_of_le (by norm_num) hl⟩

/-! ## Equation -/

private theorem rejoin {b c : Band e.θ} {u} (hc : Landed e b c u)
    {f g y z : TenField}
    (hr : Rub (west e) y z)
    (hb : EqOn f b.source.uncurry ((Fill.rim e).cap 2))
    (hcap : EqOn g f ((Fill.rim e).cap 0))
    (hactive : EqOn g y (west e).active)
    (hz : EqOn z f (west e).collar) :
    EqOn g c.source.uncurry (sp ⁻¹' ki) := by
  have rub := hr.rhs (hz.trans (hb.mono ((swathe _).trans h.apron_cap)))
  intro x hx
  rcases h.either hx with ha|ha
  · rw [hcap ha, hb (from_cap ha), h.echo hc ha]
  · rw [hc.source, hactive ha]
    exact rub ha

section

variable [ClipAPI]

omit [ClipAPI] in
theorem active_law (u) {x} (hx : x ∈ (west e).active) :
    LocalLaw orthodox (show0 e).scene (oxygen (west e)) x u := by
  unfold oxygen
  rw [h.setting]
  exact (h.shelf_quiet (h.active_shelf hx)).law u

theorem deck_law {u} (hu : Green (west e) u) (ξ) {x} (hx : x ∈ (west e).active) :
    LocalLaw (clip (west e).γ) ((west e).scene ξ) (oxygen (west e)) x u := by
  unfold oxygen
  rw [h.setting]
  exact (h.west_quiet ξ (field_round _ hx.1)).clipped (hu x (subset_closure hx))

theorem equation (hp : CueIn 6 p) :
    Ev (EqOn (((ashore e).fn p).take (show0 e).toTake).F.uncurry
      ((ashore e).fn p).source.uncurry (sp ⁻¹' ki)) := by
  filter_upwards [(h.grown.round.chair p hp).eqn, h.fn hp,
    h.run.green hp, h.run.rub h.intake hp] with _ hb hc hg hr
  rw [h.take_F] at hb ⊢
  refine h.rejoin hc hr hb (h.hears.eval hc.cap.u _) ?_ ?_
  · exact fun _ hx => (h.active_law _ hx).eq_eval (h.deck_law hg _ hx)
      (near_eq h.firm.open_active hc.active hx)
  · exact fun _ hx => (h.active_law _ hx.1).eval.symm

theorem equation_lance (hp : CueIn 6 p) (hs : s.Safe)
    (hb : Ev (EqOn ((((Fill.arc e).fn p).take (show0 e).toTake).dF
      (hit (Fill.arc e) p s).u).uncurry
      (hit (Fill.arc e) p s).source.uncurry ((Fill.rim e).cap 2))) :
    Ev (EqOn ((((ashore e).fn p).take (show0 e).toTake).dF
      (hit (ashore e) p s).u).uncurry
      (hit (ashore e) p s).source.uncurry (sp ⁻¹' ki)) := by
  filter_upwards [hb, h.fn hp, h.lance hp hs, h.run.green hp, h.run.rub_lance h.intake hp hs]
    with _ hb hc hc' hg hr
  rw [h.take_dF] at hb ⊢
  refine h.rejoin hc' hr hb (h.hears.deval hc.cap.u _ hc'.cap.u _) ?_ ?_
  · exact fun _ hx => (h.active_law _ hx).eq_deval (h.deck_law hg _ hx)
      (near_eq h.firm.open_active hc.active hx)
      (near_eq h.firm.open_active hc'.active hx)
  · cases s <;> exact fun _ hx => ((h.active_law _ hx.1).deval _ _).symm

end

/-! ## Patching -/

theorem level : e.θ.sound ≤ West.order e.θ :=
  le_trans (Nat.le_add_right ..) h.through_west

theorem level_fill : West.order e.θ ≤ Fill.order e.θ :=
  le_trans (Nat.le_add_right ..) h.to_fill

theorem ship_period : 0 < (show0 e).P :=
  h.shrink.period ▸ h.period

open Album.Base (venue)

private theorem patch (hp : CueIn 6 p)
    {b : Hy (Band e.θ)} {u v : Hy State}
    (hb : Band.Ringing (venue e + 4) (Fill.order e.θ) b)
    (hc : Ev (Landed e b (attach (west e) (b,v)) u))
    (he : Ev ((west e).Ext (West.order e.θ) v))
    (hv : v ≲g[pulse.poly, Iso (West.order e.θ) univ] 1) :
    Band.Patch (((Fill.arc e).fn p).take (show0 e).toTake)
      (West.order e.θ) b (attach (west e) (b,v)) where
  page := .of_forall (by intro; rfl)
  slots := .of_forall (by intro; rfl)
  tip := by
    filter_upwards [hc, h.tip hp] with _ hc ht y k _
    exact ((near_eq (h.open_cap _) hc.cap.u (ht y)).iteratedFDeriv ℝ k).self_of_nhds
  diff := hv.congr (.of_forall (add_sub_cancel_left _ _).symm)
  source := by
    obtain ⟨_,_,ht⟩ := tide_cost h.firm h.level_fill
    obtain ⟨_,hf,hb⟩ := hb.source
    exact ⟨_, hf.mono (fun h => ht h), by ugrow [hb]⟩
  per := (hb.per.and he).mono fun ⟨hp,he⟩ => add_per hp he.per
  per_source := hb.per_source.mono (tide_per h.firm)

theorem patch_fn (hp : CueIn 6 p) :
    Band.Patch (((Fill.arc e).fn p).take (show0 e).toTake)
      (West.order e.θ) ((Fill.arc e).fn p) ((ashore e).fn p) :=
  h.patch hp (h.grown.round.chair p hp).toRinging (h.fn hp)
    (h.rescue.ext p hp) (h.rescue.poly p hp)

section

variable [ClipAPI] [Band.ChangeAPI]

theorem chair (hp : CueIn 6 p) :
    Band.Chair (show0 e).toTake (venue e + 4) (West.order e.θ)
      ((ashore e).fn p) (sp ⁻¹' ki) :=
  Band.chair_change (h.grown.round.chair p hp)
    h.valid h.ship_period h.level h.level_fill (h.patch_fn hp) (h.equation hp)

theorem follow (hp : CueIn 6 p) (hs : s.Fair)
    {pages : Hy (ℤ → Page)}
    (hb : Band.Follow (((Fill.arc e).fn p).take (show0 e).toTake)
      (venue e + 4) (Fill.order e.θ) (hit (Fill.arc e) p s) pages ((Fill.rim e).cap 2)) :
    Band.Follow (((ashore e).fn p).take (show0 e).toTake)
      (venue e + 4) (West.order e.θ) (hit (ashore e) p s) pages (sp ⁻¹' ki) := by
  refine Band.follow_change (h.grown.round.chair p hp) hb
    h.valid h.ship_period h.level h.level_fill (h.patch_fn hp)
    ?_ (.of_forall (by intro; rfl)) (h.equation_lance hp hs.safe hb.eqn)
  have ha := h.lance hp hs.safe
  simp only [hit_ashore] at ha ⊢
  exact h.patch hp hb.toRinging ha (h.rescue.lance p hp s hs.safe) (h.rescue.lance_poly p hp s hs)

end

private theorem time {b : Band e.θ} {v : State}
    (hb : Band.Time (show0 e).P b) (hv : Function.Periodic v (west e).P) :
    Band.Time (show0 e).P (attach (west e) (b,v)) := by
  rw [← h.shrink.period] at hb ⊢
  exact ⟨tide_twist h.firm hb.source, hb.u.add hv, hb.slots⟩

theorem twist (hp : CueIn 6 p) (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev (Band.Twist (show0 e).P z ((ashore e).nil p z i)) := by
  have hv : Ev (∀ w t, (lift e).nil p z i w (t + (west e).P) = (lift e).nil p z i (w*z) t) :=
    ev_forall.mpr fun w => h.rescue.twist p hp (.nil z i w) hz
  filter_upwards [hv, h.grown.round.twist p hp z hz i] with _ hv hb
  rw [← h.shrink.period] at hb ⊢
  refine ⟨fun w => tide_twist h.firm (hb.source w), fun w t => ?_, hb.slots⟩
  exact congrArg₂ (· + ·) (hb.u w t) (hv w t)

/-- Spliced campaign round. -/
theorem round [ClipAPI] [Band.ChangeAPI] :
    Round (show0 e).toTake (venue e + 4) (ashore e) 6
      (West.order e.θ) (fun _ => sp ⁻¹' ki) where
  u_jets := (h.grown.round.u_jets.and h.rescue.jets).mono fun ⟨j,k⟩ => jets_iso_add j k h.level
  slots_jets := h.grown.round.slots_jets
  page_jets := h.grown.round.page_jets
  source_jets :=
    let ⟨_,hp,ht⟩ := tide_cost h.firm h.level_fill
    h.grown.round.source_jets.mono fun j => j.map_gauge (tide (west e)) hp ht
  chair _ hp := h.chair hp
  time p hp :=
    ((h.grown.round.time p hp).and (h.rescue.echo p hp)).mono fun ⟨hb,hv⟩ => h.time hb hv
  vel p hp v hv := h.follow hp (s := .tangent v) hv (h.grown.round.vel p hp v hv)
  vel_time p hp v hv :=
    ((h.grown.round.vel_time p hp v hv).and (h.rescue.twist p hp (.tangent v) trivial)).mono
      fun ⟨hb,hv⟩ => h.time hb hv
  nil p hp z hz i w hw := h.follow hp (s := .nil z i w) ⟨hz,hw⟩
    (h.grown.round.nil p hp z hz i w hw)
  twist _ hp := h.twist hp

/-! ## Origin and asymptotics -/

private theorem refer_closed {x} (hx : x ∈ sp ⁻¹' ki) :
    (west e).u.uncurry x = (west e).hem x • (show0 e).u.uncurry x := by
  let U : Set Sp := {y | rad (sp y) < 0.133}
  have hu : x ∈ closure U := by
    have hm : MapsTo (tx (x 0)) {y | rad y < 0.133} U := fun _ hy => by simpa [U] using hy
    rw [← tx_sp x]
    apply hm.closure (continuous_const.tx continuous_id')
    rw [closure_rad_lt (by norm_num)]
    exact hx
  have he : EqOn (west e).u.uncurry ((west e).hem • (show0 e).u.uncurry) U :=
    fun _ hx => h.shrink.reference _ hx
  have ch : Continuous (west e).hem :=
    Real.smoothTransition.continuous.comp (continuous_const.add
      (continuous_const.mul (h.firm.cd_height.continuous.add continuous_const)))
  refine he.closure (continuous_iff_continuousAt.mpr fun y => ?_)
    (ch.smul (continuous_iff_continuousAt.mpr fun y => ?_)) hu
  · exact (h.firm.cd_base (k := 0) (lt_of_lt_of_le (by decide) h.firm.large) y).continuousAt
  · exact (ev_const.mp (h.base_bound y (.of_forall trivial)).cd).continuousAt

theorem copy :
    Ev (Band.Copy ((ashore e).fn 0) (Album.Base.zero e).band (sp ⁻¹' ki)) := by
  filter_upwards [h.grown.copy, h.run.origin, h.fn (cue_zero e h.run.radius)]
    with _ hc ho ha
  refine ⟨by rw [ha.source, hc.source, map_zero], hc.page, hc.slots, fun x hx => ?_⟩
  rcases h.either hx with hcap|hact
  · exact (ha.cap.u hcap).trans (hc.u (from_cap hcap))
  · rw [ha.active hact, ho.1]
    rw [h.base]
    exact (h.refer_closed hx).trans (by rw [hem_one hact, one_smul])

theorem resonance {r} (hr : r ≤ 6) :
    West.Resonance (show0 e).toTake (Fill.rim e) (ashore e) (Fill.arc e) r where
  fn _ hp := (h.fn (smaller hr hp)).mono fun h => h.cap
  grad _ hp _ hs := (h.grad (smaller hr hp) hs).mono fun h => h.cap
  env _ hp := (h.fn (smaller hr hp)).mono fun ha => h.hears.env ha.cap.u _
  lc _ hp := (h.fn (smaller hr hp)).mono fun ha => h.hears.lc ha.cap.u _

theorem scope :
    Eyepatch (West.zone (Fill.rim e)) {x | 1 < (Suit.beam e).ρ x} (show0 e).u
      ((ashore e).map Band.u) ((Album.guide e).map (Band.u.comp Album.band)) 6 := by
  have le : e.θ.L - 50 ≤ e.θ.L^2 :=
    (Nat.sub_le ..).trans (Nat.le_self_pow (by decide) _)
  rw [← h.shrink.beam]
  refine h.run.scope h.open_zone h.zone_active
    (by exact .of_forall fun hx => Or.inl hx.2) le _ (Band.u.comp Album.band)
    h.base_zone h.shrink.column h.base _
    (fun _ hp => (h.fn hp).mono fun ha => ha.active.symm.mono h.zone_active)
    (fun _ hp _ hs => ?_)
  simp only [Arc.grad_map]
  exact (h.grad hp hs).mono fun ha => ha.active.symm.mono h.zone_active

variable [ClipAPI]

private theorem zone_lc {u v : State} (hu : Green (west e) u)
    (he : EqOn u.uncurry v.uncurry (West.zone (Fill.rim e))) :
    EqOn ((show0 e).scene.lc v).uncurry ((west e).lc (west e).ξ u).uncurry
      (West.zone (Fill.rim e)) := by
  intro x hx
  have ha := h.zone_active hx
  exact (h.active_law v ha).eq_lc (h.deck_law hu _ ha) (near_eq h.open_zone he.symm hx)

theorem beacon {r} (hr : r ≤ 6) :
    West.Beacon (show0 e).toTake (Fill.rim e) ((ashore e).map Band.u) r := by
  refine ⟨_, _, _, h.firm, h.shrinking, h.shrink.radius.1, h.shrink.depth,
    fun x hx => h.shrink.height x (hx.trans h.shrink.radius.1.le),
    h.zone_lc h.firm.safe h.base_zone, fun p hp => ?_⟩
  have hc := smaller hr hp
  exact ⟨(brig e).arc.fn p, by rw [h.shrink.dial]; exact h.run.forecast hc,
    by rw [h.shrink.dial]; exact (h.run.atCue p hc).portal,
    ((h.run.green hc).and (h.fn hc)).mono fun ⟨hu,ha⟩ =>
      h.zone_lc hu (ha.active.symm.mono h.zone_active)⟩

attribute [local instance] makeWest

theorem good [Band.ChangeAPI] : West.Good e where
  round := h.round.shrink (by norm_num)
  copy := h.copy
  echo := h.resonance (by norm_num)
  scope :=
    have hr : (5.4:ℝ) ≤ 6 := by norm_num
    ⟨fun _ hp => h.scope.haze _ (smaller hr hp), fun _ hp => h.scope.fn _ (smaller hr hp),
      fun _ hp => h.scope.grad _ (smaller hr hp)⟩
  beacon := h.beacon (by norm_num)

end Landing

/-- Keep the identification available for use in `East`. -/
class LandingAPI [West] [Requested] : Prop where
  landed {e : Cal.Env} (he : Requested.valid e) : Landing e
  identify (e : Cal.Env) : West.arc e = ashore e

attribute [local instance] makeWest in
theorem provideLanding
    [Requested] [Wizard.API] [Plan.API] [Fill.Aux] [Fill.API] [Wrap.API]
    [Tracks] [Album.Media] [Spot] [Optics.Threats] [World] [Wedges]
    [Cal.SiteCore] [Cal.SiteData] [Stage] [StoryAPI] [Port.Control.RenderBaseAPI] [Cal.HeaderFace]
    [Wedge.MoldAPI] [Reduced.ReducedAPI] [PanelAPI] [RegAPI] [Micro.ParaPhysAPI]
    [StageAPI] : LandingAPI where
  landed he := (admiral he).land
  identify _ := rfl

attribute [local instance] makeWest in
theorem provideWest [Requested] [LandingAPI] [ClipAPI] [Band.ChangeAPI] :
    West.API where
  good he := (LandingAPI.landed he).good

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.Sail.makeWest
  Stabilization.Branching.Stab.Laser.Next.Sail.provideLanding
  Stabilization.Branching.Stab.Laser.Next.Sail.provideWest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail
