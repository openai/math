module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Route
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeatherAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroPatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Reduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Relay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym

/-!
# Physical equations around the traveler

We will construct physical fields with residuals bounded **pointwise**.
The budget on the residual depends on a local vacuum test, and in I has
to be arbitrarily small. We need to borrow the physical equations for the
host (on legs) and for an optical model (in the window), and use the *same*
accuracy in these equations.

* `Live` tracks the potential support of our physical wave. There,
  actual medium agrees with the window medium throughout a halo
  **between the vacuum test radii** (even in the free case, by
  clearance); also agrees with host where `Outside`.
* `Check` includes vacuum accuracy throughout the halo, so where Outside
  we can apply host test, at its smaller radius. `Desk`: in window
  coordinates, valid for decoding at this accuracy.
* Solve and overlap agreement estimates for raw decoding:
  `Cable.solve`, `Plug.glue`. The Cable/Plug hypotheses capture
  what's needed from axial fields and leg fields to do this, in
  particular matching at the section. We get these fields in Pass.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price
open Run Axial
open Ep (K)
open Filter Topology
open scoped Accelerate

variable [Epoch] {R : Region} {k : Shape}
variable {p p' x y : ℋ (X 4)}

namespace Stage
variable (s : Stage R k)

abbrev Free := Ev s.bin.free

lemma close_near {a : ℝ} (hp : s.Close p) (hd : K.Bd a (p'-p)) (ha : a < 0) :
    s.Close p' :=
  via (s.drop hd ha) hp

/-- Domain containing the traveler's potential support in the belt. This
is where we'll prove all the physical equations. It is stable throughout
a halo, and there the model medium agrees with the actual one. -/
structure Live (p : ℋ (X 4)) : Prop where
  belt : s.Belt (p 0)
  close : s.Close p
  clear : s.Free → ∀ p' : ℋ (X 4), Halo R p p' →
    Ev (Away R.rulings (Ep.shutter ^ (0.8 : ℝ)) p')

lemma live_of_real (hf : ¬ s.Free) (hb : s.Belt (p 0)) (hp : s.Close p) : s.Live p :=
  ⟨hb, hp, fun e => (hf e).elim⟩

lemma quarter : Margin (0.25*s.c.δ) :=
  s.valid.clock.scope.margin.mul (by norm_num) (by norm_num)

lemma safe (hp : s.Close p) : Ev (R.safeAt (0.25*s.c.δ) p) := by
  evt [s.valid.stage.safe, s.patch hp] with g h
  exact g _ (.inr h)

lemma weather (hp : s.Close p) : Weather R s.c.S p :=
  s.valid.clock.scope.weather (s.safe hp)

/-- Physical operator (actual). -/
abbrev op [Cur] := s.C.op R

/-- Host operator. -/
abbrev back [Cur] := s.C.back R

/-- Physical bound with derivatives, always at the full slope. -/
abbrev Sized {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℋ (X 4)) (b : ℝ) (f : ℋ (X 4 → E)) :=
  K.Tame p s.slope b f

lemma op_sized (hp : s.Close p) : s.Sized p (100*coarse) s.op :=
  have hc := s.coupler.tame _ s.quarter _ (s.safe hp)
  (((s.weather hp).wave_actual k).prodMk (hc.2.mono (by fees s))).weaken (by fees s) le_rfl

lemma back_sized (hp : Ev (R.safeAt (0.25*s.c.δ) p)) : s.Sized p 0 s.back :=
  have h := s.valid.clock.scope.weather hp
  ((h.wave k).tame.prodMk (s.coupler.tame _ s.quarter _ hp).1).weaken (by fees s) le_rfl

/-- Outside the optical shutter, or free. -/
def Outside (p : ℋ (X 4)) : Prop :=
  s.Free ∨ Ev (2 * s.bin.deck.w < |s.act.inv p 0|)

/-- Model operator. This uses act-box metric everywhere; it is also globally
actual or globally host according to the deck choice (on valid samples). -/
abbrev localOp [Cur] : Twin k.Idx :=
  Twin.of (k.wave R.frozen s.act.g) s.C'.actual

lemma frozen : Ev (s.act.frozen = R.frozen) := by
  evt [s.valid.stage.act, s.valid.stage.same, s.valid.stage.host] with g e h
  unfold act Box.frozen Region.frozen
  cases a : s.bin.free with
  | false => rw [(g a).2.1]
  | true => rw [e a, h.2.1]

end Stage

section Agreement
open ER

omit [Epoch] in
private lemma same_data (k : Shape) (t : Frozen) {g h : TenF} {x : X 4}
    (e : g =ᶠ[𝓝 x] h) :
    t.C g x = t.C h x ∧ t.F g x = t.F h x ∧
    k.wave t g x = k.wave t h x := by
  have j : t.input g x = t.input h x := Frozen.input_congr_at e rfl
  refine ⟨by simp only [Frozen.C, e.self_of_nhds, grad4_congr e], Frozen.F_eq_of_input j, ?_⟩
  cases k
  · exact congrArg Inp.cCoeff j
  · exact congrArg Inp.xCoeff j
  · exact congrArg Inp.eCoeff j

namespace Stage
variable {s : Stage R k}

/-- Actual agrees with this medium and operator through the halo. -/
def Shares (s : Stage R k) (p : ℋ (X 4)) (g : ℋ TenF) (T : ℋ (Twin k.Idx)) : Prop :=
  ∀ y : ℋ (X 4), Halo R p y →
    Ev (R.frozen.C g y = R.frozen.C R.actual y ∧
      R.frozen.F g y = R.frozen.F R.actual y ∧
      T y = s.op y)

lemma Shares.op {g : ℋ TenF} {T : ℋ (Twin k.Idx)}
    (h : s.Shares p g T) : Ev (s.op p = T p) := by
  evt [h p here] with e; exact e.2.2.symm

private lemma shares {g : ℋ TenF} {A : ℋ (Wave.LinearEq k.Idx)}
    (h : ∀ y : ℋ (X 4), Halo R p y → Ev (R.actual y = g y ∧ s.C.actual y = A y)) :
    s.Shares p g (Twin.of (k.wave R.frozen g) A) := by
  intro y hy
  have he : Ev (∀ z ∈ Metric.closedBall y (K.val ^ (-1.5 * R.soft)), g z = R.actual z) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    have hd : Halo R y z := Scale.Bd.of_le (hz.mono fun h => mem_closedBall_iff_norm.mp h)
    evt [h z (via hd hy)] with e; exact e.1.symm
  evt [he, h y hy] with he e
  have eq : g =ᶠ[𝓝 y] R.actual := by
    filter_upwards [Metric.closedBall_mem_nhds y (Real.rpow_pos_of_pos K.pos _)] using he
  obtain ⟨c, f, o⟩ := same_data k R.frozen eq
  exact ⟨c, f, Prod.ext o e.2.symm⟩

namespace Live
variable (hp : s.Live p)
include hp

lemma near (hd : Halo R p p') : s.Live p' :=
  ⟨s.belt_near hp.belt (apart hd 0), s.close_near hp.close hd (by fees s),
    fun hf y hy => hp.clear hf y (via hy hd)⟩

private lemma free (hf : s.Free) :
    Ev (R.actual p = R.host p ∧ s.C.actual p = s.C.host p) :=
  let h := s.safe hp.close
  let e := hp.clear hf p here
  Ev.and_iff.mpr ⟨s.valid.clock.scope.away h e, s.coupler.away _ s.quarter _ h e⟩

private lemma pair : Ev (R.actual p = s.act.g p ∧ s.C.actual p = s.C'.actual p) := by
  simp only [act, C', Coupler.localize]
  by_cases hf : s.Free
  · evt [hf, hp.free hf, s.valid.stage.same, s.valid.stage.host] with f e g h
    rwa [g f, h.1, ite_eq_left f]
  · have hf' := Ev.not_iff.mpr hf
    evt [hf', s.valid.stage.act] with f g
    rw [(g (Bool.eq_false_iff.mpr f)).1, ite_eq_right f]
    exact ⟨rfl, rfl⟩

/-- Agreement with window model. -/
lemma model : s.Shares p s.act.g s.localOp :=
  shares fun _ hd => (hp.near hd).pair

private lemma off (hf : Ev (s.bin.deck.w < |s.act.inv p 0|)) :
    Ev (R.actual p = R.host p ∧ s.C.actual p = s.C.host p) := by
  evt [s.admits.off, s.valid.stage.valid, s.valid.stage.host, hf, s.dom (s.inv_local hp.close),
    s.act_right hp.close, hp.pair] with c g h f d he e
  have h₀ := g.off (s.act.inv p) d f
  have y : s.host.y (s.act.inv p) = p := h₀.1.symm.trans he
  specialize c (s.act.inv p) d f
  simp only [Function.comp_apply] at c
  rw [he, y] at c h₀
  rw [← h.1]
  exact ⟨e.1.trans h₀.2.1, e.2.trans c⟩

/-- Away from shutter (or free), agreement also with host. -/
lemma on_host (hout : s.Outside p) : s.Shares p R.host s.back := by
  apply shares
  intro y hy
  rcases hout with f | h
  · exact (hp.near hy).free f
  · apply (hp.near hy).off
    have e : Ev (|s.act.inv y 0 - s.act.inv p 0| < s.bin.deck.w) := by
      dominance only [apart (s.act_inv_bd (hp.near hy).close hp.close hy) 0, s.ready.shutter,
        s.w_pos, show -1.5*R.soft < -δ by fees s]
    evt [e, h]
    price +defeq only [e, h]

end Live
end Stage
end Agreement

/-! ### Vacuum accuracy -/

namespace Stage

/-- Transfer residual is to be controlled with this local vacuum accuracy. -/
abbrev Test (R : Region) (p : ℋ (X 4)) (q : ℝ) :=
  Ev (R = .interior ∨ R.Vac R.actual p (K.val ^ (-R.soft)) q)

/-- A live point with vacuum accuracy `q` through its halo. -/
structure Check (s : Stage R k) (p : ℋ (X 4)) (q : ℝ) : Prop extends s.Live p where
  accurate : ∀ y : ℋ (X 4), Halo R p y →
    Ev (‖R.frozen.C R.actual y‖ ≤ K.val ^ q ∧ ‖R.frozen.F R.actual y‖ ≤ K.val ^ q)

variable {s : Stage R k} {q : ℝ}

lemma Live.check (hp : s.Live p) (hq : Test R p q) : s.Check p q := by
  refine ⟨hp, fun y hy => ?_⟩
  by_cases h : R = .interior
  · have w := s.weather (hp.near hy).close
    have h₁ : K.Negl (R.frozen.C R.actual y) := w.vacC [] h
    have h₂ : K.Negl (R.frozen.F R.actual y) := w.vacF [] h
    exact Ev.and_iff.mpr ⟨by dominance only [h₁], by dominance only [h₂]⟩
  · have hd : Ev (dist y p ≤ K.val ^ (-R.soft)) := by
      simp only [dist_eq_norm]; dominance only [hy, show 0 < R.soft by fees s]
    evt [hd, hq]
    exact (hq.resolve_left h) y hd

namespace Check
variable (hp : s.Check p q)
include hp

lemma step (hd : Halo R p p') : s.Check p' q :=
  ⟨hp.near hd, fun _ hy => hp.accurate _ (via hy hd)⟩

lemma book_vac (hout : s.Outside p) : Ev (R.Vac R.host p (K.val ^ (-2*R.soft)) q) := by
  unfold Region.Vac
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun h => ?_
  simp only [dist_eq_norm] at h
  have hy : Halo R p y := (Scale.Bd.of_le h).mono (by fees s)
  evt [hp.on_host hout y hy, hp.accurate y hy] with e g
  rwa [e.1, e.2.1]

lemma error : K.Bd q (s.act.error p) := by
  have h : Ev (‖s.act.frozen.C s.act.g p‖ ≤ K.val ^ q ∧
      ‖s.act.frozen.F s.act.g p‖ ≤ K.val ^ q) := by
    evt [hp.model p here, hp.accurate p here, s.frozen] with e a f
    rwa [f, e.1, e.2.1]
  obtain ⟨hc, hf⟩ := Ev.and_iff.mp h
  apply Scale.Bd.pi
  rintro (i | i)
  · exact (Scale.Bd.of_le hc).coord i
  · exact (Scale.Bd.of_le hf).coord i

end Check
end Stage

/-! ### The two legs -/

namespace Stage
variable (s : Stage R k)

/-- False = left (incident), true = right (exit). -/
def leg [Cur] : Bool → Leg R
  | false => s.entry
  | true => s.exit

lemma good (d : Bool) : Leg.Good s (s.leg d) := by
  cases d
  · exact s.entry_good
  · exact s.exit_good

/-- In a free bin the track of either leg has good clearance. -/
private lemma clear (hf : s.Free) (d : Bool) {i : ℋ R.Tile}
    (hi : Ev (i ∈ (s.leg d).tiles)) {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc s.bin.s s.bin.t)) :
    Ev (Away R.rulings (Ep.shutter ^ (0.22 : ℝ))
      (Seam.endpt R.geo (s.leg d).seam (R.grid.phase i) t)) := by
  cases d with
  | false =>
    have h : Ev (Ep.shutter ^ (0.22 : ℝ) ≤ Ep.shutter ^ (0.2 : ℝ)) := by
      dominance only [shutter_mag, toll_pos]
    evt [h, hi, ht, hf, s.valid.setup] with h hi ht hf g
    exact fun _ hl _ hm => h.trans (g.clear hf i hi t ht _ hl _ hm)
  | true =>
    have e : Ev (s.Sends i (s.exit.spot i)) := by
      evt [s.sends, hi] with h hi; exact h i hi
    obtain ⟨j, e⟩ := Ev.exists_dep.mp e
    obtain ⟨hj, e⟩ := Ev.and_iff.mp e
    obtain ⟨spill, he⟩ := Ev.exists_iff.mp e
    evt [s.valid.free_output hf hj he, ht] with g ht
    exact g t ht

/-- On either track, in the belt, we are Live. -/
lemma track_live (d : Bool) {i : ℋ R.Tile} (h : Shot s (s.leg d) i)
    (ht : s.Belt (p 0)) (hp : Track (s.leg d) i p) : s.Live p := by
  have ti := s.belt_time ht
  refine ⟨ht, h.track_close ti hp, fun hf y hy => ?_⟩
  obtain ⟨v, hv, e⟩ := ht
  have tv : s.Time v := s.belt_time ⟨v, hv, here⟩
  let z : ℋ (X 4) := Seam.endpt R.geo (s.leg d).seam (R.grid.phase i) v
  have hz : Halo R z y :=
    via hy (via (hp.mono (by fees s)) (h.ray_diff ti tv e))
  have aw : Ev (Away R.rulings (Ep.shutter ^ (0.22 : ℝ)) z) := s.clear hf d h.mem hv
  have f : Ev (dist y z + Ep.shutter ^ (0.8 : ℝ) ≤ Ep.shutter ^ (0.22 : ℝ)) := by
    simp only [dist_eq_norm]
    dominance only [hz, shutter_mag, s.rates]
  evt [aw, f]
  intro l hl t ht
  have := dist_triangle_left z (l.pt t) y
  price only [f, this, aw l hl t ht]

end Stage

/-! ### Optical medium -/

namespace Stage
variable (s : Stage R k)

abbrev phases (x : ℋ (X 4)) := Ev (x 0 ∈ s.win.phases)

/-- Centered in the window: a Check (here in act coordinates), and
the zone fits in the phases of window evolution. -/
structure Desk (x : ℋ (X 4)) (q : ℝ) : Prop where
  here : s.Local x
  check : s.Check (s.act.y x) q
  width : ∀ y : ℋ (X 4), s.zone x y → s.phases y

lemma center (x : ℋ (X 4)) : s.zone x x := Zone.refl ..

lemma zone_local (hx : s.Local x) (hd : s.zone x y) : s.Local y :=
  follow (s.drop (s.zone_bd hd) (by fees s)) hx

lemma optical (hx : s.Local x) : Ev (x ∈ s.win.patch) := by
  evt [s.inside hx] with h; exact Metric.mem_ball.mpr (by rwa [dist_zero_right])

variable {s} {q : ℝ}

lemma Check.enter (hp : s.Check p q)
    (hw : Ev (|s.act.inv p 0| ≤ 4 * s.bin.deck.w)) : s.Desk (s.act.inv p) q := by
  refine ⟨s.inv_local hp.close, hp.step (same (s.act_right hp.close)), ?_⟩
  intro y hy
  have e : Ev (|y 0 - s.act.inv p 0| ≤ s.bin.deck.w) := by
    dominance only [apart (s.zone_bd hy) 0, s.ready.shutter, s.w_pos, show δ < R.mesh by fees s]
  evt [hw, e]
  change |y 0| ≤ 6 * s.bin.deck.w
  price only [hw, e]

namespace Desk
variable (hx : s.Desk x q)
include hx

lemma near (hd : s.zone x y) : s.Desk y q :=
  have hy := s.zone_local hx.here hd
  ⟨hy, hx.check.step ((s.act_y_bd hy hx.here (s.zone_bd hd)).mono (by fees s)),
    fun _ h => hx.width _ (hd.trans h)⟩

lemma phases : s.phases x := hx.width x (s.center x)

lemma u_bd : K.Bd (-δ) (x 0) := by
  have h : Ev (|x 0| ≤ 6 * s.bin.deck.w) := hx.phases
  dominance only [h, s.ready.shutter]

lemma accurate : Accurate s.scene.strip cost s.win.medium x q := by
  refine ⟨_, _, s.scene.agrees, ?_⟩
  intro y hd
  have hy := hx.near hd
  refine ⟨s.optical hy.here, ?_, hy.check.error⟩
  exact (s.valid.stage.d_sym s.valid.stage.lapse.toRated (s.dom hy.here)).kval.mono (by fees s)

end Desk

/-- The thin overlap: the axial zone at `x` hits the interface. -/
abbrev Lap (s : Stage R k) (d : Bool) (x : ℋ (X 4)) :=
  K.Bd (-(s.m+6*cost)) (x 0 - (s.leg d).u)

namespace Lap
variable {d : Bool} (hl : s.Lap d x)
include hl

lemma mesh : K.Bd (-R.mesh) (x 0 - (s.leg d).u) := hl.mono (by fees s)

lemma outside (hx : s.Local x) : s.Outside (s.act.y x) := by
  right
  evt [(s.good d).buffer (by fees s) hl.mesh, s.act_left hx] with h e
  rw [e]; exact h.1

lemma near (hd : s.zone x y) : s.Lap d y := via hd.2 hl

lemma snap : ∃ y : ℋ (X 4), s.zone x y ∧ Ev (y 0 = (s.leg d).u) := by
  let y : ℋ (X 4) := X.cons (s.leg d).u (X.tail x)
  have e : Ev (y 0 = (s.leg d).u) := by evt []; rfl
  have h : K.Bd (-(s.m+6*cost)) (y-x) := by
    apply Scale.Bd.pi
    refine Fin.cases ?_ ?_
    · change K.Bd _ ((s.leg d).u - x 0)
      exact reverse hl
    · exact fun i => here (x := x i.succ)
  exact ⟨y, ⟨h.mono (by fees s), apart h 0⟩, e⟩

end Lap

variable (s)

abbrev amps [Cur] := s.win.medium.ops
abbrev pull [Cur] := s.win.pull s.C'
abbrev couple [Cur] : Coupling k Signal := s.amps.couple s.pull
abbrev physical [Cur] := (design k).phys2 s.amps s.couple
abbrev decode [Cur] := (design k).dec2 s.amps s.couple 0

lemma pull_smooth : Ev (COn ⊤ s.pull s.win.patch) := by
  unfold COn
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have hp : Ev (R.safeAt (0.25*s.c.δ) (s.act.y x)) := by
    evt [hx, s.valid.stage.safe, s.scene.agrees] with hx g h
    exact g _ (Or.inr ⟨_, h.sub hx, rfl⟩)
  have hh := s.coupler.tame _ s.quarter _ hp
  evt [hx, hh.1.smooth, hh.2.smooth, s.scene.agrees,
    s.scene.pull_eq (C := s.C')] with hx ha hb ag e
  have hc : CAt ⊤ s.C'.actual (s.act.y x) := by
    simp only [C', Coupler.localize]
    split <;> assumption
  refine (hc.comp x (ag.valid.smooth_y _ (ag.sub hx))).congr_of_eventuallyEq ?_
  filter_upwards [ag.isOpen.mem_nhds hx] with y hy
  exact e hy

variable {s}

/-- The physical operator identity, valid here for the actual operator
even when we're decoding on a dummy deck. -/
lemma Desk.physics (hx : s.Desk x q) {u : ℋ k.Field} {f : ℋ (Physical2 k Signal)}
    (h : Ev (Axial.Rel s.act x u f)) (i) :
    Ev (s.physical f i x = s.op.act u (s.act.y x) i) := by
  evt [hx.check.model.op, s.optical hx.here, s.frozen, h, s.scene.agrees,
    s.scene.pull_eq (C := s.C')] with he hmem hf h hag e
  refine Represents.pair reduction.phys hag.on hmem ?_ ?_ h i
  · unfold Twin.diag
    rw [he]
    unfold Box.wave
    rw [hf]
    rfl
  · unfold Twin.off
    rw [he]
    exact e hmem

/-! ### Axial compatibility applied in the window -/

variable (s)

abbrev ZoneBound := Axial.Local s.scene.strip cost
abbrev encode [Cur] := (design k).enc2 s.amps
abbrev flaw [Cur] := (design k).resid2 s.amps s.couple 0

/-- Raw decoding in physical coordinates (without support cutoff). -/
def field [Cur] (Q : Window.Signals k) : k.Field :=
  fun p i => s.decode Q i (s.act.inv p)

/-- The full axial field. Solves the model evolution with negligible
errors, irrespective of physical vacuum accuracy. -/
structure Cable (Q : ℋ (Window.Signals k)) : Prop where
  rich : s.Rich
  band : ∀ b i, s.scene.strip.Band (Q b i)
  smooth : ∀ b i, Ev (COn ⊤ (Q b i) s.win.patch)
  bound : ∀ b i, ∀ x : ℋ (X 4), K.Bd (20*s.bill) (Q b i x)
  equation {x : ℋ (X 4)} : s.Local x → s.phases x → ∀ b i, K.Negl (s.flaw Q b i x)

/-- Matching the Cable to one leg at its interface. `u` is the leg in spacetime.
`f` is its launch signal: near the overlap this agrees with the leg. On the
interface it encodes to the Cable data, up to negligible error. -/
structure Plug (Q : ℋ (Window.Signals k)) (d : Bool)
    (u : ℋ k.Field) (f : ℋ (Physical2 k Signal)) : Prop where
  band : ∀ i, s.scene.strip.Band (f i)
  trace {x : ℋ (X 4)} : Ev (x 0 = (s.leg d).u) →
    ∀ b i, K.Negl (Q b i x - s.encode f b i x)
  sized : ∀ p : ℋ (X 4), s.Sized p (20*s.bill) u
  germ {x : ℋ (X 4)} {q : ℝ} : s.Desk x q → s.Lap d x →
    ∀ i, Ev (f i =ᶠ[𝓝 x] (fun y => u (s.act.y y) i))
  residual {p : ℋ (X 4)} {q : ℝ} : s.Check p q → s.Outside p →
    K.Bd (20*s.bill + q) (s.op.act u p)

variable {s}

lemma zone_of_eq (s : Stage R k) (h : Ev (y = x)) : s.zone x y :=
  ⟨same h, same (by evt [h]; rw [h])⟩

/-- Transfer a zone bound to a full cap after coordinate composition. -/
private lemma physical_cap (hp : s.Close p) (hz : s.zone x (s.act.inv p))
    {a : ℝ} {f : ℋ Signal} (hf : s.scene.strip.Band f) (h : s.ZoneBound x a f) :
    Cap p s.slope a (f ∘ s.act.inv) :=
  (s.swing_inv hp (by fees s)).kthen ((h.sym s.scene.ok.width hf hz).kcost (by fees s))

lemma link (s : Stage R k) : Link s.scene.strip cost s.pull :=
  s.scene.link s.admits

variable {Q : ℋ (Window.Signals k)}

namespace Cable
variable (c : s.Cable Q)
include c

lemma decoded (i) : s.scene.strip.Band (s.decode Q i) :=
  s.scene.ok.closed.dec2 (design k) s.link.linked (fun _ => s.scene.ok.closed.zero) c.band i

lemma decoded_smooth (i) : Ev (COn ⊤ (s.decode Q i) s.win.patch) :=
  let h := Medium.closed_smooth s.scene.agrees
  h.dec2 (design k) (linked_smooth s.pull_smooth) (fun _ => h.zero) c.smooth i

lemma field_smooth (hp : s.Close p) : Ev (CAt ⊤ (s.field Q) p) := by
  have g : Ev (∀ i, COn ⊤ (s.decode Q i) s.win.patch) := eventually_all.mpr c.decoded_smooth
  evt [g, s.optical (s.inv_local hp), s.inv_smooth hp] with g h hi
  exact CAt.pi_iff.mpr (fun i => (g i _ h).comp p hi)

lemma field_rel (hx : s.Local x) : Ev (Axial.Rel s.act x (s.field Q) (s.decode Q)) := by
  evt [c.field_smooth (s.act_close hx), s.act_germ_left hx] with hc e
  refine ⟨hc.lower le_top, fun i => ?_⟩
  filter_upwards [e] with y hy
  exact congrArg _ hy.symm

lemma sized_of (hp : s.Close p) {a : ℝ} (hz : s.zone x (s.act.inv p))
    (h : ∀ i, s.ZoneBound x a (s.decode Q i)) : s.Sized p a (s.field Q) :=
  ⟨c.field_smooth hp, .pi (fun i => physical_cap hp hz (c.decoded i) (h i))⟩

lemma level (x : ℋ (X 4)) (b i) : s.ZoneBound x (20*s.bill) (Q b i) :=
  fun y _ => c.bound b i y

lemma loss_le : s.loss ≤ 10*s.bill :=
  le_trans c.rich (by fees s)

lemma sized (hp : s.Close p) : s.Sized p (30*s.bill) (s.field Q) :=
  have h : s.Sized p (20*s.bill + s.loss) (s.field Q) :=
    c.sized_of hp (s.center _) (s.scene.ok.prices.dec s.link c.band (c.level _))
  h.mono (by price only [c.loss_le])

lemma valid (hx : s.Desk x q) (b i) :
    s.ZoneBound x (20*s.bill+q) (s.flaw Q b i) :=
  fun _ hd => c.equation (hx.near hd).here (hx.near hd).phases b i _

/-- Axial solve estimate after decoding. -/
lemma solve (hx : s.Desk x q) :
    K.Bd (30*s.bill+q) (s.op.act (s.field Q) (s.act.y x)) := by
  apply Scale.Bd.pi
  intro i
  have h : s.ZoneBound x (20*s.bill+q+s.loss) (s.physical (s.decode Q) i) :=
    s.scene.ok.compat.solve s.link hx.accurate c.band (c.level x) (c.valid hx) i
  exact (h.center.mono (by price only [c.loss_le])).congr (hx.physics (c.field_rel hx.here) i)

end Cable

namespace Plug
variable {d : Bool} {u : ℋ k.Field} {f : ℋ (Physical2 k Signal)}
variable (l : s.Plug Q d u f)
include l

lemma rel (hx : s.Desk x q) (hl : s.Lap d x) : Ev (Axial.Rel s.act x u f) := by
  have hf : Ev (∀ i, f i =ᶠ[𝓝 x] fun y => u (s.act.y y) i) :=
    eventually_all.mpr (l.germ hx hl)
  evt [(l.sized (s.act.y x)).smooth, hf] with h hf
  exact ⟨h.lower le_top, hf⟩

lemma germ_inv (hx : s.Desk x q) (hl : s.Lap d x) (i) :
    Ev (f i ∘ s.act.inv =ᶠ[𝓝 (s.act.y x)] fun p => u p i) := by
  have hp := s.act_close hx.here
  evt [l.germ hx hl i, s.act_left hx.here, s.act_germ_right hp, s.inv_smooth hp] with e he g h
  rw [← he] at e
  filter_upwards [h.continuousAt.eventually e, g] with p ep gp
  exact ep.trans (congrFun (congrArg _ gp) i)

lemma level (hx : s.Desk x q) (hl : s.Lap d x) (i) :
    s.ZoneBound x (20*s.bill) (f i) := by
  intro y hd
  refine ((l.sized (s.act.y y)).val.coord i).congr ?_
  evt [l.germ (hx.near hd) (hl.near hd) i] with e
  exact e.self_of_nhds.symm

lemma valid (hx : s.Desk x q) (hl : s.Lap d x) (i) :
    s.ZoneBound x (20*s.bill+q) (s.physical f i) := by
  intro y hd
  have hy := hx.near hd
  have lap := hl.near hd
  refine ((l.residual hy.check (lap.outside hy.here)).coord i).congr ?_
  evt [hy.physics (l.rel hy lap) i] with e; exact e.symm

variable (c : s.Cable Q)
include c

private lemma match_at (hx : s.Desk x q) (hl : s.Lap d x)
    (he : Ev (x 0 = (s.leg d).u)) (i) :
    s.ZoneBound x (20*s.bill+q+s.loss) (s.decode Q i - f i) := by
  refine s.scene.ok.compat.glue s.link hx.accurate c.band l.band
    (l.level hx hl) (c.valid hx) (l.valid hx hl) ?_ i
  intro y _ hy b j
  exact l.trace (by evt [hy, he]; exact hy.trans he) b j _

private lemma match_near (hx : s.Desk x q) (hl : s.Lap d x) (i) :
    s.ZoneBound x (30*s.bill+q) (f i - s.decode Q i) := by
  obtain ⟨z, hz, he⟩ := hl.snap
  intro y hd
  have h := l.match_at c (hx.near hz) (hl.near hz) he i y (hz.symm.trans hd)
  exact reverse (h.mono (by price only [c.loss_le]))

/-- Agreement estimate through the thin overlap (with derivatives). -/
lemma glue (hx : s.Desk x q) (hl : s.Lap d x) :
    s.Sized (s.act.y x) (30*s.bill+q) (u - s.field Q) := by
  have hp := s.act_close hx.here
  constructor
  · evt [(l.sized (s.act.y x)).smooth, c.field_smooth hp] with h g
    exact h.sub g
  · have hz := s.zone_of_eq (s.act_left hx.here)
    apply Gauge.Sym.pi
    intro i
    have hb := s.scene.ok.closed.sub (l.band i) (c.decoded i)
    refine (physical_cap hp hz hb (l.match_near c hx hl i)).congr ?_
    evt [l.germ_inv hx hl i] with e
    filter_upwards [e] with p ep
    exact congrArg (· - s.field Q p i) ep.symm

end Plug
end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
