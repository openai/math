module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutGallery
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.ThirdWedgeUncutAuxLocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutReelSymbols
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber

/-!
# The auxiliary equation: shipping fields back and forth on a reel

Finishes the vacuum argument of `Gallery` and the rough solver for the
constraint wave. We use scanning by the auxiliary ribbon construction:
patch together steps on individual tapes, with slow
corrections. The key is that the scan, though a gainful operation,
*preserves a field class*, so we can repeat it as often as needed.

Roadmap, including some suggested entry points:

* `Show.complete`, `Show.response_c` at bottom. The steps of their
  iterations are `Notes.turn`. Terms: `total` (operator on the actual
  metric), `over` (on the slow host), `shock = over - total`.
* A `Piece` (`Notes`) combines a slow field and a ribbon field. To turn,
  get a new smaller piece; `over` on the new is `shock` on the old
  (up to negligible error). Do it first locally, then patching (`Move`)
  leaves a slow discharge: absorb that using a slow solve.
* To patch we need the geometry of scanning tapes (`Visit`,
  `PortCall`); think also cargo shipping, with `Visit.load` getting
  slow fields onto a tape and `ship` putting tape fields together,
  yielding rough or slow fields, depending on the speed of the cargo.
* For operator transfer: `LitCall` on clear tape, `Shadow` a
  differential lab for handling the complement. Worked out in
  `LitCall.initial_tension` for representing the initial piece (the
  constraint), `LitCall.thread_error` and `Move.of_thread` for the turn.
  `Repeat` for maintaining periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW Price

open ER Wedge Ribbon Ribbon.Test Function Filter Topology Tone
open Reeling (Coast Site Shift)
open scoped Accelerate FastAdditive

/-! ## The reel and its coordinates -/

variable [Epoch]

/-- The inner tests on one tape. This reel operates at slow rate `RSolver`,
using the actual fields (`Press`). -/
abbrev probe (k : ℋ Knob) (i : ℋ Kit.Lens) := (stillReel k).test i

section
variable [Cur]

/-- From tape to centered lab coordinates. -/
abbrev eye (k : Knob) (i : Kit.Lens) (y : X 4) := (uTubeOn k i).emb y

/-- From tape to lab. -/
abbrev mount (k : Knob) (i : Kit.Lens) := album.place (uTubeOn k) i

/-- From tape to aligned coordinates. -/
abbrev aim (k : Knob) (i : Kit.Lens) (y : X 4) :=
  chartInvOn k (mount k i y)

abbrev depth (i : Kit.Lens) (y : X 4) := (album i).s.d (y 3)

/-- Depth saving. -/
abbrev save (i : Kit.Lens) (y : X 4) := depth i y ^ nAux

/-- Envelope at tape coordinates. -/
abbrev shift (w : ℝ → ℝ) (i : Kit.Lens) (s : ℝ) := w (s + i.t)

abbrev slowRate (i : Kit.Lens) (y : X 4) := (album i).s.slow RSolver y

end

/-- An active tape. -/
structure Booth (k : ℋ Knob) (i : ℋ Kit.Lens) : Prop extends Show k where
  active : Ev i.Ok

/-- A point on a tape, in the test domain. -/
structure Visit (k : ℋ Knob) (i : ℋ Kit.Lens) (y : ℋ (X 4)) : Prop extends Booth k i where
  admitted : (probe k i).In y

variable {k : ℋ Knob} {i : ℋ Kit.Lens}
  {x y : ℋ (X 4)} {w : ℋ (ℝ → ℝ)}

theorem shift_step (h : K.g.StepEnv w) (i : ℋ Kit.Lens) :
    K.g.StepEnv (shift w i) where
  pos := h.pos.mono fun a s => a _
  near b := h.toLocalEnv.near (by simpa)
  past e := h.past (e.mono fun b => by gcongr)

namespace Booth
variable [Ladder] [Coast] (h : Booth k i)
include h

theorem film :
    ((stillReel k).reed i).InnerProduct (rail i) ((stillReel k).seed i) :=
  h.still_ready.product h.workshop h.active

theorem valid : (probe k i).Valid := h.film.test

theorem geometry :
    (probe k i).Geometry (0 : ℋ (X 0)) (fun _ => uTubeOn k i) :=
  h.film.geometry

theorem inc :
    (probe k i).IncomingOK (0 : ℋ (X 0)) (fun _ => uIncOn k i) :=
  h.still_full.inc h.active

theorem graph :
    (probe k i).Graph (0 : ℋ (X 0)) (fun _ => uTubeOn k i)
      (fun _ => uIncOn k i) (fun _ => uFieldsOn k i) :=
  h.still_full.graph h.active

end Booth

variable [Ladder]

theorem aux_ge : 1 ≤ nAux :=
  le_trans (le_add_of_nonneg_left (by positivity)) aux_depth

variable [Coast]

theorem aux_room : nAux ≤ Source.m rates * 0.9 := by
  unfold nAux
  price only [m_near, s_close]

namespace Visit
variable (h : Visit k i y)
include h

/-- Corresponding `Reeling` site. No plot directions; the loom
is precisely the layout itself, not a virtual host, so the aligned point
`h.site.x` is the same as `aim k i y`. See `site.route_active` and
`site.route_warm` for motion bounds between tape and slow coordinates. -/
abbrev site : Site 0 :=
  ⟨stillReel k, h.still_full.toValid, i, h.active, y, h.admitted⟩

theorem deep : Ev (0 < depth i y) ∧ K.g.Dom (depth i y) 1 :=
  h.valid.d_size h.admitted.2

theorem time : Fleck (mount k i y 0) (y 3 + i.t) :=
  (h.film.placed h.site.here).2.2.2

theorem clock (r : K.g.StepEnv w) :
    K.g.Dom (w (mount k i y 0)) (shift w i (y 3)) ∧
    K.g.Dom (shift w i (y 3)) (w (mount k i y 0)) := by
  have a : ∀ {x y : ℋ ℝ}, Fleck x y → K.g.Dom (w x) (w y) :=
    fun e => r.toLocalEnv.near fun b => e (by dominance only [b])
  exact ⟨a h.time, a h.time.symm⟩

theorem save_le : K.g.Dom (save i y) 1 := by
  unfold save
  dominance only [h.deep, aux_ge]

/-- All tape points considered here give punctured points in the large wedge. -/
theorem aim_box : Ev (aim k i y ∈ wheel.slow.wedge ∩ wheel.slow.punct) :=
  h.site.inward.mono fun p => ⟨interior_subset p.1, p.2⟩

theorem bay : Bay k (mount k i y) :=
  h.site.inward.mono fun p => p.1

theorem aim_place : Ev (mount k i y = chartOn k (aim k i y)) :=
  (h.round _).mono fun p => p.symm

/-- The price yields enough depth saving even after
a gain of `ε 0.6`, and we can simultaneously change clocks. -/
theorem thread_size (q : K.g.StepEnv w) :
    K.g.Dom ((probe k i).threadPrice (shift w i) y)
      (save i y * tab w 0.6 (mount k i y 0)) := by
  change K.g.Dom ((album i).s.ℓ ^ (0.9 : ℝ) *
    (depth i y ^ Source.m rates) ^ (0.9 : ℝ) * shift w i (y 3)) _
  have a : Ev (0 < (album i).s.ℓ) := h.valid.ℓ_pos
  unfold save tab ε
  have b : H.Bd (-0.8) (album i).s.ℓ := h.site.ℓ_bounds.2
  dominance only [h.deep, a, b, aux_room, (h.clock q).2]

theorem slowRate_fast (j : Fin 4) : K.g.Dom (slowRate i y j) Reel.speed :=
  h.site.slow_dash.trans h.site.dash_fast j

end Visit

/-! ## Getting slow fields onto the tapes -/

private theorem Show.good_wheel (h : Show k) : GoodSlow K.g wheel.slow :=
  h.wheeled.ok.good Climate.rim

variable {z : ℋ VecF}

/-- On the active part (punctured): estimate a whole slow auxiliary field
in the same comoving coordinates and derivative caps used to treat its tail. -/
theorem box_aux (h : Show k) (v : wheel.Aux w z)
    (m : Ev (x ∈ wheel.slow.active ∩ wheel.slow.punct)) :
    K.g.Sym ⊤ (z ∘ wheel.slow.boxMap x) (wheel.slow.boxPt x)
      (wheel.slow.cap x) (w (x 0)) := by
  obtain ⟨b, q⟩ := v
  have g := h.good_wheel
  have p := m.mono fun a => a.1.1
  have r := g.to_box m (((q x).regular p).cost fun j => by dominance only [g.cost_lo m j])
  have s := r.cost (g.cap_lo m)
  have l : K.g.Dom (w (x 0) * wheel.slow.ρ x ^ nAux) (w (x 0)) := by
    dominance only [g.rho_pos m, g.rho_le p, aux_ge]
  simpa [Function.comp_def] using! (((q x).tail m).mono l).add s

/-- Transfer to tape. In the active case the coordinate change (tape to aligned
to comoving) fits, even at very small depth. -/
theorem Visit.load (h : Visit k i y) (v : wheel.Aux w z) :
    K.g.Sym ⊤ (z ∘ aim k i) y (slowRate i y) (w (aim k i y 0)) := by
  by_cases m : Ev (aim k i y ∈ wheel.slow.active)
  · have a := box_aux h.toShow v (m.and (h.aim_box.mono fun p => p.2))
    have fit : K.g.Fits ⊤ (fun u => uncom wheel.slow.o wheel.slow.b
        (wheel.slow.offset (aim k i y)) (aim k i u)) y (slowRate i y) _ :=
      (h.site.route_active m).1.fits
    simpa [Function.comp_def, Drum.boxMap] using! fit.postSym a
  · have out := Ev.not_iff.mpr m
    obtain ⟨b, q⟩ := v
    exact ((q _).ordinary ((h.aim_box.mono fun p => p.1).and out)).comp
      (h.site.route_warm (mt h.site.active_of m)).1.fits

/-! ## Cargo estimates: assembling fields on tapes -/

abbrev StrandBook := Kit.Lens → Strand
abbrev Parcel := Kit.Lens → VecF

/-- Slow field on each tape with depth saving and arbitrary mask powers.
Use lab time for the envelope weights here and in `Cargo`, `Skein`. -/
def SlowCargo (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (f : ℋ Parcel) :=
  ∀ ⦃i : ℋ Kit.Lens⦄ ⦃y : ℋ (X 4)⦄, Visit k i y → ∀ j : ℕ,
    K.g.Sym ⊤ (f i) y (slowRate i y) (save i y * w (mount k i y 0) * (album i).s.rc y ^ j)

/-- Like `SlowCargo`, but with isotropic derivative speed, allowed to be fast. -/
def Cargo (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (f : ℋ Parcel) :=
  ∀ ⦃i : ℋ Kit.Lens⦄ ⦃y : ℋ (X 4)⦄, Visit k i y → ∀ j : ℕ,
    K.g.Sym ⊤ (f i) y (fun _ => Reel.speed)
      (save i y * w (mount k i y 0) * (album i).s.rc y ^ j)

/-- Circle profiles on each tape (`Frayed`, with bounds for mean and oscillation). -/
def Skein (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (B : ℋ StrandBook) :=
  ∀ ⦃i : ℋ Kit.Lens⦄, Booth k i →
    (probe k i).Frayed (B i) (fun y => save i y * w (mount k i y 0))

section
variable [Cur]

/-- Evaluate at the phase. -/
abbrev oscillate (B : StrandBook) : Parcel :=
  fun i y => B i (y, y 0 / (album i).s.lam)

abbrev retrieve (k : Knob) (i : Kit.Lens) (x : X 4) :=
  (uTubeOn k i).back (x - (album i).offset)

/-- Assemble, including taper. -/
def ship (k : Knob) (f : Parcel) : VecF :=
  album.write (uTubeOn k) (fun i => f i ∘ (uTubeOn k i).back)

end

variable {B : ℋ StrandBook} {f : ℋ Parcel}

theorem SlowCargo.cargo (b : SlowCargo k w f) : Cargo k w f :=
  fun _ _ h j => (b h j).cost h.slowRate_fast

/-- A skein gives cargo after phase evaluation. -/
theorem Skein.cargo (b : Skein k w B) : Cargo k w (oscillate B) := by
  intro i y h j
  have q := (b h.toBooth).dual _ h.admitted j
  exact (h.site.phase_move.change h.site.dash_fast .refl).fits.postSym (q.sym h.valid _)

/-- Within the assembly box. -/
structure PortCall (k : ℋ Knob) (i : ℋ Kit.Lens) (y : ℋ (X 4)) : Prop
    extends Visit k i y where
  dock : Ev (y ∈ (album i).box)

abbrev Zone (k : ℋ Knob) (x : ℋ (X 4)) :=
  Ev (x ∈ album.zone (uTubeOn k))

omit [Ladder] [Coast] in
theorem Show.calls (h : Show k) (m : Zone k x) :
    ∃ (i : ℋ Kit.Lens) (y : ℋ (X 4)), PortCall k i y ∧ Ev (x = mount k i y) := by
  obtain ⟨i, y, t⟩ := (stillReel k).cover_iff.mp m
  exact ⟨i, y, ⟨⟨⟨h, t.ok⟩, t.test_in⟩, t.box⟩, t.place.mono fun e => e.symm⟩

theorem Show.away (h : Show k) (m : ¬ Zone k x) : Ev (ship k f =ᶠ[𝓝 x] 0) := by
  unfold Zone at m
  evt [Ev.not_iff.mpr m, h.sound] with r s
  exact Album.Sound.absent s r _

abbrev wrap [Cur] (f : Parcel) (i : Kit.Lens) (y : X 4) := (album i).tape y • f i y

namespace PortCall
variable (h : PortCall k i y)
include h

theorem here : Ev (ship k f =ᶠ[𝓝 (mount k i y)] wrap f i ∘ retrieve k i) := by
  evt [h.active, h.dock, h.sound] with a b s
  exact Album.Sound.here s a b _

theorem inverses :
    Ev ((uTubeOn k i).back (eye k i y) = y ∧ ∀ᶠ z in 𝓝 (eye k i y),
      mount k i ((uTubeOn k i).back z) = z + (album i).offset) := by
  evt [h.active, h.dock, h.sound] with m a s
  refine ⟨(s.pocket _ m).left _ a, ?_⟩
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually
    ((s.pocket _ m).right _ a)] with z e
  exact congrArg (· + _) e

/-- Transport along `θ` (to lab). Provided the full map back to tape
coordinates fits, we can bound `ship` read via this map; includes taper. -/
theorem transport {θ : ℋ (X 4 → X 4)} {c d : ℋ (X 4)} {s : ℋ ℝ}
    (t : Ev (Tendsto θ (𝓝 x) (𝓝 (mount k i y))))
    (m : Shift (retrieve k i ∘ θ) x y c d)
    (wide : ∀ j, K.g.Dom h.site.R (d j))
    (r : K.g.Sym ⊤ (f i) y d s) :
    K.g.Sym ⊤ (ship k f ∘ θ) x c s := by
  have a : K.g.Sym ⊤ (wrap f i) y d s := by
    simpa using (h.site.tape.cost wide).smul r
  evrw [← m.here] at a
  refine (a.comp m.fits).congr ?_
  evt [t, h.here (f := f)] with t e
  exact e.comp_tendsto t

/-- In lab we may need a factor inverse depth in the speed. -/
theorem fast (b : Cargo k w f) (j : ℕ) :
    K.g.Sym ⊤ (ship k f) (mount k i y) (fun _ => Reel.speed / depth i y)
      (save i y * w (mount k i y 0) * (album i).s.rc y ^ j) :=
  h.transport (θ := id) (x := mount k i y) (by evt []; exact tendsto_id) h.site.read_fast.base
    (fun _ => h.site.speed_R) (b h.toVisit j)

/-- But for low derivatives no such factor, using the depth saving in `Cargo`. -/
theorem unfolded (b : Cargo k w f) (j : ℕ) :
    K.g.Sym kHost (ship k f) (mount k i y) pace
      (depth i y * w (mount k i y 0) * (album i).s.rc y ^ j) := by
  have s := h.fast b j
  refine Gauge.Sym.of_iso_cost (b := H.val ^ 5) (s.lower le_top).uc fun t l _ =>
    (s.bound_iso t le_top).trans ?_
  have u : (t.length : ℝ) + 1 ≤ nAux :=
    le_trans (add_le_add_left (by exact_mod_cast l) _) aux_depth
  unfold Reel.speed save
  dominance only [h.deep, u]

end PortCall

/-- Assembled cargo is a rough field. -/
theorem Cargo.sketch (b : Cargo k w f) (h : Show k) : Sketch k w (ship k f) := by
  intro x _
  by_cases m : Zone k x
  · obtain ⟨i, y, a, e⟩ := h.calls m
    evrw [e]
    apply (a.unfolded b 0).mono
    simpa using! a.deep.2.mul_right (w (mount k i y 0))
  · exact Gauge.Sym.zero.congr (h.away m)

/-! ### Unloading slow cargo as an auxiliary force -/

omit [Epoch] [Ladder] [Coast] in
theorem box_tends (S : Wedge.Slow) (x : X 4) :
    Tendsto (S.boxMap x) (𝓝 (S.boxPt x)) (𝓝 x) := by
  simpa only [ContinuousAt, Drum.boxPt, com_uncom] using!
    (com_reg S.o S.b (S.offset x) (S.boxPt x)).continuousAt

theorem Show.chart_cont (h : Show k) (x : ℋ (X 4)) : Ev (ContinuousAt (chartOn k) x) :=
  ((h.fit_solver x).uc 1 le_top).mono fun p => p.continuousAt

/-- Want a split estimate in aligned coordinates with regular part zero. -/
abbrev Unload (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (f : ℋ Parcel) (x : ℋ (X 4)) :=
  SplitAt K.g wheel.slow (kAux-2 : ℕ) (nAux-1) w (align k (ship k f)) 0 x

theorem Show.empty (h : Show k) (a : ¬ Zone k (chartOn k x)) :
    Unload k w f x := by
  have e : Ev (align k (ship k f) =ᶠ[𝓝 x] 0) := by
    evt [h.away (f := f) a, h.chart_cont x] with b c
    exact b.comp_tendsto c
  have s : K.g.Sym ⊤ (align k (ship k f)) x (fun _ => RSolver) (w (x 0)) :=
    Gauge.Sym.zero.congr e
  refine ⟨fun _ => (s.lower le_top).uc, fun _ => s.uc, fun _ => s, fun _ => .zero,
    e.mono fun v _ => v.eq_of_nhds, fun _ => Gauge.Sym.zero.congr ?_⟩
  evt [e] with u
  rw [sub_zero]
  exact u.comp_tendsto (box_tends _ _)

namespace PortCall
variable (h : PortCall k i y)
include h

theorem chart_tends : Ev (Tendsto (chartOn k) (𝓝 (aim k i y)) (𝓝 (mount k i y))) := by
  evt [h.chart_cont (aim k i y), h.aim_place] with c e
  rw [e]
  exact c

/-- Handling a point on a tape. Smooth: by the fast bound. Ordinary and
active-tail bounds: by `transport`, as in either system (aligned for ordinary,
comoving for active), the map back to tape fits. -/
theorem unpacked (b : SlowCargo k w f) :
    Unload k w f (aim k i y) := by
  let x : ℋ (X 4) := aim k i y
  have bill : K.g.Sym ⊤ (f i) y (slowRate i y) (save i y * w (x 0)) := by
    simpa only [pow_zero, mul_one] using! b h.toVisit 0
  have u : UCAt ⊤ (align k (ship k f)) x := by
    intro n _
    evt [(h.fast b.cargo 0).uc n le_top, (h.fit_solver x).uc n le_top, h.aim_place] with a c e
    rw [e] at a
    exact a.comp _ c
  refine ⟨fun _ n _ => u n le_top, fun _ => u, ?_, fun _ => .zero,
    h.site.fits.not_under.mono (fun a m => (a m).elim), ?_⟩
  · intro m
    have warm : ¬h.site.cold :=
      fun c => (Ev.not_iff.mp (m.mono fun a => a.2)) (h.site.active_of c)
    exact (h.transport h.chart_tends (h.site.route_warm warm).2
      h.site.iso_slow bill).mono (by dominance! only [h.save_le])
  · intro m
    have a : h.site.active := m.mono fun z => z.1
    have pos := h.good_wheel.rho_pos m
    have t : Ev (Tendsto (chartOn k ∘ wheel.slow.boxMap x)
        (𝓝 (wheel.slow.boxPt x)) (𝓝 (mount k i y))) :=
      h.chart_tends.mono fun c => c.comp (box_tends _ _)
    simp only [sub_zero]
    refine (h.transport t (h.site.route_active a).2 h.site.iso_slow bill).mono ?_
    have d : K.g.Dom (depth i y) (wheel.slow.ρ (aim k i y)) := (h.site.shell_pair a).1
    unfold save x
    dominance only [pos, d, h.deep, aux_ge]

end PortCall

/-- Assembled slow cargo is a slow auxiliary force. -/
theorem SlowCargo.discharge (b : SlowCargo k w f) (h : Show k) :
    wheel.AuxForce w (align k (ship k f)) := by
  refine ⟨0, fun x => ?_⟩
  by_cases m : Zone k (chartOn k x)
  · obtain ⟨i, y, a, e⟩ := h.calls m
    have s : Ev (x = aim k i y) := by
      evt [e, h.picture.book.left] with e l
      exact (l x).symm.trans (congrArg (chartInvOn k) e)
    evrw [s]
    exact a.unpacked b
  · exact h.empty m

/-! ## Reading in the shadow of collars -/

/-- Safely untapered. -/
structure LitCall (k : ℋ Knob) (i : ℋ Kit.Lens) (y : ℋ (X 4)) : Prop
    extends PortCall k i y where
  lit : Ev ((album i).Clear y)

/-- Lab points covered this way. -/
def Lit (k : ℋ Knob) (x : ℋ (X 4)) :=
  ∃ (i : ℋ Kit.Lens) (y : ℋ (X 4)), LitCall k i y ∧ Ev (x = mount k i y)

/-- The rest (of our low-resolution wedge, level 95). -/
abbrev Shadow (k : ℋ Knob) : Paper := fun x => Floor k x ∧ ¬ Lit k x

theorem Visit.no_read (h : Visit k i y) : Ev (mount k i y ∉ readPatch) :=
  h.site.not_patch

/-- Shadow is itself a lab; in particular contains the read patch. -/
theorem Show.shadow_lab (h : Show k) : Lab (Shadow k) := by
  refine ⟨h.channel, fun _ m => (h.lab false).tube m.1, fun x m =>
    ⟨(h.lab false).patch_in m, ?_⟩⟩
  rintro ⟨i, y, b, e⟩
  evrw [e] at m
  exact (Ev.not_iff.mp b.no_read) m

/-- On a tape in shadow: can get arbitrarily small using just depth once
and mask powers; also waves themselves negligible (through order 4). -/
theorem PortCall.collar (h : PortCall k i y) (m : Shadow k x) (e : Ev (x = mount k i y)) :
    (∀ t : ℝ, ∃ j : ℕ, K.g.Dom (depth i y * (album i).s.rc y ^ j) (K.val ^ t)) ∧
    ∀ t : ℝ, K.g.Sym 4 (uWavesOn k) x 1 (K.val ^ t) := by
  have a : EuInside k (mount k i y) := by evrw [←e]; exact m.1
  have n : Ev (¬(album i).Clear y) :=
    Ev.not_iff.mpr fun r => m.2 ⟨i, y, ⟨h, r⟩, e⟩
  have muffled := h.site.collar a n
  have p : h.site.Post := ⟨h.still_full, h.support.sound, h.dock⟩
  refine ⟨h.site.fade muffled, fun t => ?_⟩
  evrw [e]
  exact ((p.tiny_wave muffled).low t).onFiber

/-- In shadow, assembled cargo is itself negligible (to low orders). -/
theorem Cargo.pale (b : Cargo k w f) (h : Show k) :
    Ink white (Shadow k) kHost w (ship k f) := by
  refine white_of fun x m t => ?_
  by_cases z : Zone k x
  · obtain ⟨i, y, a, e⟩ := h.calls z
    obtain ⟨j, s⟩ := (a.collar m e).1 t
    evrw [e]
    exact (a.unfolded b j).mono (by dominance! only [s])
  · exact Gauge.Sym.zero.congr (h.away z)

namespace Show

variable (h : Show k)
include h

/-- Host agrees there with the actual metric up to negligible discrepancy. -/
theorem shadow_court : Courts (Shadow k) 4 (gHostOn k) (gUOn k) := by
  have l : (4 : ℕ∞) ≤ kPage := on_page
  have b : Ink white (Shadow k) 4 1 (uWavesOn k) := by
    refine white_of fun x m t => ?_
    by_cases z : Zone k x
    · obtain ⟨_, _, a, e⟩ := h.calls z
      refine (((a.collar m e).2 t).cost ?_).mono (by simp only [Pi.one_apply, mul_one]; exact .refl)
      intro j
      change K.g.Dom (1 : ℋ ℝ) (H.val ^ 5)
      dominance only
    · exact Gauge.Sym.zero.congr (h.waves_off (Ev.not_iff.mpr z))
  refine ⟨(h.host.lower l).restrict (fun _ m => m.1),
    ((h.screen h.roll_u false).lower l).restrict (fun _ m => m.1), ?_⟩
  evrw [show Ev (gHostOn k - gUOn k = -uWavesOn k) by evt []; rw [total_eq]; abel]
  exact b.neg

theorem shadow_C (m : Shadow k x) :
    Ghost 1 (rule.C (gUOn k) x - rule.C (gHostOn k) x) := by
  have b := (h.shadow_court.constraint (n := 2) h.shadow_lab).diff.ghost m
  exact b.neg.congr (.all (neg_sub _ _).symm)

/-- Hence the operator difference on rough fields also negligible. -/
theorem shadow_shock (q : K.g.StepEnv w) (s : Sketch k w z) (m : Shadow k x) :
    Ghost (w (x 0)) (shock k z x) :=
  (h.shadow_court.cF (n := 1) h.shadow_lab q
    (((s.grayish.lower on_host).restrict (fun _ a => a.1)).twin)).diff.ghost m

theorem shadow_over (q : K.g.StepEnv w) (b : Cargo k w f) (m : Shadow k x) :
    Ghost (w (x 0)) (over k (ship k f) x) :=
  (h.shadow_court.lhs.cF (n := 1) h.shadow_lab q ((b.pale h).lower on_host)).ghost m

end Show

/-! ## Lit points: translating to local fields -/

section
omit [Epoch] [Coast] [Ladder]

/-- Germ agreement under translation: first field lab, second centered. -/
def ShiftedAt {E : Type} (q b : X 4) (v u : X 4 → E) :=
  (fun z => v (z + b)) =ᶠ[𝓝 q] u

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q b : X 4} {u v : X 4 → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem ShiftedAt.val (h : ShiftedAt q b v u) : v (q + b) = u q :=
  EventuallyEq.eq_of_nhds h

theorem ShiftedAt.pd (h : ShiftedAt q b v u) (j : Fin 4) :
    ShiftedAt q b (pd j v) (pd j u) := by
  refine EventuallyEq.trans ?_ (pd_congr_ev j h)
  exact Eventually.of_forall fun z => by simp only [StableAttractors.pd, fderiv_comp_add_right]

theorem ShiftedAt.grad (h : ShiftedAt q b v u) : grad4 v (q + b) = grad4 u q :=
  funext (fun j => (h.pd j).val)

theorem ShiftedAt.hes (h : ShiftedAt q b v u) : hes4 v (q + b) = hes4 u q :=
  funext (fun j => funext (fun i => ((h.pd i).pd j).val))

end

/-- Constraint and its wave operator here are local, with shared settings
across the translation (including wave normalization). -/
structure Cabin (q b : X 4) (s : Law) (A : Ambient) : Prop where
  aux : ShiftedAt q b s.base.a A.a
  clock : A.clock q = dtCov
  f : s.base.f = 0
  lam : s.base.lam = 0
  off : ∀ g, s.C g (q+b) = s.base.C g (q+b) ∧
    ∀ v, s.cF g v (q+b) = s.base.cF g v (q+b)

variable {s : Law} {A : Ambient} {q b : X 4} {G G' : TenF} {u v : VecF}

theorem Cabin.con (h : Cabin q b s A) (m : ShiftedAt q b G G') :
    s.C G (q+b) = A.frozen.C G' q := by
  rw [(h.off G).1]
  unfold Frozen.C
  rw [m.val, m.grad, h.aux.val]; rfl

theorem Cabin.step (h : Cabin q b s A) (m : ShiftedAt q b G G')
    (p : ShiftedAt q b v u) : s.cF G v (q+b) = A.Q G' u q := by
  have d : A.normFactor G' q = unpack (invTen (G' q)) 0 0 := by
    simp [Ambient.normFactor, h.clock, dtCov, Mat.bil, Pi.single_apply]
  rw [(h.off G).2]
  unfold Ambient.Q Frozen.cF Frozen.input Frozen.data
  rw [d, m.val, m.grad, m.hes, h.aux.val, h.aux.grad, h.f, h.lam, p.val, p.grad, p.hes]
  rfl

end

section
variable [Cur]
abbrev room (k : Knob) (i : Kit.Lens) := (uTubeOn k i).base
abbrev splash (k : Knob) (i : Kit.Lens) :=
  (uTubeOn k i).wave (album i).s (uFieldsOn k i) 0
abbrev crest (k : Knob) (i : Kit.Lens) := (room k i).G + splash k i
abbrev unpackStrand (k : Knob) (i : Kit.Lens) (S : Strand) :=
  (uTubeOn k i).putC (album i).s S 0
end

namespace LitCall

variable (h : LitCall k i y)
include h

theorem centered :
    Ev (room k i = ((uLoomOn k).center i.t).ambient) :=
  h.film.drawn.base.mono fun p => p 0

/-- At lit points in the wedge: we have this local agreement between the field
operators in lab and their centered versions used for the ribbon calculation. -/
theorem cabin (m : EuInside k (mount k i y)) :
    Ev (Cabin (eye k i y) (album i).offset rule (room k i)) := by
  evt [h.channel.patched, h.centered, h.no_read, h.toShow.tube m] with p e n b
  rw [e]
  refine ⟨EventuallyEq.rfl, ?_, p.f, p.lam, fun _ =>
    ⟨p.C_off n _, fun _ => p.cF_off n _ _⟩⟩
  change mix .inner (eye k i y) = _
  rw [← mix_periodic .inner i.t (eye k i y)]
  exact mix_inner (le_trans b (by norm_num))

/-- And the host in lab corresponds as a germ to the centered `G`. -/
theorem mirror : Ev (ShiftedAt (eye k i y) (album i).offset (gHostOn k) (room k i).G) := by
  evt [h.centered, h.germ h.bay] with e m
  rw [e]
  exact m.comp_tendsto (show Tendsto (fun z => z + (album i).offset) (𝓝 (eye k i y)) _ from
    continuousAt_id.add continuousAt_const)

theorem written_clear {E : Type} [Zero E] [MulActionWithZero ℝ E] :
    Ev (∀ f : Kit.Lens → X 4 → E, ShiftedAt (eye k i y) (album i).offset
      (album.write (uTubeOn k) f) (f i)) := by
  evt [h.active, h.lit, h.sound] with m a s
  intro f
  have t : Tendsto (fun z => z + (album i).offset) (𝓝 (eye k i y)) (𝓝 (mount k i y)) :=
    continuousAt_id.add continuousAt_const
  filter_upwards [t.eventually (Album.Sound.clear s (i := i) m a f)] with z e
  exact e.trans (congrArg _ (add_sub_cancel_right _ _))

/-- Actual metric corresponds to `crest` (`G` plus ribbon wave). -/
theorem surface : Ev (ShiftedAt (eye k i y) (album i).offset (gUOn k) (crest k i)) := by
  evt [h.mirror, h.written_clear (E := Ten ℝ)] with m e
  rw [total_eq]
  exact EventuallyEq.add m (e (splash k))

theorem bare_ship : Ev (ship k f (mount k i y) = f i y) := by
  evt [h.inverses, h.written_clear (E := X 4)] with b e
  exact (e _).val.trans (congrArg _ b.1)

end LitCall

/-! ### Piece and local equations at lit points -/

section
variable [Cur]

/-- Play a book of circle profiles (evaluate and assemble). -/
abbrev play (k : Knob) (B : StrandBook) := ship k (oscillate B)

/-- The `tension`: difference in constraint (when adding ribbon wave)
on each tape, recorded as a circle profile. -/
abbrev castTension (k : Knob) : StrandBook :=
  fun i => (uTubeOn k i).tension (album i).s (uFieldsOn k i)
end

/-- Both parts: aligned slow field `z` and ribbon fields `B` (spec in `Notes`). -/
structure Piece where
  z : ℋ VecF
  B : ℋ StrandBook

/-- Result in lab. -/
abbrev perform (k : ℋ Knob) (v : Piece) : ℋ VecF :=
  display k v.z + play k v.B

/-- Tape input on the other hand: `z` evaluated on the tape plus `B` there,
before tapering and phase evaluation. -/
abbrev prompt (k : ℋ Knob) (v : Piece) : ℋ StrandBook :=
  fun i => (fun u => v.z (aim k i u.1)) + v.B i

variable {v : Piece}

namespace LitCall
variable (h : LitCall k i y)
include h

theorem playback :
    Ev (ShiftedAt (eye k i y) (album i).offset (play k B) (unpackStrand k i (B i))) := by
  evt [h.written_clear (E := X 4)] with e
  refine EventuallyEq.trans (e _) ?_
  exact Eventually.of_forall fun z => by simp [unpackStrand, Tube.putC, oscillate]

/-- The tape input indeed represents the result in the clear region. -/
theorem prompted :
    Ev (ShiftedAt (eye k i y) (album i).offset (perform k v)
      (unpackStrand k i (prompt k v i))) := by
  evt [h.inverses, h.playback (B := v.B)] with r p
  filter_upwards [r.2, p] with u a e
  change display k v.z (u+(album i).offset) + play k v.B (u+(album i).offset) =
    display k v.z (mount k i ((uTubeOn k i).back u)) + unpackStrand k i (v.B i) u
  rw [e, a]

/-- Can represent the constraint difference by `play` on lit points. -/
theorem initial_tension (m : EuInside k (mount k i y)) :
    Ev (rule.C (gUOn k) (mount k i y) =
      rule.C (gHostOn k) (mount k i y) + play k (castTension k) (mount k i y)) := by
  evt [h.cabin m, h.mirror, h.surface, h.bare_ship (f := oscillate (castTension k))]
    with cab host tot here
  unfold play
  rw [here]
  simp only [oscillate, castTension, Tube.tension, sub_self]
  change _ = _ + ((room k i).frozen.C (crest k i) (eye k i y)
    - (room k i).frozen.C (room k i).G (eye k i y))
  rw [← cab.con host, ← cab.con tot]
  change _ = _ + (rule.C (gUOn k) (mount k i y) - rule.C (gHostOn k) (mount k i y))
  abel

/-- And we can use the threaded relation here; after translating
the three operations from centered to lab, it gives a negligible discrepancy. -/
theorem thread_error (m : EuInside k (mount k i y)) (q : K.g.StepEnv w)
    {R : ℋ StrandBook}
    (r : (probe k i).Threaded (uTubeOn k i) (uFieldsOn k i) (shift w i)
      (prompt k v i) (R i) (f i)) :
    Ghost (w (mount k i y 0))
      (over k (play k R) (mount k i y) -
        shock k (perform k v) (mount k i y) - ship k f (mount k i y)) := by
  have d : Ghost (shift w i (y 3))
      ((room k i).Q (room k i).G (unpackStrand k i (R i)) (eye k i y) -
        ((room k i).Q (room k i).G (unpackStrand k i (prompt k v i)) (eye k i y)
        - (room k i).Q (crest k i) (unpackStrand k i (prompt k v i)) (eye k i y)) - f i y) :=
    r.error _ h.admitted 0
  refine (d.mono 0 (by dominance! only [(h.clock q).2])).congr ?_
  evt [h.cabin m, h.mirror, h.surface, h.bare_ship (f := f),
    h.playback (B := R), h.prompted (v := v)] with cab host tot here played input
  rw [here, ← cab.step host played, ← cab.step host input, ← cab.step tot input]
  rfl

end LitCall

/-! ## Preserving periodicity -/

/-- If `p` holds, want periodicity via tape-to-tape repetition. -/
abbrev Repeat {E : Type} (p : Prop) (f : ℋ (Kit.Lens → E)) :=
  p → Ev (∀ i : Kit.Lens, i.Ok → f (i.shift 1) = f i)

variable {p : Prop}

namespace Show
variable (h : Show k)
include h

theorem ship_often (r : Repeat p f) : Often p (ship k f) := by
  intro b
  apply h.write_periodic
  evt [h.recorded.echo, r b] with a e
  intro i m
  rw [(a i m 1).uTube, e i m]

theorem played_often (r : Repeat p B) : Often p (play k B) := by
  apply h.ship_often
  intro b
  evt [h.recorded.echo, r b] with a e
  intro i m
  unfold oscillate
  rw [(a i m 1).span, e i m]

theorem tension_often : Repeat p (castTension k) := by
  intro _
  evt [h.recorded.echo] with a
  intro i m
  unfold castTension
  have s := a i m 1
  rw [s.span, s.uTube, s.uFields]

/-- Echo for input on tape, given periodicity and echo in the piece. -/
theorem prompt_often (zp : Often p v.z) (bp : Repeat p v.B) :
    Repeat p (prompt k v) := by
  intro b
  evt [h.recorded.echo, bp b, h.display_often zp b] with a e d
  intro i m
  funext u
  change display k v.z (mount k (i.shift 1) u.1) + _ =
    display k v.z (mount k i u.1) + _
  have f : mount k (i.shift 1) u.1 = mount k i u.1 + X.cons Δ 0 := by
    unfold mount Album.place
    rw [(a i m 1).uTube, (a i m 1).offset, mark_one, ← add_assoc]
  rw [f, d _, e i m]

end Show

/-! ## Advancing the piece -/

variable {w' : ℋ (ℝ → ℝ)}

omit [Ladder] [Coast] in
theorem Skein.mono (b : Skein k w B) (m : ∀ s : ℋ ℝ, K.g.Dom (w s) (w' s)) :
    Skein k w' B :=
  fun i a => ⟨(b a).per, fun y r j =>
    ((b a).dual _ r j).mono (((m (mount k i y 0)).mul_left _).mul_right _)⟩

/-- Piece estimates and periodicity requirements. -/
structure Notes (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (p : Prop)
    (v : Piece) : Prop where
  slow : wheel.Aux w v.z
  strands : Skein k w v.B
  period : Often p v.z
  echo : Repeat p v.B

theorem Notes.play_period (s : Notes k w p v) (h : Show k) : Often p (perform k v) :=
  (h.display_often s.period).add (h.played_often s.echo)

/-- The piece played in lab is a rough field. -/
theorem Notes.field (s : Notes k w p v) (h : Show k) :
    Sketch k w (perform k v) :=
  (h.display_aux s.slow).add (s.strands.cargo.sketch h)

omit [Ladder] [Coast] in
theorem Notes.prompt_per (s : Notes k w p v) (h : Booth k i) :
    Ev (Cyc.Per (prompt k v i)) := by
  evt [(s.strands h).per] with a
  intro x ψ
  exact congrArg (_ + ·) (a x ψ)

theorem Notes.dual (s : Notes k w p v) (q : K.g.StepEnv w) (h : Visit k i y) :
    (probe k i).DualAt y (prompt k v i) (shift w i (y 3)) := by
  refine DualAt.mono ?_ (h.clock q).1
  refine (DualAt.of_slow h.valid (h.load s.slow)).add ?_
  refine ((s.strands h.toBooth).dual _ h.admitted 0).mono ?_
  simpa using! h.save_le.mul_right (w (mount k i y 0))

/-- Read its output at a gain. -/
theorem of_frayed (q : K.g.StepEnv w)
    (b : ∀ ⦃i : ℋ Kit.Lens⦄, Booth k i →
      (probe k i).Frayed (B i) ((probe k i).threadPrice (shift w i))) :
    Skein k (tab w 0.6) B :=
  fun i a => ⟨(b a).per, fun y m j =>
    ((b a).dual _ m j).mono (((show Visit k i y from ⟨a, m⟩).thread_size q).mul_right _)⟩

/-- Gainful solution `over (play R) ≈ shock (perform v) + ship f`
(relations at weight `w`; smaller `R`, `f`). -/
structure Move (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (p : Prop) (v : Piece)
    (R : ℋ StrandBook) (f : ℋ Parcel) : Prop where
  strands : Skein k (tab w 0.6) R
  force : SlowCargo k (tab w 0.6) f
  error : Blank k w (over k (play k R) - shock k (perform k v) - ship k f)
  echo : Repeat p R
  echo_force : Repeat p f

/-- `Move` by threading. `LitCall.thread_error` on lit; in the shadow
the terms are individually negligible. -/
theorem Move.of_thread (h : Show k) (q : K.g.StepEnv w) (input : Sketch k w (perform k v))
    {R : ℋ StrandBook} (re : Repeat p R) (fe : Repeat p f)
    (t : ∀ ⦃i : ℋ Kit.Lens⦄, Booth k i →
      (probe k i).Threaded (uTubeOn k i) (uFieldsOn k i) (shift w i)
        (prompt k v i) (R i) (f i)) :
    Move k w p v R f := by
  have sr := of_frayed q (fun _ a => (t a).frayed)
  have sf : SlowCargo k (tab w 0.6) f := fun _ _ a j =>
    ((t a.toBooth).slow _ a.admitted j).mono ((a.thread_size q).mul_right _)
  refine ⟨sr, sf, ?_, re, fe⟩
  intro x m _
  by_cases a : Lit k x
  · obtain ⟨i, y, g, e⟩ := a
    evrw [e] at m
    evrw [e]
    exact g.thread_error m q (t g.toBooth)
  · have d : Shadow k x := ⟨m, a⟩
    have e := (h.shadow_over (tab_step q _) sr.cargo d).paid
    exact (e.sub (h.shadow_shock q input d)).sub ((sf.cargo.pale h).ghost d).paid

/-- Apply the threader through the reel and check repetition. -/
theorem Notes.move (s : Notes k w p v) (h : Show k) (q : K.g.StepEnv w)
    (flat : FixedOften p w) : ∃ R f, Move k w p v R f := by
  obtain ⟨φ, spec⟩ := threader K
  let T : ℋ (Kit.Lens → Strand × VecF) := fun i =>
    φ (album i).s RSolver (album i).hi (uTubeOn k i) (uFieldsOn k i)
      (shift w i) (prompt k v i)

  have per : Repeat p T := by
    intro hp
    evt [flat hp, h.recorded.echo, h.prompt_often s.period s.echo hp] with c a b
    intro i m
    have d : shift w (i.shift 1) = shift w i := funext fun _ => c _ _
    dsimp only [T]
    have e := a i m 1
    rw [e.span, e.hi, e.uTube, e.uFields, d, b i m]

  refine ⟨fun i => (T i).1, fun i => (T i).2, Move.of_thread h q (s.field h)
    (fun hp => (per hp).mono fun r i m => congrArg Prod.fst (r i m))
    (fun hp => (per hp).mono fun r i m => congrArg Prod.snd (r i m)) ?_⟩
  intro i a
  exact spec rfl a.valid a.geometry a.inc a.graph (shift_step q i) (s.prompt_per a)
    (fun y m => s.dual q ⟨a, m⟩)

/-- Pay for the slow packet coming from the ribbons by a negative
correction on the host. -/
theorem Show.discharge (h : Show k) (q : K.g.StepEnv w) (b : SlowCargo k w f)
    (echo : Repeat p f) :
    SlowAnswers k w p (-ship k f) := by
  have g := h.host_solve q (Split.neg (b.discharge h))
    (h.align_often (h.ship_often echo)).neg
  change SlowAnswers k w p (-display k (align k (ship k f))) at g
  evrw [h.display_align (u := ship k f)] at g
  exact g

/-- Gainful turn: `over` on the new piece matches `shock` on the old.
Move, then pay for the discharge by a negative correction. Use the level
(`a`) convention of `Gallery`. -/
theorem Notes.turn {a : ℝ} (s : Notes k (tab w a) p v) (h : Show k)
    (q : K.g.StepEnv w) (flat : FixedOften p w) :
    ∃ u, Notes k (tab w (a+0.4)) p u ∧
      Blank k w (over k (perform k u) - shock k (perform k v)) := by
  have t := tab_step q a
  obtain ⟨R, f, b⟩ := s.move h t (flat.tab _)
  obtain ⟨z, ⟨r, e⟩, g⟩ := h.discharge (tab_step t _) b.force b.echo_force

  have n : Notes k (tab w (a+0.4)) p ⟨z, R⟩ :=
    ⟨Split.mono r (fun _ => by unfold tab ε; dominance only),
      b.strands.mono (tab_two _ (by linarith only)), e, b.echo⟩
  refine ⟨_, n, Blank.paid ((g.paid.add b.error).congr ?_)⟩
  intro x m _
  evt [h.over_artist.add q (h.display_aux n.slow).paid (n.strands.cargo.sketch h).paid m] with add
  unfold perform
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, add]
  abel

/-! ## Apply to constraint vanishing -/

theorem tension_skein :
    Skein k (tab 1 0.6) (castTension k) :=
  of_frayed one_step fun _ a => a.graph.frayed a.valid a.geometry a.inc

namespace Show
variable (h : Show k)
include h

/-- Initial piece for representing the constraint: constraint of the host,
plus the assembled constraint difference. -/
abbrev opening (k : ℋ Knob) : Piece :=
  ⟨(uDraftOn k).con, castTension k⟩

theorem start : Notes k (tab 1 (-1)) True (opening k) :=
  let b := h.low.initial h.aux_at
  ⟨Split.mono b.1 (fun _ => by unfold tab ε; simp only [Pi.one_apply]; dominance only),
    tension_skein.mono (tab_lower _ (by norm_num)),
    fun _ => b.2, h.tension_often⟩

/-- Representation valid to negligible error (in shadow, both constraint
difference and its ribbon representative negligible). -/
theorem constraint_start :
    Blank k 1 (rule.C (gUOn k) - perform k (opening k)) := by
  intro x m b
  have e : Ev (display k (uDraftOn k).con x = rule.C (gHostOn k) x) := by
    evt [h.law_bay b, h.round x] with e t
    exact (congrArg (rule.C (uDraftOn k).lab) t).trans e.2.1.symm
  change Ghost 1 (rule.C (gUOn k) x - (display k _ x + play k _ x))
  evrw [e]
  by_cases a : Lit k x
  · obtain ⟨i, y, g, t⟩ := a
    evrw [t] at m
    evrw [t]
    exact Ghost.zero.congr ((g.initial_tension m).mono fun p => sub_eq_zero.mpr p)
  · have d : Shadow k x := ⟨m, a⟩
    exact ((h.shadow_C d).sub ((tension_skein.cargo.pale h).ghost d).paid).congr
      (.all (sub_add_eq_sub_sub _ _ _))

/-- Represent, then turn and switch (`Show.switch`, using Bianchi and
periodic uniqueness on the host). By ascent we can thus get to a negligible
representative; so, constraint vanishing (up to negligible), completing `UncutBook`. -/
theorem complete : UncutBook k := by
  apply h.final_book
  apply blank_medium.ascend id (fun i => i.blank) (perform k)
    (fun a => Notes k (tab 1 a) True) (-1) (fun s => s.field h)
  · exact ⟨_, h.start, h.constraint_start⟩
  · intro _ _ _ s c
    obtain ⟨u, t, e⟩ := s.turn h one_step (fun _ => .all (fun _ _ => rfl))
    exact ⟨u, t, h.switch (s.field h).paid (t.field h).paid
      (s.play_period h trivial) (t.play_period h trivial) c e⟩

/-! ## Rough right solver for constraint wave -/

theorem c_start {f : ℋ VecF} (q : K.g.StepEnv w) (r : Challenge w f) :
    ∃ v, Notes k (tab w (-0.01)) False v ∧ Blank k w (over k (perform k v) - f) := by
  obtain ⟨z, ⟨s, per⟩, e⟩ := h.host_solve (p := False) q (h.align_split r) False.elim
  refine ⟨⟨z, 0⟩, ⟨s, ?_, per, False.elim⟩, ?_⟩
  · exact fun _ _ => ⟨.all (fun _ _ => rfl), fun _ _ _ => DualAt.zero⟩
  · evrw [h.display_align (u := f)] at e
    have zero : Ev (perform k ⟨z, 0⟩ = display k z) := by
      evt []
      have hz : play k 0 = 0 := Album.write_zero
      simp [perform, hz]
    evrw [zero]
    exact e

/-- Solving on host with a piece `v` counts as solving on actual metric
with residual `shock` on that field. -/
theorem restore {f : ℋ VecF} {a : ℝ} (l : -20 ≤ a)
    (s : Notes k (tab w a) False v) (e : Blank k w (over k (perform k v) - f)) :
    RoughAnswers k w (total k) (f - shock k (perform k v)) := by
  refine ⟨_, (s.field h).lower l, e.congr ?_⟩
  intro _ _ _
  evt []
  simp only [Pi.sub_apply, shock]
  abel

/-- Ascent from initial slow solve, with `Notes.turn` for the advance. -/
theorem response_c {f : ℋ VecF} (q : K.g.StepEnv w) (r : Challenge w f) :
    Response k w (total k) f := by
  apply h.respond h.total_artist q r
  apply (h.total_artist.medium q).ascend (shock k) _ (perform k)
    (fun a => Notes k (tab w a) False) (-0.01) (fun s => s.field h)
  · obtain ⟨v, s, e⟩ := h.c_start q r
    exact ⟨v, s, h.restore (by norm_num) s e⟩
  · intro _ _ l s _
    obtain ⟨u, t, e⟩ := s.turn h q False.elim
    exact ⟨u, t, h.restore (by linarith only [l]) t e⟩
  · exact fun i => ((h.over_artist.write q i).sub (h.total_artist.write q i)).blank

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
