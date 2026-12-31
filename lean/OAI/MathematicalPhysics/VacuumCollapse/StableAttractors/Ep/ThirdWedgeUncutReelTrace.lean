module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Readout
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutCoast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutReelSymbols -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMixed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate

-- internal

/-!
# Trace of a reel and of a plot variation

Edge/carrier resolution of assembled wave addition (ReelSymbols).
At fixed lab coordinates, take any mixed partial in the plot
(mask: each parameter at most once). Produce a ribbon readout
for that partial, then specialize to trace and variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Tactic.Generic

open Ribbon ER Fourth.Opt

@[expose] public section

/-- Exact decomposition into edge part plus localized carrier on each ribbon,
for use with optical profiles. The first variation here is at fixed Eulerian
position. -/
structure Reel.Traces [Epoch] {n : ℕ} (r : Reel n) : Prop where
  trace (i : ℋ Kit.Lens) :
    ∃ a : ℋ (Readout (Ten ℝ)),
      ∀ {y x : ℋ (X 4)}, r.On i y x →
      ∀ {R size : ℋ ℝ}, K.g.Dom r.R R → K.g.Dom (1 : ℋ ℝ) size →
        Readout.At K R a (album i) y (r.waves r.p x) size
  variation (i : ℋ Kit.Lens) (j : Fin n) :
    ∃ a : ℋ (Readout (Ten ℝ)),
      ∀ {y x : ℋ (X 4)}, r.On i y x →
      ∀ {R size : ℋ ℝ}, K.g.Dom r.R R → K.g.Dom (H.val ^ 4 * r.pc i (x 0) j) size →
        Readout.At K R a (album i) y (pd j (fun q => r.waves q x) r.p) size

end

-- begin internal

namespace Reeling
open scoped EvRW

open scoped Accelerate
open Wedge Reel Ep.Studio
open Set Filter Topology Function

variable [Epoch] [Ladder] [Coast] {n : ℕ}

variable {r : Reel n}

/-! ## Ribbon trace

When varying at fixed lab position, the label changes on the tape.
Lift this change to the angle by adding the change in carrier phase.
-/

/-- Change of label at frozen lab coordinates. -/
def arrest (r : Reel n) (i : ℋ Kit.Lens) : ℋ (X n → X 4 → X 4) :=
  fun q y => (r.tube i q).back
    (album.place (r.tubes r.p) i y - (album i).offset)

/-- Phase lift. -/
def replay (r : Reel n) (i : ℋ Kit.Lens) : ℋ (X n → X 4 × ℝ → X 4 × ℝ) :=
  fun q z =>
    let y := arrest r i q z.1
    (y, z.2 + (y - z.1) 0 / (album i).s.lam)

/-- Reconstruction at fixed lab position. -/
def exposeTrace (r : Reel n) (i : ℋ Kit.Lens) : ℋ (X n → Readout (Ten ℝ)) :=
  fun q =>
    ⟨(clip r i q).p true ∘ arrest r i q, (clip r i q).h true ∘ replay r i q⟩

/-- A readout independent of test points. Use empty word for trace itself,
one letter for the first variation. -/
def probeTrace (r : Reel n) (i : ℋ Kit.Lens) (w : List (Fin n)) :
    ℋ (Readout (Ten ℝ)) :=
  ⟨fun y => pds w (fun q => (exposeTrace r i q).p y) r.p,
    fun z => pds w (fun q => (exposeTrace r i q).h z) r.p⟩

omit [Epoch] [Ladder] [Coast] in
theorem Jet.probe {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X n → E → F)} {p c : ℋ (X n)} {x : ℋ E} {a : ℋ (ι → ℝ)} {t : ℋ ℝ}
    (h : Jet p f x c a t) (w : List (Fin n)) (hw : w ∈ Mask.simple) :
    G.Sym ⊤ (fun y => pds w (fun q => f q y) p) x a (t * (w.map c).prod) :=
  (h.slice_left w hw).congr ((h.uc _ le_top).mono fun v => sliceL_eq v w le_rfl)

/-! ### Move the label at frozen lab point -/

namespace Site
open scoped Dominance
variable (s : Site n)

abbrev held : ℋ (X n → X 4 → X 4) := arrest s.r s.i

abbrev slip : ℋ (X n → X 4 → X 4) := fun q y => s.held q y - y

theorem basic_hold :
    Move s.p s.held s.y s.y (s.d⁻¹ • s.pc) s.iso s.iso := by
  refine (s.frozen.open_move.comp s.basic.1.base.lift).congr ?_
  evt [s.boat_pack] with m
  have c : ContinuousAt (fun z => (s.p, z.2)) (s.p, s.y) :=
    continuousAt_const.prodMk continuousAt_snd
  exact (c.eventually m).mono fun _ h => congrArg (s.read _) h.symm

/-- The change of labels is exactly zero at the base parameter
(as germ). Thus the difference costs the fast rate on the plot only. -/
theorem slipping :
    Move s.p s.slip s.y 0 (s.toll s.pc) s.iso fast := by
  have low : Move s.p s.slip s.y 0 (s.d⁻¹ • s.pc) s.iso s.iso :=
    ⟨s.basic_hold.here.mono (fun e => sub_eq_zero.mpr e),
      s.basic_hold.fits.sub .snd_proj⟩
  simp only [toll, div_eq_mul_inv, mul_smul]
  refine low.upgrade ?_ speed_lo .refl ?_
  · have k : Shift (fun _ => (0 : X 4)) s.y 0 s.iso fast :=
      ⟨.all rfl, .const 0⟩
    refine k.congr ?_
    evt [s.read_lab] with m
    have c : ContinuousAt (fun y => (s.p, y)) s.y := continuousAt_const.prodMk continuousAt_id
    exact (c.eventually m).mono fun _ => sub_eq_zero.mpr
  · intro i
    change G.Dom speed (speed * s.R)
    dominance only [s.one_R]

theorem holds {a : ℋ Cap} (l : s.iso ≼ a) (h : a ≼ s.dash) :
    Move s.p s.held s.y s.y (s.toll s.pc) a a := by
  have k := (s.slipping.change .refl l (h.trans s.dash_fast)).fits.add .snd_proj
  refine ⟨s.basic_hold.here, ?_⟩
  simpa [uncurry, slip] using! k

theorem plays (θ : ℋ ℝ) :
    Move s.p (replay s.r s.i) (s.y, θ) (s.y, θ) (s.toll s.pc)
      (Test.ang s.core) (Test.ang s.core) := by
  have l := s.iso_slow.trans (s.slow_edge.trans s.edge_core)
  have y := s.fst_move s.core θ
  have f := (s.holds l s.core_dash).comp y.lift
  have g := (s.slipping.change .refl l .refl).comp y.lift
  have a : Shift s.phase 0 0 fast 1 :=
    ⟨.all (by simp [phase]), (s.phase_fits 0).cost_left s.dash_fast⟩
  have h := a.lift.comp g
  have b : Shift Prod.snd (s.y, θ) θ (Test.ang s.core) 1 :=
    ⟨.all rfl, .snd_proj⟩
  refine ⟨?_, f.fits.prodMk (b.lift.fits.add h.fits)⟩
  evt [s.basic_hold.here] with e
  change (s.held s.p s.y, θ + (s.held s.p s.y - s.y) 0 / _) = _
  simp [e]

/-! ### Reading costs -/

private theorem ti (i : Fin 2) :
    Ev (0 < s.σ.ti s.t i) ∧ G.Dom (s.σ.ti s.t i) 1 :=
  let k := s.valid.ti_size s.inside.2 i
  ⟨k.1, k.2.1⟩

theorem wt_edge {r : ℋ ℝ} (h : G.Dom s.R r) :
    s.edge ≼ Readout.wt r (s.σ.ℓ + ‖xx s.y‖) s.c s.y := by
  intro i
  cases i using tx_cases
  · exact h
  · rename_i i
    simp only [edge, Span.edge, Span.cap, Span.W, Readout.wt, ixt_tx]
    change G.Dom (min s.σ.ℓ⁻¹
      (max s.R (diffB / (diffB * s.σ.ℓ + ‖xx s.y‖)) / s.σ.ti s.t i))
      (r / ((s.σ.ℓ + ‖xx s.y‖) * s.σ.ti s.t i))
    have f : Ev (RI ≤ s.R) := s.hr.cap.mono fun h => h.1
    have p : Ev (0 < s.σ.ℓ) := s.valid.ℓ_pos
    dominance only [h, f, p, s.ti i, s.xx_bd, s.ℓ_bounds.2]
  · exact h

theorem wt_core {r : ℋ ℝ} (h : G.Dom s.R r) :
    Test.ang s.core ≼ Sum.elim (Readout.wt r s.σ.ℓ s.c s.y) (fun _ => r) := by
  refine Cheaper.sum ?_ (fun _ => s.modest.lo.trans h)
  intro i
  cases i using tx_cases
  · exact h
  · rename_i i
    simp only [core, Span.core, Readout.wt, ixt_tx]
    change G.Dom s.σ.ℓ⁻¹ (r / (s.σ.ℓ * s.σ.ti s.t i))
    dominance only [s.one_R, h, s.ti i]
  · exact h

/-! ### Tape collar and trace -/

abbrev record : ℋ (X n → Readout (Ten ℝ)) := exposeTrace s.r s.i

theorem closed :
    Ev (Readout.closed s.c s.y → ∀ᶠ q in 𝓝 s.p,
      (s.record q).p s.y = 0 ∧ ∀ θ, (s.record q).h (s.y, θ) = 0) := by
  evt [s.basic_hold.here, s.basic_hold.fits.uc.continuous, s.r_pos, s.width_pos] with e a hr hw
  intro m
  have t : Tendsto (fun q => s.held q s.y) (𝓝 s.p) (𝓝 s.y) := by
    nth_rw 2 [← e]
    exact (a.comp (f := fun q => (q, s.y)) (continuousAt_id.prodMk continuousAt_const)).tendsto
  filter_upwards [t.eventually (Case.tape_border hr hw m)] with q z
  change _ = 0 at z
  have v : (s.k q).set true (s.held q s.y) = 0 := by
    change s.c.tape (s.held q s.y) • _ = _
    rw [z, zero_smul]
  have w (x) : (s.k q).set true (s.held q s.y) x = 0 := by rw [v]; rfl
  exact ⟨w _, fun _ => w _⟩

abbrev pay : ℋ (X n) := dock • s.r.pc s.i (s.e 0)

private theorem recording {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {f : ℋ (X n → E → Ten ℝ)} {x : ℋ E} {a : ℋ (ι → ℝ)} {t : ℋ ℝ}
    (j : Jet s.p f x (s.toll s.pc) a (s.amp * t)) :
    Jet s.p f x s.pay a t := by
  have c : s.toll s.pc ≼ s.d⁻¹ • s.pay := by
    intro i
    change G.Dom (speed / s.d * s.pc i) (s.d⁻¹ * (dock * s.r.pc s.i (s.e 0) i))
    dominance only [speed_dock, s.pc_cover i]
  refine (j.cost c .refl).trade_plot s.hr.count s.high_d ?_
  unfold amp
  dominance only [large, gain_bd, s.d_bd, s.d_pos]

namespace Post
variable {s} (h : s.Post)
include h

theorem recorded_p :
    Jet s.p (fun q => (s.record q).p) s.y s.pay s.edge 1 := by
  apply s.recording
  have k := s.holds (s.iso_slow.trans s.slow_edge) (s.edge_core.trans s.core_dash)
  refine (((s.p_clip h.full true 0).cost (.more s.toll_lo) .refl).pull k).size ?_
  simpa using s.echo_amp

theorem recorded_h (θ : ℋ ℝ) (j : ℕ) :
    Jet s.p (fun q => (s.record q).h) (s.y, θ) s.pay (Test.ang s.core) (s.rh ^ j) := by
  apply s.recording
  refine (((s.h_clip h.full true j θ).cost (.more s.toll_lo) .refl).pull (s.plays θ)).size ?_
  dominance only [s.rc_size.2]

omit [Ladder] [Coast] in
theorem playback :
    Ev (∀ᶠ q in 𝓝 s.p,
      s.r.waves q s.e = (s.record q).p s.y + (s.record q).h (s.y, s.phase s.y)) := by
  evt [h.waves] with k
  have c : ContinuousAt (fun q => (q, s.e)) s.p := continuousAt_id.prodMk continuousAt_const
  filter_upwards [c.eventually k] with q k
  have e : replay s.r s.i q (s.y, s.phase s.y) =
      (s.held q s.y, s.phase (s.held q s.y)) := by
    change (s.held q s.y, s.y 0 / s.σ.lam + (s.held q s.y 0 - s.y 0) / s.σ.lam) = _
    rw [← add_div, add_sub_cancel]
  change s.r.waves q s.e =
    (s.k q).p true (s.held q s.y) + (s.k q).h true (replay s.r s.i q (s.y, s.phase s.y))
  rw [e]
  exact k

omit [Ladder] [Coast] in
theorem periodic : Ev (∀ q, Cyc.Per (s.record q).h) := by
  evt [(s.graph h.full).per] with k
  intro q y θ
  unfold record exposeTrace
  simp only [comp_apply, replay, Clip.h]
  rw [add_right_comm θ]
  exact congrArg _ (k q _ _)

theorem trace (w : List (Fin n)) (hw : w ∈ Mask.simple)
    {R size : ℋ ℝ} (k : G.Dom s.R R) (z : G.Dom (w.map s.pay).prod size) :
    Readout.At K R (probeTrace s.r s.i w) s.c s.y
      (pds w (fun q => s.r.waves q s.e) s.p) size where
  value := by
    evt [h.playback, h.recorded_p.onBase.uc w.length le_top,
      (h.recorded_h (s.phase s.y) 0).onBase.uc w.length le_top] with e a b
    exact (pds_congr w e).trans (pds_add w a b)
  periodic := by
    evt [h.periodic] with per
    intro θ
    exact pds_congr w (Eventually.of_forall fun q => per q _ θ)
  zero := by
    evt [s.closed] with e
    intro m
    have at_zero {f : X n → Ten ℝ} (c : f =ᶠ[𝓝 s.p] 0) :
        pds w f s.p = 0 := (pds_congr w c).trans (pds_zero w)
    exact ⟨at_zero ((e m).mono fun _ v => v.1),
      fun θ => at_zero ((e m).mono fun _ v => v.2 θ)⟩
  p := ((h.recorded_p.probe w hw).cost (s.wt_edge k)).mono (by simpa using z)
  h θ l := by
    refine (((h.recorded_h θ l).probe w hw).cost (s.wt_core k)).mono ?_
    change G.Dom (s.rh ^ l * _) (size * s.rh ^ l)
    dominance only [z]

end Post
end Site

theorem readout (h : r.Full) (sound : Sound r) (i : ℋ Kit.Lens)
    (w : List (Fin n)) (hw : w ∈ Mask.simple) :
    ∃ a : ℋ (Readout (Ten ℝ)), ∀ {y e : ℋ (X 4)}, r.On i y e →
      ∀ {R size : ℋ ℝ}, G.Dom r.R R → G.Dom (w.map (dock • r.pc i (e 0))).prod size →
        Readout.At K R a (album i) y (pds w (fun q => r.waves q e) r.p) size := by
  refine ⟨probeTrace r i w, ?_⟩
  intro y e m R size k
  have he : Ev ((visit h.toValid m).e = e) := m.place
  evrw [← he]
  exact ((posted h sound m).trace w hw k :)

end Reeling

-- end internal

/-- Exact tape traces of wave and variation. -/
public theorem reel_traces : Usually (∀ {n : ℕ} {r : Reel n},
    r.Full → Ev (album.SoundAt r.tubes r.p) → r.Traces) := /-impl-/ by
  generic e =>
    have := demand% ladder
    have := demand% Reeling.coast
    intro n r h s
    refine ⟨fun i => Reeling.readout h s i [] Mask.simple.nil, fun i j => ?_⟩
    have t := Reeling.readout h s i [j] (by simp [Mask.mem_simple])
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at t
    exact t

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
