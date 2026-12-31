module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Splice
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Warrant
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.CoordinateAndHistoryLemmas
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.Analysis.AsymptoticField.ValuationHistory.Slice

/-!
# Season tickets via provenance of game weather

Extra regularity available in a game:
* The far input is very regular; even local water (Near) has provenance,
  as an emission from just one crew (sign); here and throughout,
  by game we mean a Valid film (including its variations).
  The physical side of the proof also uses Wet for other emissions.
* Season tickets: we can use those drives (and hence rides) **with warrants**
  working across whole arrays — subject to conditions on crew and deletion.
  Independent of packet qualifications; useful even in replays through
  the same exterior.
* Input to the proof here: `Wet.Spray`, regularity of those local emissions
  at other travelers, proved separately.

## Exterior of a ride on film
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open SeparatedParameters
open ValuationHistory
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade
open Analysis.AsymptoticField RegularStages CapsuleExposure
open scoped FastCol

variable [Scale] [Params] [Width]

namespace CascadeTransport
variable [Express] [Fleet] [Wet] {l : Leg}

/-- Delete local water through the aperture, dots too. -/
def deleted (x : Dot (Air l).X) : Dot (Air l).X := (delete l x.val, delete l x.vel)

theorem gate_delete [Gimbal] [GimbalLaw] {x} (h : Gate l x) : Gate l (delete l x) :=
  (GimbalLaw.law l).refill h _ (((deleteNear_tracks _).bound x.2.1).trans
    ((le_max_left _ _).trans (GimbalLaw.law l |>.water h)))

def SignWater (l) (x : (Near (route l)).X) := ∃ w, Wet.lab l .sign w = x

/-- Provenance of game weather: blend for Main and far fields;
sign water for the near field. -/
structure Source (l) (x : Dot (Air l).X) : Prop where
  gate : Gate l x.val
  blend : BlendBoth x
  near : SignWater l x.r.l.val ∧ SignWater l x.r.l.vel
  early : l = .toMain → x.r.l = 0

section

omit [Express] [Fleet]

theorem SignWater.zero : SignWater l 0 := ⟨0, map_zero _⟩

theorem spray_sign (g : Rig l) (c : Dot 𝓡) (x : Dot (Load l .sign).X) :
    let z := dscale c ((Splash.cloud g .sign).run x).l
    SignWater l z.val ∧ SignWater l z.vel := by
  let y := (g.track .sign).run x
  refine ⟨⟨(dscale c y).val, map_smul ..⟩, (dscale c y).vel, ?_⟩
  simp only [dscale, Dot.vel, map_add, map_smul]
  rfl

theorem plume_blend [Wet.Price] {g : Rig l} {k}
    (c : Dot 𝓡) {x} (h : (Splash.cloud g k).Ok x.val) :
    let z := dscale c ((Splash.cloud g k).run x).r.l
    AmbientField.Blend z.val ∧ AmbientField.Blend z.vel := by
  have ok := h.2.2
  exact ⟨(Wet.Price.blend ok).smul _,
    ((Wet.Price.blend_push ok _).smul _).add ((Wet.Price.blend ok).smul _)⟩

end

end CascadeTransport

namespace RegularStages
open CascadeTransport

variable [Activation.Screens]

abbrev Film.outside (f : Film) : (l : Leg) → Dot (Air l).X
  | .arrive => f.air0
  | .toMain => f.airM
  | .sail => f.air1
  | .issue => f.air2

omit [Width] [Activation.Screens] in
lemma scaleVis_at {A} {x y} (h : (scaleVis A).At x y) :
    y = dscale x.l x.r := by
  rw [← h.2]
  exact Prod.ext rfl (add_comm ..)

omit [Params] [Width] [Activation.Screens] in
theorem dscale_zero {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (c : Dot 𝓡) : dscale c (0 : Dot X) = 0 := by
  simp [dscale]

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps] [Express] [Fleet]
  [Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op] {m : Mode} {f : Film}

lemma Valid.gate [ExpressLaw] [FleetLaw] (h : Valid m f) (l) :
    Gate l (f.outside l).val := by
  cases l
  · exact ((dispatch0.ok _).mp h.land.ok).1
  · exact ((dispatchM.ok _).mp h.land2.ok).1
  · exact ((dispatch1.ok _).mp h.pass.ok).1
  · exact ((dispatch2.ok _).mp h.issue.ok).1

variable [Wet] [Gimbal] [GimbalLaw]

/-- Receipt of an operational sign-crew splash (including visibility). -/
def receipt {l} (a : Dot 𝓡) (x : Dot (Load l .sign).X) : Dot (Splash.Toss l).X :=
  dscale a ((Splash.cloud (Gimbal.rig l) .sign).run x)

abbrev Film.w0 (f : Film) := receipt f.vis ⦗f.air0, f.packet.r.r⦘
abbrev Film.w1 (f : Film) := receipt f.vis ⦗f.air1, f.exit.r⦘
abbrev Film.w2 (f : Film) := receipt f.vis ⦗f.air2, f.pass.l.r.r⦘

theorem Valid.receipt0 (h : Valid m f) :
    f.wet0 = ⦗⦗f.w0.l, 0⦘, f.w0.r.l⦘ := by
  rw [← dscale_zero f.vis, scaleVis_at h.wet0]
  simp only [Dot.l_pair, Dot.r_pair]
  rw [← h.splash0.2, GimbalLaw.zero]
  rfl

theorem Valid.receipt1 (h : Valid m f) :
    f.wet1 = ⦗⦗⦗f.w1.l, 0⦘, ⦗0, f.w1.r.l⦘⦘, f.w1.r.l⦘ := by
  rw [← dscale_zero (X := (Near .early).X) f.vis, ← dscale_zero f.vis,
    scaleVis_at h.wet1]
  simp only [Dot.l_pair, Dot.r_pair]
  rw [← h.splash1.2, GimbalLaw.one]
  rfl

theorem Valid.receipt2 (h : Valid m f) :
    f.wet2 = ⦗⦗⦗f.w2.l, 0⦘, f.w2.r.r⦘, f.w2.r.l⦘ := by
  rw [← dscale_zero f.vis, scaleVis_at h.wet2]
  simp only [Dot.l_pair, Dot.r_pair]
  rw [← h.splash2.2, GimbalLaw.two]
  rfl

theorem Valid.source [Wet.Price] [BlendLaw] [ExpressLaw] [FleetLaw]
    (h : Valid m f) (l) : Source l (f.outside l) := by
  have g := h.gate l
  revert g
  cases l
  · rw [Film.outside, Film.air0, ← h.feedback, Film.sendTides, h.receipt0]
    exact fun g => ⟨g, ⟨.zero, .zero, .zero, .zero⟩, spray_sign .., by simp⟩
  · rw [Film.outside, Film.airM, ← h.feedback, Film.sendTides, h.receipt1]
    refine fun g => ⟨g, ⟨.zero, .zero, plume_blend _ ?_⟩, ⟨.zero, .zero⟩, fun _ => rfl⟩
    have w := h.splash1.ok
    rw [GimbalLaw.one] at w
    exact w.1
  · rw [Film.outside, Film.air1, ← h.feedback, Film.sendTides, h.receipt1]
    exact fun g => ⟨g, ⟨.zero, .zero, .zero, .zero⟩, spray_sign .., by simp⟩
  · rw [Film.outside, Film.air2, ← h.feedback, Film.sendTides, h.receipt2]
    exact fun g => ⟨g, ⟨(BlendLaw.main h).1, (BlendLaw.main h).2, .zero, .zero⟩,
      spray_sign .., by simp⟩

end RegularStages
end StableCascade

/-! ## Season ticket -/

namespace StableCascade.CascadeTransport
open Analysis.AsymptoticField RegularStages CapsuleExposure ChronologicalExpansion
open scoped FastCol

variable [Scale] [Params] [Width] [Express] [Fleet] [Gimbal] [Locator]

/-- Each drive mild through its allowed price. -/
def Tame (l) (x : Dot (Air l).X) (k : Crew) : Prop :=
  ∀ (r : rides l k) (j), ∀ {d e}, 0 < d → e < 1 →
    dm d ((drive l (uport r j)).run x) ≤ e →
    Mild l ((drive l (uport r j)).run x) d e

/-- A single warrant works for all replays and passengers. -/
def Rostered (l) (x : Dot (Air l).X) (k : Crew) : Prop :=
  rides l k → ∃ w, ∀ (z : Dot (Batch (embarks l) k).X) j, Journal (dget z j) →
    Haul w (Locator.pick (route l) k j) (dget z j) (dget ((ride l k).run ⦗x, z⦘) j)

structure Season (l) (x : Dot (Air l).X) : Prop where
  gate : Gate l x.val
  gate_deleted : Gate l (deleted x).val
  tame {k} : k ≠ .sign ∨ x.r.l = 0 → Tame l x k
  tame_deleted {k} : k ≠ .sign ∨ x.r.l = 0 → Tame l (deleted x) k
  roster {k} : (k ≠ .sign ∧ k ≠ .mic) ∨ x.r.l = 0 → Rostered l x k
  roster_deleted {k} : k ≠ .sign ∨ x.r.l = 0 → Rostered l (deleted x) k
  roster_arrive {k} : l = .arrive → k ≠ .sign → Rostered l x k

variable [Activation.Screens] [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]

class Seasons : Prop where
  issued {m f} : Valid m f → ∀ l, Season l (f.outside l)

end StableCascade.CascadeTransport

/-!
## Weaving weather for an entire roster

Here we use a per-crew law on local water (`Wet.Spray`), phrased for
a sign emission of arbitrary represented track. For entropy we need
the weather shared over a whole roster, as a function of the roster label.
This is first achieved on booking sites. Its cost is taken through
full time slices and all spatial orders. We assemble it for both
ordinary and deleted exteriors, using Torque for the dry contribution,
and issue blanket warrants for trips.

For mic, low sharing cost needn't hold through the aperture; use deletion.
-/

namespace StableCascade.CascadeTransport
open Analysis.AsymptoticField RegularStages CapsuleExposure PacketTravel Set Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

private theorem face_mix {w y : Dot Motor} {z : Dot (Col ParabolicEvolution.Lane)} {c : Dot 𝓡} {t}
    (e : w.r = y.r) (h : slice w.l t = slice y.l t + dscale c (slice z t)) (u) :
    face w t u = face y t u +
      ((c.val • gust z.val u t, 0), (c.val • gust z.vel u t + c.vel • gust z.val u t, 0)) := by
  have em : w.val.2 = y.val.2 := congrArg Dot.val e
  have en : w.vel.2 = y.vel.2 := congrArg Dot.vel e
  simp only [face, matrix_apply, gust_apply, em, en, Prod.mk_add_mk, add_zero]
  rw [← peek_smul, ← peek_smul, ← peek_smul, ← peek_add, ← peek_add, ← peek_add]
  exact congrArg (fun a : Dot (Col ParabolicEvolution.Sheet) =>
    ((peek a.val u, sym (y.val.2 t)), (peek a.vel u, sym (y.vel.2 t)))) h

variable [p : Params]

/-- When reading a roster contribution from local water.
For mic we don't ask for the common formula through the aperture. -/
def Listening (l : Leg) (k : Crew) (t : Hyper ℝ) : Prop :=
  k = .mic → l ≠ .arrive → t ∉ Ico openAt shutAt

namespace Woven
variable {Y : Type} {Y₀ : RepresentativeSequence Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]
  {D : Set Pane} {F G : Pane → MCad Y}

theorem zero : Woven D (fun _ => (0 : MCad Y)) :=
  ⟨NearlyInternalOn.const 0, by simp; fun_prop, ‖(0 : Y)‖, fun _ _ _ => by
    simpa only [MCad.zero_apply] using JetBound.const (0 : Y)⟩

theorem add (h : Woven D F) (g : Woven D G) : Woven D (fun z => F z + G z) where
  ni := h.ni.add g.ni
  reg t := by
    simp only [MCad.add_apply]
    exact (h.reg t).add (g.reg t)
  fee := by
    obtain ⟨a, ha⟩ := h.fee
    obtain ⟨b, hb⟩ := g.fee
    simp only [MCad.add_apply]
    exact ⟨max a b, fun t z hz => (ha t z hz).add (hb t z hz)⟩

theorem scale (c : MCad 𝓡) (h : Woven D F) :
    ∃ G : Pane → MCad Y, Woven D G ∧ ∀ z t, G z t = c t • F z t := by
  have hs : NearlyInternal (fun z : 𝓡 × Y => z.1 • z.2) := by fun_prop
  let G z := MCad.post (fun a : 𝓡 × Y => a.1 • a.2) (c.prod (F z))
  have e z t : G z t = c t • F z t := by simp [G, MCad.post_apply hs]
  refine ⟨G, ⟨?_, ?_, ?_⟩, e⟩
  · exact (MCad.ni_post hs).after (MCad.ni_prod.after ((NearlyInternalOn.const c).prod h.ni))
  · simp only [e]
    exact fun t => RegularOn.smul (by fun_prop) (h.reg t)
  · obtain ⟨b, hb⟩ := h.fee
    simp only [e]
    exact ⟨‖c‖ * b, fun t z hz => ((JetBound.const _).mono (c.norm_apply_le t)).smul (hb t z hz)⟩

end Woven

/-! The clock / dilation weight on local water also has MCad time dependence. -/

variable [Width]

attribute [local fun_prop] NearlyInternalOn.max
theorem power_hist {l} {x : Dot (Air l).X} (h : Warm l ((steam l).out x.l.val)) :
    ∃ c : MCad (Dot 𝓡), ∀ t, power x t = c t := by
  let g : ((𝓡 × 𝓡) × 𝓡 × 𝓡) → Dot 𝓡 := fun y =>
    let m := max y.1.2 (1 / 2)
    ((1 + y.1.1) / m ^ 2, y.2.1 / m ^ 2 - 2 * (1 + y.1.1) * y.2.2 / m ^ 3)
  have hg : NearlyInternal g := by
    dsimp [g]
    fun_prop (disch := intros; positivity)
  let s := (steam l).run x.l
  let F : MCad ((𝓡 × 𝓡) × 𝓡 × 𝓡) := (s.val.1.prod s.val.2.1.2.1).prod (s.vel.1.prod s.vel.2.1.2.1)
  refine ⟨MCad.segment (Hyper.std l.start) (Hyper.std l.stop) (MCad.post g F), fun t => ?_⟩
  rw [MCad.segment_apply, MCad.post_apply hg]
  change power x t = if t ∈ l.active then _ else _
  unfold power
  split
  · rename_i ht
    have hm' : 1 / 2 ≤ s.val.2.1.2.1 t := h.half_le ht
    simp only [g, F, MCad.prod_apply, max_eq_left hm']
    rfl
  · rfl

/-! ## Rain: regularity of local water for riders -/

variable [MemoryGeometry.Roster] {l : Leg} {k : Crew}

/-- Fine at all times; common formula through the required set of times. -/
structure Rain (r : rides l k) (T : Set (Hyper ℝ)) (x : (Near (route l)).X) : Prop where
  fine (j) : Fine (cget x (uport r j))
  common : ∃ F : Pane → MCad AsymptoticVector3, Woven (domain l k) F ∧ ∀ j t, t ∈ T → ∀ u ∈ deck,
    gust (cget x (uport r j)) u t = F (site r j, u) t

theorem Rain.zero {r : rides l k} {T} : Rain r T 0 where
  fine _ := by rw [cget_zero]; exact Fine.zero
  common := ⟨_, Woven.zero, by simp⟩

theorem Rain.after {r : rides l k} {T x} (h : Rain r T x)
    (hT : ∀ t, t ∉ Ico openAt shutAt → t ∈ T) :
    Rain r univ (deleteNear _ x) := by
  -- Multiply through by a scalar history, zero on the aperture interval.
  let c := MCad.const (1 : 𝓡)
  constructor
  · intro j
    apply Fine.Trace.fine
    convert (h.fine j).trace.scale (c - MCad.segment openAt shutAt c) using 1
    funext t
    rw [deleteNear_trace, MCad.sub_apply, MCad.segment_apply]
    split <;> simp [c]
  · obtain ⟨F, hF, e⟩ := h.common
    obtain ⟨G, hG, g⟩ := hF.scale (c - MCad.segment openAt shutAt c)
    refine ⟨G, hG, fun j t _ u hu => ?_⟩
    rw [g, MCad.sub_apply, MCad.segment_apply, gust_apply, deleteNear_trace]
    split
    · simp
    · rw [← e j t (hT t ‹_›) u hu]
      simp [c]

class Wet.Spray [Wet] : Prop where
  rain {l : Leg} {k : Crew} (late : l ≠ .toMain) (hk : k ≠ .sign) (r : rides l k)
      (w) {T : Set (Hyper ℝ)} (listening : ∀ t ∈ T, Listening l k t) :
    Rain r T (Wet.lab l .sign w)

variable [Wet] [Express] [Fleet] {x : Dot (Air l).X}

/-- What's useful for a receiving crew. We have to allow deletion
(so don't require emission provenance itself), and restrict when
we ask for common formulas (set of times `T`). -/
structure Loomed (r : rides l k) (T : Set (Hyper ℝ)) (x : Dot (Air l).X) : Prop where
  gate : Gate l x.val
  blend : BlendBoth x
  val : Rain r T x.r.l.val
  vel : Rain r T x.r.l.vel

theorem Source.rain [Wet.Spray] (h : Source l x) (r : rides l k)
    (T : Set (Hyper ℝ)) (hk : (k ≠ .sign ∧ ∀ t ∈ T, Listening l k t) ∨ x.r.l = 0) :
    Loomed r T x := by
  suffices Rain r T x.r.l.val ∧ Rain r T x.r.l.vel from
    ⟨h.gate, h.blend, this.1, this.2⟩
  by_cases hn : x.r.l = 0
  · rw [hn]
    exact ⟨.zero, .zero⟩
  have hl : l ≠ .toMain := fun e => hn (h.early e)
  obtain ⟨⟨w, hw⟩, v, hv⟩ := h.near
  obtain ⟨hk, hT⟩ := hk.resolve_right hn
  rw [← hw, ← hv]
  exact ⟨Wet.Spray.rain hl hk r w hT, Wet.Spray.rain hl hk r v hT⟩

variable [Gimbal] [GimbalLaw]

theorem Source.after [Wet.Spray] (h : Source l x) (r : rides l k)
    (hk : k ≠ .sign ∨ x.r.l = 0) : Loomed r univ (deleted x) := by
  have he := h.rain r {t | Listening l k t} (hk.imp_left fun hk => ⟨hk, fun _ ht => ht⟩)
  have ht (t) (ht : t ∉ Ico openAt shutAt) : Listening l k t := fun _ _ => ht
  exact ⟨gate_delete h.gate, he.blend, he.val.after ht, he.vel.after ht⟩

/-! ## With the dry drift -/

variable [PacketTravel.Direct] [Reservation] [TorqueLaw] {r : rides l k}

theorem Loomed.mild {T} (h : Loomed r T x) (j) {d e} (hd : 0 < d) (he : e < 1)
    (hfee : ChronologicalExpansion.dm d ((drive l (uport r j)).run x) ≤ e) :
    ChronologicalExpansion.Mild l ((drive l (uport r j)).run x) d e := by
  have tr := TorqueLaw.torque l
  obtain ⟨c, ec⟩ := power_hist ((GimbalLaw.law l).warm h.gate)
  obtain ⟨hu, hv⟩ := tr.fine h.gate h.blend (uport r j)
  have hw := (h.val.fine j).trace
  have hz := (h.vel.fine j).trace
  have en := (tr.near (x := x) h.gate (uport r j)).2
  refine ⟨hd, he, hfee, tr.roomy h.gate _, Fine.Trace.fine ?_, Fine.Trace.fine ?_⟩
  · convert hu.trace.add (hw.scale c.fst) using 1
    funext t
    rw [MCad.fst_apply, ← ec]
    exact congrArg Dot.val (en t)
  · convert hv.trace.add ((hz.scale c.fst).add (hw.scale c.snd)) using 1
    funext t
    rw [MCad.fst_apply, MCad.snd_apply, ← ec]
    exact congrArg Dot.vel (en t)

theorem Loomed.weave (h : Loomed r univ x) :
    ∃ F : Pane → MCad Face, Woven (domain l k) F ∧ ∀ j t u, u ∈ deck →
      face ((drive l (uport r j)).run x) t u = F (site r j, u) t := by
  have tr := TorqueLaw.torque l
  obtain ⟨c, ec⟩ := power_hist ((GimbalLaw.law l).warm h.gate)
  obtain ⟨F, hf, e⟩ := tr.cheap h.gate h.blend r
  obtain ⟨G, hG, g⟩ := h.val.common
  obtain ⟨H, hH, b⟩ := h.vel.common
  obtain ⟨X, hX, eX⟩ := hG.scale c.fst
  obtain ⟨Y, hY, eY⟩ := hH.scale c.fst
  obtain ⟨Z, hZ, eZ⟩ := hG.scale c.snd
  refine ⟨_, hf.add ((hX.prod .zero).prod ((hY.add hZ).prod .zero)), ?_⟩
  intro j t u hu
  simp only [MCad.add_apply, MCad.prod_apply, eX, eY, eZ, MCad.zero_apply, MCad.fst_apply,
    MCad.snd_apply, ← ec, ← g j t trivial u hu, ← b j t trivial u hu, ← e j t u hu]
  obtain ⟨e1, e2⟩ := tr.near (x := x) h.gate (uport r j)
  exact face_mix e1 (e2 t) u

end StableCascade.CascadeTransport

namespace StableCascade.CascadeTransport
open Analysis.AsymptoticField RegularStages CapsuleExposure PacketTravel ChronologicalExpansion Set
open Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

/-! ## Decoding and passage to regular maps into histories -/

private theorem room {u} (hu : u ∈ ChronologicalExpansion.buffer) : u ∈ deck := by
  rw [mem_closedBall, dist_zero_right]
  exact le_of_lt (lt_trans hu (wickRadius_mono (by norm_num)))

private theorem padded (z) (hz : z ∈ silkDom) : ball z 1 ⊆ silkDom := by
  intro x hx
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hx
  refine ⟨(IsUltrametricDist.dist_triangle_max x.1 z.1 0).trans (max_le hx.1.le hz.1), ?_⟩
  change ‖x.2‖ < _
  rw [← dist_zero_right]
  apply lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max x.2 z.2 0)
  rw [max_lt_iff, dist_zero_right]
  exact ⟨hx.2.trans_le (Real.one_le_exp (mul_nonneg (by norm_num) (p.S_pos _).le)), hz.2⟩

private abbrev small := Real.exp (-p.B 998.6)

variable [sep : Separated p]
include sep

private theorem decode_map {read : AsymptoticVector3 → AsymptoticVector3} {z : Pane}
    (hr : JetBound (closedBall 0 1) read z.1 toll) :
    PositiveOrderJetBound (closedBall 0 small) (fun x : Pane => (read x.1, x.2)) z paneStep := by
  have id₀ := CJetOffset.id_closedBall z zero_le_one
  have h := CJetOffset.prod (hr.of_closedBall.toOffset.comp id₀.fst.toMap) id₀.snd
  have h' := h.narrow_ball (r := Real.exp (-p.B 998.6)) (B := Real.exp (-p.B 998))
    (Real.exp_pos _) (by trop) (by trop)
  simpa [um_box_eq] using h'.toMap

private theorem fabric {l k} {F : ChronologicalExpansion.LoomField} (h : Woven (domain l k) F)
    {read : AsymptoticVector3 → AsymptoticVector3} (hr : Regular read)
    (hm : MapsTo read (closedBall 0 1) (abroad (house (route l) k)))
    (hj : ∀ c ∈ closedBall 0 1, JetBound (closedBall 0 1) read c toll) :
    Silk (fun z => F (read z.1, z.2)) := by
  let g (z : Pane) := (read z.1, z.2)
  have hg : RegularOn g silkDom := by unfold g; fun_prop
  have md : MapsTo g silkDom (domain l k) := fun _ hz => ⟨hm hz.1, room hz.2⟩
  obtain ⟨b, hb⟩ := h.fee
  have fees t z (hz : z ∈ silkDom) : JetBound (closedBall 0 small) (fun x => F (g x) t) z b :=
    (hb t _ (md hz)).comp (decode_map (hj _ hz.1))
  have reg := MCad.regularOn_of_slices padded one_pos (Real.exp_pos _)
    (h.ni.comp hg.ni md) (fun t => (h.reg t).comp hg md) fees
  refine ⟨reg, b, fun z hz => MCad.cjet_of_slices (reg.regAt ?_) (fun t => fees t z hz)⟩
  exact Filter.mem_of_superset (ball_mem_nhds _ one_pos) (padded _ hz)

/-! ## Issuing tickets -/

variable [Width] [MemoryGeometry.Roster] [Wet] [Express] [Fleet] [Gimbal] [GimbalLaw]
  [PacketTravel.Direct] [Reservation] [TorqueLaw] {l : Leg} {k : Crew} {x : Dot (Air l).X}

omit sep in
theorem weight_exists (h : Gate l x.val) :
    ∃ d e, 0 < d ∧ e < 1 ∧ ∀ j, dm d ((drive l j).run x) ≤ e := by
  let e := Real.exp (-0.255 * Expo.visc)
  let K := Budget.fee 929.34 * ‖x.vel‖ + 1
  have he : 0 < e := Real.exp_pos _
  have hd : 0 < e / K := div_pos he (by unfold K Budget.fee; positivity)
  refine ⟨_, e, hd, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num)
    (one_pos.trans_le (Budget.one_le_B _))), fun j => max_le ((TorqueLaw.torque l).bound h j) ?_⟩
  have a := GimbalLaw.law l
  calc
    _ ≤ e / K * K := mul_le_mul_of_nonneg_left
      (((a.drive_reg j).norm_push ((a.drive_ok _ _).mpr h) _).trans
        (le_add_of_nonneg_right zero_le_one)) hd.le
    _ = e := div_mul_cancel₀ _ (by unfold K Budget.fee; positivity)

variable [Adapter] [Locator] [LocatorLaw]

private theorem rostered (h : ∀ r : rides l k, Loomed r univ x) : Rostered l x k := by
  intro r
  obtain ⟨d, e, hd, he, fee⟩ := weight_exists (h r).gate
  obtain ⟨F, hF, hface⟩ := (h r).weave
  obtain ⟨read, hr, hm, hj, hs⟩ := LocatorLaw.books _ _ r
  have silk := fabric hF hr hm hj
  refine ⟨silk.warrant l d e (gain x), fun z j hJ => ?_⟩
  exact Mild.haul_ride r ⦗x, z⦘ (h r).gate j ((h r).mild j hd he (fee _)) silk (Locator.cube ..)
    (fun t u hu => by dsimp only; rw [hs]; exact hface j t u (room hu)) hJ

theorem Source.season [Wet.Spray] (h : Source l x) : Season l x where
  gate := h.gate
  gate_deleted := gate_delete h.gate
  tame hk r := (h.rain r ∅ (hk.imp_left fun hk => ⟨hk, by simp⟩)).mild
  tame_deleted hk r := (h.after r hk).mild
  roster hk := rostered fun r => h.rain r _ (hk.imp_left fun hk =>
    ⟨hk.1, fun _ _ he => (hk.2 he).elim⟩)
  roster_deleted hk := rostered fun r => h.after r hk
  roster_arrive hl hk := rostered fun r => h.rain r _ (.inl ⟨hk, fun _ _ _ ne => (ne hl).elim⟩)

end StableCascade.CascadeTransport

namespace StableCascade.CascadeTransport

theorem seasons [ChronologicalExpansion.Adapter] :
    WStep (GimbalLaw TorqueLaw ExpressLaw FleetLaw
      LocatorLaw Wet.Price Wet.Spray RegularStages.BlendLaw)
      (: Seasons) := by
  filter_upwards [SeparatedParameters.eventually_isSeparated] with p hp
  intros
  exact ⟨fun h l => (h.source l).season⟩

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
