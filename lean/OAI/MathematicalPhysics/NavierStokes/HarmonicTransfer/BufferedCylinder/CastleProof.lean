module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Arena
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.TubeBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PulseSuperposition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Tame


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind Set Metric
open scoped FastCol

variable [Scale]

/-!
## The snapshot criterion

An instantaneous volume map, already known ambiently, gives a good
stage provided we control the following in the cylinder:

* sharp sheets,
* phase movement (small),
* twist probe, coupling a phase movement and a spatial movement.

In both the phase and twist tests, we need disc behavior on individual
labels and distance preservation for pairs of labels. No other tests
are needed. We deduce all the probe behavior (including along any
tiny line), as well as column jets and the sharp longitudinal stretch.

Uses:
* The idle stage.
* The hop and shallow loop stages; criteria checked at each point of
  playback, separately from how time is parametrized.
-/

section

variable [Params]

/-- Transverse sheet width as a function of stretch. -/
abbrev slender (g : ℝ) := (Real.sqrt g)⁻¹

/-- Scale of a small phase move. -/
abbrev twitch := dn (-1e-8)

/-- Snapshot criterion: local geometry plus two probes, with `a` the position
map (varying with phase), `g` the stretch. -/
structure Snapshot (T : Tube) (a : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (g : AsymptoticVector3 → ℝ) : Prop where
  box {δ x} : δ ∈ phases → x ∈ T.space → Asymptotic.Wind.Box (a δ) x (slender (g x)) (g x)
  stable {x y} : x ∈ T.space → ‖y - x‖ < 1 → g y = g x
  bound {x} : x ∈ T.space → g x ≤ T.depth x
  phase_disc {δ v x} : δ ∈ phases → ‖v‖ ≤ twitch → x ∈ T.space →
    Disc (fun z => a (δ + z * v) x)
  phase_pair {δ d x y} : δ ∈ phases → ‖d‖ < twitch → x ∈ T.space → y ∈ T.space →
    ‖a (δ + d) x - a (δ + d) y‖ = ‖a δ x - a δ y‖
  twist_disc {δ x} : δ ∈ phases → x ∈ T.space →
    Disc (fun z => a (δ - z) (T.around z x))
  twist_pair {δ z x y} : δ ∈ phases → ‖z‖ < 1 → x ∈ T.space → y ∈ T.space →
    ‖a (δ - z) (T.around z x) - a (δ - z) (T.around z y)‖ = ‖a δ x - a δ y‖

/-- Complements a snapshot with the ambient information used on the stage. -/
structure Picture (T : Tube) (a : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (g : AsymptoticVector3 → ℝ)
    : Prop extends Snapshot T a g where
  ready : T.Ready
  ni : NearlyInternalOn (Function.uncurry a) (phases ×ˢ univ)
  size {δ x} : δ ∈ phases → x ∈ T.space → ‖a δ x‖ ≤ 1
  det {δ x} : δ ∈ phases → x ∈ T.space → (jacobianWithin univ (a δ) x).det = 1
  inj {δ} : δ ∈ phases → Function.Injective (a δ)

variable {T : Tube} {a : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {g : AsymptoticVector3 → ℝ}
variable {δ : 𝓡} {x : AsymptoticVector3}

-- All probes except twist have a small phase shift and a tiny axial shift
-- independent of the spatial variable. Thus their move is a nudge.
private theorem shifts [FarApart] (P : Probe) :
    P = .twist ∨ ∃ r s : 𝓡, ‖r‖ ≤ twitch ∧ ‖s‖ ≤ dn (-300) ∧
      (∀ z δ, P.turn z δ = δ + z * r) ∧
      (∀ z x, (P.move T z x - x) 2 = z * s) := by
  cases P with
  | tiny v hv =>
    right
    exact ⟨v.1, v.2 2, by trop [hv], by trop [hv, norm_le_pi_norm v.2 2],
      by intros; rfl, by simp [Probe.move]⟩
  | phase => exact .inr ⟨_, 0, by trop [], by trop [], fun _ _ => rfl, by simp [Probe.move]⟩
  | rotate | dilate =>
    exact .inr ⟨0, 0, by trop [], by trop [], by simp [Probe.turn], by simp [Probe.move]⟩
  | twist => exact .inl rfl

namespace Picture

variable (p : Picture T a g)
include p

private theorem sheet (hδ : δ ∈ phases) (hx : x ∈ T.space) :
    Sheet (a δ) x (slender (g x)) (g x) where
  near {y} c := by
    rw [← p.stable hx c.1]
    exact p.box hδ (T.space_near hx c.1)

private theorem fast (hx : x ∈ T.space) : 1 ≤ g x :=
  (p.box (δ := 0) (by simp [phases]) hx).fast

private theorem ni_x (hδ : δ ∈ phases) : NearlyInternal (a δ) :=
  p.ni.comp ((NearlyInternalOn.const δ).prod .id) (fun _ _ => ⟨hδ, trivial⟩)

private theorem dirs (hx : x ∈ T.space) : Stage.dirs T x ⊆ sheetTile (g x) := by
  rintro v ⟨h, h'⟩
  rw [sheetTile, mem_ofPred, norm_asymptoticVector3]
  constructor
  · exact max_le h (by trop [h', p.ready.charge_lb hx.1])
  · trop [p.fast hx, p.bound hx, h']

private theorem jet (hδ : δ ∈ phases) (hx : x ∈ T.space) :
    JetBound (Stage.dirs T x) (a δ) x 1 :=
  ((p.box hδ hx).jet ((p.ni_x hδ).mono (subset_univ _)) (p.size hδ hx)).mono_set (p.dirs hx)

private theorem width (hx : x ∈ T.space) (i : Fin 3) :
    max (slender (g x) * ‖(asymptoticUnitVec i : AsymptoticVector3)‖)
      (g x * ‖(asymptoticUnitVec i : AsymptoticVector3) 2‖) =
    if i = 2 then g x else slender (g x) := by
  rw [norm_asymptoticUnitVec]
  simp only [asymptoticUnitVec, Pi.single_apply, eq_comm]
  split <;> trop [p.fast hx]

theorem stretch (hδ : δ ∈ phases) (hx : x ∈ T.space) (w) :
    (Stage.mk (Function.uncurry a) w).stretch (δ, x) = g x := by
  exact ((p.box hδ hx).norm_dirDerivWithin (p.jet hδ hx).reg.diff
    (asymptoticUnitVec 2)).trans (p.width hx 2)

variable [FarApart]

open Dynamics

private theorem nudge (hx : x ∈ T.space) {u : AsymptoticVector3} (hu : ‖u‖ < 1)
    (hz : ‖u 2‖ ≤ dn (-300)) : Nudge (slender (g x)) (g x) u :=
  ⟨hu, by trop [p.fast hx, p.bound hx, p.ready.charge_le hx.1, hz]⟩

private theorem probes (P : Probe) (hδ : δ ∈ phases) (hx : x ∈ T.space) :
    Disc (fun z => a (P.turn z δ) (P.move T z x)) ∧
    ∀ y ∈ T.space, ∀ z, ‖z‖ < 1 →
      ‖a (P.turn z δ) (P.move T z x) - a (P.turn z δ) (P.move T z y)‖ = ‖a δ x - a δ y‖ := by
  rcases shifts (T := T) P with rfl | ⟨r, s, hr, hs, turn, shift⟩
  · exact ⟨p.twist_disc hδ hx, fun _ hy _ hz => p.twist_pair hδ hz hx hy⟩
  have n {z y} hz hy := p.nudge hy (move_near p.ready P (z := z) (x := y) hz hy)
    (by rw [shift]; trop [hz, hs])
  have b {z w} hz hw : ‖a (P.turn z δ) (P.move T w x)‖ ≤ 1 :=
    p.size (turn_mem P hz hδ) (move_mem p.ready P hw hx)
  constructor
  · refine (BDisc.diag (g := fun z w => a (P.turn z δ) (P.move T w x)) (A := 1) ?_ ?_).disc
    · intro w hw
      refine Disc.bdisc ?_ fun z hz => b hz hw
      simp_rw [turn]
      exact p.phase_disc hδ hr (move_mem p.ready P hw hx)
    · intro z hz
      have t := p.box (turn_mem P hz hδ) hx
      refine (t.disc (move_disc p.ready P hx) ?_).bdisc fun _ hw => b hz hw
      exact fun _ hw => by simpa [patch] using (n hw hx).close (p := x) t.slow
  · intro y hy z hz
    have h := turn_mem P hz hδ
    have e := (p.sheet h hy).pair (p.sheet h hx) (p.inj h)
      (n hz hy) (n hz hx) (by rw [shift, shift]) (by simpa using move_iso p.ready P hz hx hy)
    simp only [add_sub_cancel] at e
    rw [e, turn]
    exact p.phase_pair hδ (by trop [hz, hr]) hx hy

private theorem tame : T.Tame (Function.uncurry a) :=
  fun P _ hx => (p.probes P hx.1 hx.2).1

theorem good {w : 𝓡} (hw : ‖w‖ ≤ dn (-1e5)) :
    (Stage.mk (Function.uncurry a) w).Good T where
  stress_le := hw
  reg := tame_reg p.tame (p.ni.mono (fun _ hx => ⟨hx.1, trivial⟩)) fun _ hx => p.size hx.1 hx.2
  det := p.det
  sep {δ x y} hδ hx hy := by
    rw [norm_sub_rev, norm_sub_rev ((Stage.mk (Function.uncurry a) w).Y _)]
    change _ ≤ _ * ‖a δ y - a δ x‖
    trop [p.fast hx, p.bound hx, (p.box hδ hx).sep (p.inj hδ)
      (um_sub (T.norm_le_one hy) (T.norm_le_one hx))]
  tame := p.tame
  stretch_lb {x} hx := (p.stretch hx.1 hx.2 w).symm ▸ p.fast hx.2
  stretch_le {x} hx := (p.stretch hx.1 hx.2 w).trans_le (p.bound hx.2)
  jet hx := p.jet hx.1 hx.2
  column_jet i {x} hx := by
    rw [Stage.width, p.stretch hx.1 hx.2 w]
    have j := (p.sheet hx.1 hx.2).jet_dirDerivWithin ((p.ni_x hx.1).mono (subset_univ _))
      (p.size hx.1 hx.2) (asymptoticUnitVec i)
    rw [p.width hx.2] at j
    exact j.mono_set (p.dirs hx.2)
  pair P {_ _ _ _} hz hδ hx hy := (p.probes P hδ hx).2 _ hy _ hz
  translate {δ x y v w} hδ hx hy hv hw hl := by
    refine (p.sheet hδ hy).pair (p.sheet hδ hx) (p.inj hδ)
      (p.nudge hy (by simpa) (by simp; trop [])) (p.nudge hx (by simpa) (by simp; trop []))
      rfl ?_
    apply um_eq_rel (r := dn (-0.1)) (by trop [])
    rw [sub_sub_sub_comm, add_sub_cancel_left, add_sub_cancel_left, ← map_sub, norm_inj2]
    exact hl.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) 2) (Real.exp_pos _).le)

end Picture

/-! ### The identity embedding -/

omit [Scale] [Params] in
@[simp] lemma slender_one : slender 1 = 1 := by simp [slender]

private theorem Snapshot.id_map [FarApart] (r : T.Ready) :
    Snapshot T (fun _ => id) (fun _ => 1) where
  box _ _ := by
    rw [slender_one]
    exact box_iso (.id ..) (fun _ => rfl) _
  stable _ _ := rfl
  bound hx := r.charge_lb hx.1
  phase_disc _ _ _ := .const _
  phase_pair _ _ _ _ := rfl
  twist_disc _ hx := r.around_disc hx
  twist_pair _ hz hx hy := Dynamics.move_iso r .twist hz hx hy

theorem idle_good [FarApart] (r : T.Ready) : (⟨Prod.snd, 0⟩ : Stage).Good T := by
  have p : Picture T (fun _ => id) (fun _ => 1) := {
    toSnapshot := Snapshot.id_map r
    ready := r
    ni := NearlyInternalOn.id.snd
    det := fun _ _ => Warp.refl.det _
    inj := fun _ => Function.injective_id
    size := fun _ hx => T.norm_le_one hx }
  exact p.good (w := 0) (by trop [])

/-! ### Snapping plays -/

theorem Snapshot.picture
    {P : 𝓡 → Play} {W ε w L : ℝ} {S : Set 𝓡} {t : 𝓡}
    (s : Snapshot T (fun δ => (P δ).f t) g) (r : T.Ready) (ht : t ∈ S)
    (hp : ∀ δ ∈ phases, (P δ).Good W ε w L S)
    (hf : Play.Family P (phases ×ˢ S)) :
    Picture T (fun δ => (P δ).f t) g where
  toSnapshot := s
  ready := r
  size hd hx := ((hp _ hd).at' _ ht).core (T.norm_le_one hx)
  inj hd := ((hp _ hd).at' _ ht).left.injective
  det hd _ := ((hp _ hd).at' _ ht).det _
  ni := hf.f.comp ((NearlyInternalOn.id.fst.prod (.const t)).prod NearlyInternalOn.id.snd)
    (fun _ hx => ⟨⟨hx.1, ht⟩, trivial⟩)

/-- Postcomposition by a unit pulse; phase-independent case (the hop). -/
private theorem Snapshot.pulse
    {P : Play} {W ε w : ℝ} {S : Set 𝓡} {t : 𝓡} {F : AsymptoticVector3 → AsymptoticVector3}
    (s : Snapshot T (fun _ => F) g) (r : T.Ready)
    (b : ∀ x ∈ T.space, ‖F x‖ ≤ 1)
    (hp : P.Good W ε w 1 S) (ht : t ∈ S) :
    Snapshot T (fun _ => P.f t ∘ F) g := by
  have k := hp.at' t ht
  have e := hp.time_pos.le
  have side {x z} hx hz : ‖F (T.around z x)‖ ≤ 1 :=
    b _ (T.space_near hx (r.around_lt hz hx))
  refine {
    box := fun hd hx => (s.box hd hx).post (k.core_box e (b _ hx))
    stable := s.stable
    bound := s.bound
    phase_disc := fun _ _ _ => Disc.const _
    phase_pair := fun _ _ _ _ => rfl
    twist_disc := ?_
    twist_pair := fun hd hz hx hy => (k.core_metric e (side hx hz) (side hy hz)).trans
      ((s.twist_pair hd hz hx hy).trans (k.core_metric e (b _ hx) (b _ hy)).symm) }
  intro δ x hd hx
  have d := (s.twist_disc hd hx).bdisc (fun _ hz => side hx hz)
  exact ((k.on_f (b _ hx)).fixed e (WDisc.of_bdisc d (by rw [r.around_zero hx]))).disc

end

/-!
## The tube of a pilot and a final fold

We build a `Ready` tube from two independent inputs:

* A leaf of any width and suitable radii. Its tilt will be used with a
  small boost.
* A final fold with a stretch profile: already large everywhere, yet still
  relatively low in the middle.

The spatial part of the twist probe follows the boosted leaf by exactly
the step needed for the desired shift in final longitude. Large stretch
gives us room to spare even after paying for boost. And as the ends are
allowed higher stretch, there we ask for much smaller leaf radii.

Then put these estimates to use in a castle. Coordinates on the ready
tube stay on the straight cylinder; they refer throughout to the same
pilot and final fold, even when we are testing a different fold of the
castle.
-/

section

variable [Params] {b : Base} {F : Fold}
variable {x y : AsymptoticVector3} {d z : 𝓡}

section

omit [Params]

private theorem buffer {a : 𝓡} (ha : ‖max a 0‖ < 1) : a < 1 / 4 := by
  exact (le_max_left a 0).trans_lt (col_lt (by norm_num) (by trop [ha]))

theorem axial_subset : axial ⊆ Root.Z := by
  intro x hx
  have h := sub_lt_iff_lt_add.mp (buffer hx)
  exact abs_le.mp (h.le.trans (by norm_num))

theorem axial_box : axial ⊆ Fold.box Root.Z :=
  fun _ hs => Fold.subset_box _ (axial_subset hs)

end

/-! ### Final-fold specification
We separate out just enough of the stretch profile for designing the
tube; see also `TipArc` (hot stretch used to straighten tip data).
-/
/-- Stretch cost profile for the final fold. -/
structure FinalFold (F : Fold) : Prop where
  good : F.Good Root.Z
  high {s} : s ∈ axial → dn 1e-20 ≤ ‖F.g s‖
  top {s} : s ∈ axial → ‖F.g s‖ ≤ dn 1.021
  cool {s} : s ∈ axial → |s| ≤ 0.86 → ‖F.g s‖ ≤ dn 3e-20
  hot {s} : s ∈ axial → 0.896 ≤ |s| → dn 1.02 ≤ ‖F.g s‖

variable {w : Root} {R : ℝ}

theorem Castle.finalFold [FarApart] (c : Castle w R) : FinalFold w.final := by
  have h := c.law
  refine {
    good := c.law.good c.last
    high := fun hs => le_trans (by trop []) (h.g_range _ (axial_subset hs)).1
    top := fun hs => (h.g_range _ (axial_subset hs)).2.trans (by trop [])
    cool := fun hs hl => ?_
    hot := fun hs hl => ?_ }
  · rw [h.g_middle (axial_subset hs) (hl.trans (by norm_num))]
    trop []
  · rw [h.g_fast (axial_subset hs) ((show (0.895 : 𝓡) ≤ 0.896 by norm_num).trans hl)]
    trop []

/-! ### The twist and its first-order direction -/

namespace Base

/-- Horizontal pilot displacement at boosted parameter (to pair with axial
step d, not the boosted step). -/
def side (b : Base) (d : 𝓡) (x : AsymptoticVector3) : AsymptoticVector2 :=
  hor (b.pilot.disp (boost * d) x)

theorem around (b : Base) (x : AsymptoticVector3) (z : 𝓡) :
    (b.tube F).around z x =
      x + mk3 (b.side (F.delta (x 2) z) x) (F.delta (x 2) z) := rfl

private theorem Nice.side_symm (hb : b.Nice) (hd : ‖boost * d‖ < 1) (g : O2) :
    b.side d (g.act x) = g.act2 (b.side d x) := by
  simpa [side, Leaf.fly] using congrArg hor (hb.symm hd g x)

private theorem side_lip (b : Base) (hd : ‖boost * d‖ < 1) :
    ‖b.side d x - b.side d y‖ ≤ ‖boost * d‖ * ‖x - y‖ := by
  rw [side, side, ← map_sub]
  exact (norm_hor_le _).trans (b.pilot.lip _ hd x y)

theorem Nice.side_le (hb : b.Nice) (hd : ‖boost * d‖ < 1) (x : AsymptoticVector3) :
    ‖b.side d x‖ ≤ ‖boost * d‖ * ‖hor x‖ := by
  let y := mk3 0 (x 2)
  have hy : b.side d y = 0 := by
    refine O2.eq_zero_of_invariant _ fun t => ?_
    simp [O2.rotate2, ← hb.side_symm hd, y]
  have e : ‖x - y‖ = ‖hor x‖ := by
    rw [norm_asymptoticVector3]
    simp [y]
  simpa only [hy, sub_zero, e] using b.side_lip (x := x) (y := y) hd

end Base

namespace FinalFold

variable [FarApart] (h : FinalFold F)
include h

private theorem zoom {s : 𝓡} (hs : s ∈ axial) (hz : ‖z‖ < 1) :
    ‖boost * F.delta s z‖ ≤ ‖z‖ := by
  rw [norm_mul, h.good.norm_delta (axial_box hs) hz]
  trop [h.high hs]

theorem zoom_lt {s : 𝓡} (hs : s ∈ axial) (hz : ‖z‖ < 1) :
    ‖boost * F.delta s z‖ < 1 :=
  (h.zoom hs hz).trans_lt hz

private theorem around_le (b : Base) (hs : x 2 ∈ axial) (hz : ‖z‖ < 1) :
    ‖(b.tube F).around z x - x‖ ≤ ‖z‖ := by
  rw [b.around, add_sub_cancel_left, norm_mk3]
  exact max_le ((norm_hor_le _).trans ((b.pilot.small _ (h.zoom_lt hs hz) x).trans (h.zoom hs hz)))
    (by trop [h.zoom hs hz])

private theorem around_lip (b : Base) (hx : x 2 ∈ axial) (hy : y 2 ∈ axial)
    (hz : ‖z‖ < 1) :
    ‖(b.tube F).around z x - x - ((b.tube F).around z y - y)‖ ≤ ‖z‖ * ‖x - y‖ := by
  rcases le_or_gt 1 ‖x - y‖ with far | near
  · exact (um_sub (h.around_le b hx hz) (h.around_le b hy hz)).trans
      (le_mul_of_one_le_right (norm_nonneg _) far)
  have p₂ : ‖x 2 - y 2‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) 2
  have d := h.good.delta_diff (axial_box hy) hz (p₂.trans_lt near)
  rw [b.around, b.around, add_sub_cancel_left, add_sub_cancel_left, ← mk3_sub, norm_mk3]
  refine max_le ?_ (by trop [p₂, d, h.high hy])
  have v := b.side_lip (x := x) (y := y) (h.zoom_lt hx hz)
  have w : ‖b.side (F.delta (x 2) z) y - b.side (F.delta (y 2) z) y‖ ≤
      ‖boost‖ * ‖F.delta (x 2) z - F.delta (y 2) z‖ := by
    rw [Base.side, Base.side, ← map_sub, ← norm_mul, mul_sub]
    exact (norm_hor_le _).trans (b.pilot.lip_time y (h.zoom_lt hx hz) (h.zoom_lt hy hz))
  exact um_trans
    (v.trans (mul_le_mul_of_nonneg_right (h.zoom hx hz) (norm_nonneg _)))
    (w.trans (by trop [p₂, d, h.high hy]))

private theorem around_disc (b : Base) (hs : x 2 ∈ axial) :
    Disc (fun z => (b.tube F).around z x) := by
  have a := h.good.disc_delta (axial_box hs)
  have d := b.pilot.rig_disp x ((Disc.const boost).mul a)
    (fun _ hz => mem_ball_zero_iff.mpr (h.zoom_lt hs hz))
  exact (Disc.const x).add (Disc.mk3 ((Disc.const hor).clm_apply d) a)

private theorem around_reg (b : Base) (hz : ‖z‖ < 1) :
    RegularOn ((b.tube F).around z) (b.tube F).space := by
  have a :=
    h.good.delta_reg.comp (((RegularOn.id : RegularOn id (b.tube F).space).apply 2).prod (.const z))
      (fun _ hx => ⟨axial_box hx.1, hz⟩)
  have d := b.pilot.reg.comp (((RegularOn.const boost).mul a).prod .id)
    (fun _ hx => h.zoom_lt hx.1 hz)
  exact RegularOn.id.add (RegOn.mk3 (d.clm hor) a)

-- For the axial component use the exact property of delta;
-- for the horizontal component a Cauchy bound suffices.
private theorem ray (hb : b.Nice) (hs : x 2 ∈ axial) :
    (b.tube F).ray x 2 = (F.g (x 2))⁻¹ ∧
      ‖hor ((b.tube F).ray x)‖ ≤ ‖boost‖ * ‖F.g (x 2)‖⁻¹ * ‖hor x‖ := by
  let v z := (b.tube F).around z x - x
  have d : BDisc v 1 := ((h.around_disc b hs).sub (.const x)).bdisc
    (fun _ hz => (h.around_le b hs hz).trans hz.le)
  have dv : HasDerivAt v ((b.tube F).ray x) 0 := by
    rw [Tube.ray, ← deriv_sub_const x]
    exact (d.differentiableAt (by simp)).hasDerivAt
  constructor
  · have e := ((ContinuousLinearMap.proj (R := 𝓡) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt
      0 dv).deriv
    simpa [Function.comp_def, v, b.around, h.good.deriv_delta (axial_box hs)] using e.symm
  · rw [← (hor.hasFDerivAt.comp_hasDerivAt 0 dv).deriv]
    refine BDisc.norm_deriv_le (((Disc.const hor).clm_apply d.disc).bdisc ?_) (by simp)
    intro z hz
    simp only [v, b.around, add_sub_cancel_left, hor_mk3]
    refine (hb.side_le (h.zoom_lt hs hz) x).trans ?_
    rw [norm_mul, h.good.norm_delta (axial_box hs) hz]
    trop [hz]

theorem ready (hb : b.Nice) : (b.tube F).Ready where
  large := hb.R_ge
  ell_lb := hb.ell_lb
  ell_le := hb.ell_le
  ell_eq := hb.ell_eq
  charge_lb hs := by
    change 1 ≤ ‖F.g _‖ * _
    trop [h.high hs]
  charge_le hs := by
    change ‖F.g _‖ * _ ≤ _
    trop [h.top hs]
  charge_small {s} hs hl := by
    have sm := lt_of_not_ge fun hy => hl.not_ge (hb.end_small hs hy)
    change ‖F.g _‖ * _ ≤ _
    trop [h.cool hs (sm.le.trans (by norm_num))]
  depth_eq P {x z} hx hz := by
    refine congrArg (· * dn 1e-10) (h.good.g_eq (axial_box hx.1) ?_)
    rw [← Pi.sub_apply]
    rcases shifts (T := b.tube F) P with rfl | ⟨_, _, _, hs, _, e⟩
    · exact (norm_le_pi_norm _ 2).trans_lt ((h.around_le b hx.1 hz).trans_lt hz)
    · rw [e]; trop [hz, hs]
  around_reg := h.around_reg b
  around_disc hx := h.around_disc b hx.1
  around_zero hx := by simpa [sub_eq_zero] using h.around_le b hx.1 (z := 0) (by simp)
  around_lt hz hx := (h.around_le b hx.1 hz).trans_lt hz
  around_sep hz hx hy := h.around_lip b hx.1 hy.1 hz
  around_tri _ _ _ he := by simp [b.around, he]
  around_sym g {_ _} hz hx := by
    apply ext_hor
    · simp [b.around, hb.side_symm (h.zoom_lt hx.1 hz)]
    · simp [b.around]
  ray_fast hx := by
    rw [(h.ray hb hx.1).1]
    change (_ * _)⁻¹ ≤ _
    trop [h.high hx.1]
  tilt_le hx := by
    have r := h.ray hb hx.1
    rw [Tube.tilt, map_smul, r.1]
    trop [r.2, h.high hx.1]

end FinalFold

/-! ### Castles -/
omit [Params] in
theorem Tube.space_sub (T : Tube) (lo : 1 ≤ T.R) (hi : T.R ≤ R) :
    T.space ⊆ Root.cylinder (3 * R) := by
  intro x hx
  have b1 : (1 : 𝓡) ≤ fixed T.R := by simpa using fixed_le.mpr lo
  have r : 3 * fixed T.R ≤ fixed (3 * R) := by
    rw [fixed_mul, fixed_ofNat]
    exact mul_le_mul_of_nonneg_left (fixed_le.mpr hi) (by norm_num)
  have q := sub_lt_iff_lt_add.mp (buffer hx.2)
  have le (i : Fin 2) : |hor x i| ≤ fixed (3 * R) := by
    refine le_trans (le_of_sq_le_sq ?_ (by positivity)) r
    rw [sq_abs, sq]
    exact (component_le_dot_sq _ _).trans (q.le.trans (by
      linear_combination 5 * one_le_pow₀ b1 (n := 2)))
  exact ⟨⟨le 0, le 1⟩, axial_subset hx.1⟩

theorem Occupied.cylinder_mem (h : Occupied w R b) (hx : x ∈ (b.tube w.final).space) :
    x ∈ Root.cylinder (3 * R) :=
  (b.tube w.final).space_sub h.nice.R_ge h.seated hx

theorem Occupied.ready [FarApart] (h : Occupied w R b) : (b.tube w.final).Ready :=
  h.finalFold.ready h.nice

/-- The twist stays in a unit box at *each* fold; this uses monotonicity
of stretch up to final, not any global bound on the intermediate cylinders. -/
theorem Occupied.around_close [FarApart] (s : Occupied w R b) {i} (hi : i ∈ w.nodes)
    (hx : x ∈ (b.tube w.final).space) (hz : ‖z‖ < 1) :
    Close x ((b.tube w.final).around z x) ‖(w.fold i).g (x 2)‖ := by
  refine ⟨s.ready.around_lt hz hx, ?_⟩
  rw [b.around, Pi.add_apply, mk3_two, add_sub_cancel_left,
    s.finalFold.good.norm_delta (axial_box hx.1) hz]
  trop [hz, s.law.g_le hi _ (axial_subset hx.1), s.finalFold.high hx.1]

private theorem Castle.valid_pre [FarApart] (h : Castle w R) {i} (hi : i ≤ w.n) :
    Play.Prefix (dn (-1.1)) (w.ambient i) (w.ambient i).symm := by
  have q := ((h.law.warp hi).mono (M' := (dn (-1.1))⁻¹) (by trop [])).asPrefix
  rwa [inv_inv] at q

theorem Castle.pre [FarApart] (h : Castle w R) :
    Play.Prefix (dn (-1.1)) (castleMap w) (castleMap w).symm :=
  h.valid_pre le_rfl

/-- Useful for extracting playing laws that don't depend on the tube
when an actual pilot hasn't been chosen yet. -/
theorem Base.dummy [FarApart] (R) (hr : 1 ≤ R) : ∃ b : Base, b.Nice ∧ b.R = R := by
  refine ⟨⟨R, fun _ => dn (-30), Leaf.upright⟩, ?_, rfl⟩
  refine ⟨hr, fun _ => ?_, fun _ => ?_, fun _ _ => rfl, fun _ _ => le_rfl, fun {_} _ g x => ?_⟩
  · change _ ≤ dn _
    trop []
  · change dn _ ≤ _
    trop []
  · apply ext_hor <;> simp [Leaf.fly, Leaf.upright]

end

/-!
## From castle to hop

We verify snapshots along the entire root path, then concatenate the
pulses. The last node snapshot rule also works with an extra pulse
(ramp-up). The key geometry is at a root node: if it is nonzero,
use the ring formula. Twist movement gives small longitude and
horizontal changes in ring coordinates, and moreover *relative*
increments small compared with physical pair distance. Hence pair
distances are preserved even across the periodic seam.
-/

theorem box_scale {r : 𝓡} (hr : ‖r‖ = 1) (x) :
    Asymptotic.Wind.Box (fun y => r • y) x 1 1 :=
  box_iso (r • ContinuousLinearMap.id ..) (by simp [norm_smul, hr]) x

variable {p q : AsymptoticVector3}

theorem box_ring (hp : p ∈ rim) : Asymptotic.Wind.Box ring p 1 1 := by
  refine .one (fun _ => ring_iso hp) (fun _ => ring_fill hp) (fun _ d c => ?_)
  exact rigOn_ball_of_cjet (x := p) one_pos (ring_regular.mono (subset_univ _))
    (fun _ _ => ring_jet _) d (fun z hz => mem_ball_iff_norm.mpr (c z hz))

-- On the rim, ring distance is determined by distances to deck translates
-- (infimum capped at 1).
private theorem ring_le {p' q' : AsymptoticVector3} (hp : p ∈ rim) (hq : q ∈ rim)
    (h : ∀ k ∈ cInt, ‖shift k q' - p'‖ = ‖shift k q - p‖) :
    ‖ring q' - ring p'‖ ≤ ‖ring q - ring p‖ := by
  rcases lt_or_ge ‖ring q - ring p‖ 1 with c | d
  · obtain ⟨k, hk, e⟩ := ring_close hp hq c
    rw [← ring_repeats k hk q', ← e, ← h k hk]
    exact ring_lip _ _
  · exact (um_sub (ring_jet _).norm (ring_jet _).norm).trans d

theorem box_fold {F : Fold} {Z} (h : F.Good Z) (hp : p 2 ∈ Z)
    (hb : ‖hor p‖ ≤ 1) : AxBox F p (slender ‖F.g (p 2)‖) ‖F.g (p 2)‖ := by
  have hz := Fold.subset_box _ hp
  rw [show slender ‖F.g (p 2)‖ = ‖F.h (p 2)‖ from by trop [h.match_norm _ hz]]
  exact h.axBox hz hb

variable [Params] [FarApart]
variable {w : Root} {b : Base} {R : ℝ} {i : Hyper ℕ}
local notation "T" => b.tube w.final
variable {x y : AsymptoticVector3} {z : 𝓡}

namespace Occupied
variable (s : Occupied w R b) (hi : i ∈ w.nodes)
include s hi

local notation "F" => w.fold i

section

omit [FarApart]

theorem ax (hx : x ∈ (T).space) :
    AxBox F x (slender ‖(F).g (x 2)‖) ‖(F).g (x 2)‖ :=
  box_fold (s.law.good hi) (axial_subset hx.1) ((T).hor_le_one hx)

private theorem image_rim (hx : x ∈ (T).space) : F x ∈ rim :=
  s.law.rim hi (s.cylinder_mem hx)

theorem place (hx : x ∈ (T).space) :
    w.ambient i x = w.size i • ring (F x) :=
  s.law.placed hi x (s.cylinder_mem hx)

end

omit hi in
theorem around_mem (hx : x ∈ (T).space) (hz : ‖z‖ < 1) :
    (T).around z x ∈ (T).space :=
  Tube.space_near hx (s.ready.around_lt hz hx)

theorem folded_around (hx : x ∈ (T).space) :
    Disc (fun z => F ((T).around z x)) :=
  (s.ax hi hx).disc (s.ready.around_disc hx) (fun _ hz => s.around_close hi hx hz)

omit [FarApart] in
private theorem box (hx : x ∈ (T).space) : Asymptotic.Wind.Box (w.ambient i) x
    (slender ‖(F).g (x 2)‖) ‖(F).g (x 2)‖ :=
  (((s.ax hi hx).post (box_ring (s.image_rim hi hx))).post
    (box_scale (s.law.size_norm hi) _)).congr
      (fun _ c => (s.place hi (Tube.space_near hx c.1)).symm)

/-- Twist probe preserves distances to deck translates, in each node's folded
coordinates (before ring identification). Key input both to the node snapshot
and to checking the probe (including phase) on loop frames. -/
theorem deck_iso (hx : x ∈ (T).space) (hy : y ∈ (T).space) (hz : ‖z‖ < 1) (k) (hk : k ∈ cInt) :
    ‖shift k (F ((T).around z x)) - F ((T).around z y)‖ = ‖shift k (F x) - F y‖ := by
  apply um_eq_rel hz
  rw [sub_sub_sub_comm, shift, shift, add_sub_add_right_eq_sub]
  refine (s.law.pair b.pilot (B := boost) (by trop []) hz hi _ (s.cylinder_mem hx)
    _ (s.cylinder_mem hy)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← ring_repeats k hk (F x)]
  exact ring_lip _ _

theorem snap_node : Snapshot T (fun _ => w.ambient i) (fun x => ‖(F).g (x 2)‖) where
  box _ := s.box hi
  stable {x y} hx c :=
    (s.law.good hi).g_eq (axial_box hx.1)
      ((norm_le_pi_norm (y - x) 2).trans_lt c)
  bound hx := (s.law.g_le hi _ (axial_subset hx.1)).trans
    (le_mul_of_one_le_right (norm_nonneg _) (show 1 ≤ dn 1e-10 from by trop []))
  phase_disc _ _ _ := .const _
  phase_pair _ _ _ _ := rfl
  twist_disc _ hx := (s.box hi hx).disc (s.ready.around_disc hx)
    (fun _ hz => s.around_close hi hx hz)
  twist_pair _ hz hx hy := by
    have sx := s.around_mem hx hz
    have sy := s.around_mem hy hz
    rw [s.place hi sx, s.place hi sy, s.place hi hx, s.place hi hy, ← smul_sub, ← smul_sub,
      norm_smul, norm_smul]
    have e := s.deck_iso hi hx hy hz
    exact congrArg _ ((ring_le (s.image_rim hi hy) (s.image_rim hi hx) e).antisymm
      (ring_le (s.image_rim hi sy) (s.image_rim hi sx) (fun k hk => (e k hk).symm)))

omit hi in
private theorem snap (hle : i ≤ w.n) : ∃ g, Snapshot T (fun _ => w.ambient i) g := by
  rcases i.zero_le_nat.eq_or_lt with rfl | h
  · rw [s.law.start]
    exact ⟨_, Snapshot.id_map s.ready⟩
  · exact ⟨_, s.snap_node ⟨h, hle⟩⟩

end Occupied

/-! ### At an elementary pulse after any node -/

def nodePre (w : Root) (i : Hyper ℕ) (P : Play) :=
  P.pre (w.ambient i) (w.ambient i).symm

variable {P : Play}

/-- Even with a small spatial cost (for later use with loop playback). -/
theorem Castle.shallow_pull (h : Castle w R) (hi : i ≤ w.n) {L : ℝ}
    (hl : dn (-1e-10) ≤ L) (g : P.Good aperture scoreErr scoreTime L univ)
    (t) (x) :
    PullBound ((nodePre w i P).f t) x (dn 1.1) (dn 1.6) := by
  have s := h.law.warp hi
  exact ((g.pull (C := dn 0.01) t (w.ambient i x) (by trop [])
    (by trop [hl])).comp (s.pull x)).mono (by trop []) (by trop []) (by trop [])

-- Insert a unit play after the given root node, keeping its stretch.
private theorem Occupied.at_node (s : Occupied w R b) (hi : i ≤ w.n)
    {f} (snap : Snapshot T (fun _ => w.ambient i) f)
    (g : P.Good aperture scoreErr scoreTime 1 univ) :
    let Q := fun _ : 𝓡 => nodePre w i P
    Arena T Q univ scoreTime ∧
      ∀ t u {x}, x ∈ (T).dom → (shot Q t u).stretch x = f x.2 := by
  intro Q
  have good : (nodePre w i P).Good aperture scoreErr scoreTime warpWidth univ :=
    (g.pre (s.valid_pre hi)).space (Real.exp_pos _) (by trop [])
  have fam := good.family_const phases
  have p t : Picture T (fun δ => (Q δ).f t) f :=
    Snapshot.picture (snap.pulse s.ready
      (fun _ hx => (s.law.warp hi).inner (Tube.norm_le_one hx)) g (mem_univ t))
      s.ready (mem_univ t) (fun _ _ => good) fam
  exact ⟨⟨fun _ => good, fam, fun {t} _ => {
    stage := (p t).good
    pull := fun _ => s.shallow_pull hi (by trop []) g t }⟩,
    fun t u {_} hx => (p t).stretch hx.1 hx.2 u⟩

/-- Castle followed by a unit play: still at the final stretch of the castle. -/
theorem Occupied.fast (s : Occupied w R b)
    (g : P.Good aperture scoreErr scoreTime 1 univ) :
    Arena T (fun _ => castlePre w P) univ scoreTime ∧
      ∀ t u {x}, x ∈ (T).dom →
        (shot (fun _ => castlePre w P) t u).stretch x = ‖w.final.g (x.2 2)‖ :=
  s.at_node le_rfl (s.snap_node s.last) g

/-! ### Timeline and replay -/

/-- Given the elementary pulses for the root nodes, synthesize the initial hop. -/
theorem Castle.make_hop [Play.Laws] (h : Castle w R) {P : Hyper ℕ → Play}
    (family : Play.Family P (Iio w.n ×ˢ univ))
    (pulse : ∀ i < w.n, (P i).Pulse aperture scoreErr scoreTime ((w.step i).f 1)) :
    ∃ Q, Hop w R Q := by
  let g : Timeline.Grid := ⟨w.n, h.law.n_small.poly, h.law.n_pos, 1 / 4, 3 / 4, by norm_num⟩
  let c : Quiet.Bar := ⟨P, fun i => w.ambient i, fun i => (w.ambient i).symm⟩
  have f : c.Fits g.line aperture scoreErr scoreTime scoreTime warpWidth := {
    sound := fun _ hi => (pulse _ hi).sound
    works := by
      intro i hi
      apply Quiet.Sound.Works.unit (Real.exp_pos _) (g.line.step _ hi)
      rw [← Timeline.dur, g.duration hi, Timeline.Grid.dur, norm_div]
      change ‖(3 / 4 - 1 / 4 : 𝓡)‖ / ‖w.n.colNat‖ = 1
      rw [h.law.n_small.norm_colNat h.law.n_pos]
      norm_num
    start := by simp [c, h.law.start]
    space_pos := Real.exp_pos _
    price := fun _ hi => ⟨_, by trop [], h.valid_pre hi⟩
    edge := by
      intro i hi
      rw [show (c.pulse i).f 1 = (w.step i).f 1 from ((pulse i hi).after (by norm_num)).f]
      exact (funext (h.law.recur hi)).symm
    grouped := Quiet.Bar.grouped family h.law.ni h.law.ni_symm
  }
  refine ⟨c.mix g.line, {
    before := fun ht => f.before (subset_thicken f.pos (by rw [g.start]; exact ht))
    after := fun ht => f.after (subset_thicken f.pos (by rw [g.stop]; exact ht))
    arena := fun s => ⟨fun _ => f.good, f.good.family_const phases, fun {t} _ => ?_⟩
  }⟩
  let i := g.line.idx t
  have hi : i < w.n := g.line.idx_lt t
  obtain ⟨_, snap⟩ := s.snap hi.le
  have scene := (s.at_node hi.le snap
    ((f.sound hi).retime_good (f.works hi))).1.scene (mem_univ t)
  exact ⟨scene.pull, scene.stage⟩

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
