module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Plant
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.PigmentAction
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Chase
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.DepthAndReplayHelpers
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Alignment
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm
import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Color for a long comparison

A painted theater gives a color witnessing enhanced regularity of
placement and distances, for material label motion compatible with
a leaf per room. We slot the letters from memory into the expression
test for the played schedule; see also `Ink`, `Chase`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite PlanarIsometry
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.MovingDomain

open Set Analysis.AsymptoticField LaunchDepth Asymptotic.Wind
open scoped FastCol

variable [Scale]

public section

/-- Material placements along a comparison on a track. The parent placement
is given in terms of labels `pt` in the strip. Axial shifts in the sky are
transported, on the labels of interest, to leaves through these parent points.
-/
structure RunsOn {X : Type} [AddCommGroup X] [Module 𝓡 X]
    (c : LaunchDepth.Track) (v : ℕ) (κ : 𝓡)
    (S : Sky X) (F : 𝓡 × X → AsymptoticVector3) (i : X → Bool)
      (pt : X → AsymptoticVector3) : Prop where
  stable : S.Stable
  strip {x} : x ∈ S.dom → pt x ∈ strip (3 / 4)
  fly {x y} : x ∈ S.dom → y ∈ S.dom →
    ∃ L : Bool → Leaf, (∀ b, (L b).Periodic) ∧
      ∀ u ∈ ({x, y} : Set X), ∀ d : 𝓡, ‖d‖ < S.color.width →
        i (u + d • S.axis) = i u ∧
        (L (i u)).fly (κ * d) (pt u) = pt (u + d • S.axis)
  pair {t x} : t ∈ Icc (c.start v) (c.gate (v + 1)) → x ∈ S.dom →
    F (t, x) = (c.pairPlay v).f t (c.base (v + 1) • room (i x) (pt x))

/-- Color certifying all such runs. -/
structure Color.Plays (C : Color) (c : LaunchDepth.Track) (v : ℕ) (κ : 𝓡) : Prop where
  launch : C.launch = c.start v
  gate : C.gate = c.gate (v + 1)
  awake {X : Type} [AddCommGroup X] [Module 𝓡 X] {S : Sky X} :
    S.color = C → ∀ {F i pt}, RunsOn c v κ S F i pt → Awake S F

end

namespace Ink

/-!
## Two tickets

Make legal letters from memory. Take two positions in the strip
and move each by a leaf, common within each room, same speed. Make
letters for their positions, and for their softened inverse distance.
-/

/-- Two labels in the strip, with a choice of leaf per room. -/
structure Tickets where
  i : Bool → Bool
  p : Bool → AsymptoticVector3
  leaf : Bool → Leaf
  safe (b) : p b ∈ strip (3 / 4)
  periodic (i) : (leaf i).Periodic

def Tickets.move (P : Tickets) (b : Bool) (t : 𝓡) : AsymptoticVector3 :=
  (P.leaf (P.i b)).fly t (P.p b)

def Tickets.Stays (P : Tickets) (s : 𝓡) : Prop :=
  ∀ b z, ‖z‖ < 1 → P.move b (s * z) ∈ strip (3 / 4)

/-- Pair of analytic discs at constant sharp distance. -/
structure Parallel (f : Bool → 𝓡 → AsymptoticVector3) : Prop where
  disc (b) : Disc (f b)
  dist (t) : ‖t‖ < 1 → ‖f false t - f true t‖ = ‖f false 0 - f true 0‖

namespace Parallel
variable {f : Bool → 𝓡 → AsymptoticVector3}

theorem soft (h : Parallel f) {δ} (hd : δ ≠ 0) :
    Disc (fun z => MovingDomain.Plummer.rad δ (f false z - f true z)) :=
  (LaunchDepth.rad_disc ((norm_pos_iff.mpr hd).trans_le (le_max_right ..))
    ((h.disc _).sub (h.disc _)) (fun z hz => congrArg (max · _) (h.dist z hz))).disc

theorem congr (h : Parallel f) {g} (e : ∀ b z, ‖z‖ < 1 → g b z = f b z) :
    Parallel g where
  disc b := (h.disc b).congr fun z hz => (e b z hz).symm
  dist z hz := by
    have z0 : ‖(0 : 𝓡)‖ < 1 := by simp
    rw [e _ z hz, e _ z hz, e _ 0 z0, e _ 0 z0, h.dist z hz]

theorem smul (h : Parallel f) (c : 𝓡) : Parallel (fun b z => c • f b z) where
  disc b := (Disc.const c).smul (h.disc b)
  dist z hz := by simp only [← smul_sub, norm_smul, h.dist z hz]

theorem rotate (h : Parallel f) (a : 𝓡) :
    Parallel (fun b z => O2.rotate (a + z) (f b z)) where
  disc b := Disc.rotate ((Disc.const a).add .id) (h.disc b)
    (fun z hz => by simpa using hz.le)
  dist z hz := by simp only [← map_sub, O2.rotate, O2.norm_act, h.dist z hz]

end Parallel

theorem slow_mul {s z : 𝓡} (hs : ‖s‖ ≤ 1) (hz : ‖z‖ < 1) : ‖s * z‖ < 1 :=
  (norm_mul_le ..).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt hz)

theorem Parallel.slow {f} (h : Parallel f) {s : 𝓡} (hs : ‖s‖ ≤ 1) :
    Parallel (fun b z => f b (s * z)) where
  disc b := (h.disc b).compose_open ((Disc.const _).mul .id) (fun _ => slow_mul hs)
  dist z hz := by rw [mul_zero]; exact h.dist _ (slow_mul hs hz)

def Tickets.drift (P : Tickets) (b) (t) :=
  Memory.Chase.drift (P.leaf (P.i b)) t (P.p b)

theorem Tickets.chase (P : Tickets) {M : LaunchDepth.Memory} {v} (h : M.Shot v) :
    Parallel (fun b z => M.portrait v (P.i b) (P.drift b z)) where
  disc b := (Memory.Shot.chase h _ _ _).1
  dist z hz := by
    simp only [drift, Memory.Chase.zero]
    exact Memory.Shot.chase_pair h (P.safe _) (P.safe _) _ _ P.periodic hz

/-- Geometric and memory parameters of the comparison. -/
structure Hall where
  c : LaunchDepth.Track
  W : ℝ
  ε : ℝ
  setup : c.Setup W ε
  laws : c.Laws W ε
  v : ℕ
  hv : v < c.m
  profile : LaunchDepth.Profile
  sh : LaunchDepth.Shade 𝓡
  notch : LaunchDepth.Notch sh c.L.d.w.scheme.n
  good : (c.D.memory profile).Good
  sparse : (c.D.memory profile).Sparse sh
  pair : (c.D.memory profile).PairSparse sh

namespace Hall
section
variable (H : Hall)

abbrev M := H.c.D.memory H.profile
abbrev r := H.c.base (H.v + 1)
abbrev cap := H.c.L.d.cap

def octave (speed : 𝓡) : Octave where
  d := H.c.L.d
  s := H.c.D.s
  sh := H.sh
  speed := speed
  valid := H.setup.frame.loom.drum
  m := H.setup.frame.m
  cap := H.setup.frame.fits_dcap
  notch := H.notch

def size (k) := H.r * H.M.s.size k

/-- Position, in lab coordinates at visit `v`. -/
def lab (v : LaunchDepth.Visit) (i : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  H.size v.depth • O2.rotate (Visit.facing v H.M.s) (H.M.portrait v i p)

/-- Maximum softening parameter we use. -/
def blur := ‖H.M.s.wid H.cap‖ / 4

theorem fit {k} (hk : k ≤ H.cap) : H.M.s.fits k :=
  H.setup.frame.fits_dcap.mono hk

theorem blur_pos : 0 < H.blur :=
  div_pos (norm_pos_iff.mpr (H.M.s.wid_pos (H.fit le_rfl)).ne') (by norm_num)

theorem size_pos {k} (hk : k ≤ H.cap) : 0 < H.size k :=
  mul_pos (H.laws.base_pos _) (H.M.s.size_pos (H.fit hk))

theorem norm_size {k} (hk : k ≤ H.cap) : ‖H.size k‖ = 1 := by
  rw [size, norm_mul, show ‖H.r‖ = 1 from H.laws.base_norm _, one_mul, H.M.s.norm_size (H.fit hk)]

abbrev sees := Visit.Valid H.cap

variable {v w : LaunchDepth.Visit}

theorem shot (hv : H.sees v) : H.M.Shot v :=
  ⟨H.fit hv.depth.le, hv.angle, H.good, H.setup.frame.single⟩

theorem bound (hv : H.sees v) (i p) : ‖H.lab v i p‖ ≤ 1 := by
  rw [lab, norm_smul, H.norm_size hv.depth.le, one_mul, O2.norm_act]
  exact (H.shot hv).bound ..

def twist (hv : H.sees v) (l r : Hyper ℕ) (hr : r ≤ H.cap) : H.M.Twist H.sh :=
  ⟨v, H.shot hv, l, r, H.fit hr, H.sparse⟩

theorem congr (hv : H.sees v) (hw : H.sees w) (e : v.Same Mask.clear w) (i p) :
    H.lab v i p = H.lab w i p := by
  have z := Visit.Same.facing e (H.shot hv).fit hv.angle hw.angle
  rw [lab, lab, e.depth, (H.shot hv).congr e,
    ← sub_add_cancel (Visit.facing v H.M.s) (Visit.facing w H.M.s)]
  rw [O2.rotate, O2.proper_add, O2.mul_act, O2.act_proper_int z]

theorem ni {I : Type} {I₀} [Model I I₀] {v : I → LaunchDepth.Visit} {S}
    (f : Visit.Family v S) (h : ∀ x ∈ S, H.sees (v x)) (i p) :
    NearlyInternalOn (fun x => H.lab (v x) i p) S :=
  have fit x hx := (H.shot (h x hx)).fit
  ((NearlyInternalOn.const _).mul (H.M.s.ni_size.comp f.depth fit)).smul
    (NearlyInternalOn.actO2 (NearlyInternalOn.proper (Visit.Family.facing f fit))
      (Memory.portrait_ni H.good f fit _ _))

theorem fit_lab (hv : H.sees v) (l r) (hr : r ≤ H.cap) (i p k) :
    H.sh.fit (fun z => H.lab (v.turn (H.M.s.ripple l r z)) i p k) 0 :=
  H.sh.const_mul (H.size v.depth)
    ((Memory.Sparse.facing H.sparse (H.shot hv).fit hv.angle l (H.fit hr)).rotate
      ((H.twist hv l r hr).fit_pic i p) k)

theorem fit_pair (hv : H.sees v) (l r) (hr : r ≤ H.cap)
    {δ} (hd : δ ≠ 0) (hδ : ‖δ‖ < H.blur)
    {p q} (hp : p ∈ strip (3 / 4)) (hq : q ∈ strip (3 / 4)) (i j) :
    H.sh.fit (fun z =>
      let lab := H.lab (v.turn (H.M.s.ripple l r z))
      MovingDomain.Plummer.rad δ (lab i p - lab j q)) 0 := by
  have pos := H.size_pos hv.depth.le
  simp only [lab, Visit.turn_depth, ← smul_sub, Memory.rad_smul pos,
    ← map_sub, Memory.rad_rotate]
  refine H.sh.const_mul _ (Memory.Twist.fit_rad (H.twist hv l r hr) H.pair
    (div_ne_zero hd pos.ne') ?_ hp hq i j)
  rw [norm_div, H.norm_size hv.depth.le, div_one]
  exact hδ.le.trans (div_le_div_of_nonneg_right
    (H.M.s.norm_wid_anti hv.depth.le) (by positivity))

/-- A pair after counterrotation, across the full disc. -/
theorem counter (hv : H.sees v) (P : Tickets) :
    Parallel (fun b t => H.lab (v.turn (H.M.s.ripple 0 H.cap (-t)))
      (P.i b) (P.move b t)) := by
  have cap := H.fit (le_refl _)
  refine (((P.chase (H.shot hv)).rotate (Visit.facing v H.M.s)).smul (H.size v.depth)).congr
    fun b t _ => ?_
  have eq : (v.turn (H.M.s.ripple 0 H.cap (-t))).Same Mask.clear (v.atZ H.M.s (-t)) := by
    refine ⟨rfl, rfl, fun k hk _ => ?_⟩
    change k ≤ v.depth at hk
    rw [Visit.atZ, Visit.turn_angle,
      Visit.turn_angle, Single.ripple,
      ite_eq_left ⟨zero_le, hk.trans_lt hv.depth⟩, min_eq_left hk,
      show k - 0 = k by transfer n; simp, sub_self]
    exact cInt.zero_mem
  have s := H.shot (hv.turn (H.M.s.ni_ripple 0 cap (-t)))
  rw [lab, Visit.turn_depth, Visit.facing_full (H.shot hv).fit hv.angle cap hv.depth,
    sub_neg_eq_add, s.congr eq, Tickets.move, Memory.counter H.M]
  rfl

variable {s : 𝓡}

/-- Letter for a position. -/
theorem hums (P : Tickets) (hs : ‖s‖ ≤ 1) (b k) :
    (H.octave s).Hums (fun z v => H.lab v (P.i b) (P.move b (s * z)) k) 1 where
  bound _ hv := (norm_le_pi_norm _ _).trans (H.bound hv _ _)
  congr _ hv hw e := congrFun (H.congr hv hw e _ _) _
  family _ f h := (H.ni f h _ _).apply k
  sparse _ hv l r hr := H.fit_lab hv l r hr _ _ _
  disc hv := (((H.counter hv P).slow hs).disc b).apply k

/-- Letter for the pair kernel. -/
theorem hums_pair (P : Tickets) (hs : ‖s‖ ≤ 1) (stay : P.Stays s)
    {δ} (hd : δ ≠ 0) (hδ : ‖δ‖ < H.blur) :
    (H.octave s).Hums (fun z v => MovingDomain.Plummer.rad δ
        (H.lab v (P.i false) (P.move false (s * z)) -
         H.lab v (P.i true) (P.move true (s * z)))) (‖δ‖⁻¹) where
  bound _ _ := (MovingDomain.Plummer.norm_rad ..).trans_le
    (inv_anti₀ (norm_pos_iff.mpr hd) (le_max_right ..))
  congr _ hv hw e := by rw [H.congr hv hw e, H.congr hv hw e]
  family _ f h :=
    (MovingDomain.Plummer.regularOn_rad δ).ni.comp ((H.ni f h _ _).sub (H.ni f h _ _))
      (fun _ _ => Or.inr hd)
  sparse hz hv l r hr :=
    H.fit_pair hv l r hr hd hδ (stay _ _ hz) (stay _ _ hz) _ _
  disc hv := ((H.counter hv P).slow hs).soft hd

end

/-!
## Tickets in a long comparison

Match our letters to the played positions. On slots of the long schedule
the lab position is precisely the replay of that traversal. To see
discs at the two endpoints, we only need the placement in the room,
at launch after a fixed stem (*one* comparison). This consumes a
longitude factor, paid by the initial width.
-/

private def blank : LaunchDepth.Visit := ⟨0, fun _ => 0, 0⟩

variable (H : Hall)

private theorem blank_shot : H.M.Shot blank :=
  ⟨H.M.s.fits_zero, .const _, H.good, H.setup.frame.single⟩

private theorem blank_lab {p} (hp : p ∈ strip Geo.edge) (i) :
    H.M.portrait blank i p = room i p := by
  have see : blank.Sighting H.M.s .nil 0 0 :=
    ⟨rfl, fun _ ht => (zero_le.not_gt ht).elim, by simp [blank]⟩
  rw [H.blank_shot.portrait_cam see hp, Geo.cam, shift_zero, H.M.s.fold_nil]
  exact congrFun (H.setup.frame.deck.pulse.before (by tiny_linarith : (0 : 𝓡) ≤ _)).f _

include H in
theorem room_parallel (P : Tickets) :
    Parallel (fun b z => room (P.i b) (P.move b z)) := by
  refine ((P.chase H.blank_shot).rotate 0).congr fun b z hz => ?_
  rw [zero_add, Tickets.drift, H.blank_lab (Memory.Chase.stays _ (P.safe b) hz),
    room_rotate, Memory.Chase.drift, ← shift_add, add_neg_cancel, shift_zero]
  rfl

def door (P : Tickets) (s : 𝓡) (b z) :=
  H.r • room (P.i b) (P.move b (s * z))

def Slow (s : 𝓡) : Prop := ‖s‖ * H.c.L.turns ≤ 1

variable {s : 𝓡}

theorem slow (hs : H.Slow s) : ‖s‖ ≤ 1 :=
  (le_mul_of_one_le_right (norm_nonneg _) H.laws.loom.turns_lt.le).trans hs

theorem door_parallel (P : Tickets) (hs : H.Slow s) :
    Parallel (H.door P s) :=
  ((H.room_parallel P).slow (H.slow hs)).smul _

private theorem safe : strip (3 / 4) ⊆ strip 1 := Memory.safe.trans Geo.into

/-- Pair at the child anchor. Transport tickets to the child room:
the fold maps each leaf to a new leaf, multiplying speed. -/
theorem step_parallel (P : Tickets)
    (hs : H.Slow s) (stay : P.Stays s) :
    Parallel (fun b z => H.c.step H.v (H.door P s b z)) := by
  let l := H.c.L.stem 1
  have f := H.setup.frame
  have fit : H.c.D.s.fits l.length := f.fits_stem f.loom.passes
  have d : l.length = H.c.L.span := by simp [l]
  let F := H.c.D.s.fold l
  have image {x} (hx : x ∈ strip 1) : F x ∈ strip (3 / 4) :=
    LaunchDepth.tube_mono (by norm_num : (0.4 : 𝓡) ≤ 3 / 4)
      (f.single.image (l := l) fit (d.symm ▸ H.laws.loom.span_pos) hx)
  choose L per push using fun i => f.single.push (l := l) fit (P.leaf i) (P.periodic i)
  let Q : Tickets := ⟨P.i, fun b => F (P.p b), L, fun b => image (safe (P.safe b)), per⟩
  let w := H.c.D.s.len l.length
  have nw : ‖w * s‖ ≤ 1 := by
    have hw : ‖w‖ = H.c.L.turns := by unfold w; rw [d]; exact f.len_span
    rw [norm_mul, hw, mul_comm]
    exact hs
  refine (((H.room_parallel Q).slow nw).smul (H.c.base H.v)).congr fun b z hz => ?_
  have e := push (P.i b) (P.p b)
    (LaunchDepth.tube_mono (by norm_num : (3 : 𝓡) / 4 ≤ 0.9) (P.safe b)) (s * z) (by
      rw [Single.fold_g, ← one_div,
        lt_div_iff₀' (norm_pos_iff.mpr (H.c.D.s.len_pos fit).ne'), ← norm_mul, ← mul_assoc]
      exact slow_mul nw hz)
  rw [Single.fold_f, Single.fold_f, mul_add, add_sub_cancel_left, ← mul_assoc] at e
  have eq : Q.move b (w * s * z) = F (P.move b (s * z)) := e
  rw [eq]
  exact f.anchor_stem H.setup.pos_r H.hv _ (safe (stay b z hz))

abbrev launch := H.c.start H.v
abbrev gate := H.c.gate (H.v + 1)
abbrev long := H.c.L.long H.v

def film (P : Tickets) (s : 𝓡) (b) (p : 𝓡 × 𝓡) :=
  (H.c.pairPlay H.v).f p.1 (H.door P s b p.2)

def clock : Showtime H.launch H.gate where
  U := H.long
  β := H.c.β
  positive := H.setup.pos_β
  tick := H.c.L.tick
  performs := (H.laws).long H.hv
  end_eq := ((H.laws).long_gate H.hv).symm
  u := (NormedField.exists_norm_lt 𝓡 zero_lt_one).choose
  small := (NormedField.exists_norm_lt 𝓡 zero_lt_one).choose_spec.2
  ne := norm_pos_iff.mp (NormedField.exists_norm_lt 𝓡 zero_lt_one).choose_spec.1

theorem fits : H.c.L.d.Fits H.long :=
  ScheduleFits.append (H.laws.loom.graft H.hv).1 (H.laws.loom.join H.hv).1

theorem tuned (s) : (H.octave s).Tuned H.clock.U :=
  ⟨H.fits, H.laws.loom.symmetrize H.hv⟩

theorem can : H.c.D.Can H.r H.long H.c.L.tick H.cap (H.c.L.stem 1) .nil :=
  ⟨H.laws.base_norm _, H.fit le_rfl, Drum.Fits.upper H.fits,
   (H.laws.loom.graft H.hv).2.2.append (H.laws.loom.join H.hv).2.2, H.clock.performs⟩

theorem replays : H.c.D.Replays H.W H.ε H.r H.long H.c.L.tick H.cap (H.c.L.stem 1) .nil :=
  H.setup.frame.replay.replays H.can

theorem at_date (t) :
    (H.c.pairPlay H.v).f (H.clock.date t) = (H.c.D.replay H.r 0 H.long).f t := by
  change (H.c.D.replay H.r 0 H.long).f
    (- H.launch / H.c.β + H.c.β⁻¹ *
      (H.launch + H.c.β * t)) = _
  rw [mul_add, inv_mul_cancel_left₀ H.setup.pos_β.ne', neg_div, div_eq_inv_mul,
    neg_add_cancel_left]

theorem at_launch (P : Tickets) (hs : H.Slow s) (stay : P.Stays s) :
    Parallel (fun b z => H.film P s b (H.launch, z)) := by
  refine (H.step_parallel P hs stay).congr fun b z _ => ?_
  have left : H.clock.date 0 = H.launch := by rw [Showtime.date, mul_zero, add_zero]
  unfold film
  dsimp only
  rw [← left, H.at_date, (H.replays.before 0
    (subset_thicken H.clock.performs.min self_mem_Iic)).f]
  rfl

theorem at_gate (P : Tickets) (hs : H.Slow s) :
    Parallel (fun b z => H.film P s b (H.gate, z)) := by
  refine (H.door_parallel P hs).congr fun b z _ => ?_
  have right : H.clock.date H.long.time = H.gate := H.clock.end_eq
  unfold film
  dsimp only
  rw [← right, H.at_date, (H.replays.after 0
    (subset_thicken H.clock.performs.min self_mem_Ici)).f,
    H.setup.frame.alignment.anchor_nil H.can.norm]
  rfl

theorem stamped {q} (hq : q ∈ H.clock.window) :
    (H.c.pairPlay H.v).f (H.clock.stamp q) =
      (H.c.D.play H.r 0 (H.long.get q.1).atom).f q.2 := by
  have hi : q.1 < H.long.runs.n := H.clock.len.symm ▸ hq.1
  change (H.c.pairPlay H.v).f (H.clock.date (H.long.runs.stamp q.1 q.2)) = _
  rw [H.at_date, H.replays.f 0 hq.1 (subset_thicken H.can.performs.min
      (H.long.runs.seg_row (H.long.runs.stamp_mem hi hq.2))),
    H.long.runs.phase_stamp hi]

theorem play_lab {o : Excursion.HSpot} (ho : o.depth < H.cap)
    {t} (ht : t ∈ LaunchDepth.collar) (i) {p} (hp : p ∈ strip (3 / 4)) :
    (H.c.D.play H.r 0 o).f t (H.r • room i p) = H.lab (Screen.visit o t) i p := by
  let v := Screen.visit o t
  have f := H.setup.frame
  have fv := H.shot (Screen.visit_valid ho ht)
  have see : v.Sighting H.M.s o.anc (Asymptotic.Hyper.colAng o.angle) 0 := by
    simpa [Visit.turn, Single.ripple_zero] using Screen.sighting H.M.s 0 ho t
  have e : H.c.D.eta 0 o = (Visit.facing v) H.M.s := by
    rw [Deck.eta, neg_zero, zero_add, Single.tilt, Single.off, Visit.facing, ← see.depth]
    refine congrArg₂ (· - ·)
      (Hyper.sum_congr fv.fit.small.poly.card_range (fun k hk => ?_)) ?_
    · have hk : k < o.depth := Hyper.mem_range.mp hk
      rw [show v.angle k = _ from ite_eq_left hk]
      rfl
    · exact (ite_eq_right (lt_irrefl o.depth)).symm
  rw [f.alignment.eq (H.laws.base_norm _) 0 (H.fit ho.le) _ _ (safe hp), e, lab,
    fv.portrait_cam see (Memory.safe hp), Deck.Y,
      shift_zero, Backdrop.Y, ← see.depth,
    map_smul]
  rfl

def hue (s : 𝓡) : Hue H.launch H.gate :=
  (Showtime.source (H.tuned s)).hue

theorem match_film (P : Tickets) (stay : P.Stays s) (b)
    {z : 𝓡} (hz : ‖z‖ < 1) {q} (hq : q ∈ H.clock.window) :
    H.film P s b (H.clock.stamp q, z) =
      H.lab (H.clock.visit q) (P.i b) (P.move b (s * z)) := by
  rw [film, H.stamped hq]
  exact H.play_lab (H.fits.atom (Hyper.get_mem hq.1))
    (LaunchDepth.Icc_collar hq.2) _ (stay _ _ hz)

theorem film_glows (P : Tickets) (hs : H.Slow s) (stay : P.Stays s) (b) :
    Glow (H.hue s) (H.film P s b) :=
  Glow.pi fun k => Hue.glow (Showtime.glows (H.tuned s) (H.hums P (H.slow hs) b k)
    (fun _ hz _ hq => congrFun (H.match_film P stay b hz hq) k)
    (((H.at_launch P hs stay).disc b).apply k)
    (((H.at_gate P hs).disc b).apply k))

theorem pair_glows (P : Tickets) (hs : H.Slow s) (stay : P.Stays s)
    {δ} (hd : δ ≠ 0) (hδ : ‖δ‖ < H.blur) :
    Glow (H.hue s) (fun p => MovingDomain.Plummer.rad δ (H.film P s false p - H.film P s true p)) :=
  Hue.glow (Showtime.glows (H.tuned s) (H.hums_pair P (H.slow hs) stay hd hδ)
    (fun _ hz _ hq => by rw [H.match_film P stay false hz hq, H.match_film P stay true hz hq])
    ((H.at_launch P hs stay).soft hd)
    ((H.at_gate P hs).soft hd))

end Hall

/-! ## Constructing a Color for any painted run -/

namespace Hall

theorem two_tickets (H : Hall)
    {X : Type} [AddCommGroup X] [Module 𝓡 X] {S : Sky X} {κ F i pt}
    (h : RunsOn H.c H.v κ S F i pt)
    (x : Bool → X) (hx : ∀ b, x b ∈ S.dom)
    {d : 𝓡} (hd : ‖d‖ < S.color.width) :
    ∃ P : Tickets, P.Stays (κ * d) ∧ ∀ b,
      EqOn (fun p => F (S.line (x b) d p)) (H.film P (κ * d) b) (hueBox H.launch H.gate) := by
  obtain ⟨L, l, r⟩ := h.fly (hx false) (hx true)
  let P : Tickets :=
    ⟨fun b => i (x b), fun b => pt (x b), L, fun b => h.strip (hx b), l⟩
  have m b z (hz : ‖z‖ < 1) :
      P.move b (κ * d * z) ∈ strip (3 / 4) ∧
      ∀ t ∈ Icc H.launch H.gate, F (S.line (x b) d (t, z)) = H.film P (κ * d) b (t, z) := by
    let y := x b + (z * d) • S.axis
    have hz' : ‖z * d‖ < S.color.width := (norm_mul_le ..).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hz.le).trans_lt hd)
    have hy := h.stable (hx b) hz'
    obtain ⟨j, q⟩ := r (x b) (by cases b <;> simp) _ hz'
    rw [show κ * (z * d) = κ * d * z by rw [mul_comm z, mul_assoc]] at q
    change P.move b (κ * d * z) = pt y at q
    rw [q]
    change i y = P.i b at j
    refine ⟨h.strip hy, fun t ht => ?_⟩
    change F (t, y) = _
    rw [h.pair ht hy, film, door, q, j]
  exact ⟨P, fun b z hz => (m b z hz).1, fun _ _ hp => (m _ _ hp.2).2 _ hp.1⟩

def color (H : Hall) (width : ℝ) (κ : 𝓡) : Color where
  launch := H.launch
  gate := H.gate
  ordered := H.clock.le
  width := width
  hue {d} _ := H.hue (κ * d)

theorem plays (H : Hall) {w : ℝ} {κ : 𝓡}
    (ok : w * ‖κ‖ * H.c.L.turns ≤ 1) :
    (H.color w κ).Plays H.c H.v κ := by
  have speed {d : 𝓡} (hd : ‖d‖ < w) : H.Slow (κ * d) := by
    rw [Slow, norm_mul, mul_comm ‖κ‖]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
      (zero_le_one.trans H.laws.loom.turns_lt.le)).trans ok
  refine ⟨rfl, rfl, ?_⟩
  rintro X _ _ ⟨c, e, U⟩ hc
  change c = _ at hc
  subst c
  intro F i pt h
  constructor
  · intro x hx d hd
    obtain ⟨P, stay, eq⟩ := H.two_tickets h (fun _ => x) (fun _ => hx) hd
    exact (H.film_glows P (speed hd) stay false).congr (eq false)
  · refine ⟨H.blur, H.blur_pos, ?_⟩
    intro δ ne lt x hx y hy d hd
    obtain ⟨P, stay, eq⟩ := H.two_tickets h (fun b => cond b y x)
      (by intro b; cases b; exact hx; exact hy) hd
    exact (H.pair_glows P (speed hd) stay ne lt).congr fun _ hp =>
      congrArg (MovingDomain.Plummer.rad δ) (congrArg₂ _ (eq false hp) (eq true hp))

end Hall

end Ink

public theorem exists_color {c : LaunchDepth.Track} {W ε : ℝ}
    (h : c.Setup W ε) (laws : c.Laws W ε) (p : c.theater.Painted)
    {v : ℕ} (hv : v < c.m) {r : ℝ} (κ : 𝓡) (hk : r * ‖κ‖ * c.L.turns ≤ 1) :
    ∃ C : Color, C.width = r ∧ C.Plays c v κ := by
  obtain ⟨profile, sh, notch, g, s, b⟩ := p.palette
  let H : Ink.Hall := ⟨c, W, ε, h, laws, v, hv, profile, sh, notch, g, s, b⟩
  exact ⟨H.color r κ, rfl, H.plays hk⟩

end PressureFeedback.MovingDomain

end

end OAI.MathematicalPhysics.NavierStokes
