module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Span
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EnergyPaymentForClockProbe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Schedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Books
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy

/-!
# Column orders

First handles the geometry for the **fast** Orr column purchase,
including an artificial clock increase off-patch. Then gives the
bridge between column densities and atom weights for **both** the
slow and fast orders (`Metronome`); in particular this closes the
fast planner. Finally checks the geometry for the slow order and
sets up the book `piano` for the plane-payment part of the slow planner
(completed in `Proof`).
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Geometry

/-!
## Festival window (§RO.b)

Fast column geometry and purchase on an E scene. Away from the
patch we may increase the rates to obtain the sharp continuation
inequality globally; the corresponding densities vanish.
-/

variable [Scale] [p : Params]

open Orr Route

namespace Window

/-- Increase outside the allocation patch to meet the rapid-clock
inequality everywhere. -/
def raised (w : Window) (x : AsymptoticVector3) :=
  w.l * (1 + cpowN (p.B 308) * (1 - w.larger x))

/-- Artificial clock rates for the purchase (increase off the patch). -/
def song (w : Window) (h : 𝓡) : Song AsymptoticVector3 :=
  ⟨w.a, w.b, w.raised, w.κ, w.sharp, h⟩

/-- Actual clock rates, independent of label. -/
def beats (w : Window) := fastBeats w.l w.κ

/-- Spacetime widths on which to file F; need shape data on `hall`. -/
def stage (w : Window) : Ladder :=
  ⟨w.dom, cost 307.7, (cost 308)⁻¹, (cost 404.5)⁻¹⟩

/-- Spacetime widths of the purchase. -/
def hall (w : Window) : Venue := ⟨w.dom, (cost 308.5)⁻¹, tips⟩

variable {s : Scene} {w : Window}

theorem hall_sub [Separated p] :
    (w.hall.sheet s.run).Sub (w.tower s.run) := by
  have he : w.hall.span ≤ (cost 308)⁻¹ := by change (cost 308.5)⁻¹ ≤ _; tfast
  exact Venue.sub (b := ⟨_, _, _⟩) Subset.rfl he Subset.rfl

theorem raised_eq {x : AsymptoticVector3} (hx : w.larger x = 1) :
    w.raised x = w.l := by simp [raised, hx]

namespace Good
variable (hw : w.Good s) (hs : s.Good)
include hw

include hs in
/-- Combine wide spatial filing with tall temporal filing on the window. -/
theorem file : MovingDomain.HasLineExtensionBound ((w.stage.rung 0).sheet s.run) s.F := by
  rw [Ladder.rung_zero]
  obtain ⟨_, _, A, hf⟩ := hs.filed
  obtain ⟨B, hg⟩ := hw.tall
  have a := hf.mono (le_max_left A B)
  have b := hg.mono (le_max_right A B)
  refine ⟨_, b.nonneg, b.ni, fun p v hv => ?_⟩
  rcases hv.dir with (ht | hu) | he
  · exact b.extends' ⟨.inl (.inl ht), hv.stays⟩
  · exact a.extends' ⟨.inl (.inr hu),
      fun z hz => ⟨hw.times (hv.stays z hz).1, (hv.stays z hz).2⟩⟩
  · exact b.extends' ⟨.inr he, hv.stays⟩

variable [Separated p]

section

include hs

theorem ready : w.hall.Ready s.run := by
  unfold hall
  refine ⟨fun _ ht => hs.run.small _ (hw.times ht), hw.ord, ?_, ?_, ?_,
    hs.run.tips_soft⟩
  · dsimp; tfast
  · dsimp; tfast
  · exact fun t ht _ hv => hw.room t ht _ (lt_trans (show _ < (cost 308.5)⁻¹ from hv) (by tfast))

theorem depth {t} (ht : t ∈ w.dom) : s.run.depth t ≤ cost 307 :=
  (hs.run.past hs.run.axial (hw.times ht) (hw.late _ ht).le).trans (by tfast)

theorem light : Light (w.hall.run s.run) w.a s.seat (cost 309) := by
  have hl : w.stage.OK s.run := by
    unfold stage
    refine ⟨?_, fun _ ht => hs.run.small _ (hw.times ht),
      hw.ord, ?_, ?_, ?_, hw.room, hs.run.room⟩ <;>
      dsimp <;> tfast
  have fr := hs.file_frame (by rw [Ladder.rung_zero]; exact Subset.rfl) (hw.file hs)
  have pla := plot_file (hl.narrow 0) (hl.narrow 1) fr (fun _ hp => by
    have a := (hs.poise hp.2).at_time (hw.times hp.1)
    exact ⟨_, _, a, by change _ ≤ cost 307.7; trop [a.depth, hw.depth hs hp.1]⟩)
  have sub : (w.hall.sheet s.run).Sub ((w.stage.rung 2).sheet s.run) := by
    refine Venue.sub Subset.rfl ?_ (tips_ball.trans ?_)
    · change (cost 308.5)⁻¹ ≤ (cost 308)⁻¹ / (cost 307.7 ^ 2) ^ 2
      tfast
    · have : (cost 406)⁻¹ ≤ (cost 404.5)⁻¹ / (cost 307.7 ^ 2) ^ 2 := by tfast
      exact fun _ hv => lt_of_lt_of_le hv this
  have hg := hs.file_grad (hw.ready hs) hw.times (hw.tall.restrict hall_sub)
  exact hs.light (hw.ready hs) hw.times hw.start (pla.restrict sub) hg (by tfast)
    (fun _ ht => by trop [hw.depth hs ht, (hs.run.depth _ (hw.times ht)).1])

end

variable {x : AsymptoticVector3}

theorem raise (hx : x ∈ s.run.Ω) : w.l ≤ w.raised x :=
  le_mul_of_one_le_right hw.rate_pos.le (le_add_of_nonneg_right
    (mul_nonneg (by tfast) (sub_nonneg.mpr (hw.cutoff x hx).2)))

theorem speed (hx : x ∈ s.run.Ω) : ‖w.raised x‖ ≤ cost 309 / ‖w.sharp‖ := by
  have h := norm_mono (hw.cutoff x hx).1 (hw.cutoff x hx).2
  unfold raised
  trop [h, hw.sharp, hw.rate.2]

theorem bounds (hx : x ∈ s.run.Ω) : ‖w.raised x‖ ∈ Icc (cost 323) (cost 328.9) :=
  ⟨by trop [norm_mono hw.rate_pos.le (hw.raise hx), hw.sharp, hw.rate.1],
    by trop [hw.speed hx, hw.sharp]⟩

theorem raised_file : MovingDomain.HasLineExtensionBound (s.run.land (tierWays 2)) w.raised :=
  let sub : (s.run.land (tierWays 2)).Sub (s.run.land (ball 404.5)) :=
    ⟨Subset.rfl, fun _ => ways_top 2⟩
  ((LineExtensionBound.const _ _).mul ((LineExtensionBound.const _ _).add
    ((LineExtensionBound.const _ _).mul
    ((LineExtensionBound.const _ _).sub (hw.larger.restrict sub))))).filed

theorem rates_file (i : 𝓡) : MovingDomain.HasLineExtensionBound (s.run.land (tierWays 2))
    (fun x => (fastBeats (w.raised x) w.κ).rate i) := by
  exact ((LineExtensionBound.const _ _).mul hw.raised_file.loan).filed

include hs

/-- Raised clocks: critical continuation calibration holds even off the patch. -/
theorem rapid (hx : x ∈ s.run.Ω) (t) (ht : t ∈ Icc w.a w.b) :
    1 - w.κ ≤ (s.frame x t).D * w.raised x * w.sharp := by
  have hd := hw.ord.out hw.start hw.stop ht
  have sz := (hs.poise hx).at_time (hw.times hd)
  have hp := sz.valid.D_pos
  by_cases e : w.larger x = 0
  · refine (sub_le_self _ hw.slower.1.le).trans (col_lt (mul_pos
      (mul_pos hp (hw.rate_pos.trans_le (hw.raise hx))) hw.sharp_pos).le ?_).le
    rw [raised, e, sub_zero]
    trop [sz.D_low, sz.depth, hw.depth hs hd, hw.rate.1]
  · exact (hw.tuned x hx e t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hw.raise hx) hp.le) hw.sharp_pos.le)

variable {l : Lattice} {h : 𝓡}

theorem stamp (hl : l.Good) (hp : 0 < h) (he : ‖h‖ ∈ Icc (cost 313)⁻¹ (cost 311.99)⁻¹)
    (hx : x ∈ s.run.Ω) :
    ((w.song h).atLabel x).Stamp s.run.U (s.seat x) l.mesh (cost 329) (cost 309) := by
  have ha := hw.times hw.start
  have hb := hw.times hw.stop
  have t := hs.tick hx
  have hi : s.run.plane ≤ w.a := by
    linarith [hs.run.plane_before, hs.run.mixed_before, hs.run.gap_pos, hw.late _ hw.start]
  refine ⟨ha, (hs.run.left hs.run.plane).le.trans hi, hb, hw.duration,
    hw.rate_pos.trans_le (hw.raise hx), hw.sharp_pos, hp, by tfast, hw.slower,
    ?_, ?_, ?_, ?_, hw.rapid hs hx, ?_, ?_⟩
  all_goals simp only [song, Song.atLabel]
  · trop [he.2]
  · trop [he.1, hw.sharp]
  · trop [hw.sharp, (hw.bounds hx).2]
  · trop [hw.sharp, hw.speed hx]
  · exact t.resolves hl ha hi
      (fun i _ => by simp only [Chirp.beats, norm_fastBeats _ hw.slower]; exact hw.bounds hx)
      (by trop [t.clock_bound ha, t.clock_bound hb])
  · intro u hu _
    left
    change ‖((s.seat x).frame u).shape.η - ((s.seat x).frame _).shape.η‖ < _
    trop [t.skew_bound ha, t.skew_bound hu, (hw.bounds hx).1]

/-- All geometry and shift conditions for the fast column purchase.

The spacetime mask costs on `hall`, but for the tight spatial-shift
constraints (e.g., of Q relative to the sharp width) we can use geometry
on *much wider spatial tests* from the thin but wide registration `wd`.
This is like `Scene.Wide.green` below for the slow purchase. -/
theorem green (hl : l.Good) (hp : 0 < h) (he : ‖h‖ ∈ Icc (cost 313)⁻¹ (cost 311.99)⁻¹) :
    (w.song h).Green (w.hall.run s.run) s.run.U s.seat l.mesh (cost 329) (cost 309) := by
  obtain ⟨δ, wd⟩ := hs.wide.exists
  have sh {f : AsymptoticVector3 → 𝓡} {c : ℝ} (hc : (cost 404)⁻¹ ≤ c)
      (hf : MovingDomain.HasLineExtensionBound (s.run.land (tierWays 2)) f)
      (hb : ∀ x ∈ s.run.Ω, ‖f x‖ ≤ cost 404) :=
    wd.land_shift tips_ball hf hb hc
  have hc : (cost 404)⁻¹ ≤ (cost 309)⁻¹ ^ 100 := by tfast
  have hb (x) (hx : x ∈ s.run.Ω) : ‖w.raised x‖ ≤ cost 329 := by trop [(hw.bounds hx).2]
  have sl {t} (ht : t ∈ w.dom) := ((s.run.stack δ).rung 2).slice s.run (hw.times ht)
  refine ⟨(hw.ready hs).run, hw.times, hw.start, hw.stop, ?_, fun _ hx => hs.seat hx,
    fun _ => hw.stamp hs hl hp he, hw.light hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ hv => show _ < (cost 308.5)⁻¹ by trop [hv]
  · exact fun _ ht => wd.lapse tips_ball (hw.times ht) (by simp only [song]; trop [hw.sharp])
  · intro t ht
    simp only [Seat.shape, Scene.seat, Scene.shape_D]
    have fq := wd.plot.D.comp (sl ht)
    refine sh hc fq (fun x hx => ?_)
    have z := (hs.poise hx).at_time (hw.times ht)
    trop [z.D, z.depth]
  · intro t ht
    simp only [song, Seat.shape, Scene.seat]
    have fq := ((wd.plot.η.comp (sl ht)).loan.sub (wd.plot.η.comp (sl hw.start)).loan).filed
    refine sh hc fq (fun x hx => ?_)
    have z := (hs.poise hx).at_time (hw.times ht)
    have z' := (hs.poise hx).at_time (hw.times hw.start)
    trop [z.η, z.depth, z'.η, z'.depth]
  · simp only [song]
    exact hs.run.tips_soft.pay (hw.raised_file.restrict
      ⟨Subset.rfl, fun _ => tests_ways tips_ball (by decide)⟩)
      (by trop [hw.sharp]) (fun _ => hw.speed)
  · exact sh hc hw.raised_file (fun _ hx => (hb _ hx).trans (by tfast))
  · exact fun i _ => wd.anchor tips_ball (hw.times hw.start) (hw.rates_file i)
      (fun _ hx => (norm_fastBeats _ hw.slower _).le.trans (hb _ hx)) hc

end Good
end Window

section
omit [Params]

abbrev Density := AsymptoticVector3 → 𝓡 → 𝓡 → 𝓡

end

/-- Fee both schedules give (`Supply` forgetting license). -/
structure Pass (S : MovingDomain.Sheet AsymptoticVector3) (c : Beats) (f : Density) : Prop where
  ni : NearlyInternalOn (fun p : AsymptoticVector3 × 𝓡 × 𝓡 => f p.1 p.2.1 p.2.2)
    (S.dom ×ˢ (c.keys ×ˢ univ))
  lanes : ∀ i ∈ c.keys, ∀ u, MovingDomain.LineExtensionBound S (fun x => f x i u) (cost 329)

section
omit [Params]

private theorem watch {k : Run AsymptoticVector3}
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : 𝓡 × AsymptoticVector3 → Y} {A}
      (h : MovingDomain.LineExtensionBound k.sheet f A) : Watch k ∅ f A :=
  ⟨h, fun _ hv => hv.elim⟩

theorem deliver_zero (m : Seat) (n : Mesh) (c : Beats) (t : 𝓡) :
    m.deliver n c 0 t = 0 := by simp [Seat.deliver, isum_zero]

end

namespace Window

/-- Desired density for the actual clock rates, to convert into pulse weights. -/
structure Plays (s : Scene) (l : Lattice) (w : Window) (b : Packet) (f : Density) : Prop where
  paid : Pass (s.run.land tips) w.beats f
  silent : ∀ x ∈ s.run.Ω, (∀ t ∈ w.dom, b.mask (t, x) = 0) → f x = 0
  compact : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, t ∉ Icc w.a w.b →
    (s.seat x).deliver l.mesh w.beats (f x) t = 0
  error : ∀ x ∈ s.run.Ω, MovingDomain.LineExtensionBound ((band w.sharp).restrict w.dom)
    ((s.seat x).deliver l.mesh w.beats (f x) - b.target x) (cost 311.95)⁻¹

variable {s : Scene} {l : Lattice} {w : Window} {b : Packet}

theorem Good.band_sub (hw : w.Good s) :
    ((band w.sharp).restrict w.dom).Sub ((w.hall.run s.run).slim w.sharp).time :=
  ⟨Subset.rfl, fun _ _ hv _ hr =>
    lt_of_le_of_lt hv (lt_mul_of_one_lt_left hw.sharp_pos (by simpa using fixed_lt.mpr hr))⟩

/-- Buy with the artificial rates; where they differ from the actual ones,
payment and delivery vanish. -/
theorem Good.plays [Separated p]
    (hw : w.Good s) (hs : s.Good) (hl : l.Good) (hb : b.Valid s w) :
    ∃ f, Plays s l w b f := by
  obtain ⟨e, g, h, he, heg, hg, h₁, h₂, hp, hi, A, ha, crest⟩ := hb.signal
  have gnd := hw.green hs hl hp hi
  have plane : MovingDomain.LineExtensionBound (w.hall.sheet s.run) (offAxis s.seat b.mask) 0 :=
    (LineExtensionBound.zero _).congr (fun p hm => Seat.plane_read
      ((hs.seat hm.2).valid _ (hw.times hm.1)) (hb.plane _ hm.2 _ hm.1))
  have sep : (cost 309)⁻¹ ≤ (cost 308)⁻¹ := by tfast
  have old := gnd.old
  obtain ⟨f, sale, fee⟩ := buyFast gnd crest he heg hg (sep.trans h₁) (sep.trans h₂)
    (watch (hb.bill.restrict hall_sub))
    (watch old.grad) (watch old.X_dir) (watch old.N) (watch old.Q)
    (fun _ ht => hb.symm _ ht.2 _ ht.1) (fun _ ht => hb.trace _ ht.2 _ ht.1)
    (watch plane)
  have quiet (x) (hx : x ∈ s.run.Ω) (hz : ∀ t ∈ w.dom, b.mask (t, x) = 0) : f x = 0 :=
    sale.silent x hx (fun t ht => by rw [column, hz t ht, Seat.read_zero])
  have same (x) (hx : x ∈ s.run.Ω) (t) :
      (s.seat x).deliver l.mesh w.beats (f x) t =
      (s.seat x).deliver l.mesh ((w.song h).atLabel x).beats (f x) t := by
    by_cases ex : w.larger x = 1
    · congr 2
      exact congrArg (fun l => fastBeats l w.κ) (raised_eq ex).symm
    · have e0 := quiet x hx (fun t ht => not_imp_comm.mp (hb.supported x hx t ht) ex)
      rw [e0, deliver_zero, deliver_zero]
  have h0 := crest.fee.nonneg
  refine ⟨f, ⟨sale.volume.ni, fun i hm u => (sale.volume.lanes i hm u).mono ?_⟩, quiet,
    fun x hx t ht hu => (same x hx t).trans (sale.compact x hx t ht
      (fun h' => hu (Icc_subset_Icc he.le hg.le h'))), ?_⟩
  · simp only [Song.price, song]
    trop [ha, h0, hw.sharp]
  · intro x hx
    have bill := (fee.bill.comp (((w.hall.run s.run).slim w.sharp).row hx)).restrict hw.band_sub
    refine (bill.congr (fun t _ => sub_left_inj.mpr (same x hx t))).mono ?_
    simp only [song]
    trop [ha, h0, hi.2]

end Window

end Geometry

section Orders

/-!
## Column score sheet (§§RO.p,.b)

Convert Orr purchases to receipts. In particular closes the fast planner.
-/

variable [Scale]

open Orr

/-- A blank stroke. -/
theorem blank (l : Lattice) (R : GramTriple) (a j) (next : Path → Path) :
    thenProbe l R a j 0 next = next := by
  funext F t
  let s := Stroke.flash F (l.wave R j 0) ((0 / l.ν j) • R.kx)
  have z : s.n = fun _ => 0 := by
    funext u
    change _ *ᵥ ((0 / l.ν j) • R.kx) = 0
    rw [zero_div, zero_smul, mulVec_zero]
  have e : s.child a = F :=
    funext fun _ => Stroke.child_idle (s := s)
      (fun _ _ => congrFun z _) ordConnected_univ trivial trivial
  change s.pass a (next (s.child a)) t = _
  rw [e, Stroke.pass_idle (congrFun z t)]

namespace Lattice

theorem mesh_keys (l : Lattice) : l.mesh.keys = l.keys := by
  simp [Mesh.keys, mesh, keys]

/-- Converted width (mesh width divided by slope² away from zero).
At the zero mesh index there is no weight. -/
def width (l : Lattice) (j : 𝓡) := if j = 0 then 0 else l.step / l.ν j ^ 2

namespace Good

variable [p : Params] {l : Lattice} (h : l.Good) {j : 𝓡}
include h

theorem slope (hne : j ≠ 0) : l.mesh.slope j * (j / l.m) = -l.ν j := by
  have hp := div_ne_zero hne h.pos.ne'
  change (l.ε - (j * l.m⁻¹)⁻¹) * _ = _
  rw [← div_eq_mul_inv, sub_mul, inv_mul_cancel₀ hp, ν]
  ring

theorem tangent_mesh {R : GramTriple} (hr : R.Valid) (hne : j ≠ 0) :
    l.wave R j 0 ⬝ᵥ (R.y - l.mesh.slope j • R.x) = 0 := by
  rw [dotProduct_sub, dotProduct_smul, wave_y _ hr, wave_x _ hr, smul_eq_mul, mul_neg,
    h.slope hne, neg_neg, sub_self]

variable [Separated p]

theorem width (hj : j ∈ l.keys) : l.width j * l.mesh.slope j ^ 2 = l.mesh.width j := by
  change _ = l.step / (j * l.m⁻¹) ^ 2
  rw [Lattice.width, ← div_eq_mul_inv]
  split
  · subst j
    simp
  · rename_i e
    rw [eq_div_iff (pow_ne_zero _ (div_ne_zero e h.pos.ne')),
      _root_.mul_assoc, ← mul_pow, h.slope e, neg_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (h.ν_pos hj).ne')]

theorem ni_width : NearlyInternalOn l.width l.keys :=
  NearlyInternalOn.ite_int_eq .id (.const _) (fun _ hj => hj.1) (fun _ _ => cInt.zero_mem) (.const _)
    ((NearlyInternalOn.const _).div ((Family.ν l .id).pow _)
      (fun _ hj => pow_ne_zero _ (h.ν_pos hj.1).ne'))

theorem width_le (hj : j ∈ l.keys) : ‖l.width j‖ ≤ 1 := by
  unfold Lattice.width step
  split
  · simp
  · trop [h.unit hj, h.mesh]

end Good
end Lattice

namespace Metronome

def bar (c : Beats) : Rail := ⟨0, c.last⟩

def grid (l : Lattice) (c : Beats) : Grid := ⟨bar c, l.rail⟩

def note (r j : 𝓡) : Atom :=
  ⟨0, fun k _ => if k = 3 then r else 0, j, 0⟩

def notes (c : Beats) (z : 𝓡 × 𝓡) := note (c.rate z.1) z.2

/-- Atoms for a plane-column purchase. The clock indexed by the first key
shears at the fourth stroke and the second key specifies the probe slope. -/
def book (l : Lattice) (c : Beats) := (grid l c).book (notes c)

/-- Weights: fold in the converted width. -/
def ink (l : Lattice) (f : Density) (z : 𝓡 × 𝓡) (x : AsymptoticVector3) :=
  l.width z.2 * f x z.1 (l.mesh.slope z.2)

def amounts (l : Lattice) (c : Beats) (f : Density) :=
  (grid l c).weights (ink l f)

theorem note_response (l : Lattice) (R : GramTriple) (x) (a r j) :
    (note r j).response l x R a =
      thenProbe l R a 0 r (probe l R j 0) := by
  change thenProbe _ _ _ _ 0 (thenProbe _ _ _ _ 0 (thenProbe _ _ _ _ 0
    (thenProbe _ _ _ _ r _))) = _
  rw [blank, blank, blank]
  rfl

structure Tempo (c : Beats) : Prop where
  bar : (bar c).Good
  size : ‖c.last‖ ≤ 1
  ni : NearlyInternalOn c.rate c.keys

theorem fast (w : Window) : Tempo w.beats :=
  ⟨⟨cInt.zero_mem, ofNat_mem _ _, zero_le_two⟩, show ‖(2 : 𝓡)‖ ≤ 1 by tfast,
    ni_fastBeats _ _⟩

theorem slow (r : 𝓡) : Tempo (slowBeats r) :=
  let ⟨p, n, e⟩ := slow_last r
  ⟨⟨cInt.zero_mem, n, p⟩, e, ni_slowBeats r⟩

variable [p : Params] {l : Lattice} (hl : l.Good) {c : Beats} (hc : Tempo c)
include hl hc

theorem notes_ink (Ω : Set AsymptoticVector3) : AtomArray (grid l c).keys Ω l (notes c) := by
  refine ⟨fun _ he => ⟨fun _ => hl.zero, he.2, .inl rfl⟩, fun _ => .const _, ?_,
    NearlyInternalOn.id.snd, .const _⟩
  intro k
  simp only [notes, note]
  split
  · exact hc.ni.liftLeft.liftLeft
  · exact .const _

variable [Separated p]

theorem good : (grid l c).Good :=
  ⟨hc.bar, hl.rail, show ‖(c.last - 0 + 1) * l.rail.count‖ ≤ _ by trop [hc.size, hl.count]⟩

theorem valid (Ω : Set AsymptoticVector3) : (book l c).Valid l Ω :=
  (good hl hc).valid (notes_ink hl hc Ω)

omit hc in
theorem ni_ink {S f} (hp : Pass S c f) :
    NearlyInternalOn (fun p => ink l f p.1 p.2) ((grid l c).keys ×ˢ S.dom) :=
  hl.ni_width.liftRight.liftLeft.mul
    (hp.ni.comp (NearlyInternalOn.id.snd.prod (NearlyInternalOn.id.fst.fst.prod
      (l.mesh.ni_slope.comp NearlyInternalOn.id.fst.snd
        (fun _ he => by rw [l.mesh_keys]; exact he.1.2))))
      (fun _ he => ⟨he.2, he.1.1, trivial⟩))

theorem paid {S f} (hp : Pass S c f) :
    Paid S (book l c) (amounts l c f) (cost 329.9) :=
  (good hl hc).paid (ni_ink hl hp) (fun _ he =>
    ((LineExtensionBound.const _ _).mul (hp.lanes _ he.1 _)).mono
      (by trop [hl.width_le he.2]))

variable {s : Scene} (hs : s.Good)
  {x : AsymptoticVector3} (hx : x ∈ s.run.Ω) {t : 𝓡} (ht : t ∈ s.run.U)
include hs hx ht

omit hc in
/-- Pointwise stress identity for the conversion. The column probe uses
a unit normalization; our probe uses `kx`, so a factor of slope² is needed. -/
theorem point (r : 𝓡) {j} (hj : j ∈ l.keys) (hne : j ≠ 0) :
    s.sound l (note r j) (t, x) =
      l.mesh.slope j ^ 2 • (s.seat x).probe r (l.mesh.slope j) t := by
  let R := s.basis x
  have hr : R.Valid := hs.valid hx
  let g := (r / l.ν 0) • R.kx
  let k := Stroke.flash (s.path x) (l.wave R 0 0) g
  have axis : Stroke.Axis R (l.wave R 0 0) g :=
    ⟨hr, l.ne_zero (hl.ν_pos hl.zero).ne' hr 0, by rw [l.wave_x hr, zero_div, neg_zero],
      by rw [l.wave_d hr, zero_mul], by simp [g, smul_dotProduct, R.kx_d]⟩
  have amp : Stroke.amp R k.k g = r := by
    change (_ • R.kx) ⬝ᵥ R.x * ((l.wave R 0 0) ⬝ᵥ R.y) = _
    rw [l.wave_y hr, smul_dotProduct, hr.kx_x, l.ν_zero, div_one, smul_eq_mul, mul_one, mul_one]
  have dot : R.kx ⬝ᵥ (R.y - l.mesh.slope j • R.x) = -l.mesh.slope j := by
    rw [dotProduct_sub, dotProduct_smul, hr.kx_x, R.kx_y, smul_eq_mul, mul_one, zero_sub]
  have e := Seat.Good.passed (r := k) (R := R) (hs.seat hx) ((hs.span hx).flash _ _)
    (fun _ _ => rfl) axis (Stroke.flash_flash _ _ _ _) (l.ne_zero (hl.ν_pos hj).ne' hr 0)
    (by rw [l.wave_d hr, zero_mul]) (hl.tangent_mesh hr hne) R.kx_d t ht
  rw [amp, dot, neg_sq] at e
  rw [Scene.sound, note_response]
  exact e

/-- The actual delivery on these weights is exactly the purchased stress. -/
theorem deliver {W f} (hp : Pass (s.run.land W) c f) :
    s.deliver l (book l c) (amounts l c f) x t = (s.seat x).deliver l.mesh c (f x) t := by
  have hn := (ni_ink hl hp).holdRight hx
  have hm := (notes_ink hl hc _).here hs hl hx ht
  rw [book, amounts, Grid.delivery, (good hl hc).total_eq (hn.smul hm)]
  rw [Seat.deliver, show -l.mesh.J = (grid l c).y.a from (neg_mul _ _).symm]
  refine isum_congr (fun i _ => isum_congr (fun j hj => ?_))
  simp only [ink, notes]
  rw [← hl.width hj]
  by_cases e : j = 0
  · rw [Lattice.width, ite_eq_left e, zero_mul, zero_smul, zero_mul, zero_mul, zero_smul]
  · rw [point hl hs hx ht _ hj e, smul_smul, mul_right_comm]

end Metronome

open Metronome

variable [p : Params] [Separated p]

theorem plan_fast {s : Scene} {l : Lattice} {w : Window}
    (hs : s.Good) (hl : l.Good) (hw : w.Good s) :
    ∃ b, FastBook s l w b ∧ ∀ z : Packet, z.Valid s w →
      ∃ weights, FastIssue s l b w z weights := by
  let c := w.beats
  have hc : Tempo c := fast w
  refine ⟨book l c, ⟨valid hl hc _, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro _ _ j hj
    funext
    exact ite_eq_right hj
  · intro i hi
    have hr := abs_fastBeats w.l hw.slower ((grid l c).pair i).1
    exact ⟨_, hr.trans_eq (abs_of_pos hw.rate_pos), fun _ => rfl⟩
  · intro z hz
    obtain ⟨f, hf⟩ := hw.plays hs hl hz
    refine ⟨amounts l c f, paid hl hc hf.paid, ?_, fun x hx t ht he =>
      (deliver hl hc hs hx ht hf.paid).trans (hf.compact x hx t ht he), ?_⟩
    · intro x hx hq i _
      simp only [amounts, Grid.weights, ink, hf.silent x hx hq, Pi.zero_apply, mul_zero]
    · intro x hx
      exact (hf.error x hx).congr (fun _ ht => sub_left_inj.mpr
        (deliver hl hc hs hx (hw.times ht) hf.paid))

namespace Route

/-- Slow column parameters at the plane gate. -/
def scroll (r : Route) : Scroll :=
  ⟨r.plane, r.finish, (cpowN (p.B 323))⁻¹, cpowN (p.B 321.7), cpowN (p.B 324)⟩

def gallery (r : Route) (δ : ℝ) (W : Set AsymptoticVector3) : Venue :=
  ⟨r.zone (cost 321.2), span δ, W⟩

variable (r : Route)

theorem delay : ‖r.scroll.delay‖ = (cost 323)⁻¹ := by simp only [scroll]; tfast
theorem rate : ‖r.scroll.l‖ = cost 324 := by simp only [scroll]; tfast
theorem reach : ‖r.scroll.reach‖ = cost 321.7 := by simp only [scroll]; tfast
theorem speed {i} (hi : i ∈ r.scroll.beats.keys) :
    ‖r.scroll.beats.rate i‖ = cost 324 := (norm_slowBeats hi).trans r.rate

variable {r}

theorem stamp {m} {l : Lattice} (h : Tick r m) (hl : l.Good) :
    r.scroll.Stamp r.U m l.mesh (cost 329) := by
  have ha := h.run.gate h.run.plane
  have hp : 0 < r.scroll.reach := by simp only [scroll]; tfast
  refine ⟨ha, h.launch.le.trans (h.run.left h.run.plane).le, h.run.finish,
    (h.run.right h.run.plane).le, by simp only [scroll]; tfast,
    hp, by simp only [scroll]; tfast, ?_, ?_, ?_, ?_, ?_⟩
  · rw [delay, reach, rate]
    exact ⟨by tfast, by tfast, by tfast⟩
  · rw [delay, reach, rate]; tfast
  · intro t ht _
    exact (col_lt hp.le (by
      change ‖m.time t - m.time r.plane‖ < _
      trop [h.clock_bound ht, h.clock_bound ha, r.reach])).le
  · exact h.resolves hl ha le_rfl
      (fun _ hi => by rw [r.speed hi]; exact ⟨by tfast, by tfast⟩)
      (by trop [r.reach])
  · intro t ht
    left
    change max ‖(m.frame t).shape.η - (m.frame r.plane).shape.η‖ ‖(m.frame t).shape.r‖ < _
    trop [h.skew_bound ht, h.skew_bound ha, h.ratio_bound ht, r.rate, r.delay]

omit [Separated p] in
theorem gallery_sub {δ W} :
    ((r.gallery δ W).sheet r).Sub ((r.booth δ W).sheet r) :=
  Venue.sub (fun _ ht => ht.1) le_rfl Subset.rfl

end Route

open Route

namespace Scene.Wide

variable {s : Scene} {δ : ℝ} {W : Set AsymptoticVector3} (h : s.Wide δ)
include h

theorem gallery (hw : s.run.Tests W) : (s.run.gallery δ W).Ready s.run := by
  have a := h.booth hw
  refine ⟨fun _ ht => a.small _ ht.1, h.good.run.zone_ord, a.pos, a.span, ?_, a.land⟩
  intro t ht v hv
  refine h.good.run.zone_near ht (a.room _ ht.1 _ hv) ?_
  rw [add_sub_cancel_left]
  exact lt_of_lt_of_le hv (h.width.trans (by tfast))

theorem green (hw : s.run.Tests W) {l : Lattice} (hl : l.Good) :
    s.run.scroll.Green ((s.run.gallery δ W).run s.run) s.run.U s.seat l.mesh
      (cost 329) (cost 321.7) := by
  have a := h.gallery hw
  have g := h.good.run
  have ha : s.run.scroll.a ∈ (s.run.gallery δ W).times :=
    ⟨g.gate g.plane, (g.past g.plane (g.gate g.plane) le_rfl).trans (by tfast)⟩
  have pla := (h.plot.restrict (h.sub hw (by decide))).restrict gallery_sub
  have gr := (h.file_grad.restrict (h.sub hw (by decide))).restrict gallery_sub
  refine ⟨a.run, fun _ ht => ht.1, ha, fun _ => g.zone_tail ha, fun _ hx => h.good.seat hx,
    fun _ hx => stamp (h.good.tick hx) hl,
    h.good.light a (fun _ ht => ht.1) ha pla gr (by tfast) ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    trop [ht.2, (g.depth _ ht.1).1]
  · intro t ht v hv
    change ‖v‖ < span δ at hv
    trop [hv, h.width, s.run.delay]
  · intro t ht he
    change ‖t - s.run.finish‖ * _ < _
    trop [g.extra _ ht he, s.run.delay]
  · exact fun _ ht => h.lapse hw.width ht.1 (by trop [s.run.delay])
  · intro i hi
    exact h.anchor hw.width ha.1 (LineExtensionBound.const _ _).filed
      (fun _ _ => by trop [s.run.speed hi]) (by trop [s.run.delay, s.run.rate])

end Scene.Wide

/-- Book for plane payment. Empty reserve, as no tilted keys. -/
def Scene.piano (s : Scene) (l : Lattice) : Album :=
  ⟨book l s.run.scroll.beats, 0⟩

theorem piano_slow (s : Scene) {l : Lattice} (hl : l.Good) (c : Charge) :
    SlowBook s l c (s.piano l).book := by
  refine ⟨valid hl (slow _) _, ?_, fun _ _ he => (he rfl).elim⟩
  intro i hi j
  have e := (good hl (slow s.run.scroll.l)).pair hi
  let k := ((grid l s.run.scroll.beats).pair i).1
  change MovingDomain.LineExtensionBound _ (fun _ => if j = 3 then s.run.scroll.beats.rate k else 0) _
  have he : k ∈ s.run.scroll.beats.keys := e.1
  refine (LineExtensionBound.const _ _).mono ?_
  split
  · rw [s.run.speed he]; tfast
  · rw [norm_zero]; tfast

end Orders

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
