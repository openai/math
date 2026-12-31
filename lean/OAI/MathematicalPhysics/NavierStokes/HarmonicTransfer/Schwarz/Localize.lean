module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Source
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Taylor

/-!
# Localizing the jump solve

* The valley gives a tiny budget to switch **low** jumps.
* The world patch is decomposed in source variables. Moving
  the switch outward is a tiny expense.
* The meridian cutoff gives the wider rates on collar jets.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

open Filter Set Topology

variable [EmissionCurve]

section Core
variable {s : Segment} {x : Face}

/-! ## Low core estimates -/

theorem pace_zero (hx : x ∈ s.skin.dom) : 0 ∈ pace s x :=
  arc_cap hx.1.1 s.skin.zero_mem_cap

private theorem jet_trace {M} (hx : x ∈ s.skin.dom)
    {f : TrigonometricField s.skin.sky} (hf : JetBound (slant s x) f (x, 0) M) :
    JetBound (pace s x) (s.column.tr f) x M := by
  exact TrigonometricField.jet_slice hx Column.height_zero hf
    (fun _ hy => ⟨hy, Column.heightTile.zero_mem_cap⟩)

theorem pace_axial (hx : x ∈ s.skin.dom) {v} (hv : v ∈ pace s x) :
    ‖v.1.2‖ ≤ buffer := le_trans hv.1.2 (stride_le hx.1.1)

section
variable [Params] [FarApart] [EmissionCurve.Props]

/-- Self-stability of joint widths in the overlap; for interpolation. -/
private theorem valley_leap {P} : JetStep {x ∈ s.zone Valley | pace s x = P} P := by
  rintro y ⟨⟨hy0, hy⟩, rfl⟩ v hv r hr hr'
  have ht := hy0.1.1
  obtain ⟨d, hd, g⟩ := s.jetStep _ ht v.1.1 (le_trans hv.1.1 (Segment.t_inv ht).le) r hr hr'
  refine ⟨d, hd, fun a ha => ?_⟩
  let z := y + a • v
  have small := (dc_norm_step ha).trans (hd.trans_le hr'.le)
  have hu : z.1.1 ∈ s.tile.dom := g _ ha
  have h1 : ‖z.1.1 - y.1.1‖ ≤ beats s y.1.1 := by
    simpa [z] using um_mul_left small hv.1.1
  have h2 : ‖z.1.2 - y.1.2‖ ≤ buffer := by
    have hv' : ‖v.1.2‖ ≤ buffer := le_trans hv.1.2 (stride_le ht)
    simpa [z] using um_mul_left small hv'
  have hz := (broad_valley.iff h2).mp hy
  refine ⟨⟨s.skin_mem.mpr hu, hz⟩, ?_⟩
  change pace s z = _
  simp only [pace, arc, beats, stride_far hu hz.2, stride_far ht hy.2,
    Segment.far_shift ht h1 h2, Segment.t_shift ht h1]

omit [EmissionCurve.Props] in
private theorem pace_cap (hx : x ∈ s.skin.dom) : pace s x ⊆ Frame.z ⁻¹' EmissionCurve.cap :=
  fun _ h => (pace_axial hx h).trans (by tfast)

theorem neck_R (hx : x ∈ s.zone Core) : JetBound (pace s x) s.surface.R x 1 :=
  (((EmissionCurve.stamp_R _).jet hx.1).mono_set (pace_cap hx.1)).mono hx.2.norm_r.le

variable [PagesTheory]

private theorem jet_flux (hx : x ∈ s.zone Core) {a : s.Sky} {M}
    (h : Fine a x M) : JetBound (pace s x) (s.flux a) x M := by
  rw [Segment.flux_eq]
  have pos : 0 < EmissionCurve.span := by tfast
  have dz : JetBound (pace s x) (TrigonometricField.dz s.surface.Z) x 1 :=
    (((EmissionCurve.stamp_Z _).dz.jet hx.1).mono_set (pace_cap hx.1)).mono (div_self pos.ne').le
  have dr : JetBound (pace s x) (TrigonometricField.dz s.surface.R) x 1 :=
    (((EmissionCurve.stamp_R _).dz.jet hx.1).mono_set (pace_cap hx.1)).mono
      ((div_le_one pos).mpr (EmissionCurve.r_le _))
  have r := dz.mul (jet_trace hx.1 (h.r _ Column.height_zero))
  have z := dr.mul (jet_trace hx.1 (h.z _ Column.height_zero))
  exact ((neck_R hx).mul (r.sub z)).mono (by simp)

end

/-! ## Plain self jumps -/

abbrev loud := cost 5
abbrev tiny := cost (-1.78)

variable [ExRad] [Inflator]

/-- High jump pair. Compact. -/
abbrev edge (d : Delta) (s : Segment) := cut (d.highs s)

/-- Low jumps, only controlled in Core. -/
def body (d : Delta) : Source :=
  .triple (fun s => s.jumpP (d.bass s)) (fun s => s.jumpF (d.bass s)) 0

variable [InflateAPI] {d : Delta} {e : EchoEnd}

namespace Delta.Ready

theorem high_winds (h : d.Ready) (i) : Winds (fun s => d.highs s i) loud (cost 0.2) :=
  piece_winds (h.high i).toGood

theorem highs_eq_zero (h : d.Ready) (i) (s : Segment) :
    s.column.AirEq (s.zone Far) (d.highs s i) 0 :=
  high_zero (h.high i) s

variable [PagesTheory]

theorem edge_zero (h : d.Ready) (hx : x ∈ s.zone Far) :
    readPair x (cut (d.highs s)) = 0 :=
  cut_silent hx.1 fun i => airEq_iff.mp (h.highs_eq_zero i _) _ hx _ Column.height_zero

variable [Params] [EmissionCurve.Props]

theorem edge_twin (h : d.Ready) : Twin (edge d) :=
  cut_twin fun i => (h.high_winds i).chord

private theorem body_tuned (h : d.Ready) : (body d).Tuned := by
  have g : Twin (fun s => cut (d.bass s)) :=
    cut_twin fun i => (piece_winds (h.low i).toGood).chord
  rintro (_ | _ | _)
  · exact g.j
  · exact g.d
  · exact .zero

variable [FarApart]

theorem body_hum (h : d.Ready) (hx : x ∈ s.zone Core) :
    (body d).Hums s (pace s x) x loud := by
  have g (i) : Fine (d.bass s i) x loud := fine_low (h.low i) s _ hx
  have p (i) := jet_trace hx.1 ((g i).φ _ Column.height_zero)
  rintro (_ | _ | _)
  · exact ((p _).sub (p _)).mono (max_le le_rfl le_rfl)
  · exact ((jet_flux hx (g _)).sub (jet_flux hx (g _))).mono (max_le le_rfl le_rfl)
  · exact JetBound.zero (by tfast)

end Delta.Ready

variable [PagesTheory] [Params] [EmissionCurve.Props] [FarApart]

/-- In Valley the low jumps are tiny. Interpolate. -/
theorem Inlet.body_valley (h : Inlet d e) (hx : x ∈ s.zone Valley) :
    (body d).Hums s (pace s x) x tiny := by
  intro k
  refine TrigonometricField.reg _ |>.interp (B := loud) s.skin.isOpen (fun _ hy => hy.1.1)
    valley_leap ?_ ?_ _ ⟨hx, rfl⟩
  · intro y hy
    rw [← hy.2]
    exact h.ready.body_hum ⟨hy.1.1, hy.1.2.1⟩ k
  · intro y hy
    have split : readPair y (cut (d.both s)) = readPair y (cut (d.bass s)) := by
      rw [d.split, map_add]
      change readPair y (cut (d.bass s)) + readPair y (cut (d.highs s)) = _
      rw [h.ready.edge_zero ⟨hy.1.1, hy.1.2.2⟩, add_zero]
    have g := h.valley _ _ hy.1
    cases k
    · exact (congrArg (fun p => ‖p.1‖) split.symm).trans_le g.1
    · exact (congrArg (fun p => ‖p.2‖) split.symm).trans_le g.2
    · exact norm_zero.trans_le (by tfast)

end Core

/-!
## Three jumps

The world patch is

* the highs alone (compact),
* a master copy of the low self jumps with ample margin beyond switching,
* and a tiny leak correction, switching the master over to end jumps.

Low velocities will be treated by harmonic-through comparison with the
master in the entire core of interest; the leak costs tiny everywhere by
global jump estimates.

-/

section Decompose

variable {s : Segment} {x : Face}

/-- Central ball for comparison with self and correction. -/
abbrev court := scalePowerNorm 0.1042

private abbrev sw : ThroughLayer.Line := Segment.switch

private def out : ThroughLayer.Line := fun s => s.mask (ns 0.1045) 0

private def brush : ThroughLayer.Line := fun s => TrigonometricField.pd Face.ex s.switch * s.surface.R

/-- The end feed: correct the remainder because of the flux product rule. -/
private def feeder (e : EchoEnd) : Source :=
  .triple (sw * e.j) (sw * e.d0 - brush * e.d1) (sw * e.d1)

private theorem feeder_jump (e : EchoEnd) (s) :
    (feeder e).pair s = (s.switch * e.j s, s.switch * e.d s) := by
  refine Prod.ext rfl ?_
  simp only [feeder, Source.pair, Source.current, Source.triple, Pi.sub_apply, Pi.mul_apply,
    brush, sw, EchoEnd.d]
  rw [mul_left_comm s.surface.R, TrigonometricField.pd_mul]
  rw [mul_assoc, ← add_assoc, sub_add_cancel, mul_add]

private theorem trim_body [ExRad] [Inflator] (d : Delta) (w : ThroughLayer.Line) (s) :
    ((body d).trim w).pair s = (w s * s.jumpP (d.bass s), w s * s.jumpF (d.bass s)) := by
  refine Prod.ext rfl ?_
  simp [body, Source.pair, Source.trim, Source.triple, Source.current]

variable [Params] [FarApart] [EmissionCurve.Props]

private theorem out_valid : Segment.Admissible (ns 0.1045) :=
  ⟨EmissionCurve.per_pos, by tfast, by rw [EmissionCurve.norm_per]; tfast⟩

private theorem near_out (hx : x ∈ s.skin.dom) (hn : ‖bar x.1.2‖ ≤ court) :
    out s x = 0 := by
  apply s.mask_zero out_valid 0 hx
  rw [sub_zero]
  exact hn.trans_lt (by tfast)

private theorem far_out (hx : x ∈ s.skin.dom) (hn : ¬ Core x.1.2) :
    out s x = 1 := by
  apply s.mask_one out_valid 0 hx
  rw [sub_zero]
  exact lt_of_le_of_lt (by tfast) (not_le.mp hn)

private theorem chord_out : Plays out := Segment.chord_mask out_valid 0

private theorem jet_out (hx : x ∈ s.skin.dom) : JetBound (pace s x) (out s) x 1 :=
  (s.cjet_mask out_valid 0 hx).mono_set (fun _ hv => (pace_axial hx hv).trans (by tfast))

private theorem jet_sw (hx : x ∈ s.skin.dom) : JetBound (pace s x) s.switch x 1 :=
  (s.cjet_switch hx).mono_set (fun _ hv => (pace_axial hx hv).trans (by tfast))

omit [Params] [FarApart] [EmissionCurve.Props] in
private theorem brush_zero (hx : x ∈ s.skin.dom) {z : 𝓒}
    (h : ⇑s.switch =ᶠ[𝓝 x] fun _ => z) : ⇑(brush s) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [s.skin.isOpen.mem_nhds hx, h.eventuallyEq_nhds] with y hy he
  rw [brush, TrigonometricField.mul_apply,
    TrigonometricField.pd_germ hy he, dirDerivWithin_const, zero_mul]

private theorem jet_brush (hx : x ∈ s.skin.dom) : JetBound (pace s x) (brush s) x 1 := by
  by_cases h : Core x.1.2
  · have he : Face.ex ∈ pace s x :=
      ⟨⟨(pace_zero hx).1.1, norm_one.trans_le (stride_one hx.1.1)⟩, (pace_zero hx).2⟩
    exact ((TrigonometricField.jet_pd hx (jet_sw hx) he).mul (neck_R ⟨hx, h⟩)).mono (one_mul _).le
  · have hz : ⇑s.switch =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(broad_core.not.zone s).mem_nhds ⟨hx, h⟩] with y hy
      exact s.switch_one hy.1 (mt Mid.core hy.2)
    exact (JetBound.zero zero_le_one).congr (brush_zero hx hz)

private theorem feeder_slow {e : EchoEnd} (h : e.Valid) : Slow (feeder e) tiny where
  tuned := by
    have p := Segment.chord_switch
    rintro (_ | _ | _)
    · exact p.mul h.j.toChord
    · exact (p.mul h.d0.toChord).sub (((p.pd Face.ex).mul chord_R).mul h.d1.toChord)
    · exact p.mul h.d1.toChord
  hum s x hx := by
    by_cases hf : Far x.1.2
    · have pv : pace s x = s.farDirs x := arc_far hx.1.1 hf _
      have j {l : ThroughLayer.Line} (g : l.Fits tiny) : JetBound (pace s x) (l s) x tiny := by
        rw [pv]
        exact g.small _ _ hx
      rintro (_ | _ | _)
      · exact ((jet_sw hx).mul (j h.j)).mono (one_mul _).le
      · exact (((jet_sw hx).mul (j h.d0)).sub ((jet_brush hx).mul (j h.d1))).mono (by simp)
      · exact ((jet_sw hx).mul (j h.d1)).mono (one_mul _).le
    · have hz : ⇑s.switch =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(broad_far.not.zone s).mem_nhds ⟨hx, hf⟩] with y hy
        exact s.switch_zero hy.1 (mt Ends.far hy.2)
      refine Source.Silent.hums ?_ (by tfast)
      intro k
      filter_upwards [hz, brush_zero hx hz] with y hy hb
      cases k <;> simp [feeder, Source.triple, sw, hy, hb]

variable [ExRad] [Inflator]

/-- Center contribution to low sources (out to an enlarged switch). -/
@[no_expose] def master (d : Delta) : Source :=
  (body d).trim (1 - out)

/-- Adjust from enlarged switch to actual switch; add end feed. -/
@[no_expose] def leak (d : Delta) (e : EchoEnd) : Source :=
  (body d).trim (out - sw) + feeder e

/-- Low part of the switched data. -/
def mellow (d : Delta) (e : EchoEnd) : Source :=
  master d + leak d e

theorem master_court (d : Delta) (hx : x ∈ s.skin.dom) (hn : ‖bar x.1.2‖ ≤ court) :
    readPair x ((master d).pair s) = readPair x (cut (d.bass s)) := by
  rw [master, trim_body]
  simp [readPair, near_out hx hn, cut]

omit [Params] [FarApart] [EmissionCurve.Props] in
private theorem mellow_pair (d : Delta) (e : EchoEnd) (s) :
    (mellow d e).pair s =
      ((1 - s.switch) * s.jumpP (d.bass s) + s.switch * e.j s,
       (1 - s.switch) * s.jumpF (d.bass s) + s.switch * e.d s) := by
  rw [mellow, master, leak, Source.pair_add, Source.pair_add,
    trim_body, trim_body, feeder_jump]
  apply Prod.ext <;> simp only [Pi.sub_apply, Pi.one_apply, sw, Prod.fst_add, Prod.snd_add]
  all_goals rw [← add_assoc, ← add_mul, sub_add_sub_cancel]

theorem mellow_notch (d : Delta) (e : EchoEnd) (hx : x ∈ s.skin.dom) (hn : ¬ Ends x.1.2) :
    readPair x ((mellow d e).pair s) = readPair x (cut (d.bass s)) := by
  rw [mellow_pair]
  simp [readPair, cut, s.switch_zero hx hn]

variable [PagesTheory] [InflateAPI] {d : Delta} {e : EchoEnd}

namespace Inlet

/-- The decomposition. -/
theorem patch_eq (h : Inlet d e) (s) :
    patch d e s = (mellow d e).pair s + edge d s := by
  rw [mellow_pair, edge, patch, d.split, s.jumpP_add, s.jumpF_add]
  have g {f : TrigonometricField s.skin}
    (hf : ∀ x ∈ s.zone Far, f x = 0) (a b : TrigonometricField s.skin) :
      (1 - s.switch) * (a + f) + b = (1 - s.switch) * a + b + f := by
    have eq : (1 - s.switch) * f = f := by
      refine TrigonometricField.ext fun x hx => ?_
      by_cases he : Ends x.1.2
      · simp [hf x ⟨hx, he.far⟩]
      · simp [s.switch_zero hx he]
    rw [mul_add, eq, add_right_comm]
  exact Prod.ext
    (g (fun _ hx => congrArg Prod.fst (h.ready.edge_zero hx)) _ _)
    (g (fun _ hx => congrArg Prod.snd (h.ready.edge_zero hx)) _ _)

theorem leak_slow (h : Inlet d e) : Slow (leak d e) tiny := by
  refine Slow.add ⟨h.ready.body_tuned.trim (chord_out.sub Segment.chord_switch), ?_⟩
    (feeder_slow h.ends)
  intro s x hx
  by_cases hv : Valley x.1.2
  · exact (h.body_valley ⟨hx, hv⟩).trim (((jet_out hx).sub (jet_sw hx)).mono (by simp))
  refine (Source.silent_trim _ ?_).hums (by tfast)
  filter_upwards [(broad_valley.not.zone s).mem_nhds ⟨hx, hv⟩] with y hy
  change out s y - s.switch y = _
  by_cases hc : Core y.1.2
  · have hn : ¬ Ends y.1.2 := fun he => hy.2 ⟨hc, he.far⟩
    rw [near_out hy.1 ((not_le.mp hn).le.trans (by tfast)), s.switch_zero hy.1 hn, sub_self]
  · rw [far_out hy.1 hc, s.switch_one hy.1 (mt Mid.core hc), sub_self]

omit [PagesTheory] [InflateAPI] in
private theorem master_hum (hx : x ∈ s.skin.dom) {M} (hM : 0 ≤ M)
    (hh : Core x.1.2 → (body d).Hums s (pace s x) x M) :
    (master d).Hums s (pace s x) x M := by
  by_cases hc : Core x.1.2
  · exact (hh hc).trim (((JetBound.const 1).sub (jet_out hx)).mono (by simp))
  refine (Source.silent_trim _ ?_).hums hM
  filter_upwards [(broad_core.not.zone s).mem_nhds ⟨hx, hc⟩] with y hy
  exact sub_eq_zero.mpr (far_out hy.1 hy.2).symm

theorem master_slow (h : Inlet d e) : Slow (master d) loud where
  tuned := h.ready.body_tuned.trim (Chord.one.sub chord_out)
  hum _ _ hx := master_hum hx (by tfast) (fun hc => h.ready.body_hum ⟨hx, hc⟩)

theorem mellow_slow (h : Inlet d e) : Slow (mellow d e) loud :=
  h.master_slow.add (h.leak_slow.mono (by tfast))

theorem mellow_far (h : Inlet d e) (hx : x ∈ s.zone Far) :
    (mellow d e).Hums s (pace s x) x tiny :=
  (master_hum hx.1 (by tfast) (fun hc => h.body_valley ⟨hx.1, hc, hx.2⟩)).add
    (h.leak_slow.hum _ _ hx.1)

theorem twin (h : Inlet d e) : Twin (patch d e) := by
  rw [funext h.patch_eq]
  exact h.mellow_slow.tuned.twin.add h.ready.edge_twin

end Inlet
end Decompose

/-!
## Localized jump estimates

Low jump operators preserve the required widths along the rail.
Decompose data around one meridian coordinate by a fixed spatial
cutoff, using the inactive sky estimate for the tail (zero jump data
in range). For valuation-small data in far regions we get small
velocity jets on the far sky as well.

-/

open EmissionCurve.Shoal

variable {s : Segment}

/-- Air jet at improved directions on a station. -/
structure TopAt (a : s.Sky) (p : Face) (h : 𝓡) (L M : ℝ) : Prop where
  φ : JetBound (slant s p) a.φ (p, h) L
  v : a.v.All (fun g : TrigonometricField s.skin.sky => JetBound (slant s p) g (p, h) M)

private theorem to_top {a : s.Sky} {p h W L M L' M'}
    (g : SkyBound a (p, h) (pulse s p.1.1) W yaw L M)
    (lo : stride s p.1.1 p.1.2 ≤ W) (hl : L ≤ L') (hm : M ≤ M') :
    TopAt a p h L' M' := by
  have sub : slant s p ⊆ box (pulse s p.1.1) W yaw ×ˢ rad base :=
    fun _ k => ⟨⟨⟨k.1.1.1, le_trans k.1.1.2 lo⟩, k.1.2⟩,
      (show ‖_‖ < Column.reach from k.2).le.trans (by tfast)⟩
  exact ⟨(g.φ.mono_set sub).mono hl, g.v.mono (fun _ u => (u.mono_set sub).mono hm)⟩

private theorem TopAt.add {a b : s.Sky} {p h L M}
    (ha : TopAt a p h L M) (hb : TopAt b p h L M) :
    TopAt (a + b) p h L M where
  φ := (ha.φ.add hb.φ).mono (max_le le_rfl le_rfl)
  v := ⟨(ha.v.r.add hb.v.r).mono (max_le le_rfl le_rfl),
    (ha.v.z.add hb.v.z).mono (max_le le_rfl le_rfl),
    (ha.v.a.add hb.v.a).mono (max_le le_rfl le_rfl)⟩

variable [Params] [EmissionCurve.Props]
variable {t x : 𝓡} {R m : ℝ} {c : Source}

/-! ### Base charges -/

abbrev big := cost 6
abbrev small := cost (-1.7)

variable {T : Set 𝓡} {W : ℝ} {z : AsymptoticVector3}

theorem sea_pot (g : c.Wallet s t T W m) (ht : t ∈ s.tile.dom) (hz : z ∈ domain) :
    ‖(EmissionCurve.sea t z (c.pair s)).1‖ ≤ m :=
  let ⟨_, h⟩ := EmissionCurve.SolveTheory.clear_iff.mpr hz
  (EmissionCurve.JumpSolver.sea_bound g ht h).φ.norm

theorem sea_tiny (g : c.Wallet s t T W tiny) (ht : t ∈ s.tile.dom) (hz : z ∈ domain) :
    ‖(EmissionCurve.sea t z (c.pair s)).2‖ ≤ small := by
  obtain ⟨_, h⟩ := EmissionCurve.SolveTheory.clear_iff.mpr hz
  have l : base ≤ min W yaw := le_min g.widths.xsmall g.widths.asmall
  exact (EmissionCurve.JumpSolver.sea_bound g ht h).v.norm.trans
    ((div_le_div_of_nonneg_left (by tfast) (by tfast) l).trans (by tfast))

private theorem debit {W M} (lo : yaw ≤ W) (hm : 0 ≤ m) (hg : m / yaw ≤ M) :
    m / scale W yaw x ≤ M :=
  (div_le_div_of_nonneg_left hm (by tfast)
    (le_min lo (le_mul_of_one_le_left (by tfast) (EmissionCurve.one_le_r _)))).trans hg

/-! ### Split a jump source by meridian cutoff -/

/-- A source decomposition, for estimates at time t, centered at x. -/
structure Bisect (s : Segment) (t x : 𝓡) (R : ℝ) (c : Source) (m : ℝ)
    (a b : Source) : Prop where
  eqn : c = a + b
  near : a.Wallet s t (pulse s t) (stride s t x) m
  far : b.Wallet s t (pulse s t) yaw loud
  tail : b.Tuned
  silence : ∀ y ∈ s.skin.dom, ‖bar (y.1.2 - x)‖ < R → b.Silent s y

private theorem cont_chord (x : 𝓡) : Continuous fun y : Face => ‖bar (y.1.2 - x)‖ := by
  simp_rw [← EmissionCurve.Track.chord_cbar]
  have hp : Continuous EmissionCurve.pos :=
    continuousOn_univ.mp (EmissionCurve.regular_r.prod EmissionCurve.regular_z).continuousOn
  exact ((hp.comp continuous_fst.snd).sub continuous_const).norm

variable [FarApart]

theorem Slow.speed (g : Slow c tiny) {p : Face} (hp : p ∈ s.skin.dom)
    (i) {h} (hh : h ∈ Column.heightTile.dom) :
    ‖(readAir p h (sprays (c.pair s) i)).v‖ ≤ small := by
  have ht := hp.1.1
  have v := (EmissionCurve.JumpSolver.sky_bound i (g.wallet ht) ht p.1.2 p.2 h hh).v
  exact le_trans (max_le v.r.norm (max_le v.z.norm v.a.norm))
    (debit le_rfl (by tfast) (by tfast))

/-- If the budget `m` holds near a station, localize *all tracks*
on an admissible width. This does not multiply flux as-is, but the
far source has no jumps nearby. -/
private theorem Slow.bisect (h : Slow c loud) (ht : t ∈ s.tile.dom)
    (lo : stride s t x ≤ R) (hi : R ≤ buffer) (hm : 0 ≤ m)
    (hc : ∀ y, ‖bar (y - x)‖ ≤ R → stride s t y = stride s t x ∧
      ∀ a, c.Hums s (pace s ((t, y), a)) ((t, y), a) m) :
    ∃ a b, Bisect s t x R c m a b := by
  obtain ⟨r, rfl⟩ := exists_norm_col_eq ((zero_lt_one.trans_le (stride_one ht)).trans_le lo)
  have can : Segment.Admissible r := ⟨EmissionCurve.per_pos,
    le_trans (by tfast) ((stride_one ht).trans lo),
    hi.trans_lt (by rw [EmissionCurve.norm_per]; tfast)⟩
  let l : ThroughLayer.Line := fun s => s.mask r x
  have hl : Plays l := Segment.chord_mask can x
  have tay := h.tuned.trim hl
  have hlo : yaw ≤ stride s t x := le_trans (by tfast) (stride_one ht)
  refine ⟨c.trim (1 - l), c.trim l, Source.trim_split _ _,
    ?_, ?_, tay, ?_⟩
  · refine (h.tuned.trim (Chord.one.sub hl)).wallet ht
      (ranges (pulse_zero ht) hlo (stride_le ht)) (fun y a => ?_)
    have hy : ((t, y), a) ∈ s.skin.dom := s.skin_mem.mpr ht
    by_cases hw : ‖bar (y - x)‖ ≤ ‖r‖
    · obtain ⟨he, g⟩ := hc y hw
      rw [← he]
      refine (g a).trim (?_ : JetBound (pace s ((t, y), a)) ((1 - l) s) _ _)
      exact ((JetBound.const 1).sub ((s.cjet_mask can x hy).mono_set
        (fun _ k => le_trans k.1.2 (he.trans_le lo)))).mono (by simp)
    · refine (Source.silent_trim _ ?_).hums hm
      filter_upwards [s.skin.isOpen.mem_nhds hy,
        (cont_chord x).continuousAt (lt_mem_nhds (not_le.mp hw))] with z hz hz'
      exact sub_eq_zero.mpr (s.mask_one can x hz hz').symm
  · refine tay.wallet ht (ranges (pulse_zero ht) le_rfl (by tfast)) (fun y a => ?_)
    exact (h.base ht y a).trim ((s.cjet_mask can x (s.skin_mem.mpr ht)).mono_set
      (fun _ k => le_trans k.1.2 (hlo.trans lo)))
  · intro y hy hw
    refine Source.silent_trim _ ?_
    filter_upwards [s.skin.isOpen.mem_nhds hy,
      (cont_chord x).continuousAt (gt_mem_nhds hw)] with z hz hz'
    exact s.mask_zero can x hz hz'

private theorem Slow.bisect_here (h : Slow c loud) (ht : t ∈ s.tile.dom) (x : 𝓡) :
    ∃ a b, Bisect s t x (stride s t x) c loud a b :=
  h.bisect ht le_rfl (stride_le ht) (by tfast) (fun _ hy =>
    ⟨stride_adj ht hy, fun _ => h.hum _ _ (s.skin_mem.mpr ht)⟩)

/-- At the chosen station and time, use the near data with local stride;
the far data have a margin `R`, thus also allow the same jet directions
and in fact gain `1/R` on velocity. -/
private theorem Bisect.sky {a b} (g : Bisect s t x R c m a b)
    (ht : t ∈ s.tile.dom) (lo : stride s t x ≤ R) (hi : R ≤ buffer) (hm : 0 ≤ m)
    (hg : m ≤ loud) {M} (gl : loud / R ≤ M) (gm : m / yaw ≤ M)
    (i α) {h} (hh : h ∈ Column.heightTile.dom) :
    TopAt (sprays (c.pair s) i) ((t, x), α) h loud M := by
  have st (y) (hy : ‖y - x‖ < R) (θ) : b.Silent s ((t, y), θ) :=
    g.silence _ (s.skin_mem.mpr ht) ((norm_cbar_le ..).trans_lt hy)
  have yawn : yaw ≤ stride s t x := le_trans (by tfast) (stride_one ht)
  rw [g.eqn, Source.pair_add, sprays_add]
  exact TopAt.add
    (to_top (EmissionCurve.JumpSolver.sky_bound i g.near ht _ _ _ hh) le_rfl hg (debit yawn hm gm))
    (to_top (EmissionCurve.JumpSolver.inactive i g.far ht (le_trans (by tfast) (yawn.trans lo))
      (hi.trans (by tfast)) (fun y hy θ => st y hy θ _)
      (fun y hy θ => st y hy θ _) (fun y hy θ => (st y hy θ).current)
      (fun _ _ _ => Eventually.of_forall fun _ => rfl) α h hh) lo le_rfl gl)

theorem Slow.sky (g : Slow c loud) {p : Face} (hp : p ∈ s.skin.dom)
    (i) {h} (hh : h ∈ Column.heightTile.dom) :
    TopAt (sprays (c.pair s) i) p h loud big := by
  have ht := hp.1.1
  obtain ⟨_, _, b⟩ := g.bisect_here ht p.1.2
  exact b.sky ht le_rfl (stride_le ht) (by tfast) le_rfl
    ((div_le_self (by tfast) (stride_one ht)).trans (by tfast)) (by tfast) _ _ hh

variable [PagesTheory] [ExRad] [Inflator] [InflateAPI]

theorem Inlet.bisect_far {d e} (h : Inlet d e) (ht : t ∈ s.tile.dom) (hx : Far x) :
    ∃ a b, Bisect s t x buffer (mellow d e) tiny a b :=
  h.mellow_slow.bisect ht (stride_le ht) le_rfl (by tfast)
    (fun _ hy => ⟨stride_far_adj ht hx hy,
      fun _ => h.mellow_far ⟨s.skin_mem.mpr ht, (far_adj hy).mp hx⟩⟩)

theorem Inlet.sky_far {d e} (g : Inlet d e) {p : Face} (hp : p ∈ s.zone Far)
    (i) {h} (hh : h ∈ Column.heightTile.dom) :
    TopAt (sprays ((mellow d e).pair s) i) p h loud small := by
  have ht := hp.1.1.1
  obtain ⟨_, _, b⟩ := g.bisect_far ht hp.2
  exact b.sky ht (stride_le ht) le_rfl (by tfast) (by tfast) (by tfast) (by tfast) _ _ hh

end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
