module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gauge.SolutionsFromReducedData
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Span.Integrate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Frequency
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Gauge

open Analysis.AsymptoticField Set ThroughLayer Segment ExteriorPotential Packet
open scoped FastPack

/-!
## Low rates and high localization for the gauge

The `Sig` predicate only controls rates for low labels. This is enough
to build the pressure jump, even around the change of rate between
focusing and emission. To build the time primitive we ask rates for
both components of its differential. No quasi-monotonicity of the
axial rate in time is needed.
-/

public section

open Filter Topology

variable [Scale] {s : Segment} {p q : Sheet s.tile} {A B : ℝ}

namespace Sig

theorem mono (h : Sig s p A) (le : A ≤ B) : Sig s p B :=
  {h with bound := h.bound.trans le}

theorem add (h : Sig s p A) (k : Sig s q B) : Sig s (p + q) (max A B) where
  bound := um_add' h.bound k.bound
  real := by rw [star_add, h.real, k.real]
  time hi := (h.time hi).add (k.time hi)
  space hi := (h.space hi).add (k.space hi)
  high hi x hx hz := by
    rw [Pack.add_apply, TrigonometricField.add_apply, h.high hi x hx hz, k.high hi x hx hz, add_zero]

theorem neg (h : Sig s p A) : Sig s (-p) A where
  bound := (norm_neg _).trans_le h.bound
  real := by rw [star_neg, h.real]
  time hi := (h.time hi).neg
  space hi := (h.space hi).neg
  high hi x hx hz := by rw [Pack.neg_apply, TrigonometricField.neg_apply, h.high hi x hx hz, neg_zero]

theorem sub (h : Sig s p A) (k : Sig s q B) : Sig s (p - q) (max A B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem plus (h : Sig s p A) (k : Sig s q A) : Sig s (p + q) A :=
  (h.add k).mono (max_le le_rfl le_rfl)

theorem minus (h : Sig s p A) (k : Sig s q A) : Sig s (p - q) A :=
  (h.sub k).mono (max_le le_rfl le_rfl)

theorem smul (h : Sig s p A) (c : 𝓡) : Sig s (c • p) (‖c‖ * A) where
  bound := (norm_smul ..).trans_le (mul_le_mul_of_nonneg_left h.bound (norm_nonneg _))
  real := by rw [star_smul, star_trivial, h.real]
  time hi := by rw [← algebraMap_smul 𝓒 c]; exact (h.time hi).smul _
  space hi := by rw [← algebraMap_smul 𝓒 c]; exact (h.space hi).smul _
  high hi x hx hz := by rw [Pack.smul_apply,
    TrigonometricField.smul_apply, h.high hi x hx hz, smul_zero]

theorem one : Sig s 1 1 where
  bound := by simp
  real := star_one _
  time _ := by
    rw [Pack.one_apply]
    split
    · exact .one (fun _ h => (s.rate_t_slab.pos _ h).le)
    · exact .zero
  space _ := by
    rw [Pack.one_apply]
    split
    · exact .one (fun _ h => (s.rate_z_slab.pos _ h).le)
    · exact .zero
  high hi _ _ _ := by
    rw [Pack.one_apply, ite_eq_right (by rintro rfl; exact hi Label.low_zero)]
    rfl

theorem high_germ (h : Sig s p A) {i} (hi : ¬Label.low i)
    {x} (hx : x ∈ s.slab.dom) (hz : scalePowerNorm 0.09 ≤ ‖x.2‖) :
    (p i : _ → 𝓒) =ᶠ[𝓝 x] fun _ => 0 := by
  have o : IsOpen {x : 𝓡 × 𝓡 | scalePowerNorm 0.09 ≤ ‖x.2‖} :=
    (show IsOpen {z : 𝓡 | scalePowerNorm 0.09 ≤ ‖z‖} by
      simpa only [Metric.ball, Set.compl_ofPred, dist_zero_right, not_lt] using
        (IsUltrametricDist.isClosed_ball (0 : 𝓡)
          (scalePowerNorm 0.09)).isOpen_compl).preimage continuous_snd
  filter_upwards [o.mem_nhds hz, s.slab.isOpen.mem_nhds hx] with y hz hy
  exact h.high hi y hy hz

private theorem high_dz (h : Sig s p A) {i} (hi : ¬Label.low i)
    {x} (hx : x ∈ s.slab.dom) (hz : scalePowerNorm 0.09 ≤ ‖x.2‖) :
    TrigonometricField.dz (p i) x = 0 := by
  rw [TrigonometricField.dz, TrigonometricField.pd_apply _ _ hx,
    dirDerivWithin, fderivWithin_univ, (h.high_germ hi hx hz).fderiv_eq]
  simp

theorem gz (h : Sig s p A) : Sig s (Packet.gz p) (‖K‖ * A) where
  bound := (gz_bound _).trans (mul_le_mul_of_nonneg_left h.bound (norm_nonneg _))
  real := by rw [← gz_star, h.real]
  time hi := by
    rw [gz_apply]
    split
    · exact (h.time hi).smul _
    · exact (h.time hi).pd s.rate_t_slab _
  space hi := by
    rw [gz_apply]
    split
    · exact (h.space hi).smul _
    · exact (h.space hi).pd s.rate_z_slab _
  high hi x hx hz := by
    rw [gz_apply]
    split
    · rw [TrigonometricField.smul_apply, h.high hi x hx hz, smul_zero]
    · exact h.high_dz hi hx hz

theorem red (h : Sig s p A) : Sig s (Packet.red p) (‖K‖ * A) where
  bound := (red_bound _).trans (mul_le_mul_of_nonneg_left h.bound (norm_nonneg _))
  real := by rw [← red_star, h.real]
  time hi := by
    rw [red_apply]
    split
    · exact ((h.time hi).pd s.rate_t_slab _).smul _
    · exact h.time hi
  space hi := by
    rw [red_apply]
    split
    · exact ((h.space hi).pd s.rate_z_slab _).smul _
    · exact h.space hi
  high hi x hx hz := by
    rw [red_apply]
    split
    · rw [TrigonometricField.smul_apply, h.high_dz hi hx hz, smul_zero]
    · exact h.high hi x hx hz

end Sig

/-! ### Time primitive -/

theorem start_mem : FocusingFixedPoint.start ∈ s.tile.dom := by
  rw [← s.lo]
  exact s.win.lo_mem

theorem sig_of_derivatives {C} (hq : Sig s q A) (init : Sync {FocusingFixedPoint.start} p q)
    (ht : Sig s (dt p) B) (hz : Sig s (dz p) C) :
    Sig s p (max A (‖Dawn‖ * B)) where
  time hi := .of_pd (by tfast) (fun _ hx => t_lo hx.1) (ht.time hi)
  space hi := .of_pd (by tfast) (fun _ hx => z_lo hx.1) (hz.space hi)
  bound := by rw [← s.length]; exact s.win.norm_of_dt start_mem init hq.bound ht.bound
  real := s.win.eq_of_dt start_mem
    ((show Sync _ (star p) q by simpa only [hq.real] using init.star).trans init.symm
      (fun _ h _ _ => h))
    ((pd_star Frame.et p).trans ht.real)
  high hi := by
    intro ⟨t, z⟩ hx hz
    have hm : (FocusingFixedPoint.start, z) ∈ s.slab.dom := ⟨start_mem, trivial⟩
    rw [s.win.ftc start_mem hx.1, init _ _ hm hm rfl, hq.high hi _ hm hz, zero_add,
      s.win.anti_apply start_mem hx.1]
    refine (intervalIntegral_congr (g := fun _ => 0) ?_).trans (by simp)
    exact fun u hu => ht.high hi (u, z)
      ⟨s.win.ordConnected.uIcc_subset start_mem hx.1 hu, trivial⟩ hz

end

/-! ## Jump -/

open scoped FastAv

section
variable [Scale] [Vacuum]

namespace Docket

section
variable (d : Docket) (s : Segment)

abbrev g (e : Side) := (d.wall s).flat (d.base s) e

/-- Incoming potential, incremented up to graph. -/
def inGraph (e : Side) := d.H s e + (d.wall s).rise (d.base s) e

/-- Jump on graph, without the new flat-potentials. -/
def inc := d.inGraph s .inner - d.inGraph s .outer

/-- Target for reduced jump on graph. -/
def reduced :=
  (d.wall s).pot (d.base s) .inner - (d.wall s).pot (d.base s) .outer

/-- Target for ordinary time derivative of the raw jump. -/
def rhs :=
  ((d.wall s).bern (d.base s) .inner - (d.wall s).bern (d.base s) .outer
    + (d.wall s).G - (d.wall s).R) - U • gz (d.reduced s)

/-- Raw potential jump on graph. -/
def jump := s.win.gauge FocusingFixedPoint.start (d.inc s) (d.rhs s)

/-- New raw potentials on the flat surfaces. -/
def added : Side → Sheet s.tile
  | .outer => flatPotOut (d.g s .outer)
  | .inner => flatPotOut (d.g s .outer) + (d.jump s - d.inc s)

theorem dt_jump : dt (d.jump s) = d.rhs s := s.win.dt_gauge start_mem

theorem start_jump : Sync {FocusingFixedPoint.start} (d.jump s) (d.inc s) :=
  s.win.start_gauge start_mem

end

namespace Fit

variable {d : Docket} (h : d.Fit)
include h

theorem red_rhs (s) : red (d.rhs s) = dt (d.reduced s) := by
  rw [rhs, map_sub, red.map_smul_of_tower, red_gz, map_sub, ← h.gap, map_add, map_sub,
    ContinuationToEmission.Wall.gap, ContinuationToEmission.Wall.pressure_eq,
      ContinuationToEmission.Wall.pressure_eq, reduced, map_sub,
    smul_sub, map_sub]
  abel

section

theorem reduced_eq (s) :
    d.reduced s = red (d.inc s)
      + (flatPot .inner (d.g s .inner) - flatPot .outer (d.g s .outer)) := by
  simp only [g, reduced, ContinuationToEmission.Wall.pot_eq,
    inc, inGraph, map_sub, map_add, (h.anchors _).fits]
  abel

variable [SliceAPI]

theorem red_inc (s) :
    Sync {t | Overlap t} (red (d.inc s)) (d.reduced s) := by
  rw [h.reduced_eq]
  have k (e) := ((h.anchors s).flat e).symm.flatPot e
  simpa only [map_zero, sub_self, add_zero] using
    (Sync.refl (f := red (d.inc s))).add ((k .inner).sub (k .outer))

theorem red_jump (s) : red (d.jump s) = d.reduced s :=
  s.win.red_gauge start_mem
    ((h.red_inc s).mono (singleton_subset_iff.mpr Overlap.start)) (h.red_rhs s)

theorem dz_jump (s) : dz (d.jump s) = gz (d.reduced s) := by
  rw [← h.red_jump, gz_red]

attribute [local instance] SliceAPI.operators

theorem red_added (s e) : red (d.added s e) = flatPot e (d.g s e) := by
  cases e with
  | outer => exact red_flatPotOut _
  | inner =>
    rw [added, map_add, map_sub, red_flatPotOut, h.red_jump, h.reduced_eq]
    abel

omit h [SliceAPI] in
theorem defect (s) (Pi Po : Sheet s.tile) {j}
    (hj : Pi + (d.wall s).rise (d.base s) .inner
      - (Po + (d.wall s).rise (d.base s) .outer) = j) :
    (d.wall s).raw (d.base s) .inner Pi + (d.wall s).G - (d.wall s).raw (d.base s) .outer Po
    - (d.wall s).R =
    d.rhs s - dt j + U • (gz (d.reduced s) - dz j) := by
  rw [← hj, rhs, ContinuationToEmission.Wall.raw,
    ContinuationToEmission.Wall.raw, map_sub, map_sub, smul_sub, smul_sub]
  abel

theorem complete (s) : Complete univ (d.wall s) (d.base s)
    (fun e => d.incoming s e + (d.added s e, red (d.g s e))) where
  flux e := Sync.of_eq (add_comm _ _)
  pot e := .of_eq (by
    change red (d.H s e + d.added s e) = _
    rw [map_add, (h.anchors _).fits, h.red_added]
    exact add_comm ..)
  pressure := .of_eq (by
    rw [← sub_eq_zero, defect (j := d.jump s), d.dt_jump, h.dz_jump,
      sub_self, sub_self, smul_zero, add_zero]
    change d.H s .inner + d.added s .inner + (d.wall s).rise (d.base s) .inner -
      (d.H s .outer + d.added s .outer + (d.wall s).rise (d.base s) .outer) = d.jump s
    rw [added, added, inc, inGraph, inGraph]
    abel)

theorem seam_jump (s) : Sync {t | Overlap t} (d.jump s) (d.inc s) := by
  refine s.win.sync_of_dt start_mem start_mem
    ⟨fun _ _ _ hy _ hz => Overlap.mono hy hz.2⟩ Overlap.start
    (d.start_jump s) ?_
  have hd := (h.red_inc s).symm.gz
  rw [gz_red] at hd
  have hq := (h.anchors s).seam.sub Sync.refl (f' := (d.wall s).R)
  rw [defect (j := d.inc s) s (d.H s .inner) (d.H s .outer) rfl, sub_self] at hq
  have he := ((Sync.refl (f := d.rhs s - dt (d.inc s))).add
    ((hd.sub Sync.refl (f' := dz (d.inc s))).smul U)).symm.left hq
  rw [sub_self, smul_zero, add_zero] at he
  rw [d.dt_jump]
  simpa only [sub_add_cancel, zero_add] using he.add (Sync.refl (f := dt (d.inc s)))

theorem blank_added (s e) : Sync {t | Overlap t} (d.added s e) (0 : Sheet s.tile) := by
  have k := ((h.anchors s).flat .outer).flatPotOut
  rw [map_zero] at k
  cases e with
  | outer => exact k
  | inner =>
    rw [added]
    simpa only [sub_self, add_zero] using k.add
      ((h.seam_jump s).sub (Sync.refl (f := d.inc s)))

end

section
variable [SliceAPI]

theorem sync_g (e) : Sync {t | Early t} (d.g pre e) (d.g full e) :=
  h.wall.flat h.base (h.valid _) (h.valid _) isOpen_early e

theorem sync_added (e) : Sync {t | Early t} (d.added pre e) (d.added full e) := by
  have out := (h.sync_g .outer).flatPotOut
  cases e with
  | outer => exact out
  | inner =>
    have rise := h.wall.rise h.base (h.valid _) (h.valid _) isOpen_early
    have bern := h.wall.bern h.base (h.valid _) (h.valid _) isOpen_early
    have pot := h.wall.pot h.base (h.valid _) (h.valid _) isOpen_early
    have hi : Sync {t | Early t} (d.inc pre) (d.inc full) :=
      ((h.H .inner).add (rise _)).sub ((h.H .outer).add (rise _))
    refine out.add (Sync.sub ?_ hi)
    change Sync _ (d.jump pre) (d.jump full)
    have ht := Overlap.start.early
    refine pre.win.sync_of_dt start_mem start_mem
      ⟨fun _ _ _ hy _ hz => Early.mono hy hz.2⟩ ht
      ((d.start_jump pre).left ((hi.mono (singleton_subset_iff.mpr ht)).right
        (d.start_jump full).symm)) ?_
    rw [dt_jump, dt_jump]
    exact ((((bern .inner).sub (bern .outer)).add (h.wall .G)).sub (h.wall .defect)).sub
      (((pot .inner).sub (pot .outer)).gz.smul U)
end

theorem sig_added [SliceAPI] (s e) : Sig s (d.added s e) (cost 4) := by
  have a := h.ask s
  have out := a.out.toSig.mono (show _ ≤ cost 4 by tfast)
  cases e with
  | outer => exact out
  | inner =>
    have hi : Sig s (d.inc s) (cost 4) := by
      rw [inc, inGraph, inGraph, add_sub_add_comm]
      exact (h.anchors s).jump.plus (((a.rise .inner).toSig.minus (a.rise .outer).toSig).mono
        (by tfast))
    have hz : Sig s (gz (d.reduced s)) (cost 1) :=
      ((a.pot .inner).toSig.minus (a.pot .outer).toSig).gz.mono (by tfast)
    have ht : Sig s (dt (d.jump s)) (cost 2) := by
      rw [d.dt_jump]
      exact (((((a.bern .inner).toSig.minus (a.bern .outer).toSig).plus a.G.toSig).mono
        (by tfast)).minus a.R.toSig).minus ((hz.smul U).mono (by tfast))
    rw [← h.dz_jump] at hz
    exact out.plus (((sig_of_derivatives hi (d.start_jump s) ht hz).mono
      (max_le le_rfl (by tfast))).minus hi)

end Fit

end Docket

/-! ### Disc -/

public section
variable {τ : Tile 𝓡}

/-- Family of valid walls. -/
structure Family (w : 𝓡 → ContinuationToEmission.Wall τ)
    (a : 𝓡 → ContinuationToEmission.Base τ) : Prop where
  wDisc : Disc w
  aDisc : Disc a
  valid : ∀ z, ‖z‖ < 1 → (w z).Valid (a z)

omit [Vacuum] in
private theorem adv {f : 𝓡 → Sheet τ} (h : Disc f) :
    Disc (fun z => dt (f z) + U • dz (f z)) :=
  (Asymptotic.Disc.pmap h dt).add ((Disc.const U).smul (Asymptotic.Disc.pmap h dz))

namespace Family

variable {w : 𝓡 → ContinuationToEmission.Wall τ} {a} (h : Family w a)
include h

omit [Vacuum] in
theorem y (e) : Disc (fun z => (w z).y (a z) e) := by
  have b := (h.aDisc.apply .y).add (Asymptotic.Disc.pmap (h.wDisc.apply .X) red)
  cases e with
  | outer => exact b
  | inner => exact b.sub (h.wDisc.apply .N)

variable [FrameCap (τ.prod zTile)]

omit [Vacuum] in
private theorem incident (e) :
    IncOutputs fun g => Disc fun z => g ((w z).y (a z) e) ((a z).p e) ((a z).W e) :=
  inc_disc (h.y e) (h.aDisc.apply _) (h.aDisc.apply _) (fun z hz => h.valid z hz e)

omit [Vacuum] in
private theorem f (e) : Disc (fun z => (w z).f (a z) e) := by
  have x := h.wDisc.apply .X
  have n := h.wDisc.apply .N
  have j := h.wDisc.apply .J
  refine (((h.aDisc.apply (.f e)).add (adv x)).add
    (show Disc (fun z => if e = .inner then ContinuationToEmission.current
      (w z).N (w z).J else 0) from ?_)
    ).add (h.incident e).incCorr
  split_ifs
  · exact ContinuationToEmission.disc_current n j
  · exact Disc.const _

variable [Global]

private theorem selfFields (e) :
    Outputs fun g => Disc fun z => g ((w z).y (a z) e) ((w z).f (a z) e) :=
  all_disc (h.y e) (h.f e) (fun z hz => h.valid z hz e)

theorem rise (e) : Disc (fun z => (w z).rise (a z) e) :=
  ((h.selfFields e).intVel e .w).add ((h.incident e).incInt .w)

theorem flat (e) : Disc (fun z => (w z).flat (a z) e) :=
  (h.selfFields e).cvt e

theorem pot (e) : Disc (fun z => (w z).pot (a z) e) :=
  ((h.selfFields e).pot e).add (h.incident e).incPot

theorem bern (e) : Disc (fun z => (w z).bern (a z) e) := by
  have v (i) : Disc (fun z => (w z).vel (a z) e i) :=
    ((h.selfFields e).vel e i).add ((h.incident e).incVel i)
  exact bernTerm_disc (h.y e) v

theorem raw (e) {p} (dp : Disc p) :
    Disc (fun z => (w z).raw (a z) e (p z)) := by
  have d := dp.add (h.rise e)
  exact (adv d).neg.add (h.bern e)

end Family

end

namespace Docket

variable [Global]

/-! #### Disc for the new flat potentials -/

theorem disc_pair {d : 𝓡 → Docket} (hd : Disc d) (hv : ∀ z, ‖z‖ < 1 → (d z).Fit)
    (s : Segment) (e : Side) :
    Disc (fun z => (d z).g s e) ∧ Disc (fun z => (d z).added s e) := by
  have h : Family (fun z => (d z).wall s) (fun z => (d z).base s) :=
    ⟨hd.fst.apply s, hd.snd.fst.apply s, fun z hz => (hv z hz).valid _⟩
  refine ⟨h.flat e, ?_⟩
  have out := Asymptotic.Disc.pmap (h.flat .outer) flatPotOut
  cases e with
  | outer => exact out
  | inner =>
    have ig (e) : Disc (fun z => (d z).inGraph s e) :=
      ((hd.snd.snd.apply e).apply s).add (h.rise e)
    have inc : Disc (fun z => (d z).inc s) := (ig _).sub (ig _)
    have phi : Disc (fun z => (d z).reduced s) := (h.pot _).sub (h.pot _)
    have rhs : Disc (fun z => (d z).rhs s) :=
      ((((h.bern _).sub (h.bern _)).add (h.wDisc.apply .G)).sub (h.wDisc.apply .defect)).sub
        ((Disc.const U).smul (Asymptotic.Disc.pmap phi gz))
    have j : Disc (fun z => (d z).jump s) :=
      inc.add (Asymptotic.Disc.pmap (rhs.sub (Asymptotic.Disc.pmap inc dt))
        (s.win.anti FocusingFixedPoint.start))
    exact out.add (j.sub inc)

end Docket

end

/-! ## Bulk potentials -/

open Schwarz PhysicalExtension

section
variable [Scale]

/-! Split traces into low-rate and high-supported pieces. -/

abbrev high (i : Label) := ¬i.low

abbrev cut (l : Label → Prop) (p : Trace) : Trace := fun s => (p s).part l

abbrev reduce (p : Trace) : Trace := fun s => red (p s)

/-- Sized trace with compatibility and zero seam. -/
structure Good (p : Trace) (A : ℝ) : Prop where
  size (s) : Sig s (p s) A
  sync : Sync {t | Early t} (p pre) (p full)
  blank (s) : Sync {t | Overlap t} (p s) (0 : Sheet s.tile)

namespace Good

variable {p A} (h : Good p A)
include h

theorem reduce : Good (reduce p) (‖K‖ * A) :=
  ⟨fun s => (h.size s).red, h.sync.red, fun s => by simpa only [map_zero] using (h.blank s).red⟩

theorem fit {l} (hs : ∀ i, l (-i) ↔ l i) : Piece.Fit (cut l p) where
  real s := by rw [cut, star_part _ hs, (h.size s).real]
  sync i x hx ht := h.sync.part l i x ⟨mem_pre hx.1 ht, hx.2⟩ hx ht
  blank s i x hx ht := by
    classical
    rw [cut, Pack.part_apply]
    split
    · exact h.blank s i x hx hx ht
    · rfl

theorem bound (l s) : ‖cut l p s‖ ≤ A :=
  (Pack.norm_part_le ..).trans (h.size s).bound

theorem small : (cut Label.low p).Small A := by
  classical
  intro s i x hx
  refine (jet ?_ ?_ hx).mono ((Pack.norm_apply_le ..).trans (h.bound _ _))
  all_goals
    rw [cut, Pack.part_apply]
    split
    next hi => first | exact (h.size s).time hi | exact (h.size s).space hi
    exact TrigonometricField.Rate.zero

theorem zero {s} (i) (x) (hx : x ∈ s.slab.dom) (hz : scalePowerNorm 0.09 ≤ ‖x.2‖) :
    cut high p s i x = 0 := by
  classical
  rw [cut, Pack.part_apply]
  split
  next hi => exact (h.size s).high hi x hx hz
  rfl

end Good

theorem carrier {s : Segment} {f : Sheet s.tile} {A} (h : Symbol s f A) {t}
    (ht : t ∈ s.tile.dom) (i) : Carrier fun z => f.part high i (t, z) := by
  classical
  rw [Pack.part_apply]
  split
  next hi => exact Carrier.of_ZSlow ht hi (h.zHigh hi)
  exact ⟨K, ‖(0 : 𝓒)‖,
    by tfast, fun _ => by simp only [TrigonometricField.zero_apply, mul_zero]; exact JetBound.const _⟩

variable [Vacuum]

theorem red_price [Global] (s : Segment) (e) {g : Sheet s.tile} (hg : ‖g‖ ≤ cost 0.002) :
    ‖flatPot e g‖ ≤ cost 0.1 := by
  have pos := (Real.exp_pos 10).le
  have bound : ‖flatPot (τ := s.tile) e‖ ≤ Real.exp 10 :=
    ContinuousLinearMap.opNorm_le_of_ball zero_lt_one pos fun _ h =>
      (all_bound_mul valid_half (mem_ball_zero_iff.mp h).le).flatPot e
  exact ((flatPot e).le_of_opNorm_le bound g).trans
    ((mul_le_mul_of_nonneg_left hg pos).trans (by unfold cost; tfast))

variable [ExRad]

/-- Potential/Neumann compatibility survives projection onto labels. -/
theorem compatible [MulAPI] {s : Segment} (l) {t} (ht : t ∈ s.tile.dom)
    {g P : Sheet s.tile} {e} (h : red P = flatPot e g) :
    Compatible e t (g.part l) (P.part l) := by
  classical
  intro i z
  rw [red_part, h, Pack.part_apply]
  have diag {f f' : Sheet s.tile} (eq : f i = f' i) :
      flatPot e f i (t, z) = flatPot e f' i (t, z) := by
    rw [flatPot_apply _ _ _ ht, flatPot_apply _ _ _ ht, eq]
  split
  next hi => exact diag (by rw [Pack.part_apply, ite_eq_left hi])
  next hi => rw [← diag (f := 0) (by rw [Pack.part_apply, ite_eq_right hi]; rfl), map_zero]; rfl

variable [Operator]

section
variable [Meters] [Laws]

/-! Low-label time rate for the actual bulk field (before feedback). -/

theorem deep_bound (s : Segment) (e) {t} (ht : t ∈ s.tile.dom) {x} (hx : x ∈ (cartTile e).dom)
    (n) {g P : Sheet s.tile} {A} (hg : ∀ i z, ‖TrigonometricField.pdn (1, 0) n (g i) (t, z)‖ ≤ A)
    (hp : ∀ i z, ‖TrigonometricField.pdn (1, 0) n (P i) (t, z)‖ ≤ A) :
    ‖TrigonometricField.pdn (1, 0) n (bulk e (g, P)) (t, x)‖ ≤ Real.exp 1 * A := by
  induction n generalizing g P with
  | zero =>
    have h := bulk_sub_le e ht ht (g := g) (P := P) (g' := 0) (P' := 0) (A := A)
    simp only [Pack.zero_apply, TrigonometricField.zero_apply, sub_zero,
      show bulk e (0, 0) = (0 : TrigonometricField (s.tile.prod _)) from map_zero _] at h
    exact h hg hp hx
  | succ n ih =>
    simp only [TrigonometricField.pdn_succ] at hg hp
    rw [TrigonometricField.pdn_succ, ← bulk_dt]
    exact ih hg hp

theorem deep_rate (s : Segment) (e) {g P : Trace} {A B} (hg : g.Small A) (hp : P.Small B) :
    TrigonometricField.Rate (1, 0) (fun x => s.tFreq x.1) (bulk e (g s, P s)) := by
  refine ⟨Real.exp 1 * max A B, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ n
  have r {f : Trace} {M} (h : f.Small M) (l : M ≤ max A B) (i z) :
      ‖TrigonometricField.pdn (1, 0) n (f s i) (t, z)‖ ≤ max A B * s.tFreq t ^ n := by
    have hy : (t, z) ∈ s.slab.dom := ⟨ht, trivial⟩
    have j := (h s i _ hy).mono l
    rw [directions_eq] at j
    exact TrigonometricField.rateAt_of_jet hy (t_pos ht) j (fun _ => s.square.et_mem hy) n
  rw [mul_assoc]
  exact deep_bound s e ht hx n (r hg (le_max_left ..)) (r hp (le_max_right ..))

end

/-! ### Assembling the Schwarz correction -/

namespace Docket
section
variable (d : Docket) (e : Side)

abbrev datum : Trace := fun s => d.g s e
abbrev pot : Trace := fun s => d.added s e

def piece (l : Label → Prop) : Piece e :=
  ((cut l (d.pot e), cut l (reduce (d.datum e))),
    fun s => bulk e (cut l (d.datum e) s, cut l (d.pot e) s))

def delta : Delta := fun e => (d.piece e Label.low, d.piece e high)

theorem total_pot (s) : (d.delta.total e).pot s = d.pot e s := Pack.part_add_not ..

theorem total_radial (s) : (d.delta.total e).radial s = red (d.datum e s) := Pack.part_add_not ..

theorem total_deep (s) : (d.delta.total e).deep s = bulk e (d.datum e s, d.pot e s) := by
  let pair := fun l => (cut l (d.datum e) s, cut l (d.pot e) s)
  change bulk e (pair Label.low) + bulk e (pair high) = _
  rw [← map_add]
  exact congrArg _ (Prod.ext (Pack.part_add_not ..) (Pack.part_add_not ..))

end

namespace Fit

variable [SliceAPI] {d : Docket} (h : d.Fit)
include h

omit [ExRad] [Operator] in
theorem datum (e) : Good (d.datum e) (cost 0.002) :=
  ⟨fun s => ((h.ask s).flat e).toSig, h.sync_g e, fun s => (h.anchors s).flat e⟩

omit [ExRad] [Operator] in
theorem pot (e) : Good (d.pot e) (cost 4) :=
  ⟨fun s => h.sig_added s e, h.sync_added e, fun s => h.blank_added s e⟩

variable [Global] [Meters] [Laws] [MulAPI]

theorem good (e) {l} (hs : ∀ i, l (-i) ↔ l i) : (d.piece e l).Good where
  pot := (h.pot e).fit hs
  radial := (h.datum e).reduce.fit hs
  real s := by
    change star (bulk e (cut l (d.datum e) s, cut l (d.pot e) s)) = _
    rw [← bulk_star, ((h.pot e).fit hs).real, ((h.datum e).fit hs).real]; rfl
  pot_le s := ((h.pot e).bound _ _).trans (by unfold cost; tfast)
  radial_le s := ((h.datum e).reduce.bound _ _).trans (by unfold cost; tfast)
  red_le s := by
    change ‖red ((d.added s e).part l)‖ ≤ _
    rw [red_part, h.red_added]
    exact (Pack.norm_part_le ..).trans (red_price s e ((h.datum e).size s).bound)
  patch s t ht z := by
    have p := bulk_patch ht (compatible l ht (h.red_added s e)) z
    rw [red_part] at p
    exact p
  harm s t ht x hx := bulk_harmonic ht (compatible l ht (h.red_added s e)) hx

theorem low (e) : (d.delta.low e).Low where
  toGood := h.good e (fun _ => Label.low_neg)
  pot_rate := ⟨_, (h.pot e).small⟩
  radial_rate := ⟨_, (h.datum e).reduce.small⟩
  deep_le s := (norm_bulk_le ..).trans ((mul_le_mul_of_nonneg_left
    (max_le_max ((h.datum e).bound _ _) ((h.pot e).bound _ _))
    (Real.exp_pos _).le).trans (by unfold cost; tfast))

theorem high (e) : (d.delta.high e).High where
  toGood := h.good e (fun _ => not_congr Label.low_neg)
  vanish s i x hx hz := by
    have hz' := (show scalePowerNorm 0.09 ≤ scalePowerNorm 0.094 by tfast).trans hz
    exact ⟨(h.pot e).zero i _ hx hz', (h.datum e).reduce.zero i _ hx hz'⟩
  compact s t ht x hx far := by
    refine bulk_support ht (compatible Gauge.high ht (h.red_added s e))
      (carrier ((h.ask s).flat e) ht) (M := scalePowerNorm 0.09) (by tfast) ?_ hx
      (far.imp_left ((show scalePowerNorm 0.09 < scalePowerNorm 0.094 by tfast).trans_le ·))
    intro i z hz
    exact ⟨(h.datum e).zero i _ ⟨ht, trivial⟩ hz.le, (h.pot e).zero i _ ⟨ht, trivial⟩ hz.le⟩

theorem ready : d.delta.Ready :=
  ⟨h.low, h.high, deep_rate _ _ (h.datum _).small (h.pot _).small⟩

end Fit

variable [Global]

theorem disc_piece {d : 𝓡 → Docket} (hd : Disc d) (hf : ∀ z, ‖z‖ < 1 → (d z).Fit) (e l) :
    Disc (fun z => (d z).piece e l) := by
  have p (s) := disc_pair hd hf s e
  have u (s) := Asymptotic.Disc.pmap (p s).2 (Pack.partL _ l)
  unfold piece
  refine Disc.prodMk (Disc.prodMk (Disc.pi u) (Disc.pi fun s =>
    Asymptotic.Disc.pmap (Asymptotic.Disc.pmap (p s).1 red) (Pack.partL _ l))) (Disc.pi fun s => ?_)
  exact ((Asymptotic.Disc.pmap (p s).1 (Pack.partL _ l)).prodMk (u s)).map
    ((bulk e).restrictScalars 𝓡)

theorem rig : RigOn delta {d | d.Fit} :=
  fun _ hd hf => Disc.pi fun e => (disc_piece hd hf e _).prodMk (disc_piece hd hf e _)

end Docket

theorem obtainLaw [Global] [SliceAPI] [MulAPI] [Meters] [Laws] :
    ∃ _ : Maker, Law := by
  let : Maker := ⟨Docket.delta⟩
  refine ⟨this, Docket.rig, fun h => h.ready, ?_, ?_⟩
  · intro d h s
    have : d.trace s = fun e => d.incoming s e + (d.added s e, red (d.g s e)) := by
      funext e
      change d.incoming s e + (d.delta.total e).trace s = _
      rw [Piece.trace, d.total_pot, d.total_radial]
    rw [this]
    exact h.complete s
  · intro d h s e
    dsimp only
    rw [show make d = d.delta from rfl, d.total_pot, d.total_deep]
    exact ⟨h.red_added s e, rfl⟩

end

public theorem makerStep :
    WStep (ExteriorPotential.Global ExteriorPotential.SliceAPI
      ExteriorPotential.MulAPI PhysicalExtension.Laws) (Maker : Law) := by
  filter_upwards with p
  intros
  exact obtainLaw

end HarmonicTransfer.Gauge

end

end OAI.MathematicalPhysics.NavierStokes
