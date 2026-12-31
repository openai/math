module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Drive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Resize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-!
# Freezing the handoff data

The vacuum and the layer are frozen with a common clock. Only the vacuum
gets a factor of the clock derivative: we want to preserve the kinematic
compatibility with both rims. Here we give
basic estimates, then treat the equations.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack FastEnds
-- Maintain a common background throughout this file.
variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

variable {s : Segment}

local notation "G#" => reel s
local notation "P#" => s.page
local notation "J#" => s.weakColumn
local notation "W#" => s.weakSurface

open Segment Hold

/-! ## Preserving chords -/

section

instance : Double (fun s => s.flimsy.qSlab) where
  pre _ hx he := ⟨⟨Double.pre hx.1.1 he, hx.1.2⟩, hx.2⟩

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem freeze_add (x d : Face) (h : d.1.1 = 0) :
    freezeFace (x + d) = freezeFace x + d :=
  Prod.ext (Prod.ext (show freeze (_ + _) = _ + _ by rw [h, add_zero, add_zero]; rfl) rfl) rfl

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [Frame X] {b : Segment → Tile X} [Double b] {e : X}

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem tone_chord {a : Tile X} {f : TrigonometricField a} {π : X → X}
    (hf : Tone e f) (he : Frame.t e = 0) (m : ∀ s, (b s).Maps a π)
    (add : ∀ x d, Frame.t d = 0 → π (x + d) = π x + d) :
    Chord e fun s => TrigonometricField.pull (m s) f where
  real s := by rw [← TrigonometricField.pull_star, hf.real]
  periodic s := hf.periodic.pull (m s) fun _ _ _ =>
    add _ _ (by rw [map_smul, Frame.t_ez, smul_zero])
  sync _ hx he := by rw [TrigonometricField.pull_apply _ _ hx,
    TrigonometricField.pull_apply _ _ (Double.pre hx he)]
  trig s := hf.trig.pull (m s) fun _ _ _ _ => add _ _ (by rw [map_smul, he, smul_zero])

end

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem chord_base {f} (h : Tone Face.ea f) : Chord Face.ea fun s => Hold.base s f :=
  tone_chord h rfl ice_maps freeze_add

theorem chord_bulk {f} (h : ∀ b i, Tone Lane.ea (f b i)) :
    LaneChord fun s => Hold.bulk s f :=
  fun b i => tone_chord (h b i) rfl lane_maps fun _ _ he =>
    Prod.ext (Prod.ext (freeze_add _ _ he) rfl) rfl

theorem chord_cloud {f} (h : Tone (Face.ea, 0) f) :
    Chord (Face.ea, 0) fun s => Hold.cloud s f :=
  have e : Frame.t (Face.ea, (0 : 𝓡)) = 0 := rfl
  have k : Chord (Face.ea, 0) pace := by
    refine Chord.common (fun x => freezeSpeed (Frame.t x)) (fun _ _ => pace_apply _) (by simp) ?_ ?_
    · intro x; rw [map_add, map_smul, Frame.t_ez, smul_zero, add_zero]
    · intro x z; rw [map_add, map_smul, e, smul_zero, add_zero]
  k.mul
    (tone_chord h rfl sky_maps fun _ _ he => Prod.ext (freeze_add _ _ he) rfl)

end

/-! ## Ice data -/

variable {a : Cord} {q : SeedPair}

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] in
theorem chord_air (h : q.Good a) (i) : PairedChord fun s => q.oldAir s i :=
  have k := h.tune i
  ⟨chord_cloud k.φ, chord_cloud k.r, chord_cloud k.z, chord_cloud k.ang⟩

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem small_cloud {f m} (h : pre.OnSky pre.keep seamDirs f m) :
    s.OnSky s.skin.dom s.farDirs (Hold.cloud s f) m := by
  intro x hx u hu
  let D := seamDirs x ×ˢ Column.heightTile.cap
  have t : JetBound D (pace s) (x, u) 1 :=
    ((seam_scale hx).speed.comp_fst (fun _ k => k.1)).congr (Filter.eventually_of_mem
      (s.skin.sky.isOpen.mem_nhds ⟨hx, hu⟩) fun _ hk => pace_apply s hk)
  have j := TrigonometricField.jet_pull (m := sky_maps s) (x := (x, u)) ⟨hx, hu⟩ (seam_scale hx).sky
    (h _ (freezeFace_keep hx) _ hu)
  exact ((t.mul j).mono (one_mul _).le).mono_set (prod_mono (far_in_seam hx) (Subset.refl _))

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] in
theorem small_air (h : q.Good a) (s : Segment) :
    s.AirSmall s.skin.dom s.farDirs (q.oldAir s) (cost (-1.86)) :=
  fun i =>
    have b := h.small i
    ⟨small_cloud b.φ, small_cloud b.r, small_cloud b.z, small_cloud b.ang⟩

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem old_rim (q : SeedPair) (s) (i) :
    ((q.old s).rim i).h = Hold.base s (q.story.rim i).h := by cases i <;> rfl

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] in
theorem old_low (h : q.Good a) (s : Segment) : s.Low (q.old s) where
  rim i := by
    rw [old_rim]
    exact (TrigonometricField.norm_pull_le (ice_maps s) _).trans_lt (h.low.rim i)
  bulk := by
    refine lt_of_le_of_lt (norm_le_of_strip fun b i => ?_) h.low.bulk
    exact (TrigonometricField.norm_pull_le (lane_maps s) _).trans (strip_norm_le q.story.film.h b i)

variable {p : Pin s}

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem Pin.seam (p : Pin s) : p.dir ⊆ seamDirs p.x := p.far.trans (far_in_seam p.hx)

private theorem base_in {f : pre.Ground} {m} (hf : JetBound (seamDirs p.x) f (freezeFace p.x) m) :
    Bill p (Hold.base s f) m :=
  (TrigonometricField.jet_pull (m := ice_maps s) p.hx (seam_scale p.hx).base hf).mono_set p.seam

private theorem early_far (hp : p.x ∈ s.zone Far) :
    freezeFace p.x ∈ pre.keep ∩ pre.zone Far :=
  ⟨freezeFace_keep p.hx, (freezeFace_keep p.hx).1, hp.2⟩

private theorem bulk_in {f m} (hp : p.x ∈ s.zone Far)
    (h : pre.OnLane (pre.keep ∩ pre.zone Far) seamDirs f m) :
    Bill p (Hold.bulk s f) (m (freezeFace p.x)) := by
  intro b i y hy r hr
  have j := (seam_scale p.hx).lane (s := s) (y := y) (q := r)
  exact (TrigonometricField.jet_pull (m := lane_maps s) (x := ((p.x, y), r)) ⟨⟨p.hx, hy⟩, hr⟩ j
    (h _ (early_far hp) b i _ hy _ hr)).mono_set
      (prod_mono (prod_mono p.seam (Subset.refl _)) (Subset.refl _))

end

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
private theorem cruise_ice (s : Segment) : Hold.bulk s pre.cruise = s.cruise := by
  funext b i
  apply TrigonometricField.ext
  intro l hx
  refine (bulk_apply s pre.cruise b i hx).trans ?_
  rw [s.cruise_apply b i hx, pre.cruise_apply b i ((lane_maps s).mapsTo hx)]
  rfl

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem ice_one (s : Segment) : Hold.bulk s 1 = 1 := rfl

section
variable (h : q.Good a) (hp : p.x ∈ s.zone Far)
include h hp

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] in
theorem incoming_rim (i) : Bill p ((q.old s).rim i).h (cost (-0.7)) := by
  rw [old_rim]
  exact base_in (h.near.rim i _ (early_far hp))

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] in
theorem incoming_m : Bill p (q.old s).film.m (scalePowerNorm (-100)) := bulk_in hp h.near.m

theorem incoming_fits : Fits p (read (q.old s)) (cost (-0.1)) where
  H := by
    dsimp only [read, Reel.read, Spool.H, Spool.mk]
    have rim : Bill p (q.old s).inner.h _ := incoming_rim h hp .inner
    with_reducible exact (p.ri.mul (p.area rim (by trop []))).mono (by trop [p.facts])
  w := by
    have k := bulk_in hp h.near.u
    rw [map_sub, cruise_ice] at k
    exact k.mono (by trop [p.facts])
  ell := by
    have k : Bill p (q.old s).film.v (cost (-1.6) / p.rad) := bulk_in hp h.near.v
    dsimp only [read, Reel.read, Spool.ell, Spool.mk]
    with_reducible exact ((p.r.lift.pow 2).mul k).mono (by trop [p.facts])
  m := (incoming_m h hp).mono (by trop [])
  X := (bulk_in hp h.near.wx).mono (by trop [])
  A := by
    have k := bulk_in hp h.near.wa
    rw [map_sub, ice_one] at k
    exact k.mono (by trop [])

end

section

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds]

theorem small_fog (h : q.Good a) (p : Pin s) (i) :
    Bill p (fog (q.oldAir s) i).φ (cost (-1.86)) ∧
    Wind p (fog (q.oldAir s) i) (cost (-1.86)) := by
  have k := small_air h s i
  exact ⟨sky_bill k.φ p.hx, sky_bill k.r p.hx, sky_bill k.z p.hx, sky_bill k.ang p.hx⟩

theorem incoming_jp (h : q.Good a) (p : Pin s) : Bill p (jp (q.oldAir s)) (cost (-1.86)) :=
  (small_fog h p .outer).1.tr.sub' (small_fog h p .inner).1.tr

theorem incoming_light (h : q.Good a) (hp : p.x ∈ s.zone Far) :
    Light p (q.old s) (q.oldAir s) where
  low := old_low h s
  height i := (incoming_rim h hp i).mono (by trop [])
  wind i := (small_fog h p i).2.mono (by trop [])
  m := (incoming_m h hp).mono (by trop [])

end

end

/-!
## Frozen laws and jump identity

We transfer the full equations through the handoff overlap.
Also, the old air is vacuum globally, and we prove the flux jump
identity throughout the freeze. The latter is a direct computation
transferring the identity itself: this avoids a separate transfer
of kinematic equations when changing the rate of the clock.
-/

open Column
local notation "G%" => reel pre
local notation "P%" => Segment.page pre
local notation "J%" => Segment.weakColumn pre
local notation "W%" => Segment.weakSurface pre

/-! ### Fixed-time transfer -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a b : Tile X} {f : TrigonometricField a} {g : TrigonometricField b} {x y v : X}

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem pd_match (hx : x ∈ a.dom) (hy : y ∈ b.dom)
    (e : ∀ t : 𝓡, y + t • v ∈ b.dom → f (x + t • v) = g (y + t • v)) :
    TrigonometricField.pd v f x = TrigonometricField.pd v g y := by
  rw [TrigonometricField.pd_apply _ _ hx, TrigonometricField.pd_apply _ _ hy]
  refine (hasDerivAt_dirDerivWithin_line (f.jet hx).reg.diff v).unique
    ((hasDerivAt_dirDerivWithin_line (g.jet hy).reg.diff v).congr_of_eventuallyEq ?_)
  exact ((show Continuous (fun t : 𝓡 => y + t • v) by fun_prop).continuousAt.eventually
    (b.isOpen.eventually_mem (show y + (0 : 𝓡) • v ∈ b.dom by simpa))).mono e

end

/-- Transfer column operations through one time slice. -/
def pane (s : Segment) (t : 𝓡) : Pass J% s.weakColumn where
  region := {x ∈ s.flimsy.dom | Frame.t x = t}
  map := freezeFace
  read _ := RingHom.id _
  left x := P%.ev (freezeFace x)
  right := s.page.ev

namespace Pane

variable {t : 𝓡}
local notation "pan%" => pane s t

section

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

private theorem sky_pd {f g} (h : pan%.Sky f g) (v : Face × 𝓡) (hv : Frame.t v.1 = 0) :
    pan%.Sky (TrigonometricField.pd v f) (TrigonometricField.pd v g) := by
  intro x hx u hu
  change TrigonometricField.pd v f (freezeFace x, u) = TrigonometricField.pd v g (x, u)
  refine pd_match ⟨(freezeFace_keep hx.1).1, hu⟩ ⟨hx.1, hu⟩ ?_
  intro r hr
  change f (freezeFace x + r • v.1, _) = _
  have e : Frame.t (r • v.1) = 0 := by rw [map_smul, hv, smul_zero]
  rw [← freeze_add _ _ e]
  exact h (x + r • v.1) ⟨hr.1, by rw [map_add, hx.2, e, add_zero]⟩ _ hr.2

private theorem base_pd {f g} (h : pan%.Base f g) (v : Face) (hv : Frame.t v = 0) :
    pan%.Base (TrigonometricField.pd v f) (TrigonometricField.pd v g) := by
  intro x hx
  change TrigonometricField.pd v f (freezeFace x) = TrigonometricField.pd v g x
  refine pd_match (a := pre.flimsy) (freezeFace_keep hx.1).1 hx.1 ?_
  intro r hr
  have e : Frame.t (r • v) = 0 := by rw [map_smul, hv, smul_zero]
  rw [← freeze_add _ _ e]
  exact h _ ⟨hr, by rw [map_add, hx.2, e, add_zero]⟩

private theorem left {x} (hx : x ∈ pan%.region) : freezeFace x ∈ pre.flimsy.dom :=
  (freezeFace_keep hx.1).1

private theorem flat : pan%.Flat where
  lift {f g} h x hx u hu :=
    (ev_lift (c := J%) (p := P%) (left hx) hu f).trans
      ((h _ hx).trans (ev_lift (c := J#) (p := P#) hx.1 hu g).symm)
  tr {f g} h x hx :=
    (ev_tr (c := J%) (p := P%) (left hx) f).trans
      ((h _ hx _ height_zero).trans (ev_tr (c := J#) (p := P#) hx.1 g).symm)
  H x hx u hu := by
    change J%.H (freezeFace x, u) = J#.H (x, u)
    exact (fld_H _ _ _ (x := (_, u)) ⟨left hx, hu⟩).trans
      (fld_H _ _ _ (x := (_, u)) ⟨hx.1, hu⟩).symm
  dx h := sky_pd h _ rfl
  da h := sky_pd h _ rfl
  dh h := sky_pd h _ rfl
  smul z _ _ h _ hx := congrArg (z • ·) (h _ hx)
  cont_left _ := TrigonometricField.continuous_apply _
  cont_right _ := TrigonometricField.continuous_apply _

end

omit [Layout] [LayoutBounds] in
private theorem wall : pan%.WallRel W% W# where
  R _ hx := ((EmissionCurve.stamp_R _).apply (left hx)).trans
    ((EmissionCurve.stamp_R _).apply hx.1).symm
  Z _ hx := ((EmissionCurve.stamp_Z _).apply (left hx)).trans
    ((EmissionCurve.stamp_Z _).apply hx.1).symm
  nr _ hx := ((EmissionCurve.stamp_nr _).apply (left hx)).trans
    ((EmissionCurve.stamp_nr _).apply hx.1).symm
  nz _ hx := ((EmissionCurve.stamp_nz _).apply (left hx)).trans
    ((EmissionCurve.stamp_nz _).apply hx.1).symm

private abbrev speed (t : 𝓡) : 𝓒 := freezeSpeed t

section

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

private theorem speed_sky (f) :
    pan%.Sky (speed t • pre.weakenSky f) (s.weakenSky (Hold.cloud s f)) := by
  intro x hx u hu
  change speed t * pre.weakenSky f (freezeFace x, u) = s.weakenSky (Hold.cloud s f) (x, u)
  have hl : (freezeFace x, u) ∈ pre.skin.sky.dom := ⟨left hx, hu⟩
  have hr : (x, u) ∈ s.skin.sky.dom := ⟨hx.1, hu⟩
  rw [weakenSky_apply _ hl, weakenSky_apply _ hr, cloud_apply _ _ hr, ← hx.2]
  rfl

private theorem air (q : SeedPair) (i) :
    pan%.AirRel (speed t • fog q.air i) (fog (q.oldAir s) i) :=
  ⟨speed_sky _, speed_sky _, speed_sky _, speed_sky _⟩

private theorem sub {f g f' g'} (h : pan%.Base f f') (k : pan%.Base g g') :
    pan%.Base (f - g) (f' - g') :=
  fun _ hx => congrArg₂ (· - ·) (h _ hx) (k _ hx)

private theorem add {f g f' g'} (h : pan%.Base f f') (k : pan%.Base g g') :
    pan%.Base (f + g) (f' + g') :=
  fun _ hx => congrArg₂ (· + ·) (h _ hx) (k _ hx)

end

section
variable {X B C E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
    [NormedCommRing C] [NormedAlgebra 𝓒 C] [NormedCommRing E]
    (c : Column X B C E) (w : Wall B) (u : B) (d : 𝓒) (a : Air C)

section

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

private theorem smul_N : d • c.N w a.v = c.N w (d • a).v :=
  (map_smul (c.NMap w) _ _).symm

private theorem smul_K : d • c.K w u a.v = c.K w u (d • a).v :=
  (map_smul ((c.prim u).comp (c.fluxXMap w)) _ _).symm

private theorem smul_G : d • c.G w u a.v = c.G w u (d • a).v :=
  (map_smul ((c.prim u).comp (c.fluxAMap w)) _ _).symm

end

end

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem height (q : SeedPair) (i) :
    pan%.Base (q.story.rim i).h ((q.old s).rim i).h := by
  rw [old_rim]
  exact fun _ hx => (base_apply _ _ hx.1).symm

omit [Layout] [LayoutBounds] in
private theorem passed_N (q : SeedPair) :
    pan%.Base (speed t • jf q.air) (jf (q.oldAir s)) := by
  rw [jf, jf, smul_sub, smul_N, smul_N]
  have b i := flat.tr (flat.fluxH wall (air (s := s) (t := t) q i))
  exact sub (b .outer) (b .inner)

omit [LayoutBounds] in
private theorem expanded (S : s.Tale) (c) :
    target S c =
      P#.dt (P#.total S.film.m) +
      P#.da (J#.G G#.wall (S.rim .outer).h (fog c .outer).v -
             J#.G G#.wall (S.rim .inner).h (fog c .inner).v) +
      P#.dx (J#.K G#.wall (S.rim .outer).h (fog c .outer).v -
             J#.K G#.wall (S.rim .inner).h (fog c .inner).v) := by
  rw [target, Reel.d, Reel.d1, ← mul_assoc, level.ri, one_mul]
  rfl

section

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

private theorem clock (x : Face) :
    dirDerivWithin univ Face.et freezeFace x = freezeSpeed x.1.1 • Face.et := by
  have i := HasRegularDerivAlongAt.id (x := x) (v := Face.et)
  have t := i.fst.fst.after freeze regular_freeze.atPoint
  refine (((t.prod i.fst.snd).prod i.snd).eqn).trans ?_
  let d := freezeSpeed x.1.1
  change ((d, 0), 0) = ((d * 1, d * 0), d * 0)
  rw [mul_one, mul_zero]

private theorem passed_dt (f) :
    pan%.Base (speed t • P%.dt f) (P#.dt (Hold.base s f)) := by
  intro x hx
  rw [speed, algebraMap_smul]
  change (freezeSpeed t • TrigonometricField.pd Face.et f)
    (freezeFace x) = TrigonometricField.pd Face.et (Hold.base s f) x
  rw [TrigonometricField.pd_pull_apply (ice_maps s) _ _ hx.1,
    clock, TrigonometricField.pd_smul_dir, ← hx.2]
  rfl

private theorem total (q : SeedPair) :
    P#.total (q.old s).film.m = Hold.base s (P%.total q.story.film.m) := by
  refine TrigonometricField.ext fun x hx => ?_
  rw [Hold.base, TrigonometricField.pull_apply (ice_maps s) _ hx]
  exact OverCell.EqF.totalF (a' := pre.flimsy) hx (freezeFace_keep hx).1 fun b i _ hy _ hu =>
    bulk_apply s q.story.film.m b i ⟨⟨hx, hy⟩, hu⟩

end

omit [LayoutBounds] in
private theorem passed_target {a q} (h : SeedPair.Good q a) :
    pan%.Base (speed t • target q.story q.air) (target (q.old s) (q.oldAir s)) := by
  have f := flat (s := s) (t := t)
  have G i := f.prim (height q i) (f.fluxA wall (air q i)) (h.low.rim i) ((old_low h s).rim i)
  have K i := f.prim (height q i) (f.fluxX wall (air q i)) (h.low.rim i) ((old_low h s).rim i)
  simp only [expanded, smul_add, ← map_smul P%.da, ← map_smul P%.dx,
    smul_sub, total, smul_G, smul_K]
  exact add (add (passed_dt _) (base_pd (sub (G .outer) (G .inner)) Face.ea rfl))
    (base_pd (sub (K .outer) (K .inner)) Face.ex rfl)

end Pane

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem patch_overlap : P#.Patch s.overlap :=
  ⟨s.skin.isOpen.inter (Overlap.openSet.preimage (by fun_prop)), inter_subset_left⟩

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem patch_keep : P#.Patch s.keep :=
  ⟨s.skin.isOpen.inter (Keep.openSet.preimage (by fun_prop)), inter_subset_left⟩

variable [PagesTheory] {a : Cord} {q : SeedPair}
omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
private theorem incoming (h : q.Good a) : Sailing pre.keep a q.air q.story :=
  ⟨patch_keep, h.low, h.dry, h.laws, h.vacuum, h.touch _⟩

open Pane

omit [LayoutBounds] in
theorem old_target (h : q.Good a) (s : Segment) :
    jf (q.oldAir s) = target (q.old s) (q.oldAir s) := by
  refine TrigonometricField.ext fun x hx => ?_
  have hp : x ∈ (pane s (Frame.t x)).region := ⟨hx, rfl⟩
  refine (passed_N q x hp).symm.trans (Eq.trans ?_ (passed_target h x hp))
  exact ((((incoming h).outer.mp (h.touch _)).2).smul _) _ (freezeFace_keep hx)

omit [LayoutBounds] [PagesTheory] in
theorem old_clear (h : q.Good a) (s : Segment) :
    s.Clear s.skin.dom (q.oldAir s) := by
  intro i
  have r (t) := (flat (s := s) (t := t)).vacuum wall (air q i)
    (fun _ hx => freezeFace_keep hx.1) (((incoming h).vacuum i).smul _)
  apply thick_vac domain
  exact ⟨fun x hx => (r _).gh x ⟨hx, rfl⟩,
    fun x hx => (r _).gx x ⟨hx, rfl⟩,
    fun x hx => (r _).ga x ⟨hx, rfl⟩,
    fun x hx => (r _).div x ⟨hx, rfl⟩⟩

/-! ### The seam -/

section

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory]

private theorem area : SameArea s.overlap pre.flimsy s.flimsy :=
  ⟨patch_overlap.isOpen, fun _ hx => (overlap_keep hx).1, patch_overlap.sub⟩

private theorem same_story : SameStory s.overlap q.story (q.old s) :=
  (same_old _ _).symm

private theorem same_cord : SameLayer s.overlap (pre.weight a) (s.weight a) :=
  fun x hx b i y hy r hr =>
    (pre.weight_apply a b i (x := ((x, y), r)) ⟨⟨area.left hx, hy⟩, hr⟩).trans
      (s.weight_apply a b i (x := ((x, y), r)) ⟨⟨hx.1, hy⟩, hr⟩).symm

private theorem same_cloud (f) :
    SameSky s.overlap (pre.weakenSky f) (s.weakenSky (Hold.cloud s f)) :=
  fun x hx u hu => by
    have a : (x, u) ∈ pre.skin.sky.dom := ⟨area.left hx, hu⟩
    have b : (x, u) ∈ s.skin.sky.dom := ⟨hx.1, hu⟩
    rw [weakenSky_apply _ a, weakenSky_apply _ b, cloud_apply _ _ b, freezeFace_overlap hx,
      (Overlap.adjacent hx.2).freezeSpeed_eq,
      map_one, one_mul]

private theorem same_fog (i) : SameAir s.overlap (fog q.air i) (fog (q.oldAir s) i) :=
  ⟨same_cloud _, same_cloud _, same_cloud _, same_cloud _⟩

end

section

omit [LayoutBounds]

theorem old_touch (h : q.Good a) (i) : s.Touch s.overlap (q.old s) (q.oldAir s) i :=
  area.traces (same_surface area) (same_story.rim i) (same_fog i)
    (h.low.rim i) ((old_low h s).rim i) ((h.touch i).mono overlap_keep)

theorem old_sails (h : q.Good a) (s : Segment) : Sailing s.overlap a (q.oldAir s) (q.old s) where
  patch := patch_overlap
  low := old_low h s
  dry := by
    have aux {f g} (e : SameLayer s.overlap f g) (hf : P%.Layer pre.keep f 0) :
        s.page.Layer s.overlap g 0 :=
      fun _ hx _ _ _ hy _ hr =>
        (e _ hx _ _ _ hy _ hr).symm.trans (hf _ (overlap_keep hx) _ _ _ hy _ hr)
    exact ⟨aux same_story.film.w h.dry.w, aux same_story.thread.wq h.dry.wq⟩
  laws := area.laws (same_surface area) same_story same_cord (h.laws.mono overlap_keep)
  clear i := (old_clear h s i).mono inter_subset_left
  touch := old_touch h _

theorem old_branch (h : q.Good a) :
    G#.Branch P# (s.overlap ∩ s.zone Far) (q.old s) where
  base i := (old_low h s).rim i |>.trans reach_lt_one
  layer := (old_low h s).bulk.trans reach_lt_one
  k x hx b i y hy r hr := by
    have p := (h.near.k _ ⟨overlap_keep hx.1, (overlap_keep hx.1).1, hx.2.2⟩ b i _ hy _ hr).norm
    have w : P%.lev x b i y r q.story.thread.k = P#.lev x b i y r (q.old s).thread.k :=
      same_story.thread.k _ hx.1 b i _ hy _ hr
    have u : P%.ev x W%.R = P#.ev x W#.R := (same_surface area).R _ hx.1
    have l : P%.lev x b i y r (G%.R P%) = P#.lev x b i y r (G#.R P#) :=
      (Page.lev_lift _ _ _ (overlap_keep hx.1).1 hy hr).trans
        (u.trans (Page.lev_lift _ _ _ hx.2.1 hy hr).symm)
    exact (congrArg₂ (fun r k => ‖r * k - 1‖) l w).symm.trans_lt
      (p.trans_lt (show _ < 1 by trop []))

end

omit [LayoutBounds] [PagesTheory] in
theorem ice_law : Hold.Law where
  rig _ h _ := Disc.pi fun s => Disc.pi fun i =>
    Air.disc_via ((Hold.cloud s).restrictScalars 𝓡) (h.snd.apply i)
  chord := chord_air
  clear := old_clear
  far := small_air

end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
