module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EndsSolve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigExtract
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index

/-!
# Echo output and chord preservation

Strengthen the jump echo fields to output on the original sky-base tile.
This gives the maps of `EndPlay`; for the chord condition on their outputs
we apply the family lemmas again, tracking Chord through the solver.
Finally, deduce the form of jump compatibility seen by the sheet solver
under `Coupled`.

## The stacked primitives preserve Chord

For angular Trig we use vertical locality to check on modes,
then extend by closure (over all strip inputs jointly).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack FastEnds
variable [Scale]

namespace LaneChord

section

variable {s : Segment} {f : s.Bulk}

private theorem offset (x : Face) (y q : 𝓡) (e : Face) (t : 𝓡) :
    ((x, y), q) + t • ((e, (0 : 𝓡)), (0 : 𝓡)) = ((x + t • e, y), q) := by
  simp

private theorem mode_eq {k} (h : ∀ b i, TrigonometricField.Mode Lane.ea (f b i) k)
    {x} (hx : x ∈ s.flimsy.dom) (t : 𝓡) (ht : x + t • Face.ea ∈ s.flimsy.dom) :
    OverCell.EqF (x + t • Face.ea) x f (wave (k * t) • f) := by
  intro b i y hy q hq
  have h' := h b i ((x, y), q) ⟨⟨hx, hy⟩, hq⟩ t
  rw [offset] at h'
  exact h' ⟨⟨ht, hy⟩, hq⟩

private theorem periodic_eq {t} (h : ∀ b i, TrigonometricField.ZPeriodic t (f b i))
    {x} (hx : x ∈ s.flimsy.dom) (ht : x + t • Frame.ez ∈ s.flimsy.dom) :
    OverCell.EqF (x + t • Frame.ez) x f f := by
  intro b i y hy q hq
  have h' := h b i (x := ((x, y), q)) ⟨⟨hx, hy⟩, hq⟩
  rw [Frame.ez_prod, Frame.ez_prod, offset] at h'
  exact h' ⟨⟨ht, hy⟩, hq⟩

private theorem mode_total {k} (h : ∀ b i, TrigonometricField.Mode Lane.ea (f b i) k) :
    TrigonometricField.Mode Face.ea (totalF f) k := by
  intro x hx t ht
  simpa only [map_smul, TrigonometricField.smul_apply,
    smul_eq_mul] using (mode_eq h hx t ht).totalF ht hx

private theorem mode_mount {k} (h : ∀ b i, TrigonometricField.Mode Lane.ea (f b i) k) (b i) :
    TrigonometricField.Mode Lane.ea (mountF f b i) k := by
  rintro ⟨⟨x, y⟩, q⟩ hx t ht
  rw [offset] at ht ⊢
  have e := (mode_eq h hx.1.1 t ht.1.1).mountF ht.1.1 hx.1.1
  rw [map_smul] at e
  exact e b i y hx.1.2 q hx.2

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X} {e : X}

open ContinuousLinearMap

private theorem pi {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace 𝓒 E] {g : I → E}
    (L : (I → E) →L[𝓒] TrigonometricField a)
    (h : ∀ i, TrigonometricField.Trig e ((L.comp (single _ _ i)) (g i))) :
    TrigonometricField.Trig e (L g) := by
  rw [← Finset.univ_sum_single g, map_sum]
  refine .sum _ _ fun i _ => ?_
  simpa using h i

private theorem matrix (h : ∀ b i, TrigonometricField.Trig Lane.ea (f b i))
    (L : s.Bulk →L[𝓒] TrigonometricField a)
    (m : ∀ {f : s.Bulk} {k}, (∀ b i, TrigonometricField.Mode Lane.ea (f b i) k) →
      TrigonometricField.Mode e (L f) k) :
    TrigonometricField.Trig e (L f) := by
  classical
  refine pi _ fun b => pi _ fun i => (h b i).mapL _ fun g k hg => ?_
  simp only [comp_apply, single_apply]
  refine m fun b' i' => ?_
  rw [Pi.single_apply]; split
  · rw [Pi.single_apply]; split
    · exact hg
    · exact .zero
  · exact .zero

private theorem trig_mount (h : ∀ b i, TrigonometricField.Trig Lane.ea (f b i)) (b i) :
    TrigonometricField.Trig Lane.ea (mountF f b i) := by
  have r := matrix (e := Lane.ea) h ((proj i).comp ((proj b).comp mountF)) (by
    intro g k hg
    simpa only [comp_apply, proj_apply] using mode_mount hg b i)
  simpa only [comp_apply, proj_apply] using r

end

open Segment

variable [EmissionCurve] {f : ∀ s : Segment, s.Bulk} (h : LaneChord f)
include h

private theorem sync {x} (hx : x ∈ full.flimsy.dom) (he : Early (Frame.t x)) :
    OverCell.EqF x x (f .pre) (f .full) :=
  fun b i _ hy _ hq => (h b i).sync _ ⟨⟨hx, hy⟩, hq⟩ he

private theorem real (s) : star (f s) = f s := funext fun b => funext fun i => (h b i).real s

theorem total : Chord Face.ea (fun s => totalF (f s)) where
  trig s := matrix (fun b i => (h b i).trig s) _ mode_total
  real s := by rw [← totalF_star, h.real]
  sync _ hx he := (h.sync hx he).totalF (Double.pre hx he) hx
  periodic s _ hx hy :=
    (periodic_eq (fun b i => (h b i).periodic s) hx hy).totalF hy hx

theorem mount : LaneChord (fun s => mountF (f s)) := fun b i => {
  trig := fun s => trig_mount (fun b i => (h b i).trig s) b i
  real := fun s => by
    have e : star (mountF (f s)) = mountF (f s) := by rw [← mountF_star, h.real]
    exact congrFun (congrFun e b) i
  sync := fun _ hx he =>
    (h.sync hx.1.1 he).mountF (Double.pre hx.1.1 he) hx.1.1 b i _ hx.1.2 _ hx.2
  periodic := fun s => by
    rintro ⟨⟨x, y⟩, q⟩ hx ht
    rw [Frame.ez_prod, Frame.ez_prod, offset] at ht ⊢
    exact (periodic_eq (fun b i => (h b i).periodic s) hx.1.1 ht.1.1).mountF
      ht.1.1 hx.1.1 b i y hx.1.2 q hx.2
}

end LaneChord

theorem Chord.lift [EmissionCurve] {f : ∀ s : Segment, s.Ground} (h : Chord Face.ea f) :
    LaneChord (fun s => liftF (f s)) := by
  intro b i
  simp only [liftF_apply]
  exact (h.fst (b := yBand.tile) (w := 0)).fst (b := Segment.pre.flimsy.qBand.tile) (w := 0)

namespace Bow

/-! ## Echo on the strong tile -/

-- Maintain a common background.
variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

variable {s : Segment}

section
variable [PagesTheory]

/-- Repackage a ground field with the expanded cap used for the air. -/
def polish (f : s.Ground) : TrigonometricField s.skin := TrigonometricField.build _ f

def echo (c : EndCue) : EchoEnd :=
  (fun s => polish (writeJ c (sol c s)),
   fun s => polish (write0 c (sol c s)),
   fun s => polish (write1 c (sol c s)))

abbrev endPlay : EndPlay where
  echo := echo
  sol := sol

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory]

theorem Emits.jet {f : s.Ground} (h : Emits f) {x} (hx : x ∈ s.skin.dom) :
    JetBound (s.farDirs x) f x loudness :=
  h.bill ⟨x, hx, .sharp⟩ rfl

theorem Emits.polish_apply {f : s.Ground} (h : Emits f) {x} (hx : x ∈ s.skin.dom) :
    polish f x = f x :=
  TrigonometricField.build_apply (a := s.skin)
    ⟨f.reg, loudness, fun _ k => (h.jet k).mono_set (s.far_cap k)⟩ hx

theorem Emits.polish_exact {f : s.Ground} (h : Emits f) : s.weaken (polish f) = f :=
  TrigonometricField.ext fun _ hx => (weaken_apply _ hx).trans (h.polish_apply hx)

private theorem polish_disc {f : 𝓡 → s.Ground} (d : Disc f)
    (h : ∀ i, ‖i‖ < 1 → Emits (f i)) : Disc (fun i => polish (f i)) :=
  TrigonometricField.disc_iff.mpr fun x hx => (TrigonometricField.disc_iff.mp d x hx).congr
    (fun i hi => ((h i hi).polish_apply hx).symm)

end

theorem rig_echo : RigOn echo {c | c.Valid} := by
  intro c d hm
  have dz (s : Segment) := disc_write d hm ((rig_sol d hm).apply s)
    (fun i hi => (home (hm i hi) s).sails.low)
  exact (Disc.pi fun s => polish_disc (dz s).1
      (fun i hi => (home (hm i hi) s).emitsJ)).prodMk
    ((Disc.pi fun s => polish_disc (dz s).2.1
      (fun i hi => (home (hm i hi) s).emits0)).prodMk
     (Disc.pi fun s => polish_disc (dz s).2.2 (fun i hi => (home (hm i hi) s).emits1)))

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
  [Layout] [LayoutBounds] [PagesTheory] in
private theorem shifts (s : Segment) : TrigonometricField.AllShifts s.skin Face.ea := by
  intro x hx t
  rw [s.skin_mem, Prod.fst_add, show (t • Face.ea).1 = 0 from smul_zero t, add_zero]
  exact s.skin_mem.mp hx

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem line {f : ∀ s : Segment, s.Ground} (h : ∀ s, Emits (f s))
    (k : Chord Face.ea f) : Line.Fits (fun s => polish (f s)) loudness where
  blank s x hx he := ((h s).polish_apply hx).trans ((h s).zero x ⟨hx, he⟩)
  small s x hx := ((h s).jet hx).congr (Filter.eventually_of_mem (s.skin.isOpen.mem_nhds hx)
    fun _ hy => (h s).polish_apply hy)
  real s := TrigonometricField.ext fun _ hx => by
    rw [TrigonometricField.star_apply, (h s).polish_apply hx, ← TrigonometricField.star_apply, k.real]
  periodic s _ hx hy := by
    rw [(h s).polish_apply hx, (h s).polish_apply hy]
    exact k.periodic s hx hy
  sync x hx he :=
    ((h _).polish_apply (Double.pre hx he)).trans
      ((k.sync x hx he).trans ((h _).polish_apply hx).symm)
  trig s := (shifts s).lift_trig (b := s.flimsy) rfl (fun _ => (h s).polish_apply) (k.trig s)

theorem echo_fits {c : EndCue} (hc : c.Valid)
    (j : Chord Face.ea (fun s => writeJ c (sol c s)))
    (d : Chord Face.ea (fun s => write0 c (sol c s)))
    (d' : Chord Face.ea (fun s => write1 c (sol c s))) :
    (echo c).Fits loudness :=
  ⟨line (fun s => (home hc s).emitsJ) j,
   line (fun s => (home hc s).emits0) d,
   line (fun s => (home hc s).emits1) d'⟩

end

/-! ## Chord propagation through solution and echo -/

section
section
variable {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

private def melody (a : Segment → Tile X) (v : X) :
    Strand univ (fun s => TrigonometricField (a s)) where
  Beat := Chord v
  limit h k := (isClosed_chord _ _).mem_of_tendsto (tendsto_pi_nhds.mpr (fun i => k i trivial))
    (.of_forall h)
  one := .one
  add := Chord.add
  mul := Chord.mul
  smul r _ h := by
    simp only [algebraMap_smul]
    exact h.smul _

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem vertical {a : Segment → Tile (X × 𝓡)} [Double a] {v : X}
    {f : ∀ s, TrigonometricField (a s)} (g : 𝓡 → 𝓒)
    (e : ∀ s x, x ∈ (a s).dom → f s x = g x.2)
    (r : ∀ y, star (g y) = g y) :
    Chord (v, 0) f :=
  Chord.common (fun x => g x.2) e (fun _ => r _) (by simp [Frame.ez_prod]) (by simp)

end

omit [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem chord_stamp {F : ∀ s : Segment, s.Ground} {f M}
    (h : ∀ s, EmissionCurve.Stamp (F s) f M) : Chord Face.ea F :=
  Chord.axial _ (h .full).symbol.periodic fun s _ => (h s).apply

private abbrev part := melody (fun s => s.flimsy.qSlab) Lane.ea

private def choir : Strand univ Segment.Bulk where
  Beat := LaneChord
  limit h k b i := part.limit (fun n => h n b i) (fun s hs =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (k s hs) b) i)
  one _ _ := .one
  add h k b i := (h b i).add (k b i)
  mul h k b i := (h b i).mul (k b i)
  smul r _ h b i := part.smul r (h b i)

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem lane_pd (v : Lane) {f} (h : choir.Beat f) :
    choir.Beat fun s => stripMap (TrigonometricField.pd v) (f s) := by
  change LaneChord f at h
  intro b i
  simp only [stripMap_apply]
  exact (h b i).pd v

private def chords : Voices univ (fun s => s) where
  base := melody _ Face.ea
  cloud := melody _ (Face.ea, 0)
  lane := choir
  R := chord_stamp fun _ => EmissionCurve.stamp_R _
  Z := chord_stamp fun _ => EmissionCurve.stamp_Z _
  nr := chord_stamp fun _ => EmissionCurve.stamp_nr _
  nz := chord_stamp fun _ => EmissionCurve.stamp_nz _
  ri := chord_stamp fun _ => EmissionCurve.stamp_ri _
  gi := chord_stamp fun _ => EmissionCurve.stamp_gi _
  H := vertical _ (fun s _ => Column.fld_H _ _ _) (by simp)
  free b i := vertical (fun y => (Itin.lab b i).v y) (fun s _ => s.cruise_apply b i) (by simp)
  dt h := Chord.pd h _
  dx h := Chord.pd h _
  da h := Chord.pd h _
  dtC h := Chord.pd h _
  dxC h := Chord.pd h _
  dhC h := Chord.pd h _
  trC h := Chord.slice h _
  liftC h := Chord.fst h
  dtL h := lane_pd _ h
  dxL h := lane_pd _ h
  daL h := lane_pd _ h
  dq h := lane_pd _ h
  mount := LaneChord.mount
  total := LaneChord.total
  lift := Chord.lift
  scalar h := choir.smul _ h

private theorem chord_fog {a : Atmosphere} {b}
    (h : PairedChord (fun s => a s b)) : chords.Tune fun s => fog (a s) b :=
  ⟨h.φ.restrict _ _, h.r.restrict _ _, h.z.restrict _ _, h.ang.restrict _ _⟩

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] in
private theorem chord_old {a p} (h : SeedPair.Good p a) : Sung p.old := by
  refine StoryFamily.of_all ?_ ?_ <;> intro j
  · simp only [SeedPair.old, Story.cell_via]
    exact chord_bulk (h.tone.cell j)
  · simp only [SeedPair.old, Story.base_via]
    exact chord_base (h.tone.base j)

variable {c : EndCue} (hc : c.Valid)
include hc

private theorem chorus : Octave chords (fun _ => c) where
  hat := chord_hatch
  hat' := chord_hatch'
  lag h := roll_chord wheel_base rfl (fun _ => rfl) (fun _ _ => rfl) h
  lagL {f} h := by
    change LaneChord f at h
    intro b i
    exact roll_chord (fun s => wheel_lane s b i) rfl (by simp [speed, Frame.ez_prod])
      (by simp [speed, Lane.ea]) (h b i)
  valid _ _ := hc
  weight b i := vertical (c.cord b i) (fun s _ => s.weight_apply _ _ _) fun y => by
    rw [← TrigonometricField.star_apply, hc.seed.valid.real]
  incoming := chord_old hc.seed
  old _ := chord_fog (chord_air hc.seed _)
  air _ := chord_fog (hc.air.chord _)

variable [PagesTheory]

private theorem choir_moor : chords.Song (fun s => moor s c) := by
  have h (n : ℕ) : chords.Song (fun s => (row c)^[n] (launch c s)) := by
    induction n with
    | zero => exact (chorus hc).start
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact (chorus hc).step
        (fun s _ => (self_map hc .sharp).iterate n (launch_mem hc s _)) ih
  exact chords.limit h (fun s _ => (anchored hc s .sharp).tendsto _ (launch_mem hc s _))

theorem sung : Sung (sol c) :=
  (chorus hc).play (fun s _ => (anchored hc s .sharp).mem) (choir_moor hc)

theorem fits : (echo c).Fits loudness := by
  obtain ⟨j, d, d'⟩ := (chorus hc).write (sung hc) (fun s _ => (home hc s).placed.low)
  exact echo_fits hc j d d'

end

/-! ## Weakened coupling -/

variable [PagesTheory]

def scarf (s : Segment) : s.Ground := s.weaken s.switch

omit [Layout] [LayoutBounds] [PagesTheory] in
theorem scarf_zero {x} (hx : x ∈ s.skin.dom) (h : ¬ Ends x.1.2) :
    scarf s x = 0 :=
  (weaken_apply _ hx).trans (s.switch_zero hx h)

omit [Layout] [LayoutBounds] [PagesTheory] in
theorem scarf_one {x} (hx : x ∈ s.skin.dom) (h : ¬ Mid x.1.2) :
    scarf s x = 1 :=
  (weaken_apply _ hx).trans (s.switch_one hx h)

structure Tied (c : EndCue) (v : s.Atmosphere) : Prop where
  inner : s.column.AirEq (s.zone Mid) (v .inner) (c.air s .inner)
  potential :
    jp (c.air s) - jp v = scarf s * (jump c (sol c s) - jp v)
  flux :
    jf (c.air s) - jf v = scarf s * (target (sol c s) (c.air s) - jf v)

omit [Layout] [LayoutBounds] [PagesTheory] in
private theorem offset {l m o e}
    (w : l = (1 - s.switch) * m + s.switch * (o + e))
    {p} (z : s.page.Base (s.zone Ends) (s.weaken o + s.weaken e) p) :
    s.weaken l - s.weaken m = scarf s * (p - s.weaken m) := by
  have e' : l - m = s.switch * (o + e - m) := by
    rw [w, sub_mul, one_mul, mul_sub, add_sub_right_comm, sub_right_comm, sub_self,
      zero_sub, neg_add_eq_sub]
  rw [← map_sub, e', weaken_mul, map_sub, map_add, ← scarf]
  refine TrigonometricField.ext fun x hx => ?_
  simp only [TrigonometricField.mul_apply, TrigonometricField.sub_apply]
  by_cases h : Ends x.1.2
  · rw [base_iff.mp z (show x ∈ _ from ⟨hx, h⟩)]
  · rw [scarf_zero hx h, zero_mul, zero_mul]

theorem tied {c : EndCue} (hc : c.Valid) {v}
    (h : s.Coupled (echo c) (c.seed.oldAir s) v (c.air s)) : Tied c v := by
  have w := home hc s
  have dj : s.weaken ((echo c).j s) = _ := w.emitsJ.polish_exact
  have dd : s.weaken ((echo c).d s) = fuse (write0 c (sol c s)) (write1 c (sol c s)) := by
    have e0 : s.weaken ((echo c).d0 s) = _ := w.emits0.polish_exact
    have e1 : s.weaken ((echo c).d1 s) = _ := w.emits1.polish_exact
    rw [EchoEnd.d, map_add, weak_pd, weaken_mul, e0, e1, weak_r]
    rfl
  refine ⟨h.core, ?_, ?_⟩
  · rw [← jp_eq, ← jp_eq]
    apply offset h.jp
    rw [jp_eq, dj]
    exact .refl
  · rw [← jf_eq, ← jf_eq]
    apply offset h.jf
    rw [jf_eq, dd]
    exact w.flux

end Bow
end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
