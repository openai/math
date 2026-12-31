module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Return
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.CylinderCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.ReplayingFormulasOnFamilies
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index

/-!
# Solving on both boxes

Here is the Picard map and its bounds on the state box.
We spell out an invariance for the iteration: locally it preserves
agreement with any other actual solution. This will be used first
to ensure exactness through handoff, and later on the belt to prove
agreement with a solution from the cylindrical system.

Also produce the required jump data. We track dependence through the
solver by a common mechanism (`Octave` applying `Verse`); specialize
here to analytic discs, and deduce existence, uniqueness and rig
dependence of the solution. Apply to Chord preservation separately.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Spool equalities -/

namespace HarmonicTransfer.FiberEquations
open Analysis.AsymptoticField

variable [Scale] {T B L E : Type}
  [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L]
  [NormedCommRing E]
  {g : Reel B L} {p : Page T B L E} {s : Set T}

namespace Page.SpoolEq
variable {x y u v : Spool B L}

lemma add (h : p.SpoolEq s x y) (k : p.SpoolEq s u v) :
    p.SpoolEq s (x + u) (y + v) :=
  ⟨h.H.add k.H, h.w.add k.w, h.ell.add k.ell, h.m.add k.m, h.X.add k.X, h.A.add k.A⟩

lemma sub (h : p.SpoolEq s x y) (k : p.SpoolEq s u v) :
    p.SpoolEq s (x - u) (y - v) :=
  ⟨h.H.sub k.H, h.w.sub k.w, h.ell.sub k.ell, h.m.sub k.m, h.X.sub k.X, h.A.sub k.A⟩

lemma diff_zero (h : p.SpoolEq s x y) : p.SpoolEq s (x - y) 0 :=
  (h.sub refl).trans (.of_eq (sub_self y))

lemma sub_both (u) : p.SpoolEq s x y ↔ p.SpoolEq s (x - u) (y - u) :=
  ⟨fun h => h.sub refl, fun h => by simpa only [sub_add_cancel] using h.add (refl (x := u))⟩

end Page.SpoolEq

open Page

lemma Reel.flow_sub (x y) : g.flow p (x - y) = g.flow p x - g.flow p y := by
  have e (a b) : g.along p (a - b) = g.along p a - g.along p b := by
    rw [along, map_sub, map_sub, mul_sub, sub_add_sub_comm]; rfl
  exact Spool.ext (map_sub _ _ _) (e _ _) (e _ _) (e _ _) (e _ _) (e _ _)

lemma Page.Base.area {f f'} (h : p.Base s f f') {w : Wall B} :
    p.Base s (w.area p.dx f) (w.area p.dx f') := by
  rw [Wall.area_cubic, Wall.area_cubic]
  exact ((Base.refl.mul h).add (Base.refl.mul (h.pow _))).add (Base.refl.mul (h.pow _))

lemma Page.StoryEq.read {S S'} (h : p.StoryEq s S S') :
    p.SpoolEq s (g.read p S) (g.read p S') :=
  ⟨Base.refl.mul h.inner.h.area, h.film.u.sub .refl, Layer.refl.mul h.film.v, h.film.m,
   h.thread.wx, h.thread.wa.sub .refl⟩

variable [TopologicalSpace T] [NormedAlgebra 𝓒 E] [p.Sound]

mk_iff_of_inductive_prop
  OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Page.SpoolEq
  OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Page.spoolEq_iff

lemma Page.closed_spool {y} : IsClosed {x | p.SpoolEq s x y} := by
  simp only [spoolEq_iff, Set.ofPred_and]
  refine IsClosed.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_))))
  · exact p.isClosed_base _ continuous_fst.fst continuous_const
  · exact p.isClosed_layer _ continuous_fst.snd.fst continuous_const
  · exact p.isClosed_layer _ continuous_fst.snd.snd continuous_const
  · exact p.isClosed_layer _ continuous_snd.fst continuous_const
  · exact p.isClosed_layer _ continuous_snd.snd.fst continuous_const
  · exact p.isClosed_layer _ continuous_snd.snd.snd continuous_const

end HarmonicTransfer.FiberEquations

namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
variable [Scale]

section
open scoped FastPack FastEnds
-- Maintain a common background (same in the later section on solver page).
variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

variable {s : Segment}

local notation "G#" => reel s
local notation "P#" => s.page

/-! ## Picard update -/

section

variable (c : EndCue)

/-- Initial state, extended through the segment by frozen seed and cutoff. -/
def launch (s : Segment) : State s := scale (hatch s) (read (c.seed.old s))

def tale (y : State s) : s.Tale :=
  restore c.cord (fog (c.air s) .inner) y

def stroke (y : State s) := oar c.cord (fog (c.air s) .inner) (tale c y)

/-- Drive to use for the correction. Subtract the *flow* of the initial state. -/
def ink (y : State s) := scale (hatch s) (stroke c y - G#.flow P# (launch c s))

/-- One Picard step. -/
def row (y : State s) := ret (ink c y) + launch c s

variable {c}
variable [PagesTheory] {p : Pin s} {g : Grade} {y : State s} {z : Set Face}
variable (hc : c.Valid)
include hc

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem clear (hz : z ⊆ P#.dom) : s.Clear z (c.air s) :=
  fun i => (hc.air.vac s i).mono hz

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem breeze (hz : p.x ∈ s.zone Far) (i) : Breeze p (fog (c.air s) i) :=
  wind (hc.air.small s i) hz

theorem fits_launch (p : Pin s) : Fits p (launch c s) (cost (-0.1)) :=
  (wide_clasp s).fits (by trop []) (incoming_fits hc.seed)

theorem launch_mem (s g) : launch c s ∈ box s g :=
  fun p _ => (fits_launch hc p).mono (by trop [])

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem place (hy : y ∈ box s g) :
    Placed c.cord (fog (c.air s) .inner) g y (tale c y) :=
  placed hc.seed.valid hy

/-- Strict box invariance. -/
theorem strict (hg : g.Slow) (hy : y ∈ box s g) :
    Occupies g (row c y) (cost (-0.01)) := by
  have e : Occupies g (ret (ink c y)) (cost (-0.01)) := by
    refine pay_ret hg (by trop []) (fun p hp => (wide_clasp s).fits (by trop [p.facts]) ?_)
    intro hz
    refine Fits.sub ?_ (fits_launch hc p).flow
    exact (place hc hy).oar_bill hp (breeze hc hz _) (thin_vac domain (hc.air.vac s _))
  exact fun p hp => (e p hp).add ((fits_launch hc p).mono (by trop []))

/-! ### Exactness -/

omit hc

omit [LayoutBounds] in
theorem launch_on : P#.SpoolEq (s.zone Deck) (launch c s) (read (c.seed.old s)) :=
  (wide_clasp s).on _

/-- Actual solution on a backwards pool inside the deck (where our cutoff is 1). -/
structure Actual (c : EndCue) (z : Set Face) (S : s.Tale) : Prop where
  pool : Pool s z
  near : z ⊆ s.zone Deck
  sails : Sailing z c.cord (c.air s) S
  branch : G#.Branch P# z S
  init : s.Seq (z ∩ s.overlap) S (c.seed.old s)

variable {S : s.Tale}

omit [LayoutBounds] in
private theorem ink_iff (hz : z ⊆ s.zone Deck) :
    P#.SpoolEq z (G#.flow P# (y - launch c s)) (ink c y) ↔
    P#.SpoolEq z (G#.flow P# y) (stroke c y) := by
  have e : P#.SpoolEq z (ink c y) (stroke c y - G#.flow P# (launch c s)) :=
    ((wide_clasp s).on _).mono hz
  rw [Reel.flow_sub, Page.SpoolEq.sub_both (x := G#.flow P# y) (G#.flow P# (launch c s))]
  exact ⟨(·.trans e), (·.trans e.symm)⟩

namespace Actual
variable (h : Actual c z S)
variable (hy : y ∈ box s g) (e : s.page.SpoolEq z y (read S))
include h e

omit [LayoutBounds] in
private theorem start : P#.SpoolEq (z ∩ s.overlap) y (launch c s) :=
  ((e.mono inter_subset_left).trans h.init.read).trans
    (launch_on.mono (inter_subset_left.trans h.near)).symm

include hc hy

section

omit [LayoutBounds]

theorem match_story : s.Seq z (tale c y) S :=
  h.sails.same h.branch (place hc hy) e

private theorem exact_ink : P#.SpoolEq z (G#.flow P# (y - launch c s)) (ink c y) := by
  apply (ink_iff h.near).mpr
  have t := h.sails.congr (place hc hy).low (h.match_story hc hy e).symm
  exact (Page.SpoolEq.of_eq (congrArg _ (place hc hy).read.symm)).trans t.oar

private theorem zero_ink : P#.SpoolEq (z ∩ s.overlap) (ink c y) 0 := by
  refine ((h.exact_ink hc hy e).symm.mono inter_subset_left).trans ?_
  rw [Reel.flow_sub]
  exact ((h.start e).flow (h.pool.inter (pool_overlap s)).patch).diff_zero

end

/-- Picard iteration preserves agreement throughout an actual patch:
restoration recovers the given solution there by branch agreement, then
return recovers its state by startup agreement and the drive equation. -/
theorem preserve : P#.SpoolEq z (row c y) (read S) := by
  have d := ret_back h.pool (h.zero_ink hc hy e) (h.start e).diff_zero (h.exact_ink hc hy e)
  exact ((d.add .refl).trans (.of_eq (sub_add_cancel ..))).trans e

end Actual

abbrev seamZone (s : Segment) := s.zone Deck ∩ s.overlap

include hc

omit [LayoutBounds] in
theorem actual_old (s : Segment) : Actual c (seamZone s) (c.seed.old s) where
  pool := (pool_zone s broad_deck).inter (pool_overlap s)
  near := inter_subset_left
  sails :=
    ((old_sails hc.seed s).change (clear hc (pool_overlap s).patch.sub)
      (hc.init s .inner).symm).mono
        ((pool_zone s broad_deck).inter (pool_overlap s)).patch inter_subset_right
  branch := (old_branch hc.seed).mono fun _ hx => ⟨hx.2, hx.1.1, hx.1.2.far⟩
  init := .refl

/-- Fixed point with correct startup gives exact equations. -/
theorem fixed_sails (hy : y ∈ box s g) (fix : row c y = y)
    (e : P#.SpoolEq (seamZone s) y (read (c.seed.old s))) :
    Sailing (s.zone Deck) c.cord (c.air s) (tale c y) := by
  have k := (pool_zone s broad_deck).patch
  refine (place hc hy).sails k (clear hc k.sub) ((ink_iff (Subset.refl _)).mp ?_)
  have diff : ret (ink c y) = y - launch c s := eq_sub_of_add_eq fix
  rw [← diff]
  exact ret_deriv k.sub (((actual_old hc s).zero_ink hc hy e).mono (fun _ hx => ⟨hx, hx.2⟩))

end

/-!
## Jump echoes

We first produce the three echo fields on the weak tile. They must
satisfy jump prescriptions on Ends. They will actually have strong
rates and be promoted to the usual tile later.
-/

section
variable [PagesTheory]

section
variable (c : EndCue) (S : s.Tale)

def write0 :=
  hatch' s * (d0 S (c.air s) - d0 (c.seed.old s) (c.seed.oldAir s))

def write1 :=
  hatch' s * (d1 S (c.air s) - d1 (c.seed.old s) (c.seed.oldAir s))

def writeRate :=
  hatch' s * (jr S (c.air s) - P#.dt (jp (c.seed.oldAir s)))

def writeJ := ret₀ (writeRate c S)

/-- Absolute end jump of potential. -/
def jump := jp (c.seed.oldAir s) + writeJ c S

end

abbrev loudness := cost (-1.82)

structure Emits (f : s.Ground) : Prop where
  zero : P#.Base s.overlap f 0
  bill (p : Pin s) (hp : p.grade = .sharp) : Bill p f loudness

/-- A successful solution through Deck. -/
structure Home (c : EndCue) (S : s.Tale) : Prop where
  valid : c.Valid
  sails : Sailing (s.zone Deck) c.cord (c.air s) S
  placed : Placed c.cord (fog (c.air s) .inner) .sharp (read S) S
  init : s.Seq (seamZone s) S (c.seed.old s)

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem ends_deck (s : Segment) : s.zone Ends ⊆ s.zone Deck := fun _ hx => ⟨hx.1, deck_ends hx.2⟩

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem poolEnds (s : Segment) : Pool s (s.zone Ends) := pool_zone s broad_ends

namespace Home
variable {c : EndCue} {S : s.Tale} (h : Home c S)
include h

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem end_sails : Sailing (s.zone Ends) c.cord (c.air s) S :=
  h.sails.mono (poolEnds s).patch (ends_deck s)

theorem bounds : s.EndBounds S :=
  h.placed.bounds ((air_norm _).trans (h.valid.norm s .inner))

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
private theorem agree : s.Aeq (seamZone s) (c.air s) (c.seed.oldAir s) :=
  fun i => (h.valid.init s i).mono inter_subset_right

omit [LayoutBounds] in
private theorem zone : P#.Patch (seamZone s) := (actual_old h.valid s).pool.patch

omit [LayoutBounds] in
private theorem seed_touch : s.Touch (seamZone s) S (c.air s) .outer :=
  Column.traces_congr h.zone .refl ((old_low h.valid.seed s).rim _) (h.sails.low.rim _)
    (h.init.symm.rim _) (weaken_airEq h.zone.sub (h.agree _).symm)
    ((old_touch h.valid.seed _).mono inter_subset_right)

omit h [Layout] [LayoutBounds] [PagesTheory] in
private theorem dim {f g} (k : P#.Base (seamZone s) f g) :
    P#.Base s.overlap (hatch' s * (f - g)) 0 := by
  intro x hx
  by_cases m : Deck x.1.2
  · rw [map_mul, map_sub, k x ⟨⟨hx.1, m⟩, hx⟩, sub_self, mul_zero, map_zero]
  exact (narrow_clasp s).mul_zero _ x ⟨hx.1, m⟩

section

omit [LayoutBounds]

private theorem rate_zero : P#.Base s.overlap (writeRate c S) 0 :=
  dim ((((h.sails.mono h.zone inter_subset_left).outer.mp h.seed_touch).1).symm.trans
    ((jp_congr h.zone.sub h.agree).dt h.zone))

private theorem flux_zero :
    P#.Base s.overlap (write0 c S) 0 ∧ P#.Base s.overlap (write1 c S) 0 := by
  obtain ⟨z, o⟩ := d_congr h.zone h.sails.low (old_low h.valid.seed s) h.init h.agree
  exact ⟨dim z, dim o⟩

private theorem energy {p : Pin s} (hp : p.grade = .sharp) (hx : p.x ∈ s.zone Deck) :
    Light p S (c.air s) ∧ Light p (c.seed.old s) (c.seed.oldAir s) :=
  ⟨h.placed.light hp (breeze h.valid ⟨hx.1, hx.2.far⟩),
    incoming_light h.valid.seed ⟨hx.1, hx.2.far⟩⟩

theorem emits0 : Emits (write0 c S) where
  zero := h.flux_zero.1
  bill _ hp := (narrow_clasp s).mask (by trop []) fun hx =>
    ((h.energy hp hx).1.zero.sub (h.energy hp hx).2.zero).mono (by trop [])

theorem emits1 : Emits (write1 c S) where
  zero := h.flux_zero.2
  bill _ hp := (narrow_clasp s).mask (by trop []) fun hx =>
    ((h.energy hp hx).1.one.sub (h.energy hp hx).2.one).mono (by trop [])

end

theorem emitsJ : Emits (writeJ c S) where
  zero :=
    ret_base_back (pool_overlap s) (h.rate_zero.mono inter_subset_left) .refl
      ((Page.Base.of_eq (map_zero _)).trans h.rate_zero.symm)
  bill _ hp := by
    refine pay_base (fun q hq _ => ?_) (by trop [])
    have eq : q.time = tide q.x := Pin.slow_time ((hq.trans hp).symm ▸ .sharp)
    rw [← eq]
    refine (narrow_clasp s).mask (by trop [q.facts]) (fun hx => ?_)
    exact ((h.placed.rate (hq.trans hp) (breeze h.valid ⟨hx.1, hx.2.far⟩)).sub
      (incoming_jp h.valid.seed q).dt).mono (by trop [q.facts])

omit [LayoutBounds] in
theorem potential :
    P#.Base (s.zone Ends) (P#.dt (jump c S)) (jr S (c.air s)) := by
  have e := (ret_base_deriv (poolEnds s).patch.sub (h.rate_zero.mono inter_subset_right)).trans
    ((narrow_clasp s).mul_one _)
  rw [jump, map_add]
  exact (Page.Base.refl.add e).trans (.of_eq (add_sub_cancel ..))

end Home

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem fuse_sub (f g i j : s.Ground) : fuse (f - i) (g - j) = fuse f g - fuse i j := by
  rw [fuse, mul_sub, map_sub, sub_add_sub_comm]; rfl

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem fuse_eq {z} (k : P#.Patch z) {f g i j}
    (h : P#.Base z f i) (e : P#.Base z g j) :
    P#.Base z (fuse f g) (fuse i j) :=
  h.add ((Page.Base.refl.mul e).dx k)

omit [LayoutBounds] in
theorem Home.flux {c : EndCue} {S : s.Tale} (h : Home c S) :
    P#.Base (s.zone Ends) (jf (c.seed.oldAir s) + fuse (write0 c S) (write1 c S))
      (target S (c.air s)) := by
  rw [old_target h.valid.seed]
  refine (Page.Base.refl.add (fuse_eq (poolEnds s).patch ((narrow_clasp s).mul_one _)
    ((narrow_clasp s).mul_one _))).trans (.of_eq ?_)
  rw [fuse_sub, target_eq, target_eq, add_sub_cancel]

end

/-!
## Propagation through one full row and echo

Specialize the replay lemmas to the solver page.
-/

abbrev windward (s : Segment) : Column Face s.Ground (Cloud s) 𝓒 := s.weakColumn

variable {ι : Type} {D : Set ι} {seg : ι → Segment}

abbrev Voices (D : Set ι) (seg : ι → Segment) :=
  Verse D (fun i => (seg i).page) (fun i => reel (seg i)) (fun i => windward (seg i))

/-- Compatibility requirements in addition to those of a Verse.
The family of inputs should give, on each good index, a valid cue;
only that index's segment is used for the Beat properties. -/
structure Octave (v : Voices D seg) (c : ι → EndCue) : Prop where
  hat : v.base.Beat fun i => hatch (seg i)
  hat' : v.base.Beat fun i => hatch' (seg i)
  lag {f} : v.base.Beat f → v.base.Beat (fun i => ret₀ (f i))
  lagL {f} : v.lane.Beat f → v.lane.Beat (fun i => retL (f i))
  valid : ∀ i ∈ D, (c i).Valid
  weight : v.lane.Beat fun i => (seg i).weight (c i).cord
  incoming : v.Play fun i => (c i).seed.old (seg i)
  old (b) : v.Tune fun i => fog ((c i).seed.oldAir (seg i)) b
  air (b) : v.Tune fun i => fog ((c i).air (seg i)) b

namespace Octave
variable {v : Voices D seg} {c : ι → EndCue} (h : Octave v c)
variable {y : ∀ i, State (seg i)}
include h

section

omit [Params] [FarApart] [EmissionCurve.Props]

private theorem cut (k : v.Song y) :
    v.Song (fun i => scale (hatch (seg i)) (y i)) := by
  have t := v.lift h.hat
  exact ⟨h.hat.mul k.H, t.mul k.w, t.mul k.ell, t.mul k.m, t.mul k.X, t.mul k.A⟩

private theorem wait (k : v.Song y) :
    v.Song (fun i => ret (y i)) :=
  ⟨h.lag k.H, h.lagL k.w, h.lagL k.ell, h.lagL k.m, h.lagL k.X, h.lagL k.A⟩

theorem start : v.Song (fun i => launch (c i) (seg i)) :=
  h.cut h.incoming.read

end

variable [PagesTheory]

section
variable {g : Grade} (hy : ∀ i ∈ D, y i ∈ box (seg i) g) (k : v.Song y)
include hy

omit [PagesTheory] in
private theorem inner : Verse.Reach D (fun i => (tale (c i) (y i)).inner.h) :=
  fun i hi => (place (h.valid i hi) (hy i hi)).low.rim .inner

include k

theorem play : v.Play (fun i => tale (c i) (y i)) := by
  have t i hi := place (h.valid i hi) (hy i hi)
  exact Verse.build (fun _ _ => shape) (fun i hi => small (hy i hi))
    (fun i hi => (t i hi).tilt) (h.inner hy) (fun i hi => (t i hi).branch.layer)
    (fun i hi => (t i hi).built) h.weight (h.air .inner) k

theorem step : v.Song (fun i => row (c i) (y i)) := by
  have t := h.play hy k
  have d := t.drive h.weight ((h.air .inner).flux (t.rimH .inner) (h.inner hy))
  unfold row ink stroke oar
  simp only [as_inner]
  with_reducible_and_instances exact (h.wait (h.cut (d.sub h.start.flow))).add h.start

end

omit [Params] [FarApart] [EmissionCurve.Props] [PagesTheory] in
theorem write {S : ∀ i, (seg i).Tale}
    (t : v.Play S) (hl : ∀ i ∈ D, (seg i).Low (S i)) :
    v.base.Beat (fun i => writeJ (c i) (S i)) ∧
    v.base.Beat (fun i => write0 (c i) (S i)) ∧
    v.base.Beat (fun i => write1 (c i) (S i)) := by
  have e : Verse.Low D S := fun b i hi => (hl i hi).rim b
  have e' : Verse.Low D (fun i => (c i).seed.old (seg i)) :=
    fun b i hi => (old_low (h.valid i hi).seed (seg i)).rim b
  have p := (v.trC (h.old .outer).φ).sub (v.trC (h.old .inner).φ)
  exact ⟨h.lag (h.hat'.mul ((t.rate e h.air).sub (v.dt p))),
         h.hat'.mul ((t.d0 e h.air).sub (h.incoming.d0 e' h.old)),
         h.hat'.mul ((t.d1 e h.air).sub (h.incoming.d1 e' h.old))⟩

end Octave
end

/-!
## Rig of one step and of reading off the solution

Specialize the family lemmas to preservation of analytic discs.
-/

abbrev units := {z : 𝓡 | ‖z‖ < 1}

/-! ### Generic page on discs -/

abbrev discStrand (A : Type) [NormedCommRing A] [NormedAlgebra 𝓒 A] [NormedAlgebra 𝓡 A]
    [IsScalarTower 𝓡 𝓒 A] [IsUltrametricDist A] :
    Strand units (fun _ => A) where
  Beat := Disc
  limit := Disc.of_tendsto
  one := .const _
  add := Disc.add
  mul := Disc.mul
  smul _ _ := (Disc.const _).smul

namespace OnDisc

variable {B : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B] [NormedAlgebra 𝓡 B]
    [IsScalarTower 𝓡 𝓒 B] [IsUltrametricDist B]
  {L : Type} [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedAlgebra 𝓡 L]
    [IsScalarTower 𝓡 𝓒 L] [IsUltrametricDist L]
  {C : Type} [NormedCommRing C] [NormedAlgebra 𝓒 C] [NormedAlgebra 𝓡 C]
    [IsScalarTower 𝓡 𝓒 C] [IsUltrametricDist C]
  {X E : Type} [NormedCommRing E]
  (p : Page X B L E) (g : Reel B L) (c : Column X B C E)

abbrev discVerse : Verse units (fun _ => p) (fun _ => g) (fun _ => c) where
  base := discStrand _
  lane := discStrand _
  cloud := discStrand _
  R := Disc.const _
  Z := Disc.const _
  nr := Disc.const _
  nz := Disc.const _
  ri := Disc.const _
  gi := Disc.const _
  free := Disc.const _
  H := Disc.const _
  dt h := Disc.cmap h _
  dx h := Disc.cmap h _
  da h := Disc.cmap h _
  dtL h := Disc.cmap h _
  dxL h := Disc.cmap h _
  daL h := Disc.cmap h _
  dq h := Disc.cmap h _
  mount h := Disc.cmap h _
  total h := Disc.cmap h _
  lift h := Disc.cmap h _
  dtC h := Disc.cmap h _
  dxC h := Disc.cmap h _
  dhC h := Disc.cmap h _
  trC h := Disc.cmap h _
  liftC h := Disc.cmap h _
  scalar h := (Disc.const _).smul h

theorem song {y} : (discVerse p g c).Song y ↔ Disc y :=
  ⟨fun h => Disc.prodMk (Disc.prodMk h.H (Disc.prodMk h.w h.ell))
    (Disc.prodMk h.m (Disc.prodMk h.X h.A)),
   fun h => ⟨h.fst.fst, h.fst.snd.fst, h.fst.snd.snd, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd⟩⟩

theorem tune {w} (h : Disc w) : (discVerse p g c).Tune w :=
  ⟨h.fst, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd⟩

section Story
variable {Y Z : Type}
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

theorem family {s : 𝓡 → Story Y Z} : StoryFamily Disc Disc s ↔ Disc s := by
  rw [Story.disc_iff]
  exact ⟨fun h => ⟨h.cell, h.base⟩, fun h => .of_all h.1 h.2⟩

end Story
end OnDisc

/-! ### Solver page -/

open scoped FastPack FastEnds
variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

variable {s : Segment}

section

abbrev singer (s : Segment) : Voices units (fun _ => s) :=
  OnDisc.discVerse s.page (reel s) (windward s)

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
private theorem disc_ret {f : 𝓡 → s.Bulk} (h : Disc f) : Disc (fun i => retL (f i)) :=
  Disc.pi fun b => Disc.pi fun j => ((h.apply b).apply j).cmap _

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem disc_weight (s : Segment) {a} (h : Disc a) :
    Disc (fun i => s.weight (a i)) :=
  Disc.pi fun b => Disc.pi fun j => ((h.apply b).apply j).cmap _

variable [PagesTheory]

section

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory]

private theorem via_fog {w} (h : Disc w) (b) : (singer s).Tune (fun i => fog (w i) b) :=
  OnDisc.tune _ _ _ (Air.disc_via (s.weakenSky.restrictScalars 𝓡) (h.apply b))

private theorem singer_base : (singer s).base.Beat = Disc := rfl
private theorem singer_lane : (singer s).lane.Beat = Disc := rfl

private theorem singer_play {S} : (singer s).Play S ↔ Disc S := by
  rw [Verse.Play, singer_base, singer_lane, OnDisc.family]

end

variable {c : 𝓡 → EndCue} (d : Disc c) (hc : ∀ i, ‖i‖ < 1 → (c i).Valid)
include d hc

omit [PagesTheory] in
private theorem octave_disc (s : Segment) : Octave (singer s) c where
  hat := by rw [singer_base]; exact Disc.const _
  hat' := by rw [singer_base]; exact Disc.const _
  lag := by intro f; rw [singer_base]; exact fun h => Disc.cmap h ret₀
  lagL := by intro f; rw [singer_lane]; exact disc_ret
  valid := hc
  weight := by rw [singer_lane]; exact disc_weight s d.fst
  incoming :=
    singer_play.mpr <| Story.disc_via ((Hold.base s).restrictScalars 𝓡)
      ((Hold.bulk s).restrictScalars 𝓡) d.snd.fst.fst
  old := via_fog ((ice_law.rig d.snd.fst (fun _ _ => mem_univ _)).apply s)
  air := via_fog (d.snd.snd.apply s)

theorem disc_row {g} {y : 𝓡 → State s}
    (dy : Disc y) (hy : ∀ i, ‖i‖ < 1 → y i ∈ box s g) :
    Disc (fun i => row (c i) (y i)) :=
  (OnDisc.song s.page (reel s) (windward s)).mp <|
    (octave_disc d hc s).step hy ((OnDisc.song _ _ _).mpr dy)

theorem disc_tale {g} {y : 𝓡 → State s}
    (dy : Disc y) (hy : ∀ i, ‖i‖ < 1 → y i ∈ box s g) :
    Disc (fun i => tale (c i) (y i)) :=
  singer_play.mp <| (octave_disc d hc s).play hy ((OnDisc.song _ _ _).mpr dy)

omit [PagesTheory] in
theorem disc_write {S : 𝓡 → s.Tale}
    (dt : Disc S) (hl : ∀ i, ‖i‖ < 1 → s.Low (S i)) :
    Disc (fun i => writeJ (c i) (S i)) ∧ Disc (fun i => write0 (c i) (S i)) ∧
      Disc (fun i => write1 (c i) (S i)) := by
  have e := (octave_disc d hc s).write (singer_play.mpr dt) hl
  rw [singer_base] at e
  exact e

end

/-!
## Solve

Actual fixed point construction on a segment. The limit is the same
for both boxes (the grade does not enter the formula). We also prove
local agreement by starting anywhere in the coarser box.
-/

open Filter Topology
variable [PagesTheory]

def moor (s : Segment) (c : EndCue) : State s := boxLimit (row c)

def sol (c : EndCue) : History := fun s => tale c (moor s c)

variable {g : Grade} {c : EndCue}

theorem self_map (hc : c.Valid) (hg : g.Slow) : MapsTo (row c) (box s g) (box s g) :=
  fun _ hy p hp => (strict hc hg hy p hp).mono (by trop [])

structure Anchored (s : Segment) (g : Grade) (c : EndCue) : Prop where
  mem : moor s c ∈ box s g
  fixed : row c (moor s c) = moor s c
  tendsto (y) (hy : y ∈ box s g) : Tendsto (fun n => (row c)^[n] y) atTop (𝓝 (moor s c))

open scoped Pointwise in
private theorem anchor (s : Segment) (hg : g.Slow) :
    RigOn (moor s) {c | c.Valid} ∧ ∀ c : EndCue, c.Valid → Anchored s g c := by
  let θ : 𝓡 := ns (0.001 * (-0.01))
  have hθ : ‖θ‖ < 1 := by unfold θ; trop []
  have rig : RigOn (Function.uncurry row) ({c : EndCue | c.Valid} ×ˢ box s g) :=
    fun _ h e => disc_row h.fst (fun i k => (e i k).1) h.snd (fun i k => (e i k).2)
  have maps (c : EndCue) (hc : c.Valid) (y) (hy : y ∈ box s g) : row c y ∈ θ • box s g :=
    ⟨θ⁻¹ • row c y,
      fun p hp => ((strict hc hg hy p hp).smul _).mono (by unfold θ; trop []),
      smul_inv_smul₀ (show θ ≠ 0 from (cpowN_pos _).ne') _⟩
  obtain ⟨r, e⟩ := (isBox s g).boxLimit_spec row rig hθ maps
  exact ⟨r, fun c hc => ⟨(isBox s g).smul_subset hθ.le (e c hc).1,
    (e c hc).2.1, (e c hc).2.2⟩⟩

theorem anchored (hc : c.Valid) (s) (hg : g.Slow) : Anchored s g c :=
  (anchor s hg).2 c hc

theorem rig_sol : RigOn sol {c | c.Valid} :=
  fun _ h hm => Disc.pi fun s =>
    disc_tale h hm ((anchor s .sharp).1 h hm) (fun i hi => (anchored (hm i hi) s .sharp).mem)

namespace Actual

variable {z : Set Face} {S : s.Tale} (h : Actual c z S)
variable (hc : c.Valid)
include h hc

private theorem agree_state (hg : g.Slow) {y} (hy : y ∈ box s g)
    (e : s.page.SpoolEq z y (read S)) : s.page.SpoolEq z (moor s c) (read S) := by
  refine Page.closed_spool.mem_of_tendsto ((anchored hc s hg).tendsto y hy)
    (Eventually.of_forall (fun n => ?_))
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.preserve hc ((self_map hc hg).iterate n hy) ih

/-- Local agreement. Apply when the local state can be extended to
a member of the (coarser) solver box. -/
theorem agree {y} (hy : y ∈ box s .weak)
    (e : s.page.SpoolEq z y (read S)) : s.Seq z (sol c s) S :=
  h.match_story hc (anchored hc s .weak).mem (h.agree_state hc .weak hy e)

end Actual

theorem home (hc : c.Valid) (s) : Home c (sol c s) := by
  have a := anchored hc s .sharp
  have j := actual_old hc s
  have e := j.agree_state hc .sharp (launch_mem hc s _) (launch_on.mono j.near)
  have t : Placed c.cord (fog (c.air s) .inner) .sharp (moor s c) (sol c s) := place hc a.mem
  have r : read (sol c s) = moor s c := t.read
  exact ⟨hc, fixed_sails hc a.mem a.fixed e, r.symm ▸ t, j.match_story hc a.mem e⟩

end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
