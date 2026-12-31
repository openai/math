module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.PatchBridge
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure
public import OAI.NumberTheory.Langlands.BlochKato.SR.Rig
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hearing
import OAI.NumberTheory.Langlands.BlochKato.Cal.Thermal
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Cal.Turn

/-!
# Spots and pitch patches

For calibrated observations over a sky, the primes in a phase ray may
also vary. Use patch limits of *spots*, to pass relative pitch tests
along phase rays.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory Cal

variable {J I : Type} {V : UFrame I} {L : UFrame J}

/-- Filter image. -/
abbrev aim (f : J → I) (L : UFrame J) : UFrame I :=
  ⟨L.ultra.map f⟩

section
variable {Ω : J × I → Type} [∀ p, MeasurableSpace (Ω p)]
    {μ : ∀ p, Measure (Ω p)}

abbrev fiber (j : J) (x : Σ i, Ω (j,i)) : Sigma Ω := ⟨(j,x.1),x.2⟩

lemma spot_patch (w : (L.prod V).Spot μ) :
    PatchLimit L w.u (fun j l => ∃ v : V.Spot (fun i => μ (j,i)), l = aim (fiber j) v.u) := by
  intro P h
  refine w.le_tail (UFrame.eventually_tail.mpr ?_)
  intro s hs
  refine (L.eventually_prod).mpr ?_
  filter_upwards [h] with j hj
  have t : ∀ᶠ x in V.tail (fun i => μ (j,i)), P (fiber j x) :=
    UFrame.tail_iff_spot.mpr fun v => hj _ ⟨v,rfl⟩
  exact UFrame.eventually_tail.mp t hs

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {D : Hub} {P : Pattern C D}
    {k : I → ℕ} {r : ℝ} {X : I → EN.Geo finiteKit}
    {c : Loom P k X} {Ω : I → Type} {e : ∀ i, Eye (X i) (Ω i)}
    {w : ∀ i, Ω i}

lemma aim_weighsAt (f : J → I)
    (h : WeighsAt L.f r (fun j => c (f j)) (fun j => e (f j)) (fun j => w (f j))) :
    WeighsAt (aim f L).f r c e w := by
  intro m _ _ S P Q t t' ht l
  exact h S P Q ht (show Tendsto (fun j => t (f j)) _ _ from l)

private lemma aim_rings (f : J → I)
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {S : Stack P.shape m} {T : Stack P.shape n}
    {A : ∀ i, Matrix n m (D.W (k i))} {M}
    (h : RingsAt L.f r (fun j => c (f j)) (fun j => e (f j)) (fun j => w (f j))
      S T (fun j => A (f j)) M) :
    RingsAt (aim f L).f r c e w S T A M := by
  intro t ht a b hb l
  exact h ht hb (show Tendsto (fun j => a (f j)) _ _ from l)

lemma aim_shows (f : J → I)
    {pos : ∀ i, TimeGroup (C.G (k i))}
    (h : Shows P L (k ∘ f) r (fun j => c (f j)) (fun j => e (f j)) (fun j => w (f j))
      Set.univ (fun j => pos (f j))) :
    Shows P (aim f L) k r c e w Set.univ pos := by
  intro z hz hz' l
  have t := h hz hz' l
  exact ⟨fun b j => aim_rings f (t.scalar b j),
    fun b j => aim_rings f (t.op b j),
    fun b j => aim_rings f (t.row b j)⟩

/-- Supplying the Lipschitz hypothesis of pitch patching. -/
lemma graph_lip (W : Type) [CommRing W] [Finite W] {G : EN.Geo finiteKit}
    {Y : Type} {u : Eye G Y}
    (h : Resolves u) (rate : G.rate (.ofFinite W) = r) :
    GraphLip W u r := by
  intro m n _ _ _ A a ha x y w
  obtain ⟨cone,⟨_,_,law⟩,_⟩ := h
  rw [Real.dist_eq]
  refine (law.J_lip x y _ w).trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
  refine le_of_sq_le_sq ?_ (by positivity)
  change dist (Tone.state G (heat (A := Cal.Strip W (m ⊕ n)) Port.std (graph A) a)) 0 ^ 2 ≤ _
  rw [((on_graph A).beam (L := Cal.Strip W (m ⊕ n)) Port.std ha.le ha.le).self, rate_reg, rate, mul_pow]
  nth_rw 1 [mul_comm (Fintype.card n : ℝ)]
  rw [sq a]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total 0 (r * Fintype.card n) with h|h
  · rw [Real.sq_sqrt h]
  · exact h.trans (sq_nonneg _)

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Illuminated lanterns

A lantern (rig with one eye and phase) witnessing calibration of the
marker charts. We use the wiring theory with **all** available
leg-table entries in the circuit.
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable {I : Type} {U : UFrame I}

namespace Rig

variable (p : Rig T U)

abbrev loom : Loom T.pattern p.k p.X := fun i => T.loom (p.i i)

abbrev pick : Crayon B.D p.k := fun i => T.pick (p.i i)

lemma Good.weighs {p : Rig T U} (h : p.Good) :
    Weighs U.f (speed n) p.loom :=
  h.run.pat.weighs.comp h.tends

lemma Good.rate {p : Rig T U} (h : p.Good) (i) :
    (p.X i).rate (.ofFinite (p.Letter i)) = speed n :=
  h.run.rate _

end Rig

namespace Lantern
variable (l : Lantern T U)

structure Illuminated : Prop extends l.Valid where
  lit : WeighsAt U.f (speed n) l.loom l.w.e l.w.atPhase

/-- Use every available table. -/
def list : LegList B.C l.k :=
  LegTable T.pattern l.k (fun S T => RingsAt U.f (speed n) l.loom l.w.e l.w.atPhase S T)

abbrev circuit :=
  T.pattern.circuit U l.k l.pick l.list

lemma tunes : Tunes T.pattern U l.k l.pick l.list l.circuit :=
  T.pattern.tunes ..

variable {l}

namespace Illuminated

lemma hears (h : l.Illuminated) :
    Hears T.pattern U l.k (speed n) l.pick l.loom l.w.e l.w.atPhase l.list :=
  ⟨Eventually.of_forall h.watch.ok,h.toGood.weighs,h.lit,
    h.toGood.run.pat.base U _ h.tends,fun v => v⟩

lemma rate (h : l.Illuminated) : WordRate U.f l.X (speed n) l.Letter :=
  h.hears.wordRate

lemma heard [Hearing] (h : l.Illuminated) :
    Heard T.pattern U l.k (speed n) l.pick l.loom l.w.e l.w.atPhase l.list :=
  Hearing.heard h.hears

end Illuminated
end Lantern

namespace Venue

private lemma by_mass {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ ν : ∀ i, Measure (Ω i)} {b : ℝ} (hb : 0 < b)
    (h : ∀ i, ENNReal.ofReal b • μ i ≤ ν i) (w : U.Spot μ) :
    Hits U ν w.u Sigma.fst (fun x => x.2) := by
  have s : U.Slide μ ν (fun _ => id) := by
    refine UFrame.Slide.of_map_le b.toNNReal⁻¹ (Eventually.of_forall fun i =>
      ⟨measurable_id,?_⟩)
    rw [Measure.map_id]
    refine le_trans ?_ (show (↑(b.toNNReal⁻¹) : ENNReal) • ENNReal.ofReal b • μ i ≤ _ from
      fun s => mul_le_mul_right (h i s) _)
    rw [smul_smul, ENNReal.coe_inv (by positivity : b.toNNReal ≠ 0),
      ←ENNReal.ofReal, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]
  exact s.2.mono_left w.le_tail

variable (A : Venue T)

theorem arm_hits (w : A.stage.ArmSpot) :
    Hits T.U (fun i => phaseMeasure (T.Gr i) A.p) w.u Sigma.fst (fun x => x.2) :=
  by_mass (logPrime_pos A.p) (fun i => (A.light i).axis_scale.le) w

theorem face_hits {f} (w : A.stage.FaceSpot f) :
    Hits T.U (fun i => legMeasure (T.Gr i) A.p) w.u Sigma.fst (fun x => x.2) :=
  by_mass (A.factor_pos f) (fun i => (A.factor_law f i).le.trans Measure.restrict_le_self) w

end Venue
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Resonance on both axes and on rays

The calibrated wiring law is available at spots, in both orientations,
even as we take the sky limit with varying anchor prime.
On rays, the leg table plays at each finite limiting pitch.
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable {I : Type} {U : UFrame I}

abbrev Lantern.Lit (l : Lantern T U) :=
  WeighsAt U.f (speed n) l.loom l.w.e l.w.atPhase

abbrev Lantern.Plays (l : Lantern T U)
    (pos : ∀ i, TimeGroup (l.Gr i)) :=
  Shows T.pattern U l.k (speed n) l.loom l.w.e l.w.atPhase Set.univ pos

namespace Rig
variable (p : Rig T U)

def note (o : Bool) (k : ℤ) (i : p.FaceIx) :=
  let z := T.leg (p.i i.1) k i.2
  if o then z⁻¹ else z

structure Resonant : Prop extends p.Good where
  side (o b w) : (p.axis o b w).Lit
  rayTests (o) {s} : 0 < s → ∀ {f} (w : p.FaceSpot f),
    (p.ray o s w).Lit ∧ ∀ k, (p.ray o s w).Plays (p.note o k)

end Rig

namespace Venue

lemma Good.resonant {A : Venue T} (h : A.Good) : A.stage.Resonant where
  toGood := h.stage
  side o b w := by
    cases o
    · exact h.pat.axis b _ h.good _ _ _ (A.arm_hits w)
    · exact h.pat.axis (!b) _ h.good _ _ _ (A.arm_hits w)
  rayTests o s hs f w := by
    cases o
    · exact h.pat.ray _ h.good _ hs _ _ _ (A.face_hits w)
    · let v := A.stage.flip f w
      have hit := Tendsto.comp (A.face_hits v) (A.stage.flip_tends f w)
      obtain ⟨a,b⟩ := h.pat.ray _ h.good _ (inv_pos.mpr hs)
        w.u Sigma.fst (fun i => i.2.swap) hit
      refine ⟨a.change hs tendsto_const_nhds,fun k => ?_⟩
      specialize b (-k)
      intro z hz hz' l
      have e : (fun i : A.stage.FaceIx => B.C.leg (T.k i.1) (-k) i.2.swap) =
          A.stage.note true k := by
        funext i
        exact phaseLeg_swap ..
      rw [e] at b
      exact (b hz hz' l).imp (fun w => RingsAt.change w hs tendsto_const_nhds)

end Venue

namespace Sky

lemma Stable.resonant {Y : Sky T} (h : Y.Stable) : Y.stage.Resonant where
  toGood := h.stage
  side o b w := by
    apply PatchLimit.weighsAt (spot_patch w)
    refine Eventually.of_forall fun p l ⟨v,e⟩ => ?_
    subst l
    exact aim_weighsAt (fiber p) ((h.arena p).toGood.resonant.side o b v)
  rayTests o s hs f w := by
    have a (p) := (h.arena p).toGood.resonant
    have b := h.stage.ray o hs w
    constructor
    · apply PatchLimit.weighsAt (spot_patch w)
      refine Eventually.of_forall fun p l ⟨v,e⟩ => ?_
      subst l
      exact aim_weighsAt (fiber p) ((a p).rayTests o hs v).1
    intro k
    apply PatchLimit.shows (spot_patch w) (T.cast.pattern_valid _)
    refine fun _ => Eventually.of_forall fun p l ⟨v,e⟩ => ?_
    subst l
    refine ⟨Eventually.of_forall fun i =>
      graph_lip _ (b.watch.ok i) (b.toGood.rate _), ?_,?_⟩
    · exact b.toGood.run.pat.weighs.comp (by exact v.fst)
    · exact (aim_shows (fiber p) (((a p).rayTests o hs v).2 k)).mono (Set.subset_univ _)

end Sky

namespace Rig.Resonant

variable {p : Rig T U} (h : p.Resonant)
include h

lemma axis (o b w) : (p.axis o b w).Illuminated :=
  ⟨h.toGood.axis ..,h.side ..⟩

lemma ray (o) {s} (hs : 0 < s) {f} (w : p.FaceSpot f) :
    (p.ray o s w).Illuminated :=
  ⟨h.toGood.ray _ hs _, (h.rayTests _ hs w).1⟩

end Rig.Resonant

namespace Rig

abbrev legAt (p : Rig T U) (o : Bool)
    (z : ∀ i, TimeGroup (p.Gr i)) : Lantern T U where
  toRig := p
  w := {
    Ω := _
    e := fun i => (p.view o i).rel
    atPhase := z
  }

lemma Good.legAt {p : Rig T U} (h : p.Good)
    (o) (z)
    (hit : Hits T.U (fun i => TimeGroup.kappa (T.Gr i)) U p.i z)
    (bd : ∃ L : ℝ, ∀ᶠ i in U.f, |(z i).1.toAdd| ≤ L) :
    (p.legAt o z).Illuminated := by
  refine ⟨⟨h,⟨?_⟩⟩,?_⟩
  · intro i
    obtain ⟨l,r⟩ := h.run.rel o (p.i i)
    exact ⟨(h.run.sound o _).cone, ⟨_,_,l⟩,r⟩
  cases o
  · exact (h.run.pat.rel _ _ _ hit bd).1
  let μ := fun i => TimeGroup.kappa (T.Gr i)
  have s : T.U.Slide μ μ (fun _ => Inv.inv) :=
    UFrame.Slide.of_map_le 1 (Eventually.of_forall fun i =>
      ⟨measurable_inv,by simp⟩)
  have v : Hits T.U μ U p.i (fun i => (z i)⁻¹) := s.2.comp hit
  have a := (h.run.pat.rel _ _ _ v (by simpa using bd)).1
  obtain ⟨L,b⟩ := bd
  obtain ⟨x,-,l⟩ := (isCompact_Icc (a := -L) (b := L)).ultrafilter_le_nhds
    (U.ultra.map fun i => (z i).1.toAdd) (le_principal_iff.mpr (b.mono fun _ => abs_le.mp))
  change Tendsto (fun i => (z i).1.toAdd) U.f _ at l
  exact a.change (Real.exp_pos (-x)) l.neg.rexp

end Rig
end OAI.NumberTheory.Langlands.BlochKato.SR
