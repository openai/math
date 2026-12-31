module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
public import OAI.NumberTheory.Langlands.BlochKato.Float
public import OAI.NumberTheory.Langlands.BlochKato.Wash
public import OAI.NumberTheory.Langlands.BlochKato.BelowTilt
import OAI.NumberTheory.Langlands.BlochKato.PullBound
import OAI.NumberTheory.Langlands.PhaseUnfold

/-! # Weak convergence of ray fields -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}


variable {d : PosReal} {Ω : Type} [MeasurableSpace Ω]

lemma Wash.copies {f : Ω → Tone A} (h : Wash f) (n) :
    Wash (fun z => (f z).copies n) where
  meas := (Tone.continuous_copies n).measurable.comp h.meas
  good z := (h.good z).copies n
  bounded := h.bounded.imp fun _ hb z => Tone.copies_bound (hb z) n

lemma Wash.float {f : Ω → Tone A} (h : Wash f)
    {X} {e : Eye X Ω} {μ} (he : e.Basic μ)
    (ha : (e.repl μ d).Basic μ) (hr : e.RepLaw μ d)
    {x : State (replica d X) A} {y : RepSeq X A} (hy : RepTo y x) :
    Floats μ UFrame.omega.f (fun n => repScale d n ^ 2)
      (fun n z => e.J (y n) ((f z).copies n) z)
      (fun z => (e.repl μ d).J x (f z) z) where
  start n := (h.copies n).read he _
  stop := h.read ha x
  test w hw := by
    obtain ⟨_,hb⟩ := h.state (replica d X)
    simp only [← integral_const_mul, mul_left_comm (_ ^ 2)]
    exact hr.weak_J hy h.meas.aemeasurable (.of_forall h.good) (.of_forall hb) w hw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}



omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma Bend.chosen_below (t : Bend G M p A) (d n j z) :
    (t.below d n).chosen j z = (t.chosen j z).copies n := by
  by_cases hz : z ∈ t.active <;> simp [chosen, below, hz]

namespace Engine.Backed

variable [ReplicaAPI] (h : E.Backed d)
  {x : State (replica d E.X) A} {y : RepSeq E.X A} (hy : RepTo y x)
include h hy

lemma rel_float (hs : s.Valid) :
    Floats (kappa G) UFrame.omega.f (fun n => repScale d n ^ 2)
      (fun n => E.Jrel (s.copies n) (y n)) ((E.repl d).Jrel s x) := by
  unfold Jrel
  simp only [Script.rel_copies]
  exact hs.rel_wash.float h.rel h.rel_repl h.repRel hy

lemma axis_float (hs : s.Valid) (i p) :
    Floats (phaseMeasure G p) UFrame.omega.f (fun n => repScale d n ^ 2)
      (fun n => E.Jaxis i (s.copies n) (y n) p) ((E.repl d).Jaxis i s x p) := by
  unfold Jaxis
  simp only [Script.axis_copies]
  exact (hs.axis_wash i p).float (h.axis i p) (h.axis_repl i p) (h.repAxis i p) hy


variable [SecondCountableTopology G]

lemma pull_float (hs : s.Valid) (p) {r} (hr : 0 < r) :
    Floats (legMeasure G p) UFrame.omega.f (fun n => repScale d n ^ 2)
      (fun n => E.pull (s.copies n) (y n) p r) ((E.repl d).pull s x p r) := by
  obtain ⟨l,hl⟩ := hs.legs p
  have hl' (n) : ∀ m ∉ l, ∀ z : PhasePair G p,
      (s.copies n).rel (phaseLeg (B.phi p) m z) = 0 := by
    intro m hm z; simp [hl m hm]
  rw [funext (pull_eq h.rel_repl hl x r),
    funext (fun n => funext (pull_eq h.rel (hl' n) (y n) r))]
  have a i := h.axis_float hy hs i p
  refine (((a false).pull Measure.quasiMeasurePreserving_fst).add
    (((a true).pull Measure.quasiMeasurePreserving_snd).const_mul _)).add
    (Floats.sum l fun m _ => ?_)
  exact ((h.rel_float hy hs).pull (quasiMeasurePreserving_phaseLeg ..)).weight _
    (contact_mem _ _ _ hr)

lemma leak_float (hs : s.Valid) (hp : p ∈ B.good) {t : Bend G M p A}
    (ht : t.Valid (rate (E.repl d).X) s) (j) :
    Floats (legMeasure G p) UFrame.omega.f (fun n => repScale d n ^ 2)
      (fun n => E.leak (s.copies n) (t.below d n) (y n) j) ((E.repl d).leak s t x j) := by
  unfold leak
  simp only [Bend.chosen_below]

  have hr := M.pos _ j.property
  exact ((ht.wash j).float (h.ray hp hr) (h.ray_repl hp hr) (h.repRay hp hr) hy).sub
    (h.pull_float hy hs p hr)

end Engine.Backed
end OAI.NumberTheory.Langlands.BlochKato
