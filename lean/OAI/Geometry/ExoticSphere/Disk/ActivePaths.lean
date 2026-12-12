import OAI.Geometry.ExoticSphere.Disk.MatrixEntries
import OAI.Geometry.ExoticSphere.Holonomy.ConnectedOperations

/-!
Disjoint disk embeddings can be joined by active paths under the prescribed endpoint conditions.
This controls transport of matrix entries.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Disk.MatrixEntries

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG MonoidalCategory
open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.Truncation.SupportCone
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}
    {G : Type} [Group G] {O : CoordinateRing G}
    {P : MatrixLabels (SlotSystem.slots J) O}
    {X : SplitDiagram J DGCat}

def Routable (J : Type u) [Category.{v} J] [HasProjections J] : Prop :=
  ∀ {x y : J} (d : Slot x → Slot y),
    ∃ f : x ⟶ y, ∀ i, slotMap f i = some (d i)

private theorem live_equal {p : x ⟶ y} (hp : Projects p) {f : x ⟶ z}
    (e : live f = live p) :
    ∃ k : y ⟶ z, Active k ∧ f = p ≫ k := by
  obtain ⟨t, r, k, hr, hk, rfl⟩ := HasProjections.factor f
  have l : live r = live (r ≫ k) := by
    ext i
    change (∃ j, slotMap r i = some j) ↔ (∃ j, slotMap (r ≫ k) i = some j)
    simp only [slotMap_comp]
    cases slotMap r i with
    | some j => exact iff_of_true ⟨_,rfl⟩ (hk j)
    | none => simp
  obtain ⟨rfl, h⟩ := HasProjections.proj_unique hr hp (l.trans e)
  have := show r = p by simpa using h
  subst r; exact ⟨k, hk, rfl⟩

namespace Routable
variable (h : Routable J) (i : Slot x)
include h i

theorem terminalArity : Collects x := by
  intro y
  obtain ⟨f, hf⟩ := h (fun _ : Slot y => i)
  exact ⟨f, fun j => ⟨_, hf j⟩⟩

theorem coversCuts {r s : y ⟶ x} (c : Cuts r s) : CoversCuts r s := by
  intro z a b p q d
  obtain ⟨l, hl, _⟩ := HasProjections.proj_inert c.fst i
  obtain ⟨k, hk, _⟩ := HasProjections.proj_inert c.snd i
  let g : Slot z → Slot y := fun t => if t ∈ live p then l else k
  have hg (t : Slot z) : g t ∈ live r ↔ t ∈ live p := by
    unfold g
    split
    · exact iff_of_true ⟨_, hl⟩ ‹_›
    · have nk : k ∈ live s := ⟨_, hk⟩
      rw [c.compl] at nk
      exact iff_of_false nk ‹_›
  obtain ⟨f, hf⟩ := h g
  have alive (r : y ⟶ x) (t : Slot z) : t ∈ live (f ≫ r) ↔ g t ∈ live r := by
    change (∃ j, slotMap (f ≫ r) t = some j) ↔ _
    simp only [slotMap_comp, hf]
    rfl

  have eq₁ : live (f ≫ r) = live p :=
    Set.ext fun t => (alive r t).trans (hg t)
  have eq₂ : live (f ≫ s) = live q := by
    ext t
    rw [alive, c.compl, d.compl]
    exact not_congr (hg t)
  obtain ⟨u, hu, eu⟩ := live_equal d.fst eq₁
  obtain ⟨v, hv, ev⟩ := live_equal d.snd eq₂
  exact ⟨f, u, v, (fun t => ⟨_, hf t⟩), hu, hv, eu, ev⟩

end Routable

namespace Interval
open Holonomy
open Holonomy.AtlasContexts

local notation "D" => AtlasContexts diskAtlas
local notation "M" => ReflectionContexts diskReflections

theorem diskRoutable : Routable D := by
  intro x y d
  obtain ⟨f, hf⟩ := AtlasContexts.routes_exist (x := ⟨x⟩) (y := ⟨y⟩) d
  exact ⟨f.underlying, hf⟩

theorem reflectedRoutable : Routable M := by
  intro x y d
  obtain ⟨f, _, hf⟩ := ReflectionContexts.routes_exist (x := ⟨x⟩) (y := ⟨y⟩) false d
  exact ⟨f.underlying, hf⟩

/-- The disk and the disk over an interval. -/
abbrev diskPoint : D := AtlasContexts.one Topology.Prism.unit ()

abbrev intervalContext : D := AtlasContexts.one Topology.Prism.interval ()

abbrev evaluation (t : Topology.Prism.interval) : intervalContext ⟶ diskPoint :=
  intervalContext.step (Topology.Prism.const Topology.Prism.unit t)

theorem activeEval (t : Topology.Prism.interval) : Active (evaluation t) := active_step _ _

private abbrev center : Topology.Prism.unit := Topology.Prism.unit.point

private theorem span {P : Topology.Prism} (p q : Topology.Prism.unit ⟶ P) :
    ∃ r : Topology.Prism.interval ⟶ P,
      Topology.Prism.const Topology.Prism.unit (0 : Topology.Prism.interval) ≫ r = p ∧
      Topology.Prism.const Topology.Prism.unit (1 : Topology.Prism.interval) ≫ r = q := by
  refine ⟨Topology.Prism.interpolationMap (Topology.Prism.const _ (p center))
      (Topology.Prism.const _ (q center)) (𝟙 _),
    Topology.Prism.ext fun x => ?_, Topology.Prism.ext fun x => ?_⟩ <;> rw [Topology.Prism.unit_eq x center]
  · exact Topology.Prism.interpolation_zero _ _
  · exact Topology.Prism.interpolation_one _ _

variable {u : D}

private lemma hits_unique_slot {f : u ⟶ diskPoint} (hf : Active f) (i : u.Pos) :
    hits f i (0 : Fin 1) := by
  obtain ⟨j, hj⟩ := (AtlasContexts.active_iff f).mp hf i
  exact Subsingleton.elim (α := Fin 1) j 0 ▸ hj

private def embedding {f : u ⟶ diskPoint} (hf : Active f) (i : u.Pos) : DiskEmbeddings.Embedding :=
  (embeddingFamily f (hits_unique_slot hf i)).directEmbedding
    ((disjointFamily f (0 : Fin 1)).ok i _ rfl) center

private lemma pairwise_disjoint_ranges {f : u ⟶ diskPoint} (hf : Active f) :
    Pairwise fun i j => Disjoint (Set.range (embedding hf i).base)
      (Set.range (embedding hf j).base) :=
  fun {i j} ne => (disjointFamily f (0 : Fin 1)).disjointImages ne (hits_unique_slot hf i)
    (hits_unique_slot hf j) center

theorem exists_active_path {f g : u ⟶ diskPoint} (hf : Active f) (hg : Active g) :
    ∃ d : u ⟶ intervalContext, Active d ∧ d ≫ evaluation 0 = f ∧ d ≫ evaluation 1 = g := by
  obtain ⟨r, r0, r1⟩ := span (path f) (path g)
  obtain ⟨h, h0, h1, ha, hfl⟩ :=
    DiskEmbeddings.smoothFamilyOn _ _ (pairwise_disjoint_ranges hf) (pairwise_disjoint_ranges hg)
  let w : (i : u.Pos) → EmbeddingFamily Topology.Prism.interval (u.productChart i) disk :=
    fun i => SmoothFamilyOn.embeddingFamily (hfl i)
  let sh : DisjointFamily Topology.Prism.interval false u.productChart disk :=
    .full w (fun _ _ e t => ha t e) (fun _ _ => rfl)
  let d : u ⟶ intervalContext :=
    AtlasContexts.morphism r (fun _ => sh) (fun _ _ _ _ _ => Subsingleton.elim ..)
  have endpt (t : Topology.Prism.interval) {k : u ⟶ diskPoint} (hk : Active k)
      (he : ∀ i, h i t = embedding hk i)
      (re : Topology.Prism.const Topology.Prism.unit t ≫ r = path k) :
      d ≫ evaluation t = k := by
    refine AtlasContexts.ext re ?_
    intro j
    rw [Subsingleton.elim (α := Fin 1) j 0]

    refine (AtlasContexts.disjointFamily_comp_step d (Topology.Prism.const Topology.Prism.unit t)
        (0 : Fin 1)).trans ?_
    refine DisjointFamily.ext (fun i => iff_of_true trivial (hits_unique_slot hk i)) ?_
    intro i _ _
    exact EmbeddingFamily.ext fun z => by
      rw [Topology.Prism.unit_eq z center]
      exact congrArg (fun b : DiskEmbeddings.Embedding => b.toFiberEmbedding) (he i)
  exact ⟨d, (AtlasContexts.active_iff d).mpr (fun _ => ⟨(0 : Fin 1), trivial⟩),
    endpt _ hf h0 r0, endpt _ hg h1 r1⟩

abbrev reflectedPoint : M := (includeDirect diskReflections).obj diskPoint

abbrev reflectedEval (t : Topology.Prism.interval) :=
  (includeDirect diskReflections).map (evaluation t)

theorem activeReflectedEval (t : Topology.Prism.interval) : Active (reflectedEval t) :=
  show Active (evaluation t) from activeEval t

private theorem positive {u : M} {f g : u ⟶ reflectedPoint}
    (hf : Active f) (hg : Active g)
    (pf : ReflectionContexts.flip f = false) (pg : ReflectionContexts.flip g = false) :
    ∃ d, Active d ∧ d ≫ reflectedEval 0 = f ∧ d ≫ reflectedEval 1 = g := by
  obtain ⟨d, ad, ed, ed'⟩ :=
    exists_active_path (f := ReflectionContexts.arrow f) (g := ReflectionContexts.arrow g) hf hg
  exact ⟨(includeDirect diskReflections).map d, ad,
    ReflectionContexts.ext pf.symm ed, ReflectionContexts.ext pg.symm ed'⟩

end Interval

namespace MatrixEvaluation

lemma independent_pre {K : MatrixEntries.Indices P X} (E : MatrixEvaluation K x)
    {f g : y ⟶ x} (hf : Active f) (hg : Active g)
    (h : E.IndependentOfMap hf hg) {d : z ⟶ y} (hd : Active d) :
    E.IndependentOfMap (hd.comp hf) (hd.comp hg) := by
  rw [E.independentOfMap_iff] at h ⊢
  intro u
  rw [IndexedEntry.map_comp hd hf, IndexedEntry.map_comp hd hg]
  exact h _

end MatrixEvaluation

namespace Interval

open Holonomy

section
variable {P : MatrixLabels (SlotSystem.slots (ReflectionContexts diskReflections)) O}
  {X : SplitDiagram (ReflectionContexts diskReflections) DGCat}
  {K : MatrixEntries.Indices P X} {E : MatrixEvaluation K reflectedPoint}

private theorem via_reflection
    (flip : E.Fixes (active_turn diskReflections diskPoint))
    {u : ReflectionContexts diskReflections} {f : u ⟶ reflectedPoint} (hf : Active f) :
    ∃ (g : u ⟶ reflectedPoint) (hg : Active g), ReflectionContexts.flip g = false ∧
      E.IndependentOfMap hf hg := by
  cases e : ReflectionContexts.flip f
  · exact ⟨f, hf, e, fun _ => rfl⟩
  · let t := (turn diskReflections).app diskPoint
    refine ⟨f ≫ t, hf.comp (active_turn diskReflections diskPoint), ?_, ?_⟩
    · change (ReflectionContexts.flip f ^^ true) = false
      rw [e]; rfl
    rw [E.independentOfMap_iff]
    intro n
    rw [IndexedEntry.map_comp hf (active_turn diskReflections diskPoint)]
    exact ((E.fixes_iff _).mp flip _).symm

theorem independentOfMap_reflectedPoint (time : E.IndependentOfMap (activeReflectedEval 0)
      (activeReflectedEval 1))
    (flip : E.Fixes (active_turn diskReflections diskPoint))
    {u : ReflectionContexts diskReflections} {f g : u ⟶ reflectedPoint} (hf : Active f)
      (hg : Active g) :
    E.IndependentOfMap hf hg := by
  obtain ⟨_, af, pf, ef⟩ := via_reflection flip hf
  obtain ⟨_, ag, pg, eg⟩ := via_reflection flip hg
  obtain ⟨d, hd, rfl, rfl⟩ := positive af ag pf pg
  intro s t v
  exact (ef v).trans ((E.independent_pre _ _ time hd v).trans (eg v).symm)

theorem collects_reflectedPoint : Collects reflectedPoint :=
  reflectedRoutable.terminalArity (x := reflectedPoint) (0 : Fin 1)

/-- `ReflectionContexts` disk criterion. -/
theorem reflectedBinary (h : X.Segal)
    {u : ReflectionContexts diskReflections} {p q m : u ⟶ reflectedPoint} {c : Cuts p q}
      {hm : Active m}
    (time : E.IndependentOfMap (activeReflectedEval 0) (activeReflectedEval 1))
    (flip : E.Fixes (active_turn diskReflections diskPoint))
    (stack : E.PreservesProduct c hm) :
    Generators E where
  segal := h
  terminalArity := collects_reflectedPoint
  independent _ _ := independentOfMap_reflectedPoint time flip _ _
  binaryGenerator := ⟨_, _, _, _, _, _, reflectedRoutable.coversCuts (x := reflectedPoint) (0 : Fin 1) c, stack⟩

end

variable {P : MatrixLabels (SlotSystem.slots (AtlasContexts diskAtlas)) O}
  {X : SplitDiagram (AtlasContexts diskAtlas) DGCat}
  {K : MatrixEntries.Indices P X} {E : MatrixEvaluation K diskPoint}

theorem independentOfMap_diskPoint (time : E.IndependentOfMap (activeEval 0) (activeEval 1))
    {u : AtlasContexts diskAtlas} {f g : u ⟶ diskPoint} (hf : Active f) (hg : Active g) :
    E.IndependentOfMap hf hg := by
  obtain ⟨d, hd, rfl, rfl⟩ := exists_active_path hf hg
  exact E.independent_pre _ _ time hd

theorem collects_diskPoint : Collects diskPoint :=
  diskRoutable.terminalArity (x := diskPoint) (0 : Fin 1)

theorem diskBinary (h : X.Segal)
    {u : AtlasContexts diskAtlas} {p q m : u ⟶ diskPoint} {c : Cuts p q} {hm : Active m}
    (time : E.IndependentOfMap (activeEval 0) (activeEval 1))
    (stack : E.PreservesProduct c hm) :
    Generators E where
  segal := h
  terminalArity := collects_diskPoint
  independent _ _ := independentOfMap_diskPoint time _ _
  binaryGenerator := ⟨_, _, _, _, _, _, diskRoutable.coversCuts (x := diskPoint) (0 : Fin 1) c, stack⟩

end Interval

end Disk.MatrixEntries

end

end OAI.Geometry.ExoticSphere
