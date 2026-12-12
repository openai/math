import OAI.Geometry.Skein.BallSplitting
import OAI.Geometry.Skein.Khovanov.LeeDeformation
import OAI.Geometry.Skein.Khovanov.LinkLabels
import OAI.Geometry.Skein.Lee.MultilinearHomology

/-!
Graded movie maps on ordered diagrams induce multilinear ball operations when they respect isotopy,
permutation, reparametrization and substitution.
-/

namespace OAI.Geometry.Skein.MovieEvaluation

noncomputable section
open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function BigOperators

open Lee Lee.Khovanov DiskReading Khovanov EulerShift

/-- Actual setup of domain. Hole expansion convention matches `BallDiagram`. -/
def Realizable (K : FramedLink) (l : List FramedLink) (p : List (EmbeddedBall ℬ))
    (q : FramedSubmanifold AmbientSpace AmbientSpace 2) : Prop :=
  ∃ (n : ℕ) (j : Fin n → FramedLink) (u : BallDiagram j K),
      l = List.ofFn j ∧ p = List.ofFn u.ball ∧ q = u.surface

@[ext] structure OrderedDiagram (K : FramedLink) (l : List FramedLink) where
  balls : List (EmbeddedBall ℬ)
  surface : FramedSubmanifold AmbientSpace AmbientSpace 2
  realizable : Realizable K l balls surface

def ComplexFamily := FramedLink→FilteredComplex

namespace ComplexFamily
variable (F : ComplexFamily)

def complex := F

abbrev Homology (K : FramedLink) (j : Skein.Bidegree) : Type := (complex F K).homology j

/-- Ordered signed movie operations in the calculated bidegrees. -/
structure Operations (F : ComplexFamily) where
  enclose {n : ℕ} {l : Fin n→ FramedLink} {K : FramedLink} (D : BallDiagram l K) (j : Fin n→Skein.Bidegree) : MultilinearMap ℂ (fun i => F.Homology (l i) (j i)) (F.Homology K (DiagramChoice.ordinaryGrade D j))
  reparam {L R : FramedLink} (r : LinkEquiv L R) (j : Skein.Bidegree) : F.Homology L j→ₗ[ℂ] F.Homology R j
  reparam_refl (K : FramedLink) j : reparam (LinkEquiv.refl K) j = LinearMap.id

variable (G : Operations F)

def ballOperations : BallOperations where
  group L j := ModuleCat.of ℂ (F.Homology L j)
  qShift D := ballShift D
  enclose := G.enclose
  reparam := G.reparam

end ComplexFamily
variable {K L R : FramedLink} {l p s : List FramedLink} {n : ℕ}
variable {b : Fin n→ FramedLink}

def toDiagram (D : BallDiagram b K) : OrderedDiagram K (List.ofFn b) :=
  ⟨_, _, n, b, D, rfl, rfl, rfl⟩

abbrev chainFamily (F : ComplexFamily) (K : FramedLink) : FilteredComplex := F.complex K

def RealizableReparam (f : LinkEquiv K L) := ∃ t y : EmbeddedBall ℬ, t.Reparametrization y f.map

theorem realizableReparam_refl (K : FramedLink) : RealizableReparam (LinkEquiv.refl K) :=
  ⟨DiskReading.roundPort 0, DiskReading.roundPort 0, EmbeddedBall.Reparametrization.of_same
      (EmbeddedBall.SameGerm.refl _)⟩

structure MovieMaps (F : ComplexFamily) where
  ball : ∀ {K l}, OrderedDiagram K l → Operation (tensorList (chainFamily F) l) (chainFamily F K)
  reparam : ∀ {K L} (f : LinkEquiv K L), RealizableReparam f→ Operation (chainFamily F K) (chainFamily F L)

variable {F : ComplexFamily}

/-- Simultaneous precomposition with changes of parameter at inputs. -/
inductive InputReparam (C : MovieMaps F) :
    ∀ {l l' : List FramedLink},
    List (EmbeddedBall ℬ) → List (EmbeddedBall ℬ) →
    Operation (tensorList (chainFamily F) l) (tensorList (chainFamily F) l')→Prop where
  | nil : InputReparam C (l:=[]) (l':=[]) [] [] (.unit _)
  | cons {K L : FramedLink} {l l' : List FramedLink}
      {p q : List (EmbeddedBall ℬ)}
      {m : Operation (tensorList (chainFamily F) l) (tensorList (chainFamily F) l')} {t y : EmbeddedBall ℬ}
      (f : LinkEquiv K L) (e : t.Reparametrization y f.map) (h : InputReparam C p q m) :
      InputReparam C (l := K::l) (l' := L::l') (t::p) (y::q)
        (.tensor (C.reparam f ⟨_, _, e⟩) m)

/-- No exterior ambiguity at the substituted ports. -/
def children (D : BallDiagram b L) (t : EmbeddedBall ℬ) : List (EmbeddedBall ℬ) :=
  List.ofFn fun i => (D.ball i).place t.chart t.preserves_orientation
    (((D.interior i).trans Metric.ball_subset_closedBall).trans t.disk_subset_source)

def pushBall (e : Filling.DiskDiffeomorph) (v : ℬ.PreservesOrientation ℬ e.toPartialDiffeomorph)
    (t : EmbeddedBall ℬ) : EmbeddedBall ℬ := t.place e.toPartialDiffeomorph v (fun _ _ => trivial)

structure MovieLaws (C : MovieMaps F) : Prop where
  /-- Respects Euler & grading, includes framing convention. -/
  ball_degree : ∀ {n : ℕ} {b : Fin n→ FramedLink} {K} (D : BallDiagram b K),
    (C.ball (toDiagram D)).deg = ballShift D
  reparam_degree : ∀ {L K : FramedLink} (f : LinkEquiv L K) (e), (C.reparam f e).deg = 0
  reparam_refl : ∀ (K : FramedLink), (C.reparam (LinkEquiv.refl K) (realizableReparam_refl K)).Homotopic (.unit _)
  /-- Change of coordinates on input spheres, external unchanged. -/
  reparametrize : ∀ {l l' K} {a : OrderedDiagram K l} {b : OrderedDiagram K l'}
      {z}, InputReparam C (l := l) (l' := l') a.balls b.balls z →
      Set.EqOn a.surface.frame b.surface.frame (⋃ t ∈ a.balls, t.inside)ᶜ →
      (C.ball a).Homotopic (z.comp (C.ball b))

  swap : ∀ {l s L R K} {a : OrderedDiagram K (l++L::R::s)} {b : OrderedDiagram K (l++R::L::s)}
      {u v : List (EmbeddedBall ℬ)} {x y},
      a.balls = u++x::y::v → b.balls = u++y::x::v → u.length = l.length →
      a.surface = b.surface →
      (C.ball a).Homotopic
        ((Operation.prependIdentities _ l (Operation.rotate _ L R s)).comp (C.ball b))

  substitute : ∀ {l s K L} {n : ℕ} {k : Fin n→ FramedLink} (d : BallDiagram k L)
      {a : OrderedDiagram K (l++L::s)} {b : OrderedDiagram K (l++(List.ofFn k ++ s))}
      (t : EmbeddedBall ℬ) {u v},
      a.balls = u++t::v → u.length = l.length →
      List.Forall₂ EmbeddedBall.SameGerm (u++(children d t ++v)) b.balls →
      EqOn a.surface.frame b.surface.frame t.insideᶜ →
      EqOn (d.surface.pushforward t.chart).frame b.surface.frame t.inside →
      (C.ball b).Homotopic
        ((Operation.plug _ l s (C.ball (toDiagram d))).comp (C.ball a))
  isotopy : ∀ {l K} {a b : OrderedDiagram K l}
      (e : Filling.DiskDiffeomorph) (p : ℬ.PreservesOrientation ℬ e.toPartialDiffeomorph)
      (move : Isotopy e),
      (∀ x ∉ disk 4, ∀ᶠ y in 𝓝 x, ∀ t, move.step t y = y) →
      List.Forall₂ EmbeddedBall.SameGerm (a.balls.map (pushBall e p)) b.balls →
      a.surface.pushforward e.toPartialDiffeomorph = b.surface →
      (C.ball a).Homotopic (C.ball b)

  cylinder : ∀ {K} {t : ℝ} {a : OrderedDiagram K [K]},
      a.balls=[DiskReading.roundPort t] → a.surface = K.cone → t < 0 →
      (C.ball a).Homotopic (.layout (FilteredComplex.BasisIso.right (chainFamily F K)))

def SplitImagesSpan (C : MovieMaps F) := ∀ (f : AmbientSpace →L[ℝ] ℝ) (K : FramedLink),
  f ≠ 0 → Disjoint K.sheet.support ((f ∘ Subtype.val) ⁻¹' {0}) →
  ∃ (n : ℕ) (b : Fin n → FramedLink) (D : BallDiagram b K),
    Disjoint (closedDisk 4 ∩ f ⁻¹' {0}) (D.surface.support ∪ D.ballUnion)
       ∧ (C.ball (toDiagram D)).SurjectiveOnHomology

end

end OAI.Geometry.Skein.MovieEvaluation

namespace OAI.Geometry.Skein.MovieEvaluation

noncomputable section
open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function BigOperators

open Lee Lee.Khovanov DiskReading Khovanov EulerShift

variable {F : ComplexFamily}
namespace MovieMaps
variable (C : MovieMaps F) (H : MovieLaws C)
variable {K L R : FramedLink} {l p s : List FramedLink} {n : ℕ}
variable {b : Fin n→ FramedLink}
variable (E : Movie.EventMaps) (g : E.Admissible)

def homologyEquiv (F : ComplexFamily) (K : FramedLink) (j : Skein.Bidegree) :
    F.Homology K j ≃ₗ[ℂ] (chainFamily F K).homology j :=
  LinearEquiv.refl _ _

section Pure
variable (f : LinkEquiv K L) (v : RealizableReparam f)

open Classical in
def mapReparam (j : Skein.Bidegree) :
    F.Homology K j→ₗ[ℂ] F.Homology L j :=
  if v : RealizableReparam f then
   ((homologyEquiv F L j).symm.toLinearMap.comp
    ((((C.reparam f v).homologyMap E g).domRestrict _).codRestrict ((chainFamily F L).homology j)
      (fun x : (chainFamily F K).homology j => by simpa [H.reparam_degree] using
        ((C.reparam f v).map_mem_homology E g x.prop)))).comp (homologyEquiv F K j).toLinearMap
  else 0

set_option backward.isDefEq.respectTransparency false in
theorem coe_mapReparam (j : Skein.Bidegree) (x : F.Homology K j) :
    (homologyEquiv F L j (C.mapReparam H E g f j x)).val = (C.reparam f v).homologyMap E g
      (homologyEquiv F K j x).val := by
  rw [mapReparam, dite_eq_left v, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; rfl

theorem mapReparam_refl (K : FramedLink) (j : Skein.Bidegree) :
    C.mapReparam H E g (LinkEquiv.refl K) j = LinearMap.id := by
  apply LinearMap.ext; intro x
  refine (homologyEquiv F K j).injective (Subtype.ext ?_)
  rw [C.coe_mapReparam _ _ _ _ (realizableReparam_refl K)]
  change _ = (homologyEquiv F K j x).val
  obtain ⟨a, b, l⟩ := (chainFamily F K).mem_homology_iff.mp (homologyEquiv F K j x).prop
  rw [← l, Operation.map_cls,
    (H.reparam_refl K).eq_homologyClass E g a b.2]
  simp

end Pure
variable (D : BallDiagram b K) (j : Fin n→Skein.Bidegree)

def inputs (F : ComplexFamily) (b : Fin n→ FramedLink) (j : Fin n→ Skein.Bidegree)
   : MultilinearMap ℂ (fun i => F.Homology (b i) (j i)) (tensorList (chainFamily F)
       (List.ofFn b)).Chains :=
   (CycleList.tensorCycles (chainFamily F) b j).compLinearMap
     (fun i => (homologyEquiv F (b i) (j i)).toLinearMap)

def evaluateTotal :
    MultilinearMap ℂ (fun i => F.Homology (b i) (j i)) (chainFamily F K).ChainsModBoundaries :=
  (((C.ball (toDiagram D)).homologyMap E g).comp ((tensorList _ _).cls)).compMultilinearMap
    (inputs F b j)

include H in
lemma evaluateTotal_mem (x) : C.evaluateTotal E g D j x ∈
    (chainFamily F K).homology (DiagramChoice.ordinaryGrade D j) := by
  let y (i) := homologyEquiv F (b i) (j i) (x i)
  have z := CycleList.tensorCycles_isCycle (chainFamily F) y
  have t := (C.ball (toDiagram D)).map_mem_homology E g
    ((tensorList (chainFamily F) (List.ofFn b)).mem_homology_iff.mpr ⟨_, z, rfl⟩)
  rw [H.ball_degree] at t
  exact t

def evaluateGraded : MultilinearMap ℂ (fun i => F.Homology (b i) (j i))
      (F.Homology K (DiagramChoice.ordinaryGrade D j)) :=
  ((homologyEquiv F K (DiagramChoice.ordinaryGrade D j)).symm.toLinearMap).compMultilinearMap
    ((C.evaluateTotal E g D j).codRestrict _ (C.evaluateTotal_mem H E g D j))

def operations : F.Operations where
  enclose := C.evaluateGraded H E g
  reparam := C.mapReparam H E g
  reparam_refl := C.mapReparam_refl H E g

lemma coe_enclose (x) :
    (homologyEquiv F K (DiagramChoice.ordinaryGrade D j)
      ((C.operations H E g).enclose D j x)).val =
    (C.ball (toDiagram D)).homologyMap E g
      ((tensorList _ _).cls
        (CycleList.chooseCycles (f := chainFamily F) (fun i => homologyEquiv F (b i) (j i) (x i))).tensorVector) :=
  congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)

end MovieMaps

end

end OAI.Geometry.Skein.MovieEvaluation

namespace OAI.Geometry.Skein.MovieEvaluation

noncomputable section
open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function BigOperators

open Lee Lee.Khovanov DiskReading Khovanov EulerShift

variable {F : ComplexFamily}
namespace MovieMaps
variable (C : MovieMaps F) (H : MovieLaws C)
variable {K L R : FramedLink} {l p s : List FramedLink} {n : ℕ}
variable {b : Fin n→ FramedLink}
variable (E : Movie.EventMaps) (g : E.Admissible)

section

abbrev ballOperations := F.ballOperations (C.operations H E g)

end

def Represents (x : Fiber (C.ballOperations H E g) K) (j : Skein.Bidegree)
    (y : (chainFamily F K).ChainsModBoundaries) :
    Prop :=
  ∃ t : F.Homology K j, x = includeLabel (C.ballOperations H E g) K j t ∧ y =
    (homologyEquiv F K j t).val

variable {C H E g}

theorem Represents.smul {x : Fiber (C.ballOperations H E g) K} {j y} (h : C.Represents H E g x j y)
    (c : ℂ) :
    C.Represents H E g (c • x) j (c • y) := by
  obtain ⟨t, rfl, rfl⟩ := h
  refine ⟨c • t, (map_smul (includeLabel ..) ..).symm, ?_⟩
  rw [_root_.map_smul]; rfl

theorem Represents.unique {x x' : Fiber (C.ballOperations H E g) K} {j y}
    (h : C.Represents H E g x j y) (i : C.Represents H E g x' j y) :
    x = x' := by
  obtain ⟨t, rfl, rfl⟩ := h; obtain ⟨z, rfl, e⟩ := i
  rw [(homologyEquiv F K j).injective (Subtype.ext e)]

variable (C H E g)

def slotEntry (x : Slot (C.ballOperations H E g)) : Entry (chainFamily F) :=
   ⟨x.link, x.deg, homologyEquiv F x.link x.deg x.label⟩

def slotCycle (p : Slot (C.ballOperations H E g)) : CycleInput (chainFamily F) p.link :=
   ⟨p.deg, _, (chainFamily F _).isCycle_cycleRep _ (homologyEquiv F p.link p.deg p.label)⟩

@[simp] lemma slotCycle_entry (p) :
    Entry.mk p.link (C.slotCycle H E g p).entry = C.slotEntry H E g p := by
  have : (C.slotCycle H E g p).homologyClass =
      homologyEquiv F p.link p.deg p.label :=
    Subtype.ext ((chainFamily F _).cycleRep_class _ _)
  rw [CycleInput.entry, this];rfl

/-- Relation to ordered list of labels. -/
def MatchesInput (s : List (Slot (C.ballOperations H E g))) (x : CycleList (chainFamily F) l) :
    Prop :=
  (s.map (C.slotEntry H E g)) = x.entries

variable {C H E g}
namespace MatchesInput
variable {v : List (Slot (C.ballOperations H E g))} {x : CycleList (chainFamily F) l}

lemma links_eq (e : C.MatchesInput H E g v x) : v.map Slot.link = l := by
  have k := congrArg (List.map Entry.i) e
  suffices x.entries.map Entry.i = l by
    rw [List.map_map, this] at k
    exact k
  clear e k
  induction x <;> simp [*]
  rfl

lemma length_eq (e : C.MatchesInput H E g v x) : (v.map Slot.port).length = l.length := by
  rw [← e.links_eq]; simp

lemma cons (u : C.MatchesInput H E g v x) (t : Slot (C.ballOperations H E g)) :
    C.MatchesInput H E g (t::v) (.cons (C.slotCycle H E g t) x) := by
  unfold MatchesInput; simp; exact u

lemma append (u : C.MatchesInput H E g v x)
    {w : List (Slot (C.ballOperations H E g))}
    {y : CycleList (chainFamily F) s} (h : C.MatchesInput H E g w y) :
    C.MatchesInput H E g (v++w) (x.concat y) := by
  unfold MatchesInput; erw [List.map_append, CycleList.entries_concat]; exact congrArg₂ HAppend.hAppend u h

lemma exists_input (C : MovieMaps F) (H : MovieLaws C) (E : Movie.EventMaps) (g : E.Admissible)
    (v : List (Slot (C.ballOperations H E g))) :
    ∃ l, ∃ x : CycleList (chainFamily F) l, C.MatchesInput H E g v x := by
  induction v with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons t v ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,e.cons t⟩

end MatchesInput

structure ComputesEvaluation (C : MovieMaps F) (H : MovieLaws C) (E : Movie.EventMaps)
    (g : E.Admissible)
    (f : DiskReading.Filling (C.ballOperations H E g) K) (x : CycleList (chainFamily F) l)
      (a : OrderedDiagram K l) : Prop where
  balls_eq : a.balls = f.holes.map Slot.port
  surface_eq : a.surface = f.sheet
  value :
    C.Represents H E g f.evaluation (x.grade+quantumShift (C.ball a).deg)
     ((chainFamily F K).cls ((C.ball a).chainMap E x.tensorVector))

namespace MatchesInput

private lemma evaluates_indexed
  (f : IndexedFilling (C.ballOperations H E g) K)
  (x : CycleList (chainFamily F) (List.ofFn f.link))
  (h : C.MatchesInput H E g f.list.holes x) :
    C.ComputesEvaluation H E g f.list x (toDiagram f.ball) := by
  refine ⟨?_, rfl, ?_⟩
  · rw [show f.list.holes = List.ofFn _ by rfl, List.map_ofFn];rfl
  rw [Filling.evaluation_list]
  let ys := fun i => homologyEquiv F (f.link i) (f.deg i) (f.labels i)
  have e : CycleList.ofFamily (f := chainFamily F) ys = x.entries :=
    (show f.list.holes.map _ = CycleList.ofFamily (f := chainFamily F) ys from List.map_ofFn ..).symm.trans h
  have u : x.grade + quantumShift (C.ball (toDiagram f.ball)).deg = f.degree := by
    rw [H.ball_degree, ← x.sum_degrees, ←e, CycleList.ofFamily, List.map_ofFn, List.sum_ofFn];rfl

  rw [u]
  refine ⟨(C.operations H E g).enclose f.ball f.deg f.labels, rfl, ?_⟩
  have t := C.coe_enclose H E g f.ball f.deg f.labels
  have m : _ := congrArg ((C.ball (toDiagram f.ball)).homologyMap E g)
    (CycleList.eq_class (x := CycleList.chooseCycles (f := chainFamily F) ys)
      ((CycleList.entries_chooseCycles ys).trans e))
  exact m.symm.trans t.symm

lemma evaluates {f : DiskReading.Filling (C.ballOperations H E g) K}
    {x : CycleList (chainFamily F) l}
    (h : C.MatchesInput H E g f.holes x) :
    ∃ a, C.ComputesEvaluation H E g f x a := by
  rw [← Filling.toIndexed_list f] at h ⊢
  have e : List.ofFn f.toIndexed.link = l := by
    have e := h.links_eq
    rw [show f.toIndexed.list.holes = List.ofFn _ from rfl, List.map_ofFn] at e
    exact e
  subst l
  exact ⟨_, evaluates_indexed _ _ h⟩

end MatchesInput
end MovieMaps

end

end OAI.Geometry.Skein.MovieEvaluation

namespace OAI.Geometry.Skein.MovieEvaluation

noncomputable section
open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function BigOperators

open Lee Lee.Khovanov DiskReading Khovanov EulerShift

variable {F : ComplexFamily}
namespace MovieMaps
variable (C : MovieMaps F) (H : MovieLaws C)
variable {K L R : FramedLink} {l p s : List FramedLink} {n : ℕ}
variable {b : Fin n→ FramedLink}
variable (E : Movie.EventMaps) (g : E.Admissible)

variable {C H E g}

theorem evaluation_of_precompose {f f' : DiskReading.Filling (C.ballOperations H E g) K}
    {x : CycleList (chainFamily F) l} {y : CycleList (chainFamily F) p}
    {a b} (v : C.ComputesEvaluation H E g f x a)
    (w : C.ComputesEvaluation H E g f' y b)
    {z : Operation (tensorList (chainFamily F) l) (tensorList (chainFamily F) p)}
    (h : (C.ball a).Homotopic (z.comp (C.ball b)))
    {c : ℂ}
    (e : z.chainMap E x.tensorVector = c • y.tensorVector)
    (t : y.grade = x.grade+quantumShift z.deg) :
    f.evaluation = c • f'.evaluation := by
  have k := w.value.smul c
  rw [t, add_assoc, ←quantumShift_add, show z.deg+_ = _ from (h.valid E g).1.symm,
    ← _root_.map_smul] at k
  have m := h.eq_homologyClass E g _ x.isCycle.2
  rw [Operation.comp_take _ g, e, _root_.map_smul] at m
  rw [← m] at k
  exact v.value.unique k

theorem evaluation_eq_of_precompose {f f' : DiskReading.Filling (C.ballOperations H E g) K}
    {x : CycleList (chainFamily F) l} {y : CycleList (chainFamily F) p}
    {a b} (v : C.ComputesEvaluation H E g f x a)
    (w : C.ComputesEvaluation H E g f' y b)
    {z : Operation (tensorList (chainFamily F) l) (tensorList (chainFamily F) p)}
    (h : (C.ball a).Homotopic (z.comp (C.ball b)))
    (e : z.chainMap E x.tensorVector = y.tensorVector)

    (t : y.grade = x.grade+quantumShift z.deg) :
    f.evaluation = f'.evaluation :=
  (evaluation_of_precompose v w h (c := 1) (by rw [one_smul, e]) t).trans (one_smul _ _)

theorem evaluation_eq {f f' : DiskReading.Filling (C.ballOperations H E g) K}
    {x : CycleList (chainFamily F) l}
    {a b} (v : C.ComputesEvaluation H E g f x a)
    (w : C.ComputesEvaluation H E g f' x b)
    (h : (C.ball a).Homotopic (C.ball b)) :
    f.evaluation = f'.evaluation := by
  have k := w.value
  rw [← (h.valid E g).1, ← h.eq_homologyClass E g _ x.isCycle.2] at k
  exact v.value.unique k

open Lee.Khovanov.CycleList

variable {q : List FramedLink}

@[simp] lemma degree_concat {x : CycleList (chainFamily F) l} {y : CycleList (chainFamily F) p} :
    (x.concat y).grade = x.grade+y.grade := by
  induction x <;> simp [grade, add_assoc, *]
  rfl

open SeparatingCut

private lemma evaluation_swap {f f' : DiskReading.Filling (C.ballOperations H E g) K}
    {u v : List (DiskReading.Slot (C.ballOperations H E g))}
    {m n}
    (i : f.holes = u++m::n::v)
    (k : f'.holes = u++n::m::v)
    (l : f.sheet = f'.sheet) :
    f.evaluation = koszulSign m.h n.h • f'.evaluation := by
  obtain ⟨p, b, h⟩ := MatchesInput.exists_input C H E g u
  obtain ⟨q, d, e⟩ := MatchesInput.exists_input C H E g v
  obtain ⟨a, t⟩ := MatchesInput.evaluates (f := f)
    (i.symm ▸ h.append ((e.cons n).cons m))

  obtain ⟨r, w⟩ := MatchesInput.evaluates (f := f')
    (k.symm ▸ h.append ((e.cons m).cons n))
  exact evaluation_of_precompose t w
    (H.swap (x := m.port) (y := n.port) (v := v.map Slot.port)
      (by simp [t.balls_eq, i]) (by simp [w.balls_eq, k]) h.length_eq
      ((t.surface_eq.trans l).trans w.surface_eq.symm))
    (Operation.flip_action _ E g _ _ _ _)
    (by simp only [degree_concat,grade,Operation.behind_deg, Operation.rotate,Operation.deg,
      add_zero, quantumShift_zero];abel)

private lemma evaluation_permute {K} {f f' : DiskReading.Filling (C.ballOperations H E g) K} {c}
    (h : SignedPerm DiskReading.Slot.h f.holes f'.holes c) (e : f.sheet = f'.sheet) :
    f.evaluation = c • f'.evaluation := by
  generalize p : f.holes = u, q : f'.holes = v at h
  induction h generalizing f f' with
  | refl =>
    rw [one_smul, Filling.ext (p.trans q.symm) e]
  | swap => exact evaluation_swap p q e
  | @trans u v _ _ _ a _ i j =>
    let b := f.perm v (p.symm ▸ a.perm)
    rw [i (f := f) (f' := b) rfl p rfl, j (f := b) (f' := f') e rfl q, smul_smul]

-- Degree-matching entry ext.
private lemma slotEntry_eq (C : MovieMaps F) (H : MovieLaws C) (E : Movie.EventMaps)
    (g : E.Admissible) {t : Khovanov.Bidegree} (x : CycleInput (chainFamily F) K)
    (p : EmbeddedBall ℬ) (b : F.Homology K t)
    (h : x.degree = t)
    (y : (chainFamily F K).cls x.vector = (homologyEquiv F K t b).val) :
    (Entry.mk _ x.entry) = C.slotEntry H E g ⟨p, K, t, b⟩ := by
  subst t
  have i : x.homologyClass = homologyEquiv F K _ b := Subtype.ext y
  rw [CycleInput.entry, i];rfl

set_option backward.isDefEq.respectTransparency false in
private lemma exists_reparam_input {s t : List (DiskReading.Slot (C.ballOperations H E g))}
    (h : List.Forall₂ DiskReading.Slot.Reparam s t) :
    ∃ (l p : List FramedLink) (x : CycleList (chainFamily F) l) (y : CycleList (chainFamily F) p)
      (z : Operation (tensorList (chainFamily F) l) (tensorList (chainFamily F) p)),
      C.MatchesInput H E g s x ∧ C.MatchesInput H E g t y ∧
      InputReparam C (s.map Slot.port) (t.map Slot.port) z ∧ z.deg = 0 ∧
      x.grade = y.grade ∧ z.chainMap E x.tensorVector = y.tensorVector := by
  induction h with
  | nil => exact ⟨[],[],.nil,.nil,_,rfl,rfl,.nil,rfl,rfl,Operation.unit_take ..⟩
  | cons m _ ih =>
    obtain ⟨l, p, x, y, z, r, s, u, j, k, v⟩ := ih
    rename_i b c _ _ _
    obtain ⟨w⟩ := m

    have ok : RealizableReparam w.f := ⟨_, _, w.reparam⟩
    let t0 := C.slotCycle H E g b
    let y₀ := t0.move E g (C.reparam w.f ok)
    have h : y₀.degree=b.deg := by change b.deg+quantumShift (C.reparam w.f ok).deg=_; rw [H.reparam_degree,quantumShift_zero,add_zero]
    refine ⟨_, _, _, cons y₀ y, _, r.cons b, ?_, .cons w.f w.reparam u, ?_, ?_, ?_⟩
    · have i : Entry.mk c.link y₀.entry = C.slotEntry H E g c := by
        refine Eq.trans ?_ (congrArg (C.slotEntry H E g) w.label).symm
        refine slotEntry_eq _ _ _ _ _ _ _ h (Eq.trans ?_ (C.coe_mapReparam H E g
          w.f ok b.deg b.label).symm)
        unfold y₀ t0; rw [CycleInput.move]
        simp only [← Operation.map_cls _ g]
        rw [slotCycle, FilteredComplex.cycleRep_class]
      rw [MatchesInput, List.map_cons, entries_cons, i, show _ = _ from s]
    · simp [Operation.deg, H.reparam_degree, j]
    · rw [grade, grade, k, h]; rfl
    rw [CycleList.tensorVector.eq_2, Operation.tensor_take _ g, v]
    rfl

private lemma evaluation_reparametrize {f f' : DiskReading.Filling (C.ballOperations H E g) K}
    (h : f.Reparam f') : f.evaluation = f'.evaluation := by
  obtain ⟨l, p, x, y, z, s, t, u, j, k, e⟩ := exists_reparam_input h.1
  obtain ⟨a, v⟩ := s.evaluates
  obtain ⟨b, w⟩ := t.evaluates
  refine evaluation_eq_of_precompose v w (H.reparametrize ?_ ?_) e
    (by rw [j, quantumShift_zero, k, add_zero])
  · rw [v.balls_eq, w.balls_eq];exact u
  rw [v.surface_eq, w.surface_eq, v.balls_eq]
  have m : (⋃ t ∈ List.map DiskReading.Slot.port f.holes, t.inside) = slotInteriors f.holes := by
    ext i; simp [slotInteriors]
  rw [m];exact h.2

private lemma matches_of_same {s t : List (DiskReading.Slot (C.ballOperations H E g))}
    (h : List.Forall₂ Slot.Same s t) :
    s.map (C.slotEntry H E g) = t.map (C.slotEntry H E g) ∧
    List.Forall₂ EmbeddedBall.SameGerm (s.map DiskReading.Slot.port) (t.map DiskReading.Slot.port) := by
  induction h with
  | nil => exact ⟨rfl,.nil⟩
  | cons m _ ih=>
    exact ⟨by simp only [List.map_cons, ih.1]; rw [m.1];rfl, .cons m.2 ih.2⟩

private lemma evaluation_isotopy {f f' : DiskReading.Filling (C.ballOperations H E g) K}
    (h : f.Isotopy f') : f.evaluation = f'.evaluation := by
  obtain ⟨l, x, r⟩ := MatchesInput.exists_input C H E g f.holes
  obtain ⟨q, j⟩ := matches_of_same h.slots
  rw [List.map_map] at q j
  obtain ⟨a, v⟩ := r.evaluates
  obtain ⟨b, w⟩ :=
    (show C.MatchesInput H E g f'.holes x from q.symm.trans r).evaluates
  exact evaluation_eq v w (H.isotopy h.e h.positive h.move h.fixed_off_disk
    (by rw [v.balls_eq, w.balls_eq, List.map_map]; exact j)
    (by rw [v.surface_eq,w.surface_eq]; exact h.transportsSheet))

private lemma evaluation_cylinder {j : Skein.Bidegree} {x : (C.ballOperations H E g).Label K j}
    {f : DiskReading.Filling (C.ballOperations H E g) K}
    {r : ℝ} (h : r < 0)
    (v : f.holes=[⟨roundPort r, K, j, x⟩]) (s : f.sheet = K.cone) :
    f.evaluation = includeLabel (C.ballOperations H E g) K j x := by
  let t := Slot.mk (H := C.ballOperations H E g) (roundPort r) K j x
  let u := cons (C.slotCycle H E g t) .nil
  obtain ⟨a, w⟩ := MatchesInput.evaluates (x := u) (f := f) (by
    rw [v]; exact MatchesInput.cons (by exact rfl) _)
  have l := H.cylinder (a := a) (by rw [w.balls_eq, v];rfl)
    (by rw [w.surface_eq, s]) h
  have m := w.value
  rw [(l.valid _ g).1, l.eq_homologyClass _ g _ u.isCycle.2] at m
  simp only [Operation.deg, quantumShift_zero, u, grade, add_zero, CycleList.tensorVector,
    Operation.layout_take] at m
  erw [FilteredComplex.BasisIso.right_pair] at m
  exact m.unique ⟨_, rfl, (chainFamily F K).cycleRep_class j _⟩

set_option backward.isDefEq.respectTransparency false in
private lemma evaluation_substitute {f f' : DiskReading.Filling (C.ballOperations H E g) K}
    (d : f.Substitution f') : f.evaluation = f'.evaluation := by
  obtain ⟨l, b, r⟩ := MatchesInput.exists_input C H E g d.l
  obtain ⟨p, w, s⟩ := MatchesInput.exists_input C H E g d.r
  let y := fun i => homologyEquiv F (d.u.link i) (d.u.deg i) (d.u.labels i)
  let x := CycleList.chooseCycles (f := chainFamily F) y
  let z := C.ball (toDiagram d.u.ball)
  let t := CycleInput.applyList E g z x
  have i : C.MatchesInput H E g f.holes (b.concat (cons t w)) := by
    rw [d.first]
    refine r.append ?_
    rw [MatchesInput, entries_cons, List.map_cons, show _ = _ from s];congr 1
    refine Eq.symm <| slotEntry_eq _ _ _ _ _ _ _ ?_ ?_
    · unfold t CycleInput.applyList; dsimp only
      unfold z x y
      rw [H.ball_degree, ←sum_degrees, entries_chooseCycles, CycleList.ofFamily, List.map_ofFn, List.sum_ofFn];rfl
    unfold t CycleInput.applyList z x y
    change (chainFamily F d.L).cls (z.chainMap E x.tensorVector) = _
    rw [← Operation.map_cls _ g]
    exact (C.coe_enclose H E g d.u.ball d.u.deg d.u.labels).symm

  obtain ⟨j, k⟩ := matches_of_same d.second
  have i' : C.MatchesInput H E g f'.holes (b.concat (x.concat w)) := by
    rw [MatchesInput, ← j, List.map_append, List.map_append, entries_concat, entries_concat,
      show _ = _ from r, show _ = _ from s]
    unfold x
    rw [entries_chooseCycles, CycleList.ofFamily, IndexedFilling.children, List.map_ofFn]; rfl
  obtain ⟨a, u⟩ := i.evaluates
  obtain ⟨c, v⟩ := i'.evaluates
  refine Eq.symm (evaluation_eq_of_precompose v u (H.substitute d.u.ball d.t
        (v := d.r.map Slot.port)
    (by rw [u.balls_eq,d.first,List.map_append];rfl)
    r.length_eq (by
             rw [v.balls_eq]
             rw [List.map_append, List.map_append, IndexedFilling.children, List.map_ofFn] at k
             exact k)
    (by rw [u.surface_eq, v.surface_eq];exact d.unchange)
    (by rw [v.surface_eq];exact d.within))
      (Operation.plug_action _ _ g _ _ _ _) ?_)
  simp only [degree_concat, Operation.plug_deg, grade, t, CycleInput.applyList, z]; abel

theorem evaluationLaws (C : MovieMaps F) (H : MovieLaws C) (E : Movie.EventMaps)
    (g : E.Admissible) :
    EvaluationLaws (F.ballOperations (C.operations H E g)) :=
  ⟨evaluation_permute (g := g), evaluation_reparametrize (g := g), evaluation_substitute (g := g),
      evaluation_isotopy (g := g), fun _ _ _ _ => evaluation_cylinder (g := g)⟩

end MovieMaps

end

end OAI.Geometry.Skein.MovieEvaluation

namespace OAI.Geometry.Skein.MovieEvaluation

noncomputable section
open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function BigOperators

open Lee Lee.Khovanov DiskReading Khovanov EulerShift

variable {F : ComplexFamily}
namespace MovieMaps
variable (C : MovieMaps F) (H : MovieLaws C)
variable {K L R : FramedLink} {l p s : List FramedLink} {n : ℕ}
variable {b : Fin n→ FramedLink}
variable (E : Movie.EventMaps) (g : E.Admissible)

open BallSplitting

private theorem exists_indexed_labels {y : List (Entry (chainFamily F))}
    (k : y.map Entry.i = List.ofFn b) :
    ∃ (j : Fin n→Skein.Bidegree) (x : ∀i, F.Homology (b i) (j i)), List.ofFn (fun i =>
       Entry.mk (b i) ⟨j i, homologyEquiv F (b i) (j i) (x i)⟩)=y := by
  have l : y.length = n := by simpa using congrArg List.length k
  obtain ⟨f, rfl⟩ :=
    (show ∃ f : Fin n→Entry (chainFamily F), List.ofFn f = y by
      rw [←l]; exact ⟨_, List.ofFn_get _⟩)
  have e : Entry.i ∘ f = b := List.ofFn_inj.mp (by rw [←List.map_ofFn];exact k)
  subst b
  let j := fun i => (f i).label.fst
  exact ⟨j, fun i => (homologyEquiv F _ _).symm (f i).label.snd, by simp; funext; dsimp [j]⟩

private def includeHomology {K} (t : Skein.Bidegree) :
    F.Homology K t →ₗ[ℂ] (chainFamily F K).ChainsModBoundaries :=
   ((chainFamily F K).homology t).subtype.comp (homologyEquiv F K t).toLinearMap

set_option backward.isDefEq.respectTransparency false in
private theorem image_mem_grade (j : Skein.Bidegree)
    (S : Submodule ℂ (Fiber (C.ballOperations H E g) K))
    (D : BallDiagram b K)
    (s : ∀ t x, includeLabel (C.ballOperations H E g) K _
      ((C.operations H E g).enclose D t x) ∈ S)
    (m : (C.ball (toDiagram D)).SurjectiveOnHomology) :
    ∀ x : F.Homology K j, includeLabel (C.ballOperations H E g) K j x ∈ S := by
  let W := C.ball (toDiagram D)
  let R := (S.comap (includeLabel (C.ballOperations H E g) K j)).map (includeHomology j)
  let T := R.comap (W.homologyMap E g)
  have h : (tensorList (chainFamily F) (List.ofFn b)).homology (j-quantumShift W.deg) ≤ T := by
    apply FilteredComplex.listSpan
    intro x e
    have k : x.entries.map Entry.i = List.ofFn b := by
      have k' {l} (x : CycleList (chainFamily F) l) : x.entries.map Entry.i = l := by
        induction x <;> simp [*]
        rfl
      exact k' x
    obtain ⟨i, y, r⟩ := exists_indexed_labels k
    let t := IndexedFilling.mk (H := C.ballOperations H E g) n b i D y
    have v : C.MatchesInput H E g t.list.holes x := by
      rw [MatchesInput, show t.list.holes = List.ofFn t.slot from rfl, List.map_ofFn]
      exact r

    obtain ⟨a, d⟩ := v.evaluates
    have u := d.value
    have t' : a = toDiagram D := by
      refine OrderedDiagram.ext (d.balls_eq.trans ?_) d.surface_eq
      rw [show t.list.holes = List.ofFn _ from rfl, List.map_ofFn];rfl
    rw [t', e, show C.ball _ = _ from (rfl : C.ball (toDiagram D) = W), sub_add_cancel] at u
    obtain ⟨q, r, w⟩ := u
    refine ⟨q, ?_, ?_⟩
    · change includeLabel _ _ _ q ∈ S
      rw [←r, Filling.evaluation_list]
      exact s i y
    rw [Operation.map_cls, w]
    rfl
  intro x
  obtain ⟨a, v, w⟩ := m E g (homologyEquiv F K j x).prop
  obtain ⟨y, u, k⟩ := h v
  rw [w] at k
  cases (homologyEquiv F K j).injective (Subtype.ext k)
  exact u

theorem splitFillingsSpan (v : SplitImagesSpan C) :
    SplitFillingsSpan (F.ballOperations (C.operations H E g)) := by
  rintro f K ⟨i, y⟩ x
  obtain ⟨_, b, D, q, m⟩ := v f K i y
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | of j x =>
    refine image_mem_grade C H E g j _ D (fun t y => ?_) m x
    let c := IndexedFilling.mk (H := C.ballOperations H E g) _ _ t D y
    apply Submodule.subset_span
    exact ⟨c, q, (Filling.evaluation_list c).symm⟩

end MovieMaps

end

end OAI.Geometry.Skein.MovieEvaluation
