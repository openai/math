import OAI.Geometry.ExoticSphere.DiskSubstitution.NestedSlots

/-!
The operation of a disk layout is independent of the reference chart, even at rim contacts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

namespace SlotDiagram

variable {J : Type} {p : J → Ends} {q : Ends}
variable {c : J → Inset} {w : BarrelFrame} {x : Solid}
variable {v : BarrelFrame}

variable (h : SlotDiagram p q c w) (k : SlotDiagram p q c v)

/-- Exterior agreement. -/
def AgreesOutside (_ : SlotDiagram p q c w) (_ : SlotDiagram p q c v) : Prop :=
  EqOn w v (barrel ∩ exterior c)

lemma agreesOutside_of_germ (e : w =ᶠ[𝓝ˢ barrel] v) : h.AgreesOutside k :=
  fun _ m => (e.filter_mono (nhds_le_nhdsSet m.1)).eq_of_nhds

namespace AgreesOutside
variable {h k}

lemma symm (g : h.AgreesOutside k) : k.AgreesOutside h := EqOn.symm g

lemma subset (g : h.AgreesOutside k) : h.exteriorSupport ⊆ k.exteriorSupport :=
  fun _ m => ⟨⟨m.1.1, fun n => m.1.2 ((g ⟨m.1.1, m.2⟩).trans n)⟩, m.2⟩

lemma exteriorSupport (g : h.AgreesOutside k) : h.exteriorSupport = k.exteriorSupport :=
  g.subset.antisymm g.symm.subset

lemma palette (g : h.AgreesOutside k) {I : J → Type} (b : ∀ j, Disk.Matching.Coloring (I j)) :
    h.palette b = k.palette b :=
  congrArg (slotColors p q c · b) g.exteriorSupport

lemma planar (g : h.AgreesOutside k) {a} (ph : h.Planar a) : k.Planar a where
  clear := ph.clear
  planarAt x m :=
    let t := ph.planarAt _ (g.symm.subset m)
    ⟨t.level, fun s => by rw [← g ⟨m.1.1, m.2⟩]; exact t.upward s⟩

variable [Finite J]

lemma op (g : h.AgreesOutside k) : h.op = k.op := by
  refine k.identify h.aim ?_
  refine DecoratedTangle.unphased_ext (tangle_ext ?_)
  rw [h.op.underlying_insert]
  funext y
  by_cases m : chamberCoords y ∈ exterior c
  · have a : y ∈ (⋃ j, range (h.op.placements j).f)ᶜ := by
      intro t
      obtain ⟨j, x, rfl⟩ := mem_iUnion.mp t
      exact exterior_iff.mp m j (h.draft_slot j x)
    refine (h.op.insertRaw_eq_off _ (fun j => (h.jig j).actual.tangle) a).trans ?_
    rw [← h.op.underlying_insert, h.hit]
    exact pullFrame_mono (g ⟨chamberCoords_barrel _, m⟩)
  · obtain ⟨j, x, i, e⟩ := mem_iUnion.mp (not_not.mp m)
    obtain ⟨t, rfl⟩ := show x ∈ range chamberCoords from range_chamberCoords.symm ▸ i
    rw [← injective_chamberCoords ((h.aim j t).trans e)]
    apply (LocalDiffeoAt.cancel ((h.op.placements j).preservesOrientation.pointwise t).regular).mp
    rw [h.op.pull_insertRaw]
    exact congrFun (h.target_read j v).symm t

variable {F : TangleOperad} {Q : GradedRealization F} {P : F.OperadLaws}

lemma evaluationRule (g : h.AgreesOutside k) {s} (u : h.EvaluationRule Q P s) :
    k.EvaluationRule Q P s := by
  intro I b d y t
  unfold pointedEvaluation
  rw [← g.op, ← g.palette]
  exact u t

end AgreesOutside

include h

lemma germ (e : w =ᶠ[𝓝ˢ barrel] v) : SlotDiagram p q c v where
  maps := h.maps
  inside := h.inside
  disjoint := h.disjoint
  boundaryGerm := (boundaryGerm_congr e).mp h.boundaryGerm
  regular x m := (h.regular _ m).congr (e.filter_mono (nhds_le_nhdsSet m))
  hems j := by
    refine (boundaryGerm_congr ?_).mp (h.hems j)
    refine mem_nhdsSet_iff_forall.mpr fun _ m => ?_
    filter_upwards [((c j).regular m).smoothAt.continuous.eventually
      (e.filter_mono (nhds_le_nhdsSet (h.maps j m)))] with _ eq
    exact pullFrame_mono eq

end SlotDiagram

variable {J : Type} {p : J → Ends} {q : Ends}
variable {c : J → Inset} {w : BarrelFrame} {x : Solid}

structure PartialDiagram (p : J → Ends) (q : Ends)
    (c : J → Inset) (w : BarrelFrame) : Prop where
  hem : BoundaryGerm q w
  regularFrame : ∀ x ∈ barrel ∩ exterior c, RegularFrameAt ambientSpace w x
  maps (j) : MapsTo (c j).f barrel barrel
  inside (j) : MapsTo (c j).f bore bore
  disjoint : Pairwise fun i j => Disjoint (c i).area (c j).slot
  hems (j) : (c j).boundaryGerm (p j) w

lemma SlotDiagram.partialDiagram (h : SlotDiagram p q c w) : PartialDiagram p q c w where
  hem := h.boundaryGerm
  regularFrame x m := h.regular x m.1
  maps := h.maps
  inside := h.inside
  disjoint := h.disjoint
  hems := h.hems

namespace PartialDiagram
variable (h : PartialDiagram p q c w)
include h

lemma boundary_exterior : rim ⊆ exterior c :=
  fun _ m => exterior_iff.mpr fun j hx => m.2 ((h.inside j).image_subset hx)

lemma image_exterior (j) (m : x ∈ rim) :
    (c j).f x ∈ exterior c := by
  refine exterior_iff.mpr fun i k => ?_
  by_cases e : j = i
  · subst i
    exact m.2 (((c j).mem_slot m.1).mp k)
  exact disjoint_left.mp (h.disjoint e) ⟨_, m.1, rfl⟩ k

private lemma carve (b : J → BarrelFrame) :
    ∃ v, EqOn v w (exterior c) ∧ ∀ j, EqOn ((c j).read v) (b j) bore := by
  classical
  let u := fun j => extendFrame ambientSpace ambientSpace (c j).f bore (b j) w
  let v : BarrelFrame := fun x => if t : ∃ j, x ∈ (c j).slot then u t.choose x else w x
  refine ⟨v, fun _ m => dite_eq_right (by rintro ⟨j, t⟩; exact exterior_iff.mp m j t), ?_⟩
  intro j x m
  have t : ∃ j', (c j).f x ∈ (c j').slot := ⟨j, _, m, rfl⟩
  have z : t.choose = j := by_contra fun ne =>
    disjoint_left.mp (h.disjoint (Ne.symm ne)) ⟨x, bore_subset m, rfl⟩ t.choose_spec
  exact Eq.trans (pullFrame_mono (by dsimp [v]; rw [dite_eq_left t, z]))
    (((c j).regular (bore_subset m)).extendFrame_eq ((c j).inj.mono bore_subset) m (b j) w)

lemma refill [Finite J] (b : J → BarrelFrame) (t : ∀ j, Disk.Barrel.Tangle (p j) (b j)) :
    ∃ v, ∃ _ : SlotDiagram p q c v, v =ᶠ[𝓝ˢ (exterior c)] w ∧
      ∀ j, b j =ᶠ[𝓝ˢ barrel] (c j).read v := by
  obtain ⟨v, e, r⟩ := h.carve b
  let : T2Space ambientSpace.X := inferInstanceAs (T2Space Solid)
  have g : v =ᶠ[𝓝ˢ (exterior c)] w := exterior_germ e fun j =>
    ((t j).boundaryGerm.trans (h.hems j).symm).mono fun _ k m => (r j m).trans k
  have near j : b j =ᶠ[𝓝ˢ barrel] (c j).read v := by
    refine mem_nhdsSet_iff_forall.mpr fun x m => ?_
    by_cases n : x ∈ bore
    · filter_upwards [open_bore.mem_nhds n] with y hy
      exact (r j hy).symm
    have i : x ∈ rim := ⟨m, n⟩
    refine (((t j).boundaryGerm.trans (h.hems j).symm).filter_mono
      (nhds_le_nhdsSet i)).trans ?_
    filter_upwards [((c j).regular m).smoothAt.continuous.eventually (g.filter_mono
      (nhds_le_nhdsSet (h.image_exterior j i)))] with _ f
    exact pullFrame_mono f.symm
  refine ⟨v, {
    boundaryGerm := (g.filter_mono (nhdsSet_mono h.boundary_exterior)).trans h.hem
    regular := ?_
    maps := h.maps
    inside := h.inside
    disjoint := h.disjoint
    hems := fun j => (boundaryGerm_congr (near j)).mp (t j).boundaryGerm
  }, g, near⟩
  intro x m
  by_cases n : x ∈ exterior c
  · exact (h.regularFrame x ⟨m, n⟩).congr (g.symm.filter_mono (nhds_le_nhdsSet n))
  obtain ⟨j, y, i, rfl⟩ := mem_iUnion.mp (not_not.mp n)
  exact ((c j).regular (bore_subset i)).regular_of_pullback (((t j).regular _ (bore_subset i)).congr
    ((near j).filter_mono (nhds_le_nhdsSet (bore_subset i))))

end PartialDiagram

lemma SlotDiagram.refill [Finite J] (h : SlotDiagram p q c w) (b : J → BarrelFrame)
    (t : ∀ j, Disk.Barrel.Tangle (p j) (b j)) :
    ∃ v, ∃ k : SlotDiagram p q c v, h.AgreesOutside k ∧
      ∀ j, b j =ᶠ[𝓝ˢ barrel] (c j).read v := by
  obtain ⟨v, k, g, s⟩ := h.partialDiagram.refill b t
  exact ⟨v, k, fun _ m => (g.symm.filter_mono (nhds_le_nhdsSet m.2)).eq_of_nhds, s⟩

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

namespace SlotDiagram
open OAI.Algebra.BigradedComplex

variable {J : Type} {p : J → Ends} {q : Ends}
variable {c : J → Inset} {w : BarrelFrame} {x : Solid}
variable {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}

variable {I : J → Type}

section

variable [IsEmpty J] (h : SlotDiagram p q c w)

lemma exteriorSupport_vacuous : h.exteriorSupport = h.toTangle.support := by
  simp [exteriorSupport, exterior]

lemma palette_vacuous (b : ∀ j, Disk.Matching.Coloring (I j)) :
    (h.toTangle.matching.reindex (fun i : Sigma I => isEmptyElim i.1)).Similar (h.palette b) := by
  rw [palette, exteriorSupport_vacuous]
  let e :
      LocallyConstantColor h.toTangle.support ≃ DiskSubstitution.Coloring p c h.toTangle.support
        b :=
    ⟨fun a => ⟨a, isEmptyElim, isEmptyElim⟩, Coloring.toLocallyConstantColor, fun _ => rfl,
      fun _ => Coloring.ext (fun _ _ => rfl) isEmptyElim⟩
  exact ⟨⟨e, fun _ => rfl, fun _ => rfl, fun i => isEmptyElim i.1⟩⟩

lemma evaluationRule_vacuous (P : F.OperadLaws) (s : ℤ)
    (k : Q.Pure q h.toTangle.matching (h.toTangle.value F) (0, s)) :
    h.EvaluationRule Q P s := by
  intro I b d y _
  rw [finsum_of_isEmpty, add_zero]
  apply ((k.reindex _).similar (h.palette_vacuous b)).copy
  have e : (F.disk q).Isomorphic
      (F.insertion (indices p) q.index h.op fun j => (y j).obj)
      (F.objectOfTangle q.index h.toTangle.actual) := by
    rw [← h.hit]
    exact congrArg (fun a => (F.disk q).Isomorphic (F.insertion (indices p) q.index h.op a) _)
      (funext isEmptyElim) ▸ P.compatible_objects (indices p) q.index h.op _
  exact ⟨e.symm.some.change, fun i => isEmptyElim i.1⟩

lemma flat (k : Q.FlatRule) {a} (f : h.Planar a) :
    h.HasEvaluation Q P a := by
  have g := f.planarAt
  rw [exteriorSupport_vacuous] at g
  obtain ⟨s, u, t⟩ := k h.toTangle (fun _ m n => (g _ ⟨m, n⟩).level)
  exact ⟨s, h.evaluationRule_vacuous P s u,
    fun i => t (fun _ m n => (g _ ⟨m, n⟩).upward i)⟩

end

variable {h : SlotDiagram p q c w} {b : ∀ j, Disk.Matching.Coloring (I j)}

def Full (h : SlotDiagram p q c w) : Prop :=
  ∀ x ∈ h.exteriorSupport, ∃ j, x ∈ (c j).area

namespace Full

lemma points (f : h.Full) (m : x ∈ h.exteriorSupport) :
    ∃ j s i, (c j).f ((p j).endpoint s i) = x := by
  obtain ⟨j, y, k, rfl⟩ := f _ m
  obtain ⟨s, i, rfl⟩ := (h.slot_exteriorSupport j k).mp m
  exact ⟨j, s, i, rfl⟩

lemma finite [Finite J] (f : h.Full) : h.exteriorSupport.Finite :=
  (Set.finite_iUnion (fun j => Set.finite_iUnion (fun s =>
    Set.finite_range (fun i => (c j).f ((p j).endpoint s i)))) :
    Set.Finite _).subset fun _ m =>
      let ⟨j, s, i, e⟩ := f.points m
      mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨s, i, e⟩⟩

lemma ext (f : h.Full) {a d : DiskSubstitution.Coloring p c h.exteriorSupport b}
    (i : ∀ j, a.spot j = d.spot j) : a = d := by
  refine Coloring.ext ?_ i
  intro y m
  obtain ⟨j, s, n, rfl⟩ := f.points m
  exact congrFun (List.ofFn_inj.mp
    ((a.lip j s).symm.trans (i j ▸ d.lip j s))) n

private lemma same_slot {j} {s t : Bool} {n m}
    (e : (c j).f ((p j).endpoint s n) = (c j).f ((p j).endpoint t m)) :
    s = t ∧ n.val = m.val := by
  have r := (c j).inj ((p j).endpoint_rim s n).1 ((p j).endpoint_rim t m).1 e
  have : s = t := by
    have h : (if s then 1 else -1 : ℝ) = (if t then 1 else -1) := congrArg axisCoord r
    cases s <;> cases t <;> first | rfl | norm_num at h
  subst t
  exact ⟨rfl, congrArg Fin.val
    (((p j).side s).y_strict.injective (congrArg (fun z : Solid => z.1.2) r))⟩

lemma fill [Finite J] (f : h.Full)
    (wb : ∀ j, (b j).Width (p j).l.n (p j).r.n)
    (v : ∀ j, (b j).color)
    (cross : ∀ i j, i ≠ j → ∀ s t n m,
      (c i).f ((p i).endpoint s n) = (c j).f ((p j).endpoint t m) →
      (boundaryLabels (b i) (v i) s)[n.val]? = (boundaryLabels (b j) (v j) t)[m.val]?) :
    ∃ a : DiskSubstitution.Coloring p c h.exteriorSupport b, a.spot = v := by
  let L := fun j s => boundaryLabels (b j) (v j) s
  have len j s : (L j s).length = ((p j).side s).n := by
    cases s; exact (wb j).1 _; exact (wb j).2 _
  have ex (y : Solid) : ∃ d, ∀ j s i, (c j).f ((p j).endpoint s i) = y →
      (L j s)[i.val]? = some d := by
    by_cases m : y ∈ h.exteriorSupport
    · obtain ⟨j, t, i, rfl⟩ := f.points m
      refine ⟨_, fun k s n e => Eq.trans ?_ (List.getElem?_eq_getElem
        (show i.val < (L j t).length from (len j t).symm ▸ i.isLt))⟩
      by_cases w : k = j
      · subst k
        obtain ⟨rfl, r⟩ := same_slot e
        rw [r]
      exact cross k j w _ _ _ _ e
    · exact ⟨false, fun j s i e => (m (e ▸ h.boundary_in_skin j s i)).elim⟩
  choose g hg using ex
  have ct := f.finite.continuousOn g
  refine ⟨⟨LocallyConstantColor.make ct, v, ?_⟩, rfl⟩
  intro j s
  refine List.ext_getElem ((len j s).trans List.length_ofFn.symm) ?_
  intro i m _
  rw [List.getElem_ofFn, LocallyConstantColor.make_eq ct (h.boundary_in_skin ..)]
  exact Option.some.inj ((List.getElem?_eq_getElem m).symm.trans
    (hg _ j s ⟨i,by rw [← len]; exact m⟩ rfl))

end Full

def whole : Inset :=
  ⟨id, fun _ _ => (Manifold.Orientation.PreservesOrientation.identity _).pointwise _, injOn_id _⟩

lemma whole_read (w : BarrelFrame) : whole.read w = w := pullFrame_id _

section

variable [Subsingleton J] (i : J)

lemma one (h : Disk.Barrel.Tangle (p i) w) :
    SlotDiagram p (p i) (fun _ => whole) w where
  toTangle := h
  maps _ := mapsTo_id _
  inside _ := mapsTo_id _
  disjoint {_ _} n := (n (Subsingleton.elim ..)).elim
  hems j := by
    change BoundaryGerm (p j) (whole.read w)
    rw [whole_read, Subsingleton.elim j i]
    exact h.boundaryGerm

variable (k : SlotDiagram p (p i) (fun _ => whole) w)

omit [Subsingleton J] in
lemma full_one : k.Full :=
  fun _ m => ⟨i, _, m.1.1, rfl⟩

lemma op_one :
    k.op = Insertion.unit (ports p) i := by
  symm
  apply k.identify
  · intro j x; rw [Subsingleton.elim j i, Insertion.e_unit]; rfl
  · exact DecoratedTangle.unphased_ext (tangle_ext (congrArg cut (whole_read w)))

lemma palette_one (wb : ∀ j, (b j).Width (p j).l.n (p j).r.n) :
    ((k.palette b).reindex (fun n => ⟨i, n⟩)).Similar (b i) := by
  have t := full_one i k
  let s : (k.palette b).color → (b i).color := fun a => a.spot i
  have a : Bijective s := by
    refine ⟨fun _ _ e => t.ext (fun j => Subsingleton.elim i j ▸ e), ?_⟩
    intro v
    obtain ⟨u, e⟩ := t.fill wb (fun j => Subsingleton.elim i j ▸ v)
      (fun _ _ n => (n (Subsingleton.elim ..)).elim)
    exact ⟨u, congrFun e i⟩
  exact ⟨⟨Equiv.ofBijective _ a, fun x => x.lip i false,
    fun x => x.lip i true, fun _ _ => rfl⟩⟩

lemma evaluationRule_one : k.EvaluationRule Q P 0 := by
  intro I b d x hx
  rw [finsum_eq_single d i (by intro _ n; exact (n (Subsingleton.elim ..)).elim),
    show (0, 0) = (0 : Degree) from rfl, zero_add]
  unfold pointedEvaluation
  rw [op_one]
  have s := palette_one i k (fun j => (hx j).width)
  exact (((hx i).similar s.symm).copy
    (P.unit_dotted _ i x).symm).of_reindex (by
      rintro ⟨j, l⟩; cases Subsingleton.elim i j; exact ⟨l, rfl⟩)

end

lemma evaluationRule_of_binary {p : Bool → Ends} {c : Bool → Inset} (h : SlotDiagram p q c w)
    (k : ∀ {I : Bool → Type} {b : ∀ i, Disk.Matching.Coloring (I i)} {d : Bool → Degree}
      {x : ∀ i, (F.disk (p i)).Dotted (I i)},
      Q.Realizes (p false) (b false) (x false) (d false) →
      Q.Realizes (p true) (b true) (x true) (d true) →
      Q.Realizes q ((h.palette b).reindex
          CategoryTheory.BigradedDG.Morita.BundledCategory.sumEquivSigma)
        ((P.two (indices p) q.index h.op).dotted₂ (x false) (x true))
        (d false + d true)) :
    h.EvaluationRule Q P 0 := by
  intro I b d x hx
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm (d true),
    show (0, 0) = (0 : Degree) from rfl, zero_add]
  have t := k (I := I) (b := b) (d := d) (x := x) (hx false) (hx true)
  rw [P.two_dotted] at t
  exact t.of_reindex CategoryTheory.BigradedDG.Morita.BundledCategory.sumEquivSigma.surjective

end SlotDiagram
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
