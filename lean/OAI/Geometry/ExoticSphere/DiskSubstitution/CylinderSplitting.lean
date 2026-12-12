import OAI.Geometry.ExoticSphere.DiskSubstitution.CylinderRestriction

/-!
Splitting a layout along a cylinder decomposes its evaluation.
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
open LittleDisks Skein.CylinderReparam

namespace CylinderSplits

/-- All wires inside the cylinders (even on the closed box). -/
def SupportedInSlots (g : OrderedPair) (w : BarrelFrame) : Prop :=
  ∀ x ∈ barrel, x ∈ TangleCategory.support w → normalCoords x ∈ slotCores g

def VanishesOffSlots (g : OrderedPair) (w : BarrelFrame) : Prop :=
  ∀ x ∈ barrel, normalCoords x ∉ slotCores g → w =ᶠ[𝓝 x] 0

variable {p : Bool → Ends} {q : Ends} {g : OrderedPair} {w : BarrelFrame} {x : Solid}

lemma SupportedInSlots.endpointsInSlots (k : SupportedInSlots g w) (j : Disk.Barrel.Tangle q w)
    (s) :
    EndpointsInSlots g (q.side s) := by
  intro y m
  obtain ⟨i, rfl⟩ := ((q.side s).ord.hits _).mp m
  rw [(q.side s).point_y]
  exact k _ (j.endpoint_support s i).1 (j.endpoint_support s i).2

abbrev reads (g : OrderedPair) (q : Ends) := fun i => restrictPort (stackingIntervals g i) q

lemma SupportedInSlots.splitsBoundary (k : SupportedInSlots g w) (j : Disk.Barrel.Tangle q w) :
    SplitsBoundary g (reads g q) q := ⟨k.endpointsInSlots j, fun _ => rfl⟩

lemma mem_exterior_iff_normalCoords (m : x ∈ bore) :
    x ∈ exterior (slotEmbedding g) ↔ normalCoords x ∉ slotCores g := by
  rw [exterior_iff, slotCores, mem_iUnion, not_exists]
  apply forall_congr'
  intro i
  rw [stripEmbedding_slot, mem_inter_iff, and_iff_right m]
  rfl

lemma SupportedInSlots.vanishesOffSlots (k : SupportedInSlots g w) (j : Disk.Barrel.Tangle q w) :
    VanishesOffSlots g w := by
  intro x b m
  exact ((j.regular x b).off (fun h => m (k x b h))).mono fun _ n => not_not.mp n

lemma VanishesOffSlots.side (k : VanishesOffSlots g w) (i)
    (b : x ∈ barrel) (e : ‖normalCoords x‖ = 1) :
    (slotEmbedding g i).read w =ᶠ[𝓝 x] 0 :=
  zero_read _ b (k _ (stripEmbedding_maps _ b) (fun m =>
    ((stripEmbedding_core ..).mp (only _ ((stripEmbedding_body (stackingIntervals g i) _).mpr b.2) m)).ne e))

lemma VanishesOffSlots.slice (k : VanishesOffSlots g w) (i) {t : ℝ} {a : Disk.Barrel.Boundary}
    (s : Slice w t a) :
    Slice ((slotEmbedding g i).read w) t (restrictMouth (stackingIntervals g i) a) := by
  intro x b e
  rcases b.2.lt_or_eq with u|u
  · exact (near_read _ b (s _ (stripEmbedding_maps _ b) e)).trans (restrictMouth_line _ _ u)
  · exact (k.side i b u).trans (Boundary.line_zero _ u.ge).symm

lemma VanishesOffSlots.partialDiagram (k : VanishesOffSlots g w) (h : BoundaryGerm q w)
    (e : ∀ i, restrictPort (stackingIntervals g i) q = p i) :
    PartialDiagram p q (slotEmbedding g) w where
  hem := h
  regularFrame x m := by
    by_cases b : x ∈ bore
    · exact regularFrameAt_zero.congr (k x m.1 ((mem_exterior_iff_normalCoords b).mp m.2)).symm
    · exact (q.lining_regular b).congr (h.eventuallyEq_on_rim ⟨m.1, b⟩).symm
  maps _ := stripEmbedding_maps _
  inside _ := stripEmbedding_inside _
  disjoint := disjoint_slots _
  hems i := by
    rw [← e i]
    have f := faces_iff.mpr h
    exact faces_iff.mp ⟨k.slice i f.left, k.slice i f.right, fun _ => k.side i⟩

lemma SupportedInSlots.cut (k : SupportedInSlots g w) (j : Disk.Barrel.Tangle q w) :
    SlotDiagram (reads g q) q (slotEmbedding g) w :=
  let f := (k.vanishesOffSlots j).partialDiagram j.boundaryGerm (k.splitsBoundary j).read
  ⟨j, f.maps, f.inside, f.disjoint, f.hems⟩

variable (z : SlotDiagram p q (slotEmbedding g) w)

lemma full (k : SupportedInSlots g w) : z.Full := by
  intro x m
  obtain ⟨i, t⟩ := mem_iUnion.mp (k _ m.1.1 m.1.2)
  exact ⟨i, (stripEmbedding_area _).symm ▸ ⟨m.1.1, core_sub_body _ t⟩⟩

lemma seal_mem (a : Ends) (g : OrderedPair) (i s j) :
    normalCoords ((slotEmbedding g i).f (a.endpoint s j)) ∈ slotCore g i :=
  (stripEmbedding_core ..).mpr ((norm_low _).trans_lt ((a.side s).abs_y _))

lemma palette (c : SplitsBoundary g p q) (k : SupportedInSlots g w)
    {I : Bool → Type} {b : ∀ i, Disk.Matching.Coloring (I i)}
    (wb : ∀ i, (b i).Width (p i).l.n (p i).r.n) :
    ((z.palette b).reindex CategoryTheory.BigradedDG.Morita.BundledCategory.sumEquivSigma).Similar
      ((b false).horizontal (b true)) := by
  have t := full z k
  let f :=
    fun a : DiskSubstitution.Coloring p (slotEmbedding g) z.exteriorSupport b => (a.spot false,
        a.spot true)
  have i : Injective f := fun _ _ e => t.ext (fun
    | false => congrArg Prod.fst e
    | true => congrArg Prod.snd e)
  have s : Surjective f := by
    rintro ⟨u, v⟩
    obtain ⟨a, e⟩ := t.fill wb (Bool.rec u v) (by
      intro i j n s t x y d
      exact (disjoint_left.mp (disjoint g n) (seal_mem (p i) g i s x)
        (d.symm ▸ seal_mem (p j) g j t y)).elim)
    exact ⟨a, Prod.ext (congrFun e false) (congrFun e true)⟩
  have lip (a : DiskSubstitution.Coloring p (slotEmbedding g) z.exteriorSupport b) (r) :
      boundaryLabels (b false) (a.spot false) r ++ boundaryLabels (b true) (a.spot true) r =
        boundaryLabels (z.palette b) a r := by
    rw [a.lip, a.lip, z.edge]
    exact ((c.endpointsInSlots r).seals (b := fun i => (p i).side r)
      (c.side_eq r) r a.color).symm
  exact ⟨⟨Equiv.ofBijective f ⟨i, s⟩, fun a => lip a false,
    fun a => lip a true, fun | .inl _ => fun _ => rfl | .inr _ => fun _ => rfl⟩⟩

end CylinderSplits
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
open LittleDisks Skein.CylinderReparam

namespace CylinderSplits
section

variable (T : TangleOperations) (g : OrderedPair) (a : Bool → Disk.Barrel.Boundary)

abbrev colorPatch := T.union (axis g).toSplitPlace (a false).config (a true).config

abbrev sent (i : Bool) := T.send (place g i) (a i).config

lemma colorPatch_sum : (colorPatch T g a).w = (sent T g a false).w + (sent T g a true).w :=
  T.union_eq _ _ _

lemma sent_nil (i) (x : Manifold.Collars.DiskPoint) (m : x.val ∉ slotCore g i) :
    (sent T g a i).w x = 0 :=
  by_contra fun n => m ((range ..).mp ((T.sends _ _).2 n))

lemma colorPatch_endpointsInSlots :
    ∀ x ∈ (colorPatch T g a).sites, x.val ∈ slotCores g := by
  intro x h
  by_contra k
  have v := fun i => sent_nil T g a i x (fun t => k (mem_iUnion.mpr ⟨i, t⟩))
  apply (spot_support (colorPatch T g a)).symm.subset h
  rw [colorPatch_sum, Pi.add_apply, v, v, zero_add]

lemma colorPatch_read (i) :
    pullFrame Manifold.Collars.planeDisk.toOpenManifold (place g i).f (colorPatch T g a).w =
      (a i).config.w := by
  refine Eq.trans ?_ (T.sends (place g i) (a i).config).1
  funext x
  apply pullFrame_mono
  rw [colorPatch_sum, Pi.add_apply]
  have h j (n : i ≠ j) := sent_nil T g a j ((place g i).f x)
    (disjoint_left.mp (disjoint g n) (diskEmbedding_core ..))
  cases i
  · rw [h true (by decide), add_zero]
  · rw [h false (by decide), zero_add]

lemma colorPatch_level :
    ∀ x ∈ (colorPatch T g a).sites, verticalCoord x = 0 := by
  intro x m
  obtain ⟨i, v⟩ := mem_iUnion.mp (colorPatch_endpointsInSlots T g a x m)
  obtain ⟨y, rfl⟩ := (range ..).mpr v
  have n := (LocalDiffeoAt.supp_iff ((place g i).preservesOrientation.regular y)).mpr
    ((spot_support (colorPatch T g a)).symm.subset m)
  erw [colorPatch_read, spot_support] at n
  exact (diskEmbedding_z ..).mpr ((a i).level y n)

end

variable {T : TangleOperations} (Y : SignedDisk.Juxtaposition T)

section

variable (g : OrderedPair) (p : Bool → Ends)

def band : StackingLayout Y p :=
  ⟨axis g, fun s => colorPatch_level T g (fun i => (p i).side s)⟩

abbrev out := (band Y g p).out

lemma splitsBoundary : SplitsBoundary g p (out Y g p) where
  endpointsInSlots
    | false => colorPatch_endpointsInSlots T g (fun i => (p i).l)
    | true => colorPatch_endpointsInSlots T g (fun i => (p i).r)
  read i := port_ext
    (mouth_ext ((restrictMouth_eq ..).trans (colorPatch_read T g (fun j => (p j).l) i)))
    (mouth_ext ((restrictMouth_eq ..).trans (colorPatch_read T g (fun j => (p j).r) i)))

local notation "op" => StackingLayout.op (band Y g p)

lemma slots (i) : ((op).placements i).f = Prod.map (place g i).f id := by
  have h := T.beside_eq (axis g).toSplitPlace
    (p false).l.config (p false).r.config (p true).l.config (p true).r.config
  cases i
  · exact h.1
  · exact h.2.1

lemma draft_slots (i x) :
    chamberCoords (((op).placements i).f x) = (slotEmbedding g i).f (chamberCoords x) := by
  rw [slots]; exact diskEmbedding_stripEmbedding ..

lemma support_subset (u) :
    TangleCategory.support ((op).insertRaw u).w ⊆ Set.range ((op).placements false).f ∪
      Set.range ((op).placements true).f :=
  (T.beside_eq (axis g).toSplitPlace
    (p false).l.config (p false).r.config
    (p true).l.config (p true).r.config).2.2 (u false) (u true)

variable {w : BarrelFrame} (z : SlotDiagram p (out Y g p) (slotEmbedding g) w)

lemma operation (k : SupportedInSlots g w) :
    z.op = op := by
  symm
  refine z.identify (draft_slots Y g p) ?_
  refine DecoratedTangle.unphased_ext (((op).underlying_insert _).trans (tangle_ext ?_))
  funext x
  by_cases m : ∃ i, x ∈ Set.range ((op).placements i).f
  · obtain ⟨i, y, rfl⟩ := m
    apply (LocalDiffeoAt.cancel (((op).placements i).preservesOrientation.regular y)).mp
    refine (congrFun ((op).pull_insertRaw _ i) y).trans ?_
    have e : ((op).placements i).f = (z.target i).f :=
      funext fun _ => injective_chamberCoords ((draft_slots ..).trans (z.draft_target ..).symm)
    rw [e]
    exact congrFun (z.target_read i w).symm y
  trans 0
  · by_contra n
    exact m ((support_subset Y g p _ n).elim (fun t => ⟨_, t⟩) (fun t => ⟨_, t⟩))
  symm
  by_contra n
  have t := k _ (chamberCoords_barrel x) ((here_chamberCoords x).supp_iff.mp n)
  rw [yz_chamberCoords] at t
  obtain ⟨i, s⟩ := mem_iUnion.mp t
  obtain ⟨y, e⟩ := (range ..).mpr s
  apply m
  refine ⟨i, (y, x.2), ?_⟩
  rw [slots]
  exact Prod.ext e rfl

end

variable {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}
variable {Y} {p : Bool → Ends} {q : Ends} {g : OrderedPair} {w : BarrelFrame}

private lemma hits (h : Q.Horizontal P Y) (t : StackingLayout Y p)
    {I J : Type} {b : Disk.Matching.Coloring I} {c : Disk.Matching.Coloring J} {x y d e}
    (l : Q.Realizes (p false) b x d) (r : Q.Realizes (p true) c y e) :
    Q.Realizes t.out (b.horizontal c) (pairAction (t.bi P) x y) (d+e) :=
  h t l r

lemma evaluationRule (z : SlotDiagram p q (slotEmbedding g) w)
    (c : SplitsBoundary g p q) (k : SupportedInSlots g w)
    (h : Q.Horizontal P Y) :
    z.EvaluationRule Q P 0 := by
  obtain rfl := c.unique (splitsBoundary Y g p)
  apply z.evaluationRule_of_binary
  intro I b d x l r
  rw [operation Y g p z k]
  change Q.Realizes _ _ (pairAction _ _ _) _
  exact (hits h (band Y g p) l r).similar
    (palette z c k (fun | false => l.width | true => r.width)).symm

end CylinderSplits
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
