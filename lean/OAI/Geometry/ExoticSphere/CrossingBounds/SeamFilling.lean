import OAI.Geometry.ExoticSphere.CrossingBounds.CrossingProfile
import OAI.Geometry.ExoticSphere.Disk.PlanarComposition
import OAI.Geometry.Manifold.Collars.OrientedCuts
import OAI.Geometry.Skein.Cylinder.TransverseSlices
import OAI.Geometry.Skein.WeightedTangle.Crossing.Endpoints

/-!
A blank horizontal seam splits an exterior filling into stacked pieces. This gives a criterion for
reducing the number of through strands.
-/

/-! Extra travel geometry for lead. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

set_option genInjectivity false

variable (M : AnnularWords.Models) {m : ℕ} [EvenSize m] (i : Fin m)

def keep := ((Finset.univ : Finset (Fin m)).erase i).erase (successor i)

abbrev reducedConfiguration : TangleCategory.Configuration M.torus := subconfiguration M (keep i)

lemma reducedConfiguration_card : (reducedConfiguration M i).sites.card = m - 2 := by
  rw [reducedConfiguration, subconfiguration_card, keep,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨successorIndex_ne i, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

abbrev intermediateBoundary : Bool → Cylinder.Boundary .bare M.torus :=
  Cylinder.both (.bare (feet M m) (reducedConfiguration M i)) (.bare (reducedConfiguration M i)
      (feet M m))

abbrev stage := (edge M m).signature

abbrev joinOperation :
    Insertion (fun b => (intermediateBoundary M i b).signature) (stage M (m := m)) :=
  (Cylinder.OrderedStack.join (a := intermediateBoundary M i false)
      (b := intermediateBoundary M i true) rfl .half).op

lemma splitter_one : InputPartition (fun _ : Unit => @id Bool) := by
  constructor
  · rintro ⟨_, b⟩ ⟨_, c⟩ h; cases h; rfl
  · exact fun b => ⟨⟨(), b⟩, rfl⟩

lemma splitter_two : InputPartition (fun b : Bool => fun _ : Unit => b) := by
  constructor
  · rintro ⟨b, _⟩ ⟨c, _⟩ h; cases h; rfl
  · exact fun b => ⟨⟨b, ()⟩, rfl⟩

abbrev crossingBoundary : Bool → Ends := fun _ => WeightedTangle.Crossing.standardEnds

abbrev seamColoring : Bool → Coloring Empty
  | false => Coloring.band
  | true => Coloring.capCup.erase

abbrev twins (q : Ends) := bands q.l .nil q.r

abbrev stackInStrip (q : Ends) := stacking q.l .nil q.r .half

variable {M}

def Lowers {q : Ends} (outer : Insertion (fun _ : Unit => q.sig) (stage M (m := m))) : Prop :=
  (∀ b, Nonempty (DecoratedTangle (twins q b).sig)) →
    ∃ d : ∀ b, Insertion (fun _ : Unit => (twins q b).sig) (intermediateBoundary M i b).signature,
      outer.subst (ports (twins q)) splitter_one (fun _ => stackInStrip q) =
        (joinOperation M i).subst _ splitter_two d

abbrev PairOp (M : AnnularWords.Models) (m : ℕ) [EvenSize m] :=
  Insertion (ports crossingBoundary) (stage M (m := m))

structure ReductionWindow (c : PairOp M m) (tone : Bool) where
  boundary : Ends
  chart : Bool → Inset
  wire : BarrelFrame
  inner : Disk.Barrel.Configuration crossingBoundary boundary chart wire
  outer : Insertion (fun _ : Unit => boundary.sig) (stage M (m := m))
  slide : Topology.Prism.interval → PairOp M m
  smooth : InsertionPlot slide
  start : slide 0 = c
  finish : slide 1 = outer.subst (ports crossingBoundary) splitter_one (fun _ => inner.op)
  test : ∃ r, inner.BlankSeam (fun _ => seamColoring tone) r
  lower : Lowers i outer

abbrev FirstOp (M : AnnularWords.Models) (m : ℕ) [EvenSize m] :=
  Insertion (fun _ : Unit => WeightedTangle.Crossing.standardEnds.sig) (stage M (m := m))

def Braid (f : FirstOp M m) : Prop :=
  ∃ x y : Topology.Prism.interval → DecoratedTangle (edge M m).signature, DecoratedTanglePlot x ∧
    DecoratedTanglePlot y ∧
    x 0 = f.insert (fun _ => WeightedTangle.Crossing.straight) ∧
    x 1 = y 0 ∧ (y 1).flat.Transverse

structure InitialAndTransitionBounds (t : CrossingCircuit M m) : Prop where
  braid : Braid (((t.station (first m)).op 0).pack)
  windows (i : Fin m) (tone : Bool) : Nonempty (ReductionWindow i (t.transition i).centerOp.pack tone)

end CrossingBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Skein.Cylinder
open Skein.WeightedTangle (frame)
namespace SeamFilling

section
variable {Y : Manifold.Collars.OrientedManifold 2}

def PullbackFrame (q : TangleCategory.Configuration Y) : Frame (cylinder Y) :=
  pullFrame (cylinder Y) (B := Y.toOpenManifold) Prod.fst q.w

def AgreesOn (w : Frame (cylinder Y)) (q : TangleCategory.Configuration Y) (p : Band → Prop) :=
  ∀ z, p z.2 → w z = PullbackFrame q z

def Seam (w : Frame (cylinder Y)) (q : TangleCategory.Configuration Y) :=
  ∃ d : ℝ, 0 < d ∧ AgreesOn w q (fun t => |t.val| < d)

private def AgreesNearEnds (w : Frame (cylinder Y)) (l r : TangleCategory.Configuration Y) :=
  ∃ d : ℝ, d < 1 ∧ AgreesOn w l (fun t => t.val < -d) ∧ AgreesOn w r (fun t => d < t.val)

private lemma agreesOn_iff {w : Field (cylinder Y)}
    (hw : ∀ z, w.phase z = 1) (q : TangleCategory.Configuration Y) (z) :
    w z = gaugePull (cylinder Y) Prod.fst 1 (unphasedBoundary q).field z ↔
    w.frame z = PullbackFrame q z :=
  ⟨congrArg Fiber.frame, fun h => Fiber.ext h ((hw z).trans (div_one (1 : Circle)).symm)⟩

private lemma agreesNearEnds {l r : TangleCategory.Configuration Y}
    (a : DecoratedTangle (Boundary.bare l r).signature) :
    AgreesNearEnds (frame a) l r := by
  obtain ⟨d, _, k, s⟩ := a.flat.constantEnds
  rw [← a.flat_decoratedTangle]
  exact ⟨d, k, fun z h => congrArg Fiber.frame
      ((gaugePull_mono (s.west (bandIncl z) h.le)).trans (pullField_comp (bandIncl_here z).smoothAt smoothAt_fst _)),
    fun z h => congrArg Fiber.frame
      ((gaugePull_mono (s.east (bandIncl z) h.le)).trans (pullField_comp (bandIncl_here z).smoothAt smoothAt_fst _))⟩

private lemma collar {w : Field (cylinder Y)} (hw : ∀ z, w.phase z = 1)
    {l r : TangleCategory.Configuration Y} (g : AgreesNearEnds w.frame l r) :
    ∀ᶠ z in nearBoundary Y.cylinder,
      MatchesBoundary Y.cylinder (Boundary.bare l r).signature.boundary.field w z := by
  obtain ⟨d, hd, left, right⟩ := g
  obtain ⟨e, p, n⟩ := exists_between
    (show 0 < min 1 (1-d) by exact lt_min zero_lt_one (sub_pos.mpr hd))
  obtain ⟨k, v⟩ := lt_min_iff.mp n
  refine ⟨⟨e, p, k⟩, ?_⟩
  rintro ⟨x|x,t⟩ h <;> change t.val < e at h
  · apply (fromBoundary_inl ..).mpr
    exact (agreesOn_iff hw _ _).mpr (left _ (by change t.val-1 < -d; linarith))
  · apply (fromBoundary_inr ..).mpr
    exact (agreesOn_iff hw _ _).mpr (right _ (by change d < -(t.val-1); linarith))

private lemma crop {l r : TangleCategory.Configuration Y}
    (a : DecoratedTangle (Boundary.bare l r).signature)
    (t : Band → Band)
    (g : ∀ z, LocalDiffeoAt (cylinder Y) (cylinder Y) (Prod.map id t) z)
    {l' r' : TangleCategory.Configuration Y}
    (h : AgreesNearEnds (pullFrame (cylinder Y) (B := cylinder Y) (Prod.map id t) (frame a)) l'
        r') :
    ∃ v : DecoratedTangle (Boundary.bare l' r').signature, pullFrame (cylinder Y) (B := cylinder Y)
      (Prod.map id t) (frame a) = frame v := by
  let w := gaugePull (cylinder Y) (B := cylinder Y) (Prod.map id t) 1 a.field
  have c : CompatibleField .bare (cylinder Y) (Boundary.bare l' r').signature.phases w :=
    fun z => (a.compatible _).pull (g z).smoothAt (.of_forall fun _ => trivial) .refl
      (fun n => ((a.compatible _).regularFrame.surjective n).comp (g z).bij.2)
  exact ⟨realize c (atInfinity_cylinder.mpr ((atInfinity_cylinder.mp a.trivialAtInfinity).mono
    (fun x k b => pullField_blank (k (t b)))))
    (collar (fun z => (c z).unphased rfl) h), rfl⟩

private lemma back_pullbackFrame {t : Band → Band} {w : Frame (cylinder Y)}
    {z} (g : LocalDiffeoAt (cylinder Y) (cylinder Y) (Prod.map id t) z)
      {q : TangleCategory.Configuration Y} :
    pullFrame (cylinder Y) (B := cylinder Y) (Prod.map id t) w z = PullbackFrame q z ↔
      w (Prod.map id t z) = PullbackFrame q (Prod.map id t z) :=
  have h :
      pullFrame (cylinder Y) (B := cylinder Y) (Prod.map id t) (PullbackFrame q) z =
        PullbackFrame q z :=
    g.smoothAt.pullFrame_comp smoothAt_fst _
  by rw [← h]; exact g.cancel

variable {l q r : TangleCategory.Configuration Y}

private lemma hereL (l : TangleCategory.Configuration Y) (z) :
    LocalDiffeoAt (cylinder Y) (cylinder Y) (Prod.map id leftHalf) z := by
  rw [← half_l_map (a := Boundary.bare l l) (b := Boundary.bare l l) rfl]
  exact (OrderedStack.join _ _).op.placements false |>.preservesOrientation.regular z

private lemma hereR (l : TangleCategory.Configuration Y) (z) :
    LocalDiffeoAt (cylinder Y) (cylinder Y) (Prod.map id rightHalf) z := by
  rw [← half_r_map (a := Boundary.bare l l) (b := Boundary.bare l l) rfl]
  exact (OrderedStack.join _ _).op.placements true |>.preservesOrientation.regular z

private lemma split {a : DecoratedTangle (Boundary.bare l r).signature}
    (u : SeamFilling.Seam (frame a) q) :
    ∃ v : DecoratedTangle (Boundary.bare l q).signature, ∃ w : DecoratedTangle
      (Boundary.bare q r).signature,
      Stacked (p := l) (q := q) (r := r) v.tangle w.tangle a.tangle := by
  obtain ⟨d, h, middle⟩ := u
  obtain ⟨c, k, left, right⟩ := agreesNearEnds a
  let b := max c (1-d)
  have hb : b < 1 := max_lt k (by linarith)
  have cb : c ≤ b := le_max_left ..
  have db : 1-d ≤ b := le_max_right ..
  obtain ⟨v, hv⟩ := crop a leftHalf (hereL q) (l' := l) (r' := q)
    ⟨b, hb,
      fun z hz => (back_pullbackFrame (hereL q z)).mpr
        (left _ (by change (z.2.val-1)/2 < _; linarith)),
      fun z hz => (back_pullbackFrame (hereL q z)).mpr
        (middle _ (by change |(z.2.val-1)/2| < d; rw [abs_lt]
                      constructor <;> linarith [z.2.prop.2]))⟩
  obtain ⟨w, hw⟩ := crop a rightHalf (hereR q) (l' := q) (r' := r)
    ⟨b, hb,
      fun z hz => (back_pullbackFrame (hereR q z)).mpr
        (middle _ (by change |(z.2.val+1)/2| < d; rw [abs_lt]
                      constructor <;> linarith [z.2.prop.1])),
      fun z hz => (back_pullbackFrame (hereR q z)).mpr
        (right _ (by change _ < (z.2.val+1)/2; linarith))⟩
  exact ⟨v,w,hv,hw,fun _ => middle _ (by change |(0:ℝ)| < d; simpa)⟩

private lemma seam {a : DecoratedTangle (Boundary.bare l r).signature}
    {v : DecoratedTangle (Boundary.bare l q).signature} {w : DecoratedTangle
        (Boundary.bare q r).signature}
    (h : Stacked (p := l) (q := q) (r := r) v.tangle w.tangle a.tangle) :
    SeamFilling.Seam (frame a) q := by
  obtain ⟨e, he, _, left⟩ := agreesNearEnds v
  obtain ⟨d, hd, right, _⟩ := agreesNearEnds w
  refine ⟨min ((1-e)/2) ((1-d)/2), lt_min (by linarith) (by linarith), ?_⟩
  rintro ⟨x, z⟩ hz
  obtain ⟨m, n⟩ := lt_min_iff.mp hz
  rcases trichotomy_band z with ⟨y,rfl⟩|rfl|⟨y,rfl⟩
  · apply (back_pullbackFrame (hereL q (x, y))).mp
    exact (congrFun h.1 _).trans (left (x, y) (by
      change |(y.val-1)/2| < _ at m
      change e < y.val
      linarith [(abs_lt.mp m).1]))
  · exact h.2.2 x
  · apply (back_pullbackFrame (hereR q (x, y))).mp
    exact (congrFun h.2.1 _).trans (right (x, y) (by
      change |(y.val+1)/2| < _ at n
      change y.val < -d
      linarith [(abs_lt.mp n).2]))

end

lemma nests {X Y : Bool → Manifold.Collars.CollaredPiece 2} {Z : Manifold.Collars.CollaredPiece 2}
    {p : ∀ j, Background .bare (X j)} {q : ∀ j, Background .bare (Y j)} {r : Background .bare Z}
    {f : Insertion p r} {g : Insertion q r} (fits : ∀ j, range (f.placements j).f ⊆
        range (g.placements j).f)
    {u : ∀ j, DecoratedTangle (p j)} {v : ∀ j, DecoratedTangle (q j)} (hit : f.insert u =
        g.insert v) :
    ∃ d : ∀ j, Insertion (fun _ : Unit => p j) (q j), f = g.subst p splitter_two d := by
  let place j := (g.placements j).factorIn (f.placements j) (fits j)
  have fact j : (g.placements j).f ∘ (place j).f = (f.placements j).f :=
    funext ((g.placements j).factorIn_f (f.placements j) (fits j))
  have read j : pullFrame (Inner (X j)) (place j).f (frame (v j)) = frame (u j) := by
    have gv : pullFrame (Inner (Y j)) (g.placements j).f (frame (g.insert v)) = frame (v j) :=
      congrArg Field.frame (g.pull_insert v j)
    rw [← gv, ← hit]
    refine Eq.trans ?_ (congrArg Field.frame (f.pull_insert u j))
    change _ = pullFrame _ (f.placements j).f _
    rw [← fact]
    exact funext fun x => (LocalDiffeoAt.smoothAt ((place j).preservesOrientation.regular
          x)).pullFrame_comp
      (LocalDiffeoAt.smoothAt ((g.placements j).preservesOrientation.regular _)) _
  let seed (j) : InsertionSample (fun _ : Unit => p j) (q j) :=
    ⟨fun _ => place j, fun _ _ h => (h rfl).elim, fun _ => u j, v j, fun _ => read j⟩
  refine ⟨fun j => (seed j).insertion, Insertion.insertionSample_ext ?_ u ?_⟩
  · exact funext fun j => (Manifold.Collars.OrientedEmbedding.ext_fun (fact j)).symm.trans
      (g.placements_subst p splitter_two (fun j => (seed j).insertion) j ()).symm
  exact hit.trans (congrArg g.insert (funext fun j => (seed j).insert_inputs)).symm

variable {M : AnnularWords.Models} {m : ℕ} [EvenSize m] {i : Fin m}

private lemma across_half (x : ∀ b, DecoratedTangle (intermediateBoundary M i b).signature) :
    Stacked (p := feet M m) (q := reducedConfiguration M i) (r := feet M m) (x false).tangle
      (x true).tangle ((joinOperation M i).insert x).tangle := by
  rw [(joinOperation M i).underlying_insert]
  let p := intermediateBoundary M i
  exact ⟨by rw [← half_l_map (a := p false) (b := p true) rfl]; exact (joinOperation M i).pull_insertRaw _ false,
    by rw [← half_r_map (a := p false) (b := p true) rfl]; exact (joinOperation M i).pull_insertRaw _ true,
    half_mid (a := p false) (b := p true) rfl _⟩

lemma seam_split {a : DecoratedTangle (stage M (m := m))}
    (h : SeamFilling.Seam (frame a) (reducedConfiguration M i)) :
    ∃ x, a = (joinOperation M i).insert x := by
  obtain ⟨v, w, g⟩ := split (l := feet M m) (r := feet M m) h
  let x (b) : DecoratedTangle (intermediateBoundary M i b).signature := by cases b; exact v; exact w
  exact ⟨x, DecoratedTangle.unphased_ext (pushEndpoint_unique g (across_half x))⟩

variable {q : Ends}

private lemma stackInStrip_seam (x : ∀ b, DecoratedTangle (twins q b).sig) :
    SeamFilling.Seam (frame ((stackInStrip q).insert x)) Boundary.nil.config := by
  apply SeamFilling.seam (l := q.l.config) (r := q.r.config) (v := x false) (w := x true)
  rw [(stackInStrip q).underlying_insert]
  exact stacking_half_across _ _ _ _

private lemma nil_pullbackFrame :
    PullbackFrame (Y := Manifold.Collars.planeDisk) Boundary.nil.config = 0 := by
  have h : Boundary.nil.config.w = 0 := by
    funext x
    rw [FramedPoints.w, dite_eq_right (show x ∉ Boundary.nil.config.sites from Finset.notMem_empty
          x)]
    rfl
  rw [PullbackFrame, h]
  rfl

/-- Seam-suitable exterior op. -/
structure ExteriorOperation (i : Fin m) (F : Insertion (fun _ : Unit => q.sig) (stage M (m := m))) :
    Prop where
  ht (x) : ((F.placements ()).f x).2.val = x.2.val / 2
  pullbackFrame_eq_zero (x) : PullbackFrame (reducedConfiguration M i) ((F.placements ()).f x) = 0
  outside : ∃ (a : DecoratedTangle q.sig) (d : ℝ), 0 < d ∧ ∀ z, |z.2.val| < d →
    z ∉ range (F.placements ()).f → frame (F.insert (fun _ => a)) z = PullbackFrame (reducedConfiguration M i) z

private lemma inL {z : ThickenedPage.X} (p : z.2.val < 0) :
    z ∈ range ((joinOperation M i).placements false).f := by
  erw [half_l_map]
  exact ⟨(z.1, ⟨2*z.2.val+1, by constructor <;> linarith [z.2.prop.1]⟩),
    Prod.ext rfl (Subtype.ext (by dsimp [leftHalf]; ring))⟩

private lemma inR {z : ThickenedPage.X} (p : 0 < z.2.val) :
    z ∈ range ((joinOperation M i).placements true).f := by
  erw [half_r_map]
  exact ⟨(z.1, ⟨2*z.2.val-1, by constructor <;> linarith [z.2.prop.2]⟩),
    Prod.ext rfl (Subtype.ext (by dsimp [rightHalf]; ring))⟩

lemma ExteriorOperation.lowers {F : Insertion (fun _ : Unit => q.sig) (stage M (m := m))}
    (g : ExteriorOperation i F) : Lowers i F := by
  intro acts
  let x b := (acts b).some
  let y := (stackInStrip q).insert x
  obtain ⟨d, hd, S⟩ := stackInStrip_seam x
  obtain ⟨a, e, he, H⟩ := g.outside
  have h : SeamFilling.Seam (frame (F.insert (fun _ => y))) (reducedConfiguration M i) := by
    refine ⟨min (d/2) e, lt_min (by linarith) he, ?_⟩
    intro z hz
    obtain ⟨l, r⟩ := lt_min_iff.mp hz
    by_cases k : z ∈ range (F.placements ()).f
    · obtain ⟨p, rfl⟩ := k
      rw [g.pullbackFrame_eq_zero]
      apply (LocalDiffeoAt.cancel ((F.placements ()).preservesOrientation.regular p) (b' := 0)).mp
      have u : |p.2.val| < d := by
        rw [g.ht, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at l
        linarith
      have n := S p u
      rw [nil_pullbackFrame] at n
      exact (congrFun (congrArg Field.frame (F.pull_insert (fun _ => y) ())) p).trans n
    refine Eq.trans ?_ (H z r k)
    exact congrArg Fiber.frame (F.insert_eq_off _ _ (fun e =>
      let ⟨_, m⟩ := mem_iUnion.mp e
      k m))
  obtain ⟨v, b⟩ := seam_split h
  apply nests (u := x) (v := v) _ b
  rintro j _ ⟨z, rfl⟩
  have k := F.placements_subst (ports (twins q)) splitter_one (fun _ => stackInStrip q) () j
  erw [k]
  cases j
  · apply inL
    rw [Manifold.Collars.OrientedEmbedding.comp]
    change ((F.placements ()).f (((stackInStrip q).placements false).f z)).2.val < 0
    rw [g.ht, stackInStrip, stacking_aim]
    change (CylinderReparam.OrderedPair.half.l.bandMap z.2).val / 2 < 0
    rw [half_l_endpoint]; dsimp [leftHalf]; linarith [z.2.prop.2]
  · apply inR
    change 0 < ((F.placements ()).f (((stackInStrip q).placements true).f z)).2.val
    rw [g.ht, stackInStrip, stacking_aim]
    change 0 < (CylinderReparam.OrderedPair.half.r.bandMap z.2).val / 2
    rw [half_r_endpoint]; dsimp [rightHalf]; linarith [z.2.prop.1]

end SeamFilling
end CrossingBounds

end

end OAI.Geometry.ExoticSphere
