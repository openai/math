import OAI.Geometry.ExoticSphere.DiskSubstitution.ChangeOfChart

/-!
Restricting a disk layout to intervals divides its slots into consecutive groups.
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

def Slice (w : BarrelFrame) (t : ℝ) (m : Disk.Barrel.Boundary) : Prop :=
  ∀ x ∈ barrel, axisCoord x = t → w =ᶠ[𝓝 x] m.line

structure Faces (q : Ends) (w : BarrelFrame) : Prop where
  left : Slice w (-1) q.l
  right : Slice w 1 q.r
  side : ∀ x ∈ barrel, ‖normalCoords x‖ = 1 → w =ᶠ[𝓝 x] 0

variable {w : BarrelFrame} {q : Ends}

lemma faces_iff : Faces q w ↔ BoundaryGerm q w := by
  constructor
  · intro h
    refine mem_nhdsSet_iff_forall.mpr ?_
    rintro x ⟨m, n⟩
    by_cases e : |axisCoord x| = 1
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e with a|a
      · exact (h.right x m a).trans (q.lining_right (by rw [a]; norm_num)).symm
      · exact (h.left x m a).trans (q.lining_left (by rw [a]; norm_num)).symm
    have v := le_of_not_gt (fun i => n ⟨m.1.lt_of_ne e, i⟩)
    exact (h.side x m (m.2.antisymm v)).trans (q.lining_zero v).symm
  intro h
  constructor
  · intro x m e
    exact (h.eventuallyEq_on_rim ⟨m, fun i => (abs_lt.mp i.1).1.ne e.symm⟩).trans
      (q.lining_left (by rw [e]; norm_num))
  · intro x m e
    exact (h.eventuallyEq_on_rim ⟨m, fun i => (abs_lt.mp i.1).2.ne e⟩).trans
      (q.lining_right (by rw [e]; norm_num))
  · intro x m e
    exact (h.eventuallyEq_on_rim ⟨m, fun i => i.2.ne e⟩).trans (q.lining_zero e.ge)

lemma near_read {x} (c : Inset) (m : x ∈ barrel) {v : BarrelFrame}
    (h : w =ᶠ[𝓝 (c.f x)] v) :
    c.read w =ᶠ[𝓝 x] c.read v :=
  ((c.regular m).smoothAt.continuous.eventually h).mono fun _ e => pullFrame_mono e

lemma zero_read {x} (c : Inset) (m : x ∈ barrel)
    (h : w =ᶠ[𝓝 (c.f x)] 0) :
    c.read w =ᶠ[𝓝 x] 0 :=
  (show c.read 0 = 0 from pullFrame_zero _) ▸ near_read c m h

open Skein.CylinderReparam

lemma Slice.of_compression {t : ℝ} {m} (g : CylinderReparam.Interval) (h : Slice w (g.f t) m) :
    Slice ((Disk.Barrel.rescale g).read w) t m := by
  intro x b e
  rw [← rescale_line g m]
  exact near_read _ b (h _ (maps_rescale g b) (congrArg g.f e))

lemma Faces.of_compression {l r} (g : CylinderReparam.Interval) (h : Faces q w)
    (nl : Slice w g.lo l) (nr : Slice w g.hi r) :
    BoundaryGerm ⟨l, r⟩ ((Disk.Barrel.rescale g).read w) :=
  faces_iff.mp ⟨Slice.of_compression g nl, Slice.of_compression g nr,
    fun _ b e => zero_read _ b (h.side _ (maps_rescale g b) e)⟩

lemma preservesPlane_press (g : CylinderReparam.Interval) :
    PreservesPlane (Disk.Barrel.rescale g) :=
  ⟨planar_rescale g, fun _ _ e => e⟩

abbrev splitAt (t : Band) (i : Bool) := Disk.Barrel.rescale (stackingIntervals (Disk.Barrel.splitAt t) i)

namespace Interval

variable (t : Band)
variable {x : Solid}

lemma disjoint :
    Pairwise fun i j => Disjoint (DiskSubstitution.splitAt t i).area
      (DiskSubstitution.splitAt t j).slot := by
  rintro (_|_) (_|_) n <;> try exact (n rfl).elim
  all_goals
    rw [area_rescale, slot_rescale]
    apply disjoint_left.mpr
    intro x m b
  · exact b.2.1.not_ge (m.2.2.trans (Disk.Barrel.splitAt t).le)
  · exact b.2.2.not_ge ((Disk.Barrel.splitAt t).le.trans m.2.1)

lemma cover (m : x ∈ barrel) : ∃ i, x ∈ (DiskSubstitution.splitAt t i).area := by
  rcases le_total (axisCoord x) t.val with h|h
  · refine ⟨false, ?_⟩
    change x ∈ (Disk.Barrel.rescale (Disk.Barrel.splitAt t).l).area
    rw [area_rescale, splitAt_l_lo, splitAt_l_hi]
    exact ⟨m, (abs_le.mp m.1).1, h⟩
  · refine ⟨true, ?_⟩
    change x ∈ (Disk.Barrel.rescale (Disk.Barrel.splitAt t).r).area
    rw [area_rescale, splitAt_r_lo, splitAt_r_hi]
    exact ⟨m, h, (abs_le.mp m.1).2⟩

variable {t} {m : Disk.Barrel.Boundary}

lemma partialDiagram (h : BoundaryGerm q w) (s : Slice w t.val m) :
    PartialDiagram (bands q.l m q.r) q (DiskSubstitution.splitAt t) w := by
  have f := faces_iff.mpr h
  have g (i) : (DiskSubstitution.splitAt t i).boundaryGerm (bands q.l m q.r i) w := by
    cases i
    · exact f.of_compression _ ((splitAt_l_lo t).symm ▸ f.left) ((splitAt_l_hi t).symm ▸ s)
    · exact f.of_compression _ ((splitAt_r_lo t).symm ▸ s) ((splitAt_r_hi t).symm ▸ f.right)
  refine ⟨h, ?_, fun _ => maps_rescale _, fun _ => inside_rescale _, disjoint t, g⟩
  intro x b
  obtain ⟨i, y, n, rfl⟩ := cover t b.1
  have d : y ∉ bore := fun j => exterior_iff.mp b.2 i ⟨_, j, rfl⟩
  exact ((DiskSubstitution.splitAt t i).regular n).regular_of_pullback
    ((Ends.lining_regular _ d).congr ((g i).eventuallyEq_on_rim ⟨n, d⟩).symm)

lemma cut (j : Disk.Barrel.Tangle q w) (s : Slice w t.val m) :
    SlotDiagram (bands q.l m q.r) q (DiskSubstitution.splitAt t) w :=
  let g := partialDiagram j.boundaryGerm s
  ⟨j, g.maps, g.inside, g.disjoint, g.hems⟩

variable (z : SlotDiagram (bands q.l m q.r) q (DiskSubstitution.splitAt t) w)

private def point (w : ℝ) (x : Solid) : Solid := ((w, x.1.2), x.2)

include z in
lemma join (b : x ∈ barrel) (e : axisCoord x = t.val) :
    w x = m.line x := by
  let y := point 1 x
  have k : y ∈ barrel := ⟨by change |(1:ℝ)| ≤ 1; norm_num,b.2⟩
  have d : (DiskSubstitution.splitAt t false).f y = x :=
    Prod.ext (Prod.ext ((splitAt_l_hi t).trans e.symm) rfl) rfl
  rw [← d]
  apply ((DiskSubstitution.splitAt t false).regular k).cancel.mp
  change (DiskSubstitution.splitAt t false).read w y = (DiskSubstitution.splitAt t false).read
    m.line y
  rw [rescale_line]
  exact ((faces_iff.mpr (z.hems false)).right y k rfl).eq_of_nhds

lemma full : z.Full :=
  fun _ m => cover _ m.1.1

lemma op :
    z.op = stacking q.l m q.r (Disk.Barrel.splitAt t) :=
  (z.identify (stacking_chamberCoords q.l m q.r (Disk.Barrel.splitAt t))
      (stacking_act _ _ _ _ z.toTangle
    ((stacking_splitAt ..).mpr (fun _ i e => join z (bore_subset i) e))
    z.jig (fun _ _ _ => rfl))).symm

section

variable (t q m)
local notation "p" => bands q.l m q.r

lemma west (i) :
    (DiskSubstitution.splitAt t false).f ((p false).endpoint false i) = q.endpoint false i :=
  Prod.ext (Prod.ext (splitAt_l_lo t) rfl) rfl

lemma east (i) :
    (DiskSubstitution.splitAt t true).f ((p true).endpoint true i) = q.endpoint true i :=
  Prod.ext (Prod.ext (splitAt_r_hi t) rfl) rfl

lemma match_seal (i) :
    (DiskSubstitution.splitAt t false).f ((p false).endpoint true i) =
      (DiskSubstitution.splitAt t true).f ((p true).endpoint false i) :=
  Prod.ext (Prod.ext ((splitAt_l_hi t).trans (splitAt_r_lo t).symm) rfl) rfl

lemma meet {s u i j}
    (e : (DiskSubstitution.splitAt t false).f ((p false).endpoint s i) =
      (DiskSubstitution.splitAt t true).f ((p true).endpoint u j)) :
    s = true ∧ u = false ∧ i.val = j.val := by
  have h := congrArg axisCoord e
  cases s <;> cases u
  · exact (t.property.1.ne ((splitAt_l_lo t).symm.trans (h.trans (splitAt_r_lo t)))).elim
  · have := (splitAt_l_lo t).symm.trans (h.trans (splitAt_r_hi t))
    norm_num at this
  · exact ⟨rfl, rfl, congrArg Fin.val
      (m.y_strict.injective (congrArg (fun x : Solid => x.1.2) e))⟩
  · exact (t.property.2.ne ((splitAt_l_hi t).symm.trans (h.trans (splitAt_r_hi t)))).elim

end

local notation "p" => bands q.l m q.r

lemma palette {I : Bool → Type} {b : ∀ i, Disk.Matching.Coloring (I i)}
    (wl : (b false).Width q.l.n m.n) (wr : (b true).Width m.n q.r.n) :
    ((z.palette b).reindex CategoryTheory.BigradedDG.Morita.BundledCategory.sumEquivSigma).Similar
      ((b false).stack (b true)) := by
  let f (a : DiskSubstitution.Coloring p (DiskSubstitution.splitAt t) z.exteriorSupport b) :
      (b false).CompatibleColors (b true) :=
    ⟨a.spot false, a.spot true, (a.lip false true).trans
      ((congrArg List.ofFn (funext fun i =>
        congrArg a.color (match_seal q t m i))).trans (a.lip true false).symm)⟩
  have k := full z
  have i : Injective f := fun _ _ e => k.ext (fun
    | false => congrArg Coloring.CompatibleColors.l e
    | true => congrArg Coloring.CompatibleColors.r e)
  have s : Surjective f := by
    intro h
    let v : ∀ j, (b j).color := Bool.rec h.l h.r
    obtain ⟨a,e⟩ := k.fill (fun | false => wl | true => wr) v (by
      rintro (_|_) (_|_) n _ _ i j d <;> try exact (n rfl).elim
      · obtain ⟨rfl, rfl, g⟩ := meet q t m d
        rw [g]
        exact congrArg (fun l => l[j.val]?) h.eq
      · obtain ⟨rfl, rfl, g⟩ := meet q t m d.symm
        rw [g]
        exact congrArg (fun l => l[i.val]?) h.eq.symm)
    exact ⟨a, Coloring.CompatibleColors.ext (congrFun e false) (congrFun e true)⟩
  refine ⟨⟨Equiv.ofBijective f ⟨i, s⟩, ?_, ?_, ?_⟩⟩
  · intro a
    exact (a.lip false false).trans (congrArg List.ofFn
      (funext fun i => congrArg a.color (west q t m i)))
  · intro a
    exact (a.lip true true).trans (congrArg List.ofFn
      (funext fun i => congrArg a.color (east q t m i)))
  · rintro (_|_) a <;> rfl

end Interval

def pairAction {A B C : CategoryTheory.BigradedDG.Morita.BundledCategory} {I J : Type}
    (f : CategoryTheory.BigradedDG.Morita.BundledCategory.Bifunctor A B C)
    (x : A.Dotted I) (y : B.Dotted J) :=
  f.dotted₂ x y

namespace Interval

variable {t : Band} {m : Disk.Barrel.Boundary}
variable {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}

private lemma hits (h : Q.VerticalComposition P) (l m r : Disk.Barrel.Boundary) (g : OrderedPair)
    {I J : Type} {b : Disk.Matching.Coloring I} {c : Disk.Matching.Coloring J} {x y d e}
    (a : Q.Realizes ⟨l, m⟩ b x d) (s : Q.Realizes ⟨m, r⟩ c y e) :
    Q.Realizes ⟨l, r⟩ (b.stack c) (pairAction (P.composeDisks l m r g) x y) (d+e) :=
  h a s g

lemma evaluationRule (z : SlotDiagram (bands q.l m q.r) q (DiskSubstitution.splitAt t) w)
    (h : Q.VerticalComposition P) : z.EvaluationRule Q P 0 := by
  apply z.evaluationRule_of_binary
  intro I b d x l r
  rw [op]
  change Q.Realizes _ _ (pairAction _ _ _) _
  exact (hits h q.l m q.r (Disk.Barrel.splitAt t) l r).similar (palette z l.width r.width).symm

end Interval
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
