module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.FrameSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HubAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotSame

/-!
# Splitting hub peels

In the unit case by frame comparison. Otherwise, by reassociating
the peel with a second one that splits off all but the root.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.BundleSplit
open Log

variable {C : Context} {p q : Pebble C} {D : C.R.Rect}
  (m : Ribbon.More C p.X D q.X)
include m

lemma focus : q.focus = p.focus := congrArg (fun i => ({i}:Set ℝ)) m.root

lemma center (v : p.v = q.v) (k : p.k = q.k) (l : p.l = q.l) :
    p.center = q.center := by
  refine Pebble.ext ?_ v k l
  change p.X.crop C p.focus = q.X.crop C q.focus
  rw [focus m]
  refine Ribbon.ext m.star.symm (funext fun i => ?_) m.coeff.symm m.scale.symm
  by_cases hi : i ∈ p.focus
  · rw [Ribbon.base_crop_mem _ _ hi, Ribbon.base_crop_mem _ _ hi]
    rw [show i = p.X.star.root from hi]
    exact (m.of_mem (p.X.root_live _)).symm
  · rw [Ribbon.base_crop_notMem _ _ hi,Ribbon.base_crop_notMem _ _ hi]

lemma glue : p.edge.Glue D q.edge := by
  unfold Pebble.edge
  rw [focus m]
  intro i
  by_cases hi : i ∈ p.focus
  · rw [Ribbon.fringe_mem _ _ hi,Ribbon.fringe_mem _ _ hi,
      show i = p.X.star.root from hi,m.d_off (p.X.root_live _)]
    exact .inl ⟨rfl,rfl⟩
  rw [p.valid.fringe_notMem hi,q.valid.fringe_notMem hi]
  by_cases e : i ∈ p.X.axes C
  · exact .inl ⟨m.of_mem e,m.d_off e⟩
  · exact .inr ⟨m.of_notMem e,Ribbon.base_off e⟩

lemma portrait (v : p.v = q.v) (k : p.k = q.k) (l : p.l = q.l) (n : p.coeff ≠ 1) :
    Dress.Split p.portrait (C.plain D) q.portrait := by
  have h := (q.joined (fun h => n (m.coeff.symm.trans h))).2
  rw [← center m v k l] at h
  refine Dress.Peel.split_left (p.joined n).2
    (p.more.plain.split m.plain (glue m)) ⟨p.wears.valid,m.plain.valid,q.wears.valid,
      p.wears.support.symm ▸ m.disjoint,rfl,?_⟩ h ?_
  · rw [p.wears.cell,q.wears.cell]
    unfold Pebble.cell
    rw [v,k,l]; exact m.cellB ..
  · rw [p.center.wears.support]
    exact m.disjoint.mono_left p.more.left

end BSD.P4.BundleSplit

namespace BSD.P4.Ribbon.More
open Log

variable {C : Context} {X Y : Ribbon} {D : C.R.Rect}

lemma scalar_formula (h : More C X D Y) (he : X.leaves = ∅) (hs : X.coeff = 1) (v k l) :
    Knot.Same
      (Dress.peel (X.hubDress C v k l) (C.plain D) (Y.hubDress C v k l))
      (Dress.peel (C.plain (X.frameRect C v k l)) (C.plain D)
        (C.plain (Y.frameRect C v k l))) := by
  let u : X.Lit C := ⟨h.src,he,hs⟩
  rw [hubDress_impl,hubDress_impl,HubChoice.lit u,HubChoice.lit (h.lit u),h.lit_split]
  exact .refl _

lemma split_impl (h : More C X D Y) (he : X.leaves = ∅) (v k l) :
    Dress.Split (X.hubDress C v k l) (C.plain D) (Y.hubDress C v k l) := by
  by_cases hs : X.coeff = 1
  · exact ⟨⟨h.src.hub he .., h.plain.valid,h.tgt.hub (h.leaves.trans he) .., h.disjoint,
      rfl,h.cellB ..⟩,
      (h.scalar_formula he hs v k l).labeled.mpr
      ((h.src.frameRect he ..).split h.plain (h.frameRect v k l)).labeled⟩
  · let p : Pebble C := ⟨X,h.src,he,v,k,l⟩
    let q : Pebble C := ⟨Y,h.tgt,h.leaves.trans he,v,k,l⟩
    change Dress.Split (p.X.hubDress C p.v p.k p.l) _
      (q.X.hubDress C q.v q.k q.l)
    rw [p.hubDress,q.hubDress]
    exact BundleSplit.portrait h rfl rfl rfl hs

end BSD.P4.Ribbon.More

end OAI.NumberTheory.BirchSwinnertonDyer
