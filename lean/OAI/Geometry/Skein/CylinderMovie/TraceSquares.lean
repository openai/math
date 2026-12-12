import OAI.Geometry.Skein.CylinderMovie.Composition
import OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra

/-!
A square of paths relates the composites of its boundary traces. A movie family intertwines the
traces at its moving ends.
-/

/-! Square gives motion on movie composites of traces. -/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable [HasMovieOperations] {h : PhaseMode} {K : BallOperations}
  {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}

structure HasTraceFamilies (K : BallOperations) (b : Background h M) : Prop where
  splice {x y z : ℝ → DecoratedTangle b} {a : ∀ t, Movie K (x t) (y t)}
    {d : ∀ t, Movie K (y t) (z t)} :
    PictureFamily R unitIntervalSet d → PictureFamily R unitIntervalSet a →
      PictureFamily R unitIntervalSet (fun t => splice (d t) (a t))
  trace {x y : ℝ → DecoratedTangle b}
    (p : ∀ t, ObjectPath (x t) (y t)) :
    DecoratedTangleFamilyOn (R.prod R) unitSquareSet (fun u => (p u.1).curve u.2) →
      PictureFamily R unitIntervalSet (fun t => (p t).trace K)

variable {x y z w : DecoratedTangle b}

private lemma trace_agrees {p q : ObjectPath x y} (h : EqOn p.curve q.curve unitIntervalSet) :
    p.trace K = q.trace K := by
  have e : p.flattenEnds.curve ∘ Subtype.val (p := fun t => t ∈ OpenUnit) =
      q.flattenEnds.curve ∘ Subtype.val := funext fun t =>
        h (transition_change.maps ⟨t.prop.1.le, t.prop.2.le⟩)
  apply eq_run
  rw [← e]
  exact p.flattenEnds.run_spec ..

private lemma same_path {p : ObjectPath x y} {q : ObjectPath y w}
    {r : ObjectPath x z} {s : ObjectPath z w}
    (l : EqOn p.curve r.curve unitIntervalSet) (h : EqOn q.curve s.curve unitIntervalSet) :
    splice (q.trace K) (p.trace K) = splice (s.trace K) (r.trace K) := by
  have : y = z := by rw [← p.finish,l one01,r.finish]
  subst z
  rw [trace_agrees l, trace_agrees h]

omit [HasMovieOperations] in
private lemma pair {k} {P : OpenManifold k} {s : Set P.X} {f g : P.X → ℝ}
    (a : Tweens P s f) (b : Tweens P s g) :
    SmoothChangeOn P (R.prod R) s unitSquareSet (fun x => (f x, g x)) :=
  ⟨fun _ h => ⟨a.maps h, b.maps h⟩,
   fun x h => (a.smooth x h).pair (b.smooth x h)⟩

theorem Square.motion {p : ObjectPath x y} {q : ObjectPath y w}
    {r : ObjectPath x z} {s : ObjectPath z w}
    (sq : Square p q r s) (roll : HasTraceFamilies K b) :
    Motion h (ambientWeight b)
      (splice (q.trace K) (p.trace K)).val (splice (s.trace K) (r.trace K)).val := by
  obtain ⟨f, hf, hp, hq, hr, hs⟩ := sq
  have bot := (hp 0 zero01).trans p.start
  have top := (hs 1 one01).trans s.finish
  let mid (t : ℝ) := f (lerp (transition t) 1 0, lerp (transition t) 0 1)
  have c (t : ℝ) : Tweens R unitIntervalSet (fun _ => transition t) :=
    .const _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let g (t : ℝ) : ObjectPath x (mid t) :=
    ⟨_,by simpa [lerp] using bot, rfl,
      hf.reparam (pair (lerp_mem_unitInterval (c t) .refl (.const _ zero01))
        (lerp_mem_unitInterval (c t) (.const _ zero01) .refl))⟩
  let k (t : ℝ) : ObjectPath (mid t) w :=
    ⟨_,rfl,by simpa [lerp] using top,
      hf.reparam (pair (lerp_mem_unitInterval (c t) (.const _ one01) .refl)
        (lerp_mem_unitInterval (c t) .refl (.const _ one01)))⟩

  have e := transition_change.comp first
  have m := (roll.splice
    (roll.trace k (hf.reparam (pair
      (lerp_mem_unitInterval e (.const _ one01) second)
      (lerp_mem_unitInterval e second (.const _ one01)))))
    (roll.trace g (hf.reparam (pair
      (lerp_mem_unitInterval e second (.const _ zero01))
      (lerp_mem_unitInterval e (.const _ zero01) second))))).motion

  have l : splice ((k 0).trace K) ((g 0).trace K) =
      splice (q.trace K) (p.trace K) :=
    same_path
      (fun t ht => by simpa [g, transition_zero, lerp] using hp t ht)
      (fun t ht => by simpa [k, transition_zero, lerp] using hq t ht)
  have n : splice ((k 1).trace K) ((g 1).trace K) =
      splice (s.trace K) (r.trace K) :=
    same_path
      (fun t ht => by simpa [g, transition_one, lerp] using hr t ht)
      (fun t ht => by simpa [k, transition_one, lerp] using hs t ht)
  rw [← l, ← n]
  exact m

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable [HasMovieOperations] {h : PhaseMode} {K : BallOperations}
  {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
  {x y : ℝ → DecoratedTangle b} {a : ∀ t, Movie K (x t) (y t)}

abbrev PictureFamily.startPath (ha : PictureFamily R unitIntervalSet a) : ObjectPath (x 0) (x 1) :=
  ⟨_, rfl, rfl, ha.start⟩

abbrev PictureFamily.endPath (ha : PictureFamily R unitIntervalSet a) : ObjectPath (y 0) (y 1) :=
  ⟨_, rfl, rfl, ha.finish⟩

omit [HasMovieOperations] in
private lemma jt {u v : DecoratedTangle b} (j k : ObjectPath u v) (h : ∀ t, j.curve t = k.curve t) :
    j = k := by
  cases j; cases k; cases funext h; rfl

private lemma whisk_core (ha : PictureFamily R unitIntervalSet a) (roll : HasTraceFamilies K b) :
    Motion h (ambientWeight b)
      (splice (ha.endPath.trace K)
        (splice (a 0) ((ObjectPath.constant (x 0)).trace K))).val
      (splice ((ObjectPath.constant (y 1)).trace K)
        (splice (a 1) (ha.startPath.trace K))).val := by
  let f (t : ℝ) (ht : t ∈ unitIntervalSet) : ObjectPath (x 0) (x t) :=
    ⟨_,by simp [lerp],by simp [lerp],ha.start.reparam
      (lerp_mem_unitInterval .refl (.const _ zero01) (.const _ ht))⟩
  let g (t : ℝ) (ht : t ∈ unitIntervalSet) : ObjectPath (y t) (y 1) :=
    ⟨_,by simp [lerp],by simp [lerp],ha.finish.reparam
      (lerp_mem_unitInterval .refl (.const _ ht) (.const _ one01))⟩
  let m (t : ℝ) (ht : t ∈ unitIntervalSet) : Movie K (x 0) (y 1) :=
    splice ((g t ht).trace K) (splice (a t) ((f t ht).trace K))
  have hei (t) : transition t ∈ unitIntervalSet :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

  have hroll : PictureFamily R unitIntervalSet (fun t => m _ (hei t)) :=
    roll.splice
      (roll.trace (fun t => g _ (hei t)) (ha.finish.reparam
        (lerp_mem_unitInterval second (transition_change.comp first) (.const _ one01))))
      (roll.splice (ha.reparam transition_change)
        (roll.trace (fun t => f _ (hei t)) (ha.start.reparam
          (lerp_mem_unitInterval second (.const _ zero01) (transition_change.comp first)))))
  have f0 : f _ zero01 = .constant _ :=
    jt _ _ fun t => by simp [f,lerp,ObjectPath.constant]
  have f1 : f _ one01 = ha.startPath :=
    jt _ _ fun t => by simp [f,lerp]
  have g0 : g _ zero01 = ha.endPath :=
    jt _ _ fun t => by simp [g,lerp]
  have g1 : g _ one01 = .constant _ :=
    jt _ _ fun t => by simp [g,lerp,ObjectPath.constant]
  rw [← f0, ← f1, ← g0, ← g1]
  simpa only [transition_zero, transition_one] using hroll.motion

lemma hasTraceFamilies (K : BallOperations) (b : Background h M) : HasTraceFamilies K b where
  splice := PictureFamily.splice
  trace p hp := PictureFamily.trace K (P := R) (s := unitIntervalSet) (j := p) hp

lemma trace_idle (K : BallOperations) (z : DecoratedTangle b) :
    (ObjectPath.constant z).trace K = idle K z :=
  run_constant K z

lemma PictureFamily.whisker (ha : PictureFamily R unitIntervalSet a) :
    Isotopic (CylinderMovie.splice (ha.endPath.trace K) (a 0))
      (CylinderMovie.splice (a 1) (ha.startPath.trace K)) := by
  have m := whisk_core ha (hasTraceFamilies K b)
  rw [trace_idle, trace_idle] at m
  exact ((Isotopic.refl _).splice (Isotopic.symm (splice_idle _))).trans
    (Isotopic.trans m (idle_splice _))

end

end OAI.Geometry.Skein.CylinderMovie
