module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Core

/-!
# Completing a grid depends just on its raw data on nodes

In particular literal idempotence, including out-of-domain arrows.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet}

/-- Agreement in all raw data at the given faces.
For restrictions only the source face need be in the given collection. -/
structure AgreeNodes (W : Grid T C) (d : Face → Prop) (Z : Grid T C) : Prop where
  wall {F} : d F → W.wall F = Z.wall F
  mark {F} : d F → W.mark F = Z.mark F
  res {F} : d F → W.res F = Z.res F

theorem agreeNodes_complete (W : Grid T C) (d : Face → Prop) :
    (W.complete d).AgreeNodes d W where
  wall h := W.complete_wall h
  mark h := W.complete_mark h
  res h := W.complete_res h

variable {d d' : Face → Prop} {W Z : Grid T C}

theorem AgreeNodes.symm (h : W.AgreeNodes d Z) : Z.AgreeNodes d W where
  wall n := (h.wall n).symm
  mark n := (h.mark n).symm
  res n := (h.res n).symm

theorem AgreeNodes.mono (h : W.AgreeNodes d Z) (g : ∀ ⦃F⦄, d' F → d F) :
    W.AgreeNodes d' Z where
  wall n := h.wall (g n)
  mark n := h.mark (g n)
  res n := h.res (g n)

theorem AgreeNodes.X (h : W.AgreeNodes d Z) {F} (n : d F) : W.X F = Z.X F :=
  congrArg WallRep.X (h.wall n)

theorem AgreeNodes.d_eq (h : W.AgreeNodes d Z) {F} (n : d F) : W.d F = Z.d F :=
  congrArg WallRep.d (h.wall n)

theorem AgreeNodes.freeze (h : W.AgreeNodes d Z) (F A) (g : ∀ ⦃G⦄, d' G → d (F ∪ G)) :
    (W.freeze F A).AgreeNodes d' (Z.freeze F A) where
  wall {G} n := by
    simp only [Grid.freeze, Grid.reindex]
    rw [h.X (g n), h.d_eq (g n)]
  mark {G} n := by simp only [Grid.freeze, Grid.reindex, h.mark (g n)]
  res {G} n := by simp only [Grid.freeze, Grid.reindex, h.res (g n)]

theorem Compatible.agreeNodes {A x} (hx : W.Compatible d A x)
    (h : W.AgreeNodes d Z) : Z.Compatible d A x where
  mem n := by rw [← h.X n]; exact hx.mem n
  res n m r := by rw [← h.res n]; exact hx.res n m r

theorem IsLimit.agreeNodes {A X π} (hl : W.IsLimit d A X π)
    (h : W.AgreeNodes d Z) : Z.IsLimit d A X π where
  on n := by rw [← h.X n]; exact hl.on n
  res n m r := by rw [← h.res n]; exact hl.res n m r
  ext := hl.ext
  lift hx := hl.lift (hx.agreeNodes h.symm)
  lift_arr hf hr := hl.lift_arr
    (fun _ n => by rw [h.X n]; exact hf n)
    (fun _ _ n m r => by rw [h.res n]; exact hr n m r)

theorem AgreeNodes.limitCone (h : W.AgreeNodes d Z) (A) :
    W.limitCone d A = Z.limitCone d A := by
  unfold Grid.limitCone
  congr 1
  funext
  exact propext ⟨fun g => g.agreeNodes h, fun g => g.agreeNodes h.symm⟩

theorem AgreeNodes.starCone (h : W.AgreeNodes d Z) :
    W.starCone d = Z.starCone d := by
  funext F A
  unfold Grid.starCone
  split
  · next n => rw [h.X n, h.res n]
  · exact (h.mono (fun _ g => g.1)).limitCone A

theorem Cone.lift_congr (L : Cone C) (X) {f g : Face → C.Arr}
    (h : ∀ ⦃F⦄, d F → f F = g F) :
    L.lift d X f = L.lift d X g := by
  unfold lift
  congr 1
  funext
  exact propext (and_congr_right' (forall_congr' fun _ => forall_congr' fun n => by rw [h n]))

theorem AgreeNodes.complete (h : W.AgreeNodes d Z) :
    W.complete d = Z.complete d := by
  rw [Grid.complete, Grid.complete, h.starCone]
  congr 1
  · funext F
    split
    · exact h.wall ‹_›
    · congr 1
      funext p A
      exact Cone.lift_congr _ _ (fun _ g => by rw [h.d_eq g.1])
  · funext F
    split
    · exact h.mark ‹_›
    · funext H A t
      exact Cone.lift_congr _ _ (fun _ g => by rw [h.mark g.1])
  · funext F
    split
    · exact h.res ‹_›
    · rfl

theorem complete_eq_iff_agreeNodes :
    W.complete d = Z.complete d ↔ W.AgreeNodes d Z := by
  refine ⟨fun h => ?_, fun h => h.complete⟩
  exact ⟨fun n => by rw [← W.complete_wall n, h, Z.complete_wall n],
    fun n => by rw [← W.complete_mark n, h, Z.complete_mark n],
    fun n => by rw [← W.complete_res n, h, Z.complete_res n]⟩

theorem complete_idem (W : Grid T C) (d) :
    (W.complete d).complete d = W.complete d :=
  (W.agreeNodes_complete d).complete

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
