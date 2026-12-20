module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Support
import OAI.NumberTheory.BSD.RADCOM.C05.Post.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Group

/-!
# One-lane matrices

For each of our lanes, provide PP matrices from its "midst" both into
a plain lane (inclusion of coefficient and action of a set of walls)
and to the lane itself (restriction to the face).

Even though different lanes use different pairings of sites,
we can analyze each of these matrices at the center as a product
according to that pairing. Namely we show compatibility with
the weave on pairs from world multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical


namespace Layout

open Finset

variable {T : Tower} {C : Sheet} {W : World T C} {R : ℕ}


/-- No changes. -/
abbrev noneHere : Pos R → Bool := fun _ => false

variable (L : Layout R) [C.Tensor] (W)
  (σ : Equiv.Perm (Fin R))

abbrev weave (w : ℝ) (m p : Pos R → Bool) : C.Weave (Pos R) :=
  Cell.weave W (L.cells σ w m p)

/-- Left matrix and evaluation invariant. -/
def Inward (m : Pos R → Bool) (A B : C.Ob) (c : C.Arr) : Prop :=
  ∃ u, Mat W L.axes (L.lane σ m noneHere A).single (plain B).single u ∧
    ∀ w, ∃ f, (L.weave W σ w m noneHere).Hom (L.weave W σ w noneHere noneHere) f ∧
      (∀ i, f {i} = (L.matched σ i).includeArr W w (m i)) ∧
      (L.plot W).sample w u = c * f univ


theorem weave_singleton (w m p i) :
    (L.weave W σ w m p).obj {i} = Cell.obj W (L.cells σ w m p i) := by
  rw [weave, Cell.weave_obj, sum_singleton]

theorem weave_start (w) :
    (L.weave W σ w noneHere noneHere).obj univ = (L.test W w).Z := by
  change Cell.obj W (∑ i, (L.matched σ i).base w) = _
  rw [total_base]
  rfl

variable {L W σ} [C.Length] [C.Linear KB] [W.Good]
    {A B : C.Ob} {c : C.Arr}

theorem Ready.start (h : L.Ready W) (hc : c :ₒ A ⟶ B) :
    L.Inward W σ noneHere A B c := by
  rw [Inward, lane_plain]
  refine ⟨_, Mat.coeff (show W.At L.axes ∅ 0 from .zero h.has) hc, fun w => ?_⟩
  refine ⟨_, (h.cells σ w noneHere noneHere).good.hom_id, fun i => ?_, ?_⟩
  · rw [weave_singleton]; rfl
  · rw [weave_start, host, Plot.sample, union_empty, zero_add]; rfl

/-- Select one more wall. -/
structure Select (m n : Pos R → Bool) (i : Pos R) : Prop where
  old : m i = false
  new : n i = true
  off (j) : j ≠ i → m j = n j

namespace Select

variable {m n : Pos R → Bool} {i : Pos R}

theorem offset (s : Select m n i) :
    L.offset σ n + (L.matched σ i).wall.wt = L.offset σ m := by
  unfold Layout.offset
  rw [← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun j => (L.matched σ j).offset (m j)) (mem_univ i),
    add_assoc, s.new, AxisPair.offset, neg_add_cancel, s.old, AxisPair.offset]
  congr 1
  exact sum_congr rfl fun j hj => by rw [s.off j (mem_erase.mp hj).1]

theorem advance (s : Select m n i) (w) :
    L.cells σ w m noneHere i =
      Cell.advance (L.cells σ w n noneHere i) (L.matched σ i).wall := by
  refine Cell.ext rfl rfl ?_
  simp [Layout.cells, AxisPair.cell, s.old, s.new, Cell.advance, AxisPair.width]

theorem away (s : Select m n i) (w j) (hj : j ≠ i) :
    L.cells σ w m noneHere j = L.cells σ w n noneHere j := by
  rw [Layout.cells, Layout.cells, s.off j hj]

end Select


variable [T.BasicLaws] [C.Compatible KB] [C.Biexact]

theorem Ready.select (h : L.Ready W) (hc : c :ₒ A ⟶ B)
    {m n i} (s : Select m n i) (hm : L.Inward W σ m A B c) :
    L.Inward W σ n A B c := by
  obtain ⟨u, mu, val⟩ := hm
  have pt : W.At L.axes (L.face σ noneHere) (L.offset σ n) :=
    (h.lane σ n noneHere A).point
  have shift := Mat.lane_wall A pt (h.step σ i)
  rw [s.offset] at shift
  refine ⟨_, mu.comp shift, fun w => ?_⟩
  obtain ⟨f, hf, loc, hu⟩ := val w
  let g := Cell.wallFamily W (L.cells σ w n noneHere) i (L.matched σ i).wall
  have hg : (L.weave W σ w n noneHere).Hom (L.weave W σ w m noneHere) g :=
    Cell.wall_hom (h.cells ..) (h.cells ..) i
      (h.matched σ i).step (s.advance w) (s.away w)
  refine ⟨_, hf.comp hg, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst j
      have hi : f {i} = ((L.weave W σ w m noneHere).obj {i}).id := by
        rw [loc, weave_singleton, Layout.cells, s.old]
        rfl
      rw [hi, Arr.id_comp (hg.tgt _)]
      unfold g
      rw [Cell.wallFamily, ite_eq_left (mem_singleton_self _), sum_singleton, Layout.cells, s.new]
      rfl
    · have gj : g {j} = ((L.weave W σ w m noneHere).obj {j}).id := by
        dsimp only [g]
        rw [Cell.wallFamily, ite_eq_right (by simp [Ne.symm hj]), sum_singleton,
          weave_singleton, s.away w j hj]
      rw [gj, Arr.comp_id (hf.src _), loc, s.off j hj]
  · have := hf.typed univ
    have := hg.typed univ
    rw [← Arr.comp_id hc.src, Arr.comp_mul_comp (by wt) (by wt), ← hu]
    dsimp only [g]
    rw [Plot.sample, Cell.wallFamily, ite_eq_left (mem_univ _), total_cells, union_empty]
    rfl


theorem Ready.inward (h : L.Ready W) (hc : c :ₒ A ⟶ B) (m) :
    L.Inward W σ m A B c := by
  suffices ∀ s : Finset (Pos R), L.Inward W σ (fun i => decide (i ∈ s)) A B c by
    simpa using this (univ.filter fun i => m i)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, decide_false]
    exact h.start hc
  | @insert i s hi ih =>
    exact h.select hc (i := i) ⟨by simp [hi], by simp, fun j hj => by simp [hj]⟩ ih

theorem Ready.outward (h : L.Ready W) (σ m p) (A : C.Ob) :
    ∃ v, Mat W L.axes (L.lane σ m noneHere A).single (L.lane σ m p A).single v ∧
      ∀ w, ∃ f, (L.weave W σ w m noneHere).Hom (L.weave W σ w m p) f ∧
        (∀ i, f {i} = ((L.matched σ i).slice W w (m i) (p i)).p) ∧
        (L.plot W).sample w v = A.id * f univ := by
  have pt : W.At L.axes (L.face σ noneHere) (L.offset σ m) :=
    (h.lane σ m noneHere A).point
  have pf : W.IsFace L.axes (L.face σ p) :=
    (h.lane σ m p A).point.face
  have rf : (L.face σ p).Refines (L.face σ noneHere) := by
    rw [face_empty]
    exact .of_subset (empty_subset _)
  refine ⟨_, Mat.lane_res A pt pf rf, fun w => ?_⟩
  have up (i) : Cell.Up (L.cells σ w m noneHere i) (L.cells σ w m p i) :=
    ⟨rfl, empty_subset _, rfl⟩
  refine ⟨_, Cell.res_hom (h.cells ..) (h.cells ..) up, fun i => ?_, ?_⟩
  · rw [sum_singleton, sum_singleton]; rfl
  · rw [Plot.sample, union_empty, union_empty, total_cells, total_cells]
    rfl

end Layout
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
