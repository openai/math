import OAI.Geometry.Skein.Projection.Braid
import OAI.Geometry.Skein.WeightedTangle.Crossing.Model

/-!
Translating the model strands puts a single crossing in standard position and identifies its
crossing list.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

variable {I : Type}

open Projection.Braid

def FramedPoint.Standard (b : FramedPoint) : Prop := b.frame = standardFrame

/-- Blackboard with distinct projections. -/
structure EndpointConfig.InStandardPosition (r : EndpointConfig I) : Prop where
  standard (i) : (r.points i).Standard
  sep : Injective fun i => (r.points i).y 0

lemma endpoints_ready (t : Bool) : (endpoints standardFraming t).InStandardPosition where
  standard _ := rfl
  sep := by
    intro i j e
    dsimp only at e
    rw [endpoints_y, endpoints_y] at e
    cases i <;> cases j <;> try rfl
    all_goals cases t <;> norm_num [footprint, pair_fst] at e

def Strand.proj (s : Strand) (x : ℝ) : ℝ × ℝ :=
  pair.symm (s.framedPoint x).y

def Braid.Standard (a : Braid I) : Prop := ∀ i x, ((a.strands i).framedPoint x).Standard

abbrev Braid.plot (a : Braid I) := fun i => (a.strands i).proj

lemma row_standard {r : EndpointConfig I} (h : r.InStandardPosition) :
    r.constantBraid.Standard := fun i _ => h.standard i

lemma crossing_standard (e : Offset) (he : e.val ≠ 0) :
    (crossing standardFraming e he).Standard := fun _ _ => rfl

namespace Braid

lemma plot_inj (a : Braid I) (x) : Injective (strandAt a.plot x) :=
  fun _ _ e => a.sep x (Subtype.ext (pair.symm.injective e))

lemma plot_diff (a : Braid I) (i x) :
    DifferentiableAt ℝ (a.plot i) x :=
  ((pair.symm.contDiff.comp (a.strands i).smooth_position).differentiable
    (by simp)).differentiableAt

lemma crossingList_free (a : Braid I)
    (h : ∀ x, Injective fun i => ((a.strands i).framedPoint x).y 0) :
    Projection.Braid.Diagram a.plot [] where
  differentiable i x _ := a.plot_diff i x
  injective x _ := a.plot_inj x
  sorted := .nil
  crossings := by simp
  complete x _ _ _ t := (t.ne (h x t.eq)).elim

end Braid

lemma row_free {r : EndpointConfig I} (h : r.InStandardPosition) :
    Projection.Braid.Diagram r.constantBraid.plot [] :=
  r.constantBraid.crossingList_free (fun _ => h.sep)

lemma displacementProfile_deriv : HasDerivAt displacementProfile 1 0 := by
  refine (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq ?_
  exact (continuous_abs.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1/4 by norm_num))).mono fun _ h => displacementProfile_id h.le

/-- A centered crossing model. -/
def translatedPosition (c e : ℝ) (i : Bool) (x : ℝ) : ℝ × ℝ :=
  (c, 0) + pair.symm (pos e i x)

lemma translatedPosition_fst (c e i x) :
    (translatedPosition c e i x).1 = c + cond i (displacementProfile x/4)
      (-(displacementProfile x/4)) := by
  cases i <;> rfl

lemma translatedPosition_y (c e i) : (translatedPosition c e i 0).1 = c := by
  cases i <;> simp [translatedPosition_fst, displacementProfile_zero]

lemma translatedPosition_close (c e i x) :
    |(translatedPosition c e i x).1 - c| ≤ 1/8 := by
  rw [translatedPosition_fst, add_sub_cancel_left]
  cases i <;> simp only [Bool.cond_false, Bool.cond_true, abs_neg, abs_div] <;>
    rw [abs_of_pos (show (0 : ℝ) < 4 by norm_num)] <;> linarith [displacementProfile_abs x]

lemma translatedPosition_zero {c e x}
    (h : (translatedPosition c e true x).1 = (translatedPosition c e false x).1) : x = 0 := by
  simp only [translatedPosition_fst, Bool.cond_false, Bool.cond_true] at h
  exact displacementProfile_eq_zero.mp (by linarith)

def isPositive (e : ℝ) : Bool := decide (0 < e)

lemma Braid.crossingList_cross (a : Braid I) (c e : ℝ) (f t : I) (n : t ≠ f)
    (hf : a.plot f = translatedPosition c e false) (ht : a.plot t = translatedPosition c e true)
    (away : ∀ x i j, Tie a.plot x i j → i = f ∨ i = t)
    (k : ℕ) (size : {i | (a.plot i 0).1 < c}.ncard = k) :
    Projection.Braid.Diagram a.plot [⟨0, k, isPositive e⟩] := by

  have u {x i j} (h : Tie a.plot x i j) :
      i = t ∧ j = f ∨ i = f ∧ j = t := by
    rcases away _ _ _ h with rfl|rfl <;>
      rcases away x j i ⟨h.ne.symm,h.eq.symm⟩ with rfl|rfl
    · exact (h.ne rfl).elim
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact (h.ne rfl).elim
  refine ⟨fun i x _ => a.plot_diff i x, fun x _ => a.plot_inj x, by simp, ?_, ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨⟨by norm_num, by norm_num⟩, t, f, ⟨n, ?_⟩, u, ?_, ?_, ?_⟩
    · rw [ht, hf, translatedPosition_y, translatedPosition_y]
    · dsimp only [slopeY]
      norm_num [hf, ht, translatedPosition_fst, displacementProfile_deriv.deriv]
    · rwa [ht, translatedPosition_y]
    · simp [ht,hf,translatedPosition,pos,bump_one (by norm_num : |(0:ℝ)| ≤ 1/8),isPositive]
  intro x _ i j h
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  symm
  rcases u h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply translatedPosition_zero (c := c) (e := e)
    rw [← ht, ← hf, h.eq]
  · apply translatedPosition_zero (c := c) (e := e)
    rw [← ht, ← hf, h.eq]

lemma crossingList_coloredCrossing (m : Framing) (e : Offset) (he : e.val ≠ 0) :
    Projection.Braid.Diagram (crossing m e he).plot [⟨0, 0, isPositive e.val⟩] := by
  have h (i) : (crossing m e he).plot i = translatedPosition 0 e.val i := by
    funext x
    exact (zero_add _).symm
  refine (crossing m e he).crossingList_cross _ _ _ _ (by decide) (h _) (h _) ?_ _ ?_
  · rintro _ (_|_) _ _ <;> simp
  simp [h, translatedPosition_y]

variable {s : WeightedTangle.Boundary Manifold.Collars.planeCylinder}

def HasCrossing (I : Type) (k : ℕ) (e : Option Bool) (x : DecoratedTangle s) : Prop :=
  ∃ a : Braid I, Crossing.Realizes x a ∧ a.Standard ∧
    Projection.Braid.Diagram a.plot ((e.map fun b => ⟨0, k, b⟩).toList)

structure CrossingTriple (I : Type) (k : ℕ) (a b i : DecoratedTangle s) : Prop where
  neg : HasCrossing I k (some false) a
  pos : HasCrossing I k (some true) b
  nil : HasCrossing I k none i

lemma HasCrossing.straight [Finite I] {r : EndpointConfig I} (h : r.InStandardPosition) (k : ℕ) :
    HasCrossing I k none r.through :=
  ⟨_, .through r, row_standard h, row_free h⟩

lemma HasCrossing.coloredCrossing (e : Offset) (he) :
    HasCrossing Bool 0 (some (isPositive e.val)) (underlyingCrossing standardFraming e he) :=
  ⟨_, .underlyingCrossing _ _ _, crossing_standard e he,
      crossingList_coloredCrossing standardFraming e he⟩

lemma crossingTriple_standardFraming (e d : Offset) (n : e.val < 0) (p : 0 < d.val) :
    CrossingTriple Bool 0 (underlyingCrossing standardFraming e n.ne)
      (underlyingCrossing standardFraming d p.ne') straight where
  neg := by
    rw [← show isPositive e.val = false from decide_eq_false n.not_gt]
    exact .coloredCrossing _ _
  pos := by
    rw [← show isPositive d.val = true from decide_eq_true p]
    exact .coloredCrossing _ _
  nil := ⟨_, realizes_straight, row_standard (endpoints_ready _), row_free (endpoints_ready _)⟩

end

end OAI.Geometry.Skein.WeightedTangle.Crossing
