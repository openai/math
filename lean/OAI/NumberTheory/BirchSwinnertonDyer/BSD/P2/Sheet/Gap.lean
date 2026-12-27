module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Union
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-! Gap geometry on patches.

The size and gap are defined by lift: they can be computed in any stage.
Thus lattice operations are continuous; order-bounded sets live in some
stage. We only assert completeness on order-bounded intervals. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Sheet

open _root_.CategoryTheory CategoryTheory SharedCat

variable {I : Type*} [SemilatticeInf I] [IsDirectedOrder I] [Nonempty I]
variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {i : I} {S : Sheet I C}

def Patch.size : S.Patch → ℝ := S.liftPatch (fun _ => SharedCat.size)

variable (S) in
@[simp] lemma size_put (A : Subobject (S.obj i)) : (S.put A).size = size A :=
  S.liftPatch_put _ (fun _ _ _ _ => size_push_of_mono ..) _

variable (S) in
@[simp] lemma size_span (i : I) : (S.span i).size = len (S.obj i) := by
  rw [span, size_put, size_top]

namespace Patch

@[simp] lemma size_bot : size (⊥ : S.Patch) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← S.put_bot i, size_put, SharedCat.size_bot]

lemma size_strictMono : StrictMono (size (S := S)) := by
  intro a b
  obtain ⟨_,_,_,rfl,rfl⟩ := S.exists_put₂ a b
  rw [size_put,size_put,lt_iff_le_not_ge,put_le_put,put_le_put,← lt_iff_le_not_ge]
  exact fun h => SharedCat.size_strictMono h

lemma size_mono : Monotone (size (S := S)) := size_strictMono.monotone

lemma size_nonneg (a : S.Patch) : 0 ≤ a.size := size_bot.symm.le.trans (size_mono bot_le)

lemma eq_of_le_of_size_le {a b : S.Patch} (h : a ≤ b) (hs : b.size ≤ a.size) :
    a = b := h.eq_or_lt.resolve_right (fun h' => (size_strictMono h').not_ge hs)

@[simp] lemma size_eq_zero (a : S.Patch) : a.size = 0 ↔ a = ⊥ := by
  rw [← size_bot (S := S)]
  exact ⟨fun h => (eq_of_le_of_size_le bot_le h.le).symm, congrArg _⟩

lemma size_inf_add_size_sup (a b : S.Patch) :
    (a ⊓ b).size + (a ⊔ b).size = a.size + b.size := by
  obtain ⟨_,_,_,rfl,rfl⟩ := S.exists_put₂ a b
  rw [← put_inf, ← put_sup]
  simp only [size_put]
  exact SharedCat.size_inf_add_size_sup ..

instance : Dist S.Patch := ⟨fun a b => (a ⊔ b).size - (a ⊓ b).size⟩

end Patch

variable (S) in
@[simp] lemma dist_put (A B : Subobject (S.obj i)) :
    dist (S.put A) (S.put B) = dist A B := by
  rw [LengthLattice.dist_eq A B, ← S.size_put, ← S.size_put, S.put_sup, S.put_inf]
  rfl

namespace Patch

lemma dist_eq (a b : S.Patch) : dist a b = (a ⊔ b).size - (a ⊓ b).size := rfl

lemma dist_eq_size_sub {a b : S.Patch} (h : b ≤ a) : dist a b = a.size - b.size := by
  rw [dist_eq, sup_eq_left.mpr h, inf_eq_right.mpr h]

instance : MetricSpace S.Patch where
  dist_self a := by rw [dist_eq_size_sub le_rfl, sub_self]
  dist_comm a b := by rw [dist_eq,dist_eq,inf_comm,sup_comm]
  dist_triangle a b c := by
    obtain ⟨_,_,_,_,rfl,rfl,rfl⟩ := S.exists_put₃ a b c
    rw [dist_put,dist_put,dist_put]
    exact dist_triangle ..
  eq_of_dist_eq_zero {a b} := by
    obtain ⟨_,_,_,rfl,rfl⟩ := S.exists_put₂ a b
    rw [dist_put, put_inj]
    exact eq_of_dist_eq_zero

@[simp] lemma dist_bot (a : S.Patch) : dist a ⊥ = a.size := by
  rw [dist_eq_size_sub bot_le, size_bot, sub_zero]

lemma continuous_size : Continuous (size (S := S)) := by
  rw [show size (S := S) = (fun a => dist a ⊥) from funext fun a => (dist_bot a).symm]
  exact continuous_id.dist continuous_const

lemma dist_inf_right_le (a b c : S.Patch) :
    dist (a ⊓ c) (b ⊓ c) ≤ dist a b := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl⟩ := S.exists_put₃ a b c
  rw [← put_inf, ← put_inf, dist_put, dist_put]
  exact SharedCat.dist_inf_right_le ..

lemma dist_inf_left_le (a b c : S.Patch) :
    dist (c ⊓ a) (c ⊓ b) ≤ dist a b := by
  rw [inf_comm c, inf_comm c]
  exact dist_inf_right_le ..

lemma dist_sup_right_le (a b c : S.Patch) :
    dist (a ⊔ c) (b ⊔ c) ≤ dist a b := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl⟩ := S.exists_put₃ a b c
  rw [← put_sup, ← put_sup, dist_put, dist_put]
  exact SharedCat.dist_sup_right_le ..

lemma dist_sup_left_le (a b c : S.Patch) :
    dist (c ⊔ a) (c ⊔ b) ≤ dist a b := by
  rw [sup_comm c, sup_comm c]
  exact dist_sup_right_le ..

instance : TopologicalLattice S.Patch where
  continuous_inf :=
    (LipschitzWith.uncurry (Kα := 1) (Kβ := 1) (f := fun a b => a ⊓ b)
      (fun _ => .of_dist_le_mul (fun _ _ => by simp [dist_inf_right_le]))
      (fun _ => .of_dist_le_mul (fun _ _ => by simp [dist_inf_left_le]))).continuous
  continuous_sup :=
    (LipschitzWith.uncurry (Kα := 1) (Kβ := 1) (f := fun a b => a ⊔ b)
      (fun _ => .of_dist_le_mul (fun _ _ => by simp [dist_sup_right_le]))
      (fun _ => .of_dist_le_mul (fun _ _ => by simp [dist_sup_left_le]))).continuous

instance : OrderClosedTopology S.Patch where
  isClosed_le' := by
    simpa only [inf_eq_left] using isClosed_eq
      (continuous_inf : Continuous (fun p : S.Patch × S.Patch => p.1 ⊓ p.2)) continuous_fst

end Patch

variable (S)

lemma isometry_put (i : I) : Isometry (S.put (i := i)) := Isometry.of_dist_eq (S.dist_put)

lemma continuous_put (i : I) : Continuous (S.put (i := i)) := (S.isometry_put i).continuous

lemma size_unput (i : I) (a : S.Patch) : size (S.unput i a) = (a ⊓ S.span i).size := by
  rw [← size_put, put_unput]

lemma dist_unput_le (i : I) (a b : S.Patch) : dist (S.unput i a) (S.unput i b) ≤ dist a b := by
  rw [← dist_put, put_unput, put_unput]
  exact Patch.dist_inf_right_le ..

lemma continuous_unput (i : I) : Continuous (S.unput i) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun _ _ => by simpa using S.dist_unput_le i _ _)).continuous

omit [Length C] in
lemma range_put (i : I) : Set.range (S.put (i := i)) = Set.Iic (S.span i) := by
  ext a
  exact ⟨by rintro ⟨_,rfl⟩; exact S.put_le_span _, fun h => ⟨_,S.put_unput_of_le h⟩⟩

variable [Length.Complete C]

lemma isComplete_patches {T : Set S.Patch} (hb : BddAbove T) (hc : IsClosed T) :
    IsComplete T := by
  obtain ⟨a,ha⟩ := hb
  obtain ⟨i,hi⟩ := S.exists_le_span a
  have hi' : T ⊆ Set.range (S.put (i := i)) := by
    rw [range_put]
    exact fun _ hx => (ha hx).trans hi
  intro f hf hT
  obtain ⟨x,-,hx⟩ := (S.isometry_put i).isUniformInducing.isComplete_range f hf
    (hT.trans (Filter.principal_mono.mpr hi'))
  have := hf.1
  exact ⟨x,hc.mem_of_tendsto (Filter.tendsto_id'.mpr hx) (Filter.le_principal_iff.mp hT),hx⟩

instance (a : S.Patch) : CompleteSpace (Set.Iic a) :=
  (S.isComplete_patches bddAbove_Iic isClosed_Iic).completeSpace_coe

namespace Patch

lemma exists_isLUB {T : Set S.Patch} (hb : BddAbove T) : ∃ a, IsLUB T a := by
  obtain ⟨a,ha⟩ := hb
  obtain ⟨i,hi⟩ := S.exists_le_span a
  refine ⟨S.put (⨆ x : T, S.unput i x), fun x hx => ?_, fun y hy => ?_⟩
  · exact (S.put_unput_of_le ((ha hx).trans hi)).ge.trans
      (S.put_mono (le_iSup (fun y : T => S.unput i y) (⟨x,hx⟩ : T)))

  · exact S.put_le_iff.mpr (iSup_le fun x => S.unput_mono i (hy x.2))

open Classical in
instance : SupSet S.Patch :=
  ⟨fun T => if h : BddAbove T then (exists_isLUB S h).choose else ⊥⟩

instance : InfSet S.Patch := ⟨fun T => sSup (lowerBounds T)⟩

lemma isLUB {T : Set S.Patch} (hb : BddAbove T) : IsLUB T (sSup T) := by
  classical
  change IsLUB T (if h : BddAbove T then (exists_isLUB S h).choose else ⊥)
  rw [_root_.dite_eq_left hb]
  exact (exists_isLUB S hb).choose_spec

instance : ConditionallyCompleteLattice S.Patch where
  isLUB_csSup _ _ := isLUB S
  isGLB_csInf _ h _ := isLUB_lowerBounds.mp (isLUB S ⟨_, fun _ hx => hx h.choose_spec⟩)

end Patch

lemma put_iSup {α : Sort*} (A : α → Subobject (S.obj i)) :
    S.put (⨆ x, A x) = ⨆ x, S.put (A x) := by
  apply IsLUB.unique _ (Patch.isLUB S ⟨S.span i, by rintro _ ⟨x,rfl⟩; exact S.put_le_span _⟩)
  exact ⟨by rintro _ ⟨x,rfl⟩; exact S.put_mono (le_iSup _ _),
    fun _ h => S.put_le_iff.mpr (iSup_le fun x => S.put_le_iff.mp (h ⟨x,rfl⟩))⟩

lemma unput_iInf {α : Sort*} [Nonempty α] (i : I) (a : α → S.Patch) :
    S.unput i (⨅ x, a x) = ⨅ x, S.unput i (a x) := by
  exact le_antisymm
    (le_iInf fun x => S.unput_mono i (ciInf_le (OrderBot.bddBelow _) x))
    (S.put_le_iff.mp (le_ciInf fun x => S.put_le_iff.mpr (iInf_le _ _)))

lemma put_iInf {α : Sort*} [Nonempty α] (A : α → Subobject (S.obj i)) :
    S.put (⨅ x, A x) = ⨅ x, S.put (A x) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  have h : (⨅ x, S.put (A x)) ≤ S.span i :=
    (ciInf_le (OrderBot.bddBelow _) x).trans (S.put_le_span _)
  rw [← S.put_unput_of_le h, unput_iInf]
  simp

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
