module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Control
public import OAI.NumberTheory.Langlands.BlochKato.Price.Hom

/-!
# Pencil evaluation in terms of ink (basis coefficients), deals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {O k I : Type} [CommRing O] [CommRing k] [Algebra O k] {s : Set I}

/-- Substituting coupons for variables. -/
def plug {V : Type} [AddCommGroup V] [Module k V] (z : ℕ → V) : Coeff k →ₗ[k] V :=
  Finsupp.linearCombination k z

namespace Pencil

def vars (P : Pencil k I) : Finset ℕ :=
  P.support.biUnion (fun m => (P m).support)

lemma subset_vars (P : Pencil k I) (m) : (P m).support ⊆ P.vars := by
  by_cases h : m ∈ P.support
  · exact fun _ hi => Finset.mem_biUnion.mpr ⟨m,h,hi⟩
  · simp [Finsupp.notMem_support_iff.mp h]

end Pencil

namespace Pre

variable (C : Pre O k s) (P : Pencil k I)

lemma eval_eq (z) :
    C.eval P z = ∑ m ∈ P.support, C.label m (plug z (P m)) := rfl

lemma column_eq (x j) :
    C.column P x j = ∑ m ∈ P.support, P m j • C.label m x := rfl

def evalAt (z : ℕ → C.V) : Pencil k I →ₗ[k] C.V :=
  Finsupp.lsum k (fun m => C.label m ∘ₗ plug z)

@[simp] lemma evalAt_apply (z) : C.evalAt z P = C.eval P z := rfl

@[simp] lemma eval_single (m v z) :
    C.eval (Finsupp.single m v) z = C.label m (plug z v) :=
  Finsupp.lsum_single k (fun m => C.label m ∘ₗ plug z) m v

/-- A pencil as a vector of ordinary coupons indexed by variables. -/
def ink : Pencil k I →ₗ[k] (ℕ → C.V) :=
  LinearMap.pi (fun j => Finsupp.lsum k (fun m => (Finsupp.lapply j).smulRight (C.mark m)))

lemma ink_eq (j) : C.ink P j = ∑ m ∈ P.support, P m j • C.mark m := rfl

@[simp] lemma ink_single (m v j) :
    C.ink (Finsupp.single m v) j = v j • C.mark m :=
  Finsupp.lsum_single k (fun m => (Finsupp.lapply j).smulRight (C.mark m)) m v

lemma ink_zero {j} (h : j ∉ P.vars) : C.ink P j = 0 := by
  have e (m) : P m j = 0 :=
    Finsupp.notMem_support_iff.mp (fun hj => h (P.subset_vars m hj))
  simp [ink_eq,e]

lemma column_ink (x j) : C.column P x j = C.t (C.ink P j) x := by
  simp [column_eq,label,ink_eq]

lemma eval_column {q} (hq : P.vars ⊆ q) (z) :
    C.eval P z = ∑ j ∈ q, C.column P (z j) j := by
  simp only [eval,column_eq]
  rw [Finsupp.sum, Finset.sum_comm (s := q)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [(P m).sum_of_support_subset ((P.subset_vars m).trans hq) _ (by simp)]
  simp

lemma eval_ink {q} (hq : P.vars ⊆ q) (z) :
    C.eval P z = ∑ j ∈ q, C.t (C.ink P j) (z j) := by
  simp only [C.eval_column P hq,column_ink]

def run : (ℕ → C.V) →ₗ[k] C.V :=
  ∑ j ∈ P.vars, C.t (C.ink P j) ∘ₗ LinearMap.proj j

@[simp] lemma run_apply (z) : C.run P z = C.eval P z := by
  simp [run,C.eval_ink P (Finset.Subset.refl _)]

lemma eval_congr {z w} (h : ∀ j ∈ P.vars, z j = w j) : C.eval P z = C.eval P w := by
  simp only [C.eval_ink P (Finset.Subset.refl _)]
  exact Finset.sum_congr rfl fun j hj => by rw [h j hj]

@[simp] lemma eval_zero (z) : C.eval 0 z = 0 := map_zero (C.evalAt z)
@[simp] lemma eval_zero_env : C.eval P 0 = 0 := by simpa using map_zero (C.run P)

lemma lives_eval {p} (h : P.On p) {z} (hz : ∀ j ∈ P.vars, C.Lives p (z j)) :
    C.Lives p (C.eval P z) := by
  rw [C.eval_column P (Finset.Subset.refl _)]
  simp only [column_eq]
  exact Lives.sum fun j hj => Lives.sum fun m hm => ((hz j hj).label (h m hm)).smul _

lemma column_finite (x) : (Set.range (C.column P x)).Finite := by
  refine ((P.vars.image (C.column P x)).finite_toSet.insert 0).subset ?_
  rintro _ ⟨j,rfl⟩
  by_cases h : j ∈ P.vars
  · exact .inr (Finset.mem_image_of_mem _ h)
  · exact .inl (by simp [column_ink,C.ink_zero P h])

lemma note_column (x) :
    C.note (C.column P x) = C.note (C.ink P) * C.note (fun _ => x) := by
  rw [show C.column P x = _ from funext (C.column_ink P x), note_t]

lemma deal_iff {P x Q y} :
    C.Deal P x Q y ↔ C.note (C.column Q y) ≤ C.note (C.column P x) :=
  (note_le_iff_of_finite (C.column_finite P x)).symm

lemma bill_eval_mul {q} (hq : P.vars ⊆ q) (z) (x) :
    C.bill (C.eval P z) * C.bill x =
      C.bill (∑ j ∈ q, C.t (C.column P x j) (z j)) := by
  have h : C.note (fun j => C.t (C.column P (z j) j) x) =
      C.note (fun j => C.t (C.column P x j) (z j)) := by
    simp only [column_ink,note_t]
    exact mul_right_comm _ _ _
  rw [← bill_t,C.eval_column P hq,map_sum,LinearMap.sum_apply]
  exact bill_lin h (fun f g e => by simp only [map_sum,e])

variable {C P} {Q : Pencil k I} {x y : C.V}

lemma Deal.eval (h : C.Deal P x Q y) (z) :
    C.bill (C.eval Q z) * C.bill y ≤ C.bill (C.eval P z) * C.bill x := by
  rw [C.bill_eval_mul Q (q := Q.vars ∪ P.vars) Finset.subset_union_left,
    C.bill_eval_mul P (q := Q.vars ∪ P.vars) Finset.subset_union_right]
  have e : C.note (fun j => C.t (C.column Q y j) (z j)) ≤
      C.note (fun j => C.t (C.column P x j) (z j)) := by
    rw [note_t,note_t]
    exact Doc.mul_mono (C.deal_iff.mp h) le_rfl
  exact bill_lin_le e (fun f g e => by simp only [map_sum,e])

lemma Deal.mul (h : C.Deal P x Q y) (z) :
    C.Deal P (C.t x z) Q (C.t y z) := by
  rw [C.deal_iff,note_column,note_column] at *
  rw [note_t,note_t,← mul_assoc,← mul_assoc]
  exact Doc.mul_mono h le_rfl

variable {t : Set I} {D : Pre O k t}

namespace Hom

variable (f : C.Hom D)

lemma note_map_ink (h : P.On s) :
    D.note (fun j => f.map (C.ink P j)) = D.note (D.ink P) := by
  apply note_lin (f.note_map_mark (Subtype.val : P.support → _) (fun i => h _ i.property))
  intro _ _ _ g l e j
  simp only [ink_eq,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i hi => congrArg (_ • ·) (e ⟨i,hi⟩)

lemma note_map_column (h : P.On s) (x) :
    D.note (fun j => f.map (C.column P x j)) =
      D.note (D.column P (f.map x)) := by
  rw [note_column]
  simp only [column_ink,f.t,note_t,f.note_map_ink h]

lemma bill_map_eval (h : P.On s) (z) :
    D.bill (f.map (C.eval P z)) = D.bill (D.eval P (fun j => f.map (z j))) := by
  have e : D.note (fun j => f.map (C.t (C.ink P j) (z j))) =
      D.note (fun j => D.t (D.ink P j) (f.map (z j))) := by
    simp only [f.t,note_t,f.note_map_ink h]
  apply bill_lin e
  intro _ _ _ g l hl
  simp only [eval_ink _ P (Finset.Subset.refl _), map_sum, hl]

end Hom

lemma Hom.deal (f : C.Hom D) (hP : P.On s) (hQ : Q.On s) (h : C.Deal P x Q y) :
    D.Deal P (f.map x) Q (f.map y) := by
  rw [D.deal_iff,← f.note_map_column hP,← f.note_map_column hQ]
  exact f.note_le (C.deal_iff.mp h)

variable (C)

lemma note_entry {α : Type} (q : Finset (Mark I)) (h : ∀ i ∈ q, i.On s)
    {m : Mark I} (hm : m.On s) (z : α → Mark I → C.V)
    (hz : m ∉ q → ∀ j, z j m = 0) :
    C.note (fun j => z j m) ≤ C.note (fun j => ∑ i ∈ q, C.label i (z j i)) := by
  apply note_lin_le (C.note_pick (fun p : α × q => p.2.1) (fun p => h _ p.2.2) m hm
    (fun p => z p.1 p.2.1))
  intro _ _ _ f g e j
  rw [map_sum]
  calc
    _ = ∑ i ∈ q, f (if i = m then z j i else 0) := by
      rw [← map_sum]
      simp
      split
      · rfl
      · rw [hz ‹_›]
    _ = _ := Finset.sum_congr rfl fun i hi => e (j, ⟨i,hi⟩)

lemma bill_eval_entry (h : P.On s) {m : Mark I} (hm : m.On s) (z) :
    C.bill (plug z (P m)) ≤ C.bill (C.eval P z) :=
  C.note_entry _ h hm (fun _ i => plug z (P i)) (fun e _ => by
    rw [Finsupp.notMem_support_iff.mp e, map_zero])

lemma note_column_entry (h : P.On s) {m : Mark I} (hm : m.On s) (x) :
    C.note (fun j => P m j • x) ≤ C.note (C.column P x) := by
  have t := C.note_entry _ h hm (fun j i => P i j • x) (fun e _ => by
    simp [Finsupp.notMem_support_iff.mp e])
  rw [show C.column P x = _ from funext (C.column_eq P x)]
  simpa using t

end Pre

end OAI.NumberTheory.Langlands.BlochKato.Price
