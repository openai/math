module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-! # Building charges and lengths from the fibers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR Filter Set
variable {C : Sheet} {X : C.Ob} {U V : C.Cut}

namespace Cut
variable (e : C.Ob → C.Cut → ℝ) (hz : ∀ X, e X ⊥ = 0)

/-- Extending from fibers by sums. -/
def fiberSum (U : C.Cut) : ℝ :=
  ∑ X ∈ U.support, e X (U ⊓ X.full)

@[simp] theorem fiberSum_bot : fiberSum e ⊥ = 0 := by simp [fiberSum]

include hz

theorem fiberSum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    fiberSum e U = ∑ X ∈ s, e X (U ⊓ X.full) := by
  unfold fiberSum
  exact Finset.sum_subset h (fun X _ hx => by rw [not_mem_support.mp hx, hz])

theorem fiberSum_single (h : U ≤ X.full) :
    fiberSum e U = e X U := by
  rw [fiberSum_subset e hz (support_singleton h), Finset.sum_singleton, inf_of_le_left h]

theorem fiberSum_val (U V : C.Cut)
    (h : ∀ X, let A := U ⊓ X.full; let B := V ⊓ X.full
              e X (A ⊓ B) + e X (A ⊔ B) = e X A + e X B) :
    fiberSum e (U ⊓ V) + fiberSum e (U ⊔ V) = fiberSum e U + fiberSum e V := by
  have expand {A : C.Cut} (ha : A ≤ U ⊔ V) := fiberSum_subset e hz (support_mono ha)
  rw [expand (inf_le_left.trans le_sup_left), expand le_rfl, expand le_sup_left,
    expand le_sup_right, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sup_inf_full_distrib, inf_inf_distrib_right]
  exact h X

theorem fiberSum_mono (h : U ≤ V)
    (he : ∀ X, e X (U ⊓ X.full) ≤ e X (V ⊓ X.full)) :
    fiberSum e U ≤ fiberSum e V := by
  rw [fiberSum_subset e hz (support_mono h), fiberSum]
  exact Finset.sum_le_sum (fun _ _ => he _)

end Cut

namespace Charge
open Cut

section
variable (e : C.Ob → C.Cut → ℝ)
  (hv : ∀ X U V, U ≤ X.full → V ≤ X.full →
    e X (U ⊓ V) + e X (U ⊔ V) = e X U + e X V)
  (hm : ∀ (f : C.Arr) U, U ≤ f.src.full →
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)

include hm in
theorem zero_of_map (X : C.Ob) : e X ⊥ = 0 := by
  simpa using hm X.id ⊥ bot_le

/-- Build a charge from evaluations on cuts on objects satisfying valuation
and rank-nullity. -/
def ofFiber : C.Charge where
  eval := fiberSum e
  zero := fiberSum_bot _
  val U V := fiberSum_val e (zero_of_map e hm) U V fun X =>
    hv X _ _ inf_le_right inf_le_right
  map f U h := by
    have hz := zero_of_map e hm
    rw [fiberSum_single e hz (f.map_le_full U),
      fiberSum_single e hz (inf_le_left.trans h), fiberSum_single e hz h, hm f U h]

variable {e hv hm}

theorem ofFiber_eval (hu : U ≤ X.full) : ofFiber e hv hm U = e X U :=
  fiberSum_single e (zero_of_map e hm) hu

@[simp] theorem ofFiber_obj (X : C.Ob) : (ofFiber e hv hm).obj X = e X X.full :=
  ofFiber_eval le_rfl

end

variable (q : C.Charge)

theorem finset_sup_fiber (s : Finset C.Ob) (A : C.Ob → C.Cut)
    (h : ∀ X, A X ≤ X.full) :
    q (s.sup A) = ∑ X ∈ s, q (A X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert X s hx ih =>
    have hd : Disjoint (A X) (s.sup A) := by
      refine Disjoint.mono_left (h X) (Disjoint.symm ?_)
      rw [disjoint_iff, finset_sup_inf_full_distrib]
      refine bot_unique (Finset.sup_le fun Y hy => ?_)
      exact (inf_full_ne (h Y) (ne_of_mem_of_not_mem hy hx)).le
    rw [Finset.sup_insert, q.sup hd, ih, Finset.sum_insert hx]

theorem eq_sum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    q U = ∑ X ∈ s, q (U ⊓ X.full) :=
  (congrArg q (sup_inf_full_of_subset h)).symm.trans
    (q.finset_sup_fiber _ _ fun _ => inf_le_right)

theorem eq_sum (U : C.Cut) : q U = ∑ X ∈ U.support, q (U ⊓ X.full) :=
  q.eq_sum_subset (Finset.Subset.refl _)

theorem ext_fiber {q r : C.Charge}
    (h : ∀ (X : C.Ob) U, U ≤ X.full → q U = r U) : q = r := by
  apply Charge.ext
  funext U
  rw [q.eq_sum, r.eq_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _ inf_le_right

theorem ext_obj [C.Reg] {q r : C.Charge}
    (h : ∀ X, q.obj X = r.obj X) : q = r := by
  apply ext_fiber
  intro X U hu
  rw [← q.obj_sub hu, ← r.obj_sub hu, h]

theorem mono_of_fiber
    (h : ∀ (X : C.Ob) U V, U ≤ V → V ≤ X.full → q U ≤ q V) : Monotone q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv), q.eq_sum V]
  exact Finset.sum_le_sum (fun _ _ => h _ _ _ (inf_le_inf_right _ huv) inf_le_right)

theorem strict_of_fiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → q U < q V) : StrictMono q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv.le), q.eq_sum V]
  have hl (X : C.Ob) : U ⊓ X.full ≤ V ⊓ X.full := inf_le_inf_right _ huv.le
  apply Finset.sum_lt_sum
  · intro X _
    rcases (hl X).eq_or_lt with e | e
    · exact (congrArg q e).le
    · exact (h X _ _ e inf_le_right).le
  · obtain ⟨X, hx⟩ := not_forall.mp (mt eq_of_inf_full_eq huv.ne)
    have lt := lt_of_le_of_ne (hl X) hx
    exact ⟨X, mem_support.mpr ((bot_le.trans_lt lt).ne'), h X _ _ lt inf_le_right⟩

theorem mono_of_nonneg [C.Ab] (h : ∀ X, 0 ≤ q.obj X) : Monotone q := by
  apply q.mono_of_fiber
  intro X U V huv hv
  rw [← sub_nonneg, ← q.obj_cell huv hv]
  exact h _

theorem strict_of_pos [C.Ab]
    (h : ∀ X, X.full ≠ ⊥ → 0 < q.obj X) : StrictMono q := by
  apply q.strict_of_fiber
  intro X U V huv hv
  have hu := huv.le.trans hv
  let p := X.proj U
  have hm : p.map V ≠ ⊥ := by
    rw [Ne, Arr.map_eq_bot_iff (by simpa [p] using hv)]
    simpa [p, Ob.ker_proj hu] using huv.not_ge
  have hq : q (p.map V) = q V - q U := by
    rw [show p = X.proj U from rfl, q.map_proj hu hv, gap, inf_of_le_right huv.le]
  rw [← sub_pos, ← hq, ← q.obj_sub (p.map_le_full V)]
  apply h
  intro hx
  apply hm
  have e := (p.tgt.incl (p.map V)).map_full (p.tgt.src_incl (p.map V))
  rw [hx, Arr.map_bot, Ob.im_incl (p.map_le_full V)] at e
  exact e.symm

/-- Turn a monotone charge into a length. -/
abbrev toLength (h : Monotone q) : C.Length := ⟨q, h⟩

end Charge

variable [C.Length]

theorem Ranked.ofFiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → len U < len V) : C.Ranked :=
  ⟨(Length.charge C).strict_of_fiber h⟩

theorem Ranked.ofPos [C.Ab]
    (h : ∀ X : C.Ob, X.full ≠ ⊥ → 0 < X.rk) : C.Ranked :=
  ⟨(Length.charge C).strict_of_pos h⟩

theorem Cut.len_eq_sum (U : C.Cut) :
    len U = ∑ X ∈ U.support, len (U ⊓ X.full) :=
  (Length.charge C).eq_sum U

open Topology
theorem Complete.ofFiber [C.Ranked]
    (h : ∀ X : C.Ob, IsComplete (Iic X.full)) : C.Complete := by
  constructor
  intro U
  rw [completeSpace_coe_iff_isComplete]
  intro f hf hfU
  have := hf.1
  have per (X : C.Ob) : ∃ V, Tendsto (· ⊓ X.full) f (𝓝 V) := by
    have unif : UniformContinuous (· ⊓ X.full) :=
      (show LipschitzWith 1 (· ⊓ X.full) from .of_dist_le_mul
        (fun A B => by simpa [Cut.dist_eq] using d1_inf_right_le A B X.full)).uniformContinuous
    obtain ⟨V, -, hV⟩ := h X _ (hf.map unif)
      (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem fun A _ =>
        show A ⊓ X.full ≤ X.full from inf_le_right)))
    exact ⟨V, hV⟩
  choose V hV using per
  have hlim (s : Finset C.Ob) :
      Tendsto (fun A => s.sup (fun X => A ⊓ X.full)) f (𝓝 (s.sup V)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using tendsto_const_nhds
    | insert X s _ ih =>
      simp only [Finset.sup_insert]
      exact (hV X).sup_nhds ih
  have hu : ∀ᶠ A in f, A ≤ U := le_principal_iff.mp hfU
  have ht : Tendsto id f (𝓝 (U.support.sup V)) :=
    (hlim U.support).congr' (hu.mono fun _ ha =>
      Cut.sup_inf_full_of_subset (Cut.support_mono ha))
  exact ⟨_, le_of_tendsto ht hu, tendsto_id'.mp ht⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
