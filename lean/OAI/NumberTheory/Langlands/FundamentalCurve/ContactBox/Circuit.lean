module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Proj
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.System.Stable
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# A circuit of tests

Each test is formed of entry and return projections, with a common
domain (intersection of ranges of return projections).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Finset

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

lemma End.fix_finset_inf {I : Type*} (e : End L) (s : Finset I) (f : I → L)
    (h : ∀ i ∈ s, e.Fix (f i)) : e.Fix (s.inf f) := by
  exact Finset.le_inf_iff.mpr fun i hi => (e.img_mono (inf_le hi)).trans (h i hi)

/-- One test. Key nondegeneracy property: return range disjoint
from entry kernel. -/
structure Pair (L : Type*) [Lattice L] [BoundedOrder L] where
  entry : Proj L
  ret : Proj L
  disj : Disjoint ret.A entry.K

namespace Pair

variable (p q : Pair L)

def op : End L := p.ret.op * p.entry.op

def Splits (x : L) := p.entry.Splits x ∧ p.ret.Splits x

structure Cross : Prop where
  ee : Commute p.entry.op q.entry.op
  er : Commute p.entry.op q.ret.op
  re : Commute p.ret.op q.entry.op
  rr : Commute p.ret.op q.ret.op

lemma fix : p.op.Fix p.ret.A := p.ret.img_le _

lemma splits_bot : p.Splits ⊥ := ⟨End.fix_bot _, End.fix_bot _⟩
lemma splits_top : p.Splits ⊤ := ⟨End.fix_top _, End.fix_top _⟩

variable {p q} {x y : L}

lemma Splits.fix (h : p.Splits x) : p.op.Fix x := h.2.mul h.1
protected lemma Splits.inf (h : p.Splits x) (k : p.Splits y) : p.Splits (x ⊓ y) :=
  ⟨h.1.inf k.1, h.2.inf k.2⟩
protected lemma Splits.sup (h : p.Splits x) (k : p.Splits y) : p.Splits (x ⊔ y) :=
  ⟨h.1.sup k.1, h.2.sup k.2⟩

lemma Cross.commute (h : p.Cross q) : Commute p.op q.op :=
  (h.rr.mul_right h.re).mul_left (h.er.mul_right h.ee)

lemma Cross.splits (h : p.Cross q) : p.Splits q.ret.A :=
  ⟨((q.ret.commute_iff _).mp h.er.symm).1, ((q.ret.commute_iff _).mp h.rr.symm).1⟩

lemma img_le (hx : p.entry.Splits x) (hy : p.ret.Splits y)
    (h : p.entry.A ⊓ x ≤ p.ret.K ⊔ y) : p.op.img x ≤ y := by
  apply le_trans _ hy
  rw [op, End.mul_img, p.entry.img_eq hx]
  apply (p.ret.op.img_mono h).trans
  rw [End.img_sup]
  exact sup_le ((p.ret.img_le_bot.mpr le_rfl).trans bot_le) le_rfl

end Pair

structure Circuit (L : Type*) [Lattice L] [BoundedOrder L] [Ranked L] (I : Type*) where
  pair : I → Pair L
  cross : ∀ {i j}, i ≠ j → (pair i).Cross (pair j)

namespace Circuit

variable {I : Type*} (C : Circuit L I)

def dom (s : Finset I) := s.inf fun i => (C.pair i).ret.A

lemma le_dom {s : Finset I} {x} : x ≤ C.dom s ↔ ∀ i ∈ s, x ≤ (C.pair i).ret.A :=
  Finset.le_inf_iff

@[simp] lemma dom_empty : C.dom ∅ = ⊤ := rfl

lemma dom_insert [DecidableEq I] (i : I) (s) :
    C.dom (insert i s) = (C.pair i).ret.A ⊓ C.dom s := Finset.inf_insert

lemma ret_dom (i) (s) : (C.pair i).ret.Splits (C.dom s) := by
  refine End.fix_finset_inf _ _ _ fun j _ => ?_
  rcases eq_or_ne i j with rfl|n
  · exact Proj.splits_A _
  · exact (C.cross n).splits.2

lemma splits_dom {i} {s : Finset I} (hi : i ∉ s) : (C.pair i).Splits (C.dom s) :=
  ⟨End.fix_finset_inf _ _ _ (fun _ hj => (C.cross (ne_of_mem_of_not_mem hj hi).symm).splits.1),
   C.ret_dom ..⟩

lemma fix_dom (i) (s) : (C.pair i).op.Fix (C.dom s) := by
  refine End.fix_finset_inf _ _ _ fun j _ => ?_
  rcases eq_or_ne i j with rfl|n
  · exact (C.pair i).fix
  · exact (C.cross n).splits.fix

lemma dom_inf_sup (s : Finset I) {x y} (hx : ∀ i ∈ s, (C.pair i).ret.Splits x)
    (hy : ∀ i ∈ s, (C.pair i).ret.Splits y) :
    C.dom s ⊓ (x ⊔ y) = (C.dom s ⊓ x) ⊔ (C.dom s ⊓ y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    specialize ih (fun j hj => hx j (mem_insert_of_mem hj)) (fun j hj => hy j (mem_insert_of_mem hj))
    rw [dom_insert, inf_assoc, ih, Proj.inf_sup_of_split,
      inf_assoc, inf_assoc]
    · exact (C.ret_dom i s).inf (hx i (mem_insert_self ..))
    · exact (C.ret_dom i s).inf (hy i (mem_insert_self ..))

variable [Fintype I]

def sys : System L I where
  op i := (C.pair i).op
  commute i j := by
    rcases eq_or_ne i j with rfl|n
    · exact Commute.refl _
    · exact (C.cross n).commute
  dom := C.dom univ
  fix_dom i := C.fix_dom ..

lemma dom_fixed (s) : C.sys.Fixed (C.dom s) := fun _ => C.fix_dom ..

lemma le_domain {x} : x ≤ C.sys.dom ↔ ∀ i, x ≤ (C.pair i).ret.A := by
  simpa [sys] using (C.le_dom (s := univ) (x := x))

lemma dom_le (s) : C.sys.dom ≤ C.dom s :=
  C.le_dom.mpr fun i _ => C.le_domain.mp le_rfl i

/-- If a cut is killed, projecting into entry exhibits its rank
in the packet intersection (restricted to the other domains). -/
lemma kernel_rank (x : C.sys.Stable) (i) (h : (C.sys.test i).img x ≤ ⊥)
    {s : Finset I} (hi : i ∉ s) :
    rk x ≤ rk (C.dom s ⊓ ((C.pair i).entry.A ⊓ (C.pair i).ret.K)) := by
  let p := C.pair i
  have e : x.val ⊓ p.entry.K = ⊥ :=
    (p.disj.mono_left (C.le_domain.mp x.le_dom i)).eq_bot
  have r := p.entry.op.gap_img x.val ⊥
  rw [Proj.pre_bot, gap, gap, inf_bot_eq, e, sub_left_inj] at r
  rw [← System.rk_val, ← r]
  exact rk_mono <| le_inf
    ((p.entry.op.img_mono (x.le_dom.trans (C.dom_le s))).trans (C.splits_dom hi).1)
    (le_inf (p.entry.img_le _) (p.ret.img_le_bot.mp h))

def Clean (x : L) := ∀ i, (C.pair i).Splits x

omit [Fintype I] in
lemma clean_bot : C.Clean ⊥ := fun i => (C.pair i).splits_bot
omit [Fintype I] in
lemma clean_top : C.Clean ⊤ := fun i => (C.pair i).splits_top

namespace Clean

variable {C} {x y : L}

lemma fixed (h : C.Clean x) : C.sys.Fixed x := fun i => (h i).fix

omit [Fintype I] in
protected lemma inf (h : C.Clean x) (k : C.Clean y) : C.Clean (x ⊓ y) :=
  fun i => (h i).inf (k i)

omit [Fintype I] in
protected lemma sup (h : C.Clean x) (k : C.Clean y) : C.Clean (x ⊔ y) :=
  fun i => (h i).sup (k i)

def cut (h : C.Clean x) : C.sys.Stable := C.sys.atCut x h.fixed

lemma bot_cut : C.clean_bot.cut = ⊥ := System.Stable.ext (inf_bot_eq _)
lemma top_cut : C.clean_top.cut = ⊤ := System.Stable.ext (inf_top_eq _)
lemma inf_cut (h : C.Clean x) (k : C.Clean y) : (h.inf k).cut = h.cut ⊓ k.cut := by
  ext
  simp only [cut, System.val_inf, System.val_atCut]
  rw [inf_inf_inf_comm _ x, inf_idem]

lemma sup_cut (h : C.Clean x) (k : C.Clean y) : (h.sup k).cut = h.cut ⊔ k.cut :=
  System.Stable.ext (C.dom_inf_sup _ (fun i _ => (h i).2) (fun i _ => (k i).2))

lemma cut_mono (h : C.Clean x) (k : C.Clean y) (le : x ≤ y) : h.cut ≤ k.cut :=
  System.val_le.mp (inf_le_inf_left _ le)

lemma slide (h : C.Clean x) (k : C.Clean y) (i)
    (le : (C.pair i).entry.A ⊓ x ≤ (C.pair i).ret.K ⊔ y) :
    (C.sys.test i).img h.cut ≤ k.cut :=
  System.val_le.mp <| le_inf (System.Stable.le_dom _)
    (((C.pair i).op.img_mono inf_le_right).trans (Pair.img_le (h i).1 (k i).2 le))

end Clean
end Circuit
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
