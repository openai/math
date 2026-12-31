module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceRR.Fill
import Mathlib.Tactic.Ring

/-!
# Induction over a route

Remove first job to reduce a fully paid computation to two computations
along a shorter route with one spectator. For the filling reduction,
strengthen the induction to allow arbitrary extra unary tags before the
route. The case of empty route then reduces to computations with tags only.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter
open scoped Topology

namespace InvoiceRR

variable {P S : Type} [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]

namespace Tagged

variable {a : Roads S} (t : Bed P S ℝ) {l m : Route P S}

lemma tags (ht : Tagged .nil m) (hm : m.Legal a) :
    ∃ p : ℕ → P, (∀ i ∈ m.pay, 0 ≤ p i) ∧ m.cuts = marks m.pay p ∧
      m.fee t = ∏ i ∈ m.pay, t.pole (p i) := by
  induction ht with
  | refl => exact ⟨0, by simp⟩
  | @tag m _ i p ih =>
    obtain ⟨q,hq,hc,hf⟩ := ih hm.2.2
    have hi : i ∉ m.pay := fun e => hm.2.1 (m.pay_sub_used e)
    let r j := if j = i then p else q j
    have hr : r i = p := ite_eq_left rfl
    have eq (j) (hj : j ∈ m.pay) : r j = q j := ite_eq_right (ne_of_mem_of_not_mem hj hi)
    refine ⟨r, fun j hj => ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [hr]
        exact hm.1
      · rw [eq j hj]
        exact hq _ hj
    · simp [hc,hr,marks_congr eq]
    · simp only [Route.fee,Job.fee,Route.pay,Job.payer_tag]
      rw [hf, Finset.prod_insert hi, hr, Finset.prod_congr rfl
        (fun j hj => congrArg t.pole (eq j hj))]

/-- The first original job can be moved to the front even after prepending tags. -/
lemma reorder {c : Job P S} (ht : Tagged (l.cons c) m) (hm : m.Legal a) :
    ∃ n, Tagged l n ∧ (n.cons c).Legal a ∧ m.pay = (n.cons c).pay ∧
      m.used = (n.cons c).used ∧ m.cuts = (n.cons c).cuts ∧ m.fee t = (n.cons c).fee t := by
  induction ht with
  | refl => exact ⟨_, .refl, hm, rfl,rfl,rfl,rfl⟩
  | @tag m _ i p ih =>
    obtain ⟨n,ht,hn,hp,hu,hc,hf⟩ := ih hm.2.2
    have hi : i ∉ c.used ∪ n.used := by rw [← Route.used, ← hu]; exact hm.2.1
    simp only [Finset.mem_union, not_or] at hi
    have e := ne_of_mem_of_not_mem c.payer_mem_used hi.1
    rw [Route.pay] at hp; rw [Route.used] at hu; rw [Route.cuts] at hc; rw [Route.fee] at hf
    refine ⟨_,ht.tag i p,⟨hn.1, ?_, hm.1, hi.2, hn.2.2⟩, ?_, ?_, ?_, ?_⟩
    · simp [e,hn.2.1]
    · simp [hp,Finset.insert_comm]
    · simp [hu]
    · simp [hc,Set.insert_comm]
    · simp [hf,mul_left_comm]

end Tagged

namespace Book
variable {t : Bed P S ℝ} {a : Roads S} {k : Finset ℕ → ℝ}
  (B : Book t a k) {d : Twist P S} {I : Finset ℕ}

private lemma solves_cons (l : Route P S) (c : Job P S) (ih : B.Solves I l) :
    B.Solves I (l.cons c) := by
  apply B.solves_of_full
  intro m ht hm hm' hs d hd
  obtain ⟨n,ht',hn,hp,hu,hc,hf⟩ := ht.reorder t hm
  have he : insert c.payer n.pay = I := hp.symm.trans hs
  have used : c.used ∪ n.used = I := hu.symm.trans (hm'.symm.trans hs)
  have paid : n.pay = n.used := by
    refine Finset.Subset.antisymm n.pay_sub_used fun i hi => ?_
    have hi' : i ∈ insert c.payer n.pay := by
      rw [he, ← used]
      exact Finset.mem_union_right _ hi
    exact (Finset.mem_insert.mp hi').resolve_left (ne_of_mem_of_not_mem hi hn.2.1)
  have hi : c.payer ∉ n.pay := by rw [paid]; exact hn.2.1
  have pays := ih ht' hn.2.2 paid (by rw [← he]; exact Finset.subset_insert ..)
  have val {d : Twist P S} (hd : d.axes ⊆ I) :
      B.χ n.cuts d = k I * n.fee t * t.w d c.payer := by
    have free := B.ok.pays_one_off (show d.axes ⊆ insert c.payer n.pay by rwa [he])
    have : I \ n.pay = {c.payer} := by rw [← he]; simp [hi]
    rw [pays hd free, this, Finset.prod_singleton]
  have ax : c.val.axes ⊆ I := by
    rw [← used]; exact c.axes_subset.trans Finset.subset_union_left
  have fee : t.shift c.val c.payer = c.fee t := by
    have h := hn.1
    cases c with
    | tag => simp
    | edge => simp [t.shift_seam h.1, h.1.symm]
  rw [hc, hf, B.diff hn, val hd, val (Twist.axes_sub_subset hd ax), t.w_sub, fee, Route.fee]
  ring

variable [IsOrderedAddMonoid P]

lemma solves (I : Finset ℕ) (l : Route P S) : B.Solves I l := by
  induction l with
  | nil =>
    apply B.solves_of_full
    intro m ht hm _ hs d hd
    subst I
    obtain ⟨p,hp,hc,hf⟩ := ht.tags t hm
    rw [hc,hf,B.full_marks hd hp]
  | cons c l ih => exact B.solves_cons l c ih

lemma pays {l : Route P S} (hl : l.Legal a) (hl' : l.pay = l.used) (hs : l.pay ⊆ I) :
    B.Pays I l :=
  B.solves I l .refl hl hl' hs

end Book

end InvoiceRR

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
