module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Affine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Subdivision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.Finset.Direct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-!
## Split cut families
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

variable {B : Box L} {ι : Type*} {s : Finset ι} {f : ι → t.CutFam B}

open CutFam

lemma CutFam.finSup_invariant (h : ∀ i ∈ s, (f i).Invariant) : Invariant (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact invariant_bot
  | insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sup_insert]
    exact h.1.sup (ih h.2)

lemma CutFam.finSup_rational (h : ∀ i ∈ s, (f i).Rational) : CutFam.Rational (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact rational_bot
  | insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sup_insert]
    exact h.1.sup (ih h.2)

namespace Valid

open Langlands

variable (ht : t.Valid)
include ht

lemma rate_finSup {w} (h : ∀ i ∈ s, (f i).Invariant) (r : ∀ i ∈ s, (f i).Rational)
    (ind : s.SupIndep (fun i ↦ f i w)) : rate (s.sup f) = ∑ i ∈ s, (f i).rate := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h r
    have sub := Finset.subset_insert i s
    rw [Finset.sum_insert hi, Finset.sup_insert, ← ih h.2 r.2 (ind.subset sub)]
    have k := finSup_invariant h.2
    have dis : f i ⊓ s.sup f = ⊥ := by
      apply (h.1.inf ht.toLaws k).eq ht.toLaws invariant_bot (w := w)
      rw [Pi.inf_apply, Finset.sup_apply]
      exact (ind sub (Finset.mem_insert_self ..) hi).eq_bot
    rw [← ht.rate_sup_add_rate_inf h.1 r.1 k (finSup_rational r.2), dis, rate_bot, add_zero]

variable {s : Finset (FBand L)}

lemma subdiv_push_indep (hs : FBand.Partition s B.band.lo B.band.hi) {w}
    (X : ∀ I, (t.S (B.withBand I) w).Cut) :
    s.SupIndep (fun I ↦ (t.resG B (B.withBand I) w).push (X I)) :=
  (ht.resG_subdivide w hs).2.antitone_fun (fun _ _ => Mor.push_le_range ..)

lemma subdiv_rank (hs : FBand.Partition s B.band.lo B.band.hi) {w}
    (X : ∀ I, (t.S (B.withBand I) w).Cut) :
    R.rank (s.sup (fun I ↦ (t.resG B (B.withBand I) w).push (X I))).obj =
      ∑ I ∈ s, R.rank (X I).obj :=
  ((ht.subdiv_push_indep hs X).rk_sup (Sb.rk_bot _)).trans
    (Finset.sum_congr rfl fun _ hi =>
      (len R.G).sb_push_monic (ht.resG_monic (subdiv_le hs hi) w) _)

lemma rate_split (hs : FBand.Partition s B.band.lo B.band.hi)
    (c : t.CutFam B) (hc : c.Invariant)
    (d : ∀ I, t.CutFam (B.withBand I))
    (hd : ∀ I ∈ s, (d I).Invariant)
    (rd : ∀ I ∈ s, (d I).Rational) {w}
    (split : c w = s.sup (fun I ↦ (t.resG B (B.withBand I) w).push (d I w))) :
    c.rate = ∑ I ∈ s, (d I).rate := by
  let f I := (d I).extend B
  have hf : ∀ I ∈ s, (f I).Invariant :=
    fun I hi => (hd I hi).extend ht.toLaws (subdiv_le hs hi)
  have rf : ∀ I ∈ s, (f I).Rational := fun I hi => (rd I hi).extend _
  have e : c = s.sup f :=
    hc.eq ht.toLaws (finSup_invariant hf) (split.trans (Finset.sup_apply s f w).symm)
  rw [e, ht.rate_finSup hf rf (ht.subdiv_push_indep hs (fun I ↦ d I w))]
  exact Finset.sum_congr rfl fun I hi => ht.rate_extend (hd I hi) (rd I hi) (subdiv_le hs hi)

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
