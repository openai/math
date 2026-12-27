module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pack.Book
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Mixed saving at a common summand

For a triple J,M,N in the mixed hypotheses (J shared), the weight obtained
at one prime measures excess in intersecting J+M and J+N on reduction.
Survival despite J: the local book says the atom for each of J+M and J+N
is *exactly* assembled from its two constituents; this turns the excess
into joint saving.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual Filter

namespace BSD.P2.Tape.Pack

open SharedCat H Amplification Common

variable {A : Arith} {T : Tape A} {F : Level} {E : Profile → ℝ}
variable {J M N : Profile} {s t u : Set ℝ}

private lemma no_band {l : Nat.Primes} (h : ¬ Relevant (logPeriod l) t u)
    (ht : On M t) (hu : On N u) :
    primeSum F l {1,2} M N = 0 := by
  apply primeSum_eq_zero
  intro j hj
  have p : 0 < Real.log l := logPeriod_pos l
  have band {x y : ℝ} (e : y = x + (j : ℕ) * Real.log l) :
      |y-x| = Real.log l ∨ |y-x| = 2 * Real.log l := by
    subst y
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    rcases hj with rfl|rfl
    · left; norm_num
    · right; norm_num
  constructor
  · exact primeBand_eq_zero fun x y hx hy e =>
      h ⟨_,ht _ hx,_,hu _ hy,by rw [abs_sub_comm]; exact band e⟩
  · exact primeBand_eq_zero fun x y hx hy e =>
      h ⟨_,ht _ hy,_,hu _ hx,band e⟩

private lemma by_score (hJ : J.Phase F) (hM : M.Phase F) (hN : N.Phase F) (l : Nat.Primes) :
    primeSum F l {1,2} M N ≤ primeSum F l Set.univ (J+M+N) (J+M+N) / 2 := by
  rw [score_add (hJ.add hM) hN,
    primeSum_add_left F l _ hJ.compact hM.compact hN.compact,
    ← primeSum_add_compl F l {1,2} hM.compact hN.compact]
  have nn {p q : Profile} (hp : p.Phase F) (hq : q.Phase F) :=
    primeSum_nonneg F l Set.univ hp.nonneg hq.nonneg
  linarith only [nn (hJ.add hM) (hJ.add hM), nn hJ hN, nn hN hN,
    primeSum_nonneg F l ({1,2} : Set ℕ+)ᶜ hM.nonneg hN.nonneg]

private def charge (T : Tape A) (J M N : Profile) (w : ℝ) (d : Depth A) : ℝ :=
  size (atom T w d (J+M+N)) - size (atom T w d (J+M) ⊔ atom T w d (J+N))

namespace Agreement

variable [Shifts A] [T.Good] (h : Agreement T F E)
include h

private lemma charge_nonneg (hJ : J.Phase F) (hM : M.Phase F) (hN : N.Phase F)
    (w d) : 0 ≤ charge T J M N w d := by
  have ht := (hJ.add hM).add hN
  exact sub_nonneg.mpr (size_mono (sup_le
    (h.atom_mono (hJ.add hM) ht (by simpa using hN.nonneg) _ _)
    (h.atom_mono (hJ.add hN) ht (by simpa using hM.nonneg) _ _)))

private lemma claims [H.Good A]
    (hJ : J.Phase F) (hM : M.Phase F) (hN : N.Phase F)
    (hs : On J s) (ht : On M t) (hu : On N u)
    (hst : Disjoint s t) (hsu : Disjoint s u)
    {l : Nat.Primes} (hl : F.Unram l)
    (hf : Relevant (logPeriod l) t u →
      DeckFree (logPeriod l) (s ∪ t) ∧ DeckFree (logPeriod l) (s ∪ u)) :
    ∀ᶠ w in atTop, Claims A F l (charge T J M N w) (primeSum F l {1,2} M N) := by
  by_cases rel : Relevant (logPeriod l) t u
  swap
  · rw [no_band rel ht hu]
    exact .of_forall fun _ =>
      ⟨0,Finset.sum_nonneg fun _ _ => h.charge_nonneg hJ hM hN _ _⟩
  obtain ⟨fm,fn⟩ := hf rel
  let p := ![J,M,N]
  let r := ![s,t,u]
  have hp (i) : (p i).Phase F := by
    fin_cases i
    · exact hJ
    · exact hM
    · exact hN
  have sp : Spaced p (logPeriod l) r := by
    constructor
    · intro i
      fin_cases i
      · exact hs
      · exact ht
      · exact hu
    · intro i x hx y hy
      fin_cases i
      · exact fm _ (.inl hx) _ (.inl hy)
      · exact fm _ (.inr hx) _ (.inr hy)
      · exact fn _ (.inr hx) _ (.inr hy)
  obtain ⟨D,hD⟩ := h.book hp hl sp
  filter_upwards [hD, eventually_ge_atTop (J+M+N).mu, eventually_ge_atTop J.mu,
    eventually_ge_atTop M.mu, eventually_ge_atTop N.mu] with w b wTot wJ wM wN
  have eq : ∑ i, p i = J+M+N := Fin.sum_univ_three _
  have b1 := b.1
  rw [eq] at b1
  refine ⟨D, (by_score hJ hM hN _).trans (b1.trans ?_)⟩
  refine le_of_eq (Finset.sum_congr rfl (fun v _ => ?_))
  have em := b.2 v {0,1} (by simp [Clear,Set.Pairwise,r,fm,hst,hst.symm])
  have en := b.2 v {0,2} (by simp [Clear,Set.Pairwise,r,fn,hsu,hsu.symm])
  simp [p] at em en
  have all : Finset.univ = ({0,1,2} : Finset (Fin 3)) := by decide
  rw [charge, em,en,sup_assoc,sup_left_comm _ (atom _ _ _ J),sup_left_idem,
    saving, Fin.sum_univ_three,all,Finset.sup_insert,Finset.sup_insert,Finset.sup_singleton]
  apply congrArg₂ _ _ rfl
  simp [p]
  rw [h.size_atom hJ wJ,h.size_atom hM wM,h.size_atom hN wN,
    h.size_atom ((hJ.add hM).add hN) wTot,Profile.mu_add,Profile.mu_add]
  ring

public theorem mixed [H.Good A]
    (hJ : J.Phase F) (hM : M.Phase F) (hN : N.Phase F)
    (hs : On J s) (ht : On M t) (hu : On N u)
    (hst : Disjoint s t) (hsu : Disjoint s u) (htu : Disjoint t u)
    (hf : ∀ l ∈ Retained F, Relevant (Real.log l) t u →
      DeckFree (Real.log l) (s ∪ t) ∧ DeckFree (Real.log l) (s ∪ u)) :
    E (J+M+N) + E J ≤ E (J+M) + E (J+N) + primePair F (Retained F) {1,2} M N := by
  rw [primePair, ← add_sub_assoc, le_sub_comm]
  refine sumClaims (F := F) (charge T J M N) ?_ (fun l =>
    h.claims hJ hM hN hs ht hu hst hsu l.2 (hf _ l.2))
  have disj : M ⊓ N = 0 := by
    ext z
    have m : 0 ≤ M z := hM.nonneg z
    have n : 0 ≤ N z := hN.nonneg z
    change min (M z) (N z) = 0
    by_cases hm : M z = 0
    · simp [hm, n]
    have hn : N z = 0 := by
      by_contra ne; exact Set.disjoint_left.mp htu (ht z hm) (hu z ne)
    simp [hn, m]
  have all : (J+M) ⊔ (J+N) = J+M+N := by
    have : M ⊔ N = M+N := by rw [← inf_add_sup M N, disj, zero_add]
    rw [← add_sup, this, ← add_assoc]
  have hm := hJ.add hM
  have hn := hJ.add hN
  have htot := hm.add hN
  filter_upwards [eventually_gt_atTop J.mu,eventually_gt_atTop (J+M).mu,
    eventually_gt_atTop (J+N).mu,eventually_gt_atTop (J+M+N).mu] with w wJ wM wN wTot
  have inf := T.kernel_sup w hm.nonneg hn.nonneg
  rw [all] at inf
  have sup := T.kernel_inf (w := w) hm.nonneg hn.nonneg (by rw [all]; exact wTot.le)
  rw [← add_inf, disj, add_zero] at sup
  intro ι _ d hd
  refine le_trans ?_ ((Depth.sum_intersection_loss ((h hm).rational w) ((h hn).rational w)
    (s := Finset.univ) (D := d) (fun _ _ _ _ ne => hd ne)).trans ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    let S (p) := (d i).spec (T.kernel w p)
    change size (toDual (S (J+M+N))) - size (toDual (S (J+M) ⊓ S (J+N))) ≤ _
    simp only [size_toDual,S]
    rw [← inf, (d i).size_spec ((h htot).rational w)]
    exact le_of_eq (by abel)
  · rw [← sup, ← inf]
    have jm := (h hm).affine wM
    have jn := (h hn).affine wN
    have tot := (h htot).affine wTot
    simp only [Profile.mu_add, Profile.nu_add] at jm jn tot
    linear_combination jm + jn - (h hJ).affine wJ - tot

end Agreement
end BSD.P2.Tape.Pack

end OAI.NumberTheory.BirchSwinnertonDyer
