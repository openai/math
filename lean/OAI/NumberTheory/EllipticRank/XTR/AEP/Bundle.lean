module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.TV
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Refine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

open Real Finset
variable {S I J : Type} [Finite I] [Fintype J]

lemma allocate (n : J → ℕ) (total : (∑ j, n j) ≤ Nat.card I) :
    ∃ s : J → Finset I, (∀ j, (s j).card = n j) ∧
      Pairwise (Function.onFun Disjoint s) := by
  let := Fintype.ofFinite I
  obtain ⟨e⟩ : Nonempty ((Σ j, Fin (n j)) ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using total)
  let h j : Fin (n j) ↪ I := ⟨fun a => e ⟨j,a⟩,
    fun _ _ u => by simpa using e.injective u⟩
  refine ⟨fun j => univ.map (h j), by simp, ?_⟩
  intro j k ne
  apply Finset.disjoint_left.mpr
  intro i x y
  obtain ⟨a,_,rfl⟩ := mem_map.mp x
  obtain ⟨b,_,u⟩ := mem_map.mp y
  exact ne (congrArg Sigma.fst (e.injective u.symm))

omit [Fintype J] in
lemma mutual_read {s : J → Finset I} (d : Pairwise (Function.onFun Disjoint s)) :
    Mutual (fun j => read (1,s j)) := by
  intro t
  have m : Mutual (fun i (p : Bits I) => p i) := Mutual.pi
  let U : Set I := {i | ∃ j ∈ t, i ∈ s j}
  apply (m U).of
  · intro p p' h
    funext j i
    exact congrFun h ⟨i, j,j.property,i.property⟩
  · intro p p' h
    funext j i
    refine congrFun h ⟨i, ?_⟩
    rintro ⟨k,hk,hi⟩
    have ne : k ≠ j.val := by rintro rfl; exact j.property hk
    exact Finset.disjoint_left.mp (d ne) hi i.property

variable [Finite S] [Nonempty S] {T : J → Type} [∀ j, Finite (T j)]
variable {B : ℕ} {q : ℝ}

namespace Ready
variable (r : Ready S I B q)
include r

omit [∀ j, Finite (T j)] in
private theorem bit_sets (X : ∀ j, S → T j) (m : Mutual X) :
    ∃ s : J → Finset I, Pairwise (Function.onFun Disjoint s) ∧
      ∀ j,
        weight B (1,s j) ≤ H (X j) ∧ H (X j) ≤ weight B (1,s j) + 4/q^2 ∧
        (Subsingleton (Bits (s j)) ∨
          log (Nat.card (Bits (s j))) + 2*slack B q ≤ B * H (X j)) := by
  choose n up low rate using fun j => r.short _ (H_nonneg (X j))

  have total : (∑ j, n j) ≤ Nat.card I := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply le_of_mul_le_mul_right _ (show 0 < log 2 by linarith [log2])
    rw [Nat.cast_sum,sum_mul]
    refine (sum_le_sum (fun j _ => up j)).trans (le_trans ?_ r.space)
    rw [← mul_sum,← m.H_pi]
    exact mul_le_mul_of_nonneg_left (H_max _) (by positivity)
  obtain ⟨s,h,d⟩ := allocate n total
  refine ⟨s,d,fun j => ?_⟩
  rw [log_card_read,h]
  simp only [weight,h]
  refine ⟨(div_le_iff₀ (by linarith [r.blocks])).mpr (by rw [mul_comm (H _)]; exact up j),
    low j, (rate j).imp ?_ id⟩
  intro z
  have eq : s j = ∅ := card_eq_zero.mp ((h j).trans z)
  rw [eq]
  constructor
  intro a b; funext i
  exact (notMem_empty _ i.property).elim

/-- Use disjoint masks with rates near each entropy; couple to extracted bits
with small error, obtaining the common recoding. -/
private lemma coupled (X : ∀ j, S → T j) (m : Mutual X) (count : Nat.card J ≤ q) :
    ∃ (s : J → Finset I) (g : Perm (Bits I))
      (f : ∀ j, Option (Fin B → T j) → Bits (s j)),
      Pairwise (Function.onFun Disjoint s) ∧
      (∀ j, weight B (g,s j) ≤ H (X j) ∧ H (X j) ≤ weight B (g,s j) + 4/q^2) ∧
      miss (fun p j => read (g,s j) p) (fun p j => f j (raw I B (X j) p)) ≤ 10*q*eps q := by
  obtain ⟨s,d,w⟩ := r.bit_sets X m
  choose f k using fun j => r.extract_rep (X j) (w j).2.2
  let F o j := f j (Option.map (rep B (X j)) o)
  let U p j := read (1,s j) p
  let R := F ∘ harvest I S B
  let V := F ∘ some
  have mv : Mutual (fun j x => V x j) :=
    (m.iid (Fin B)).of fun j _ _ h => congrArg (fun x => f j (some x)) h
  have e : (law V).tv (law U) ≤ q * (2*eps q) := by
    apply (mutual_tv mv (mutual_read d)).trans
    have u j : law (read (1,s j)) = unif _ := uniform_read _
    simp_rw [u]
    apply (sum_le_sum (fun j _ => k j)).trans
    rw [sum_const,card_univ,nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right count (by linarith [eps_pos q])

  have v : (law R).tv (law V) ≤ eps q :=
    (Prob.tv_map _ _ F).trans r.tv_harvest
  obtain ⟨g,l⟩ := couple R U
  refine ⟨s,g,f,d,fun j => ⟨(w j).1,(w j).2.1⟩, ?_⟩
  rw [miss_symm]
  refine l.trans ?_
  have h := (Prob.tv_triangle _ _ _).trans (add_le_add v e)
  linarith [eps_pos q, show eps q ≤ q*eps q from le_mul_of_one_le_left
    (eps_pos q).le (by linarith [r.big])]

/-- Shared recoding with a fit for each face. -/
theorem bundle (X : ∀ j, S → T j) (m : Mutual X) (count : Nat.card J ≤ q) :
    ∃ (s : J → Finset I) (g : Perm (Bits I)),
      Pairwise (Function.onFun Disjoint s) ∧
      (∀ j, Fits B q (X j) (g,s j) ∧ H (X j) ≤ weight B (g,s j) + 4/q^2) ∧
      (∀ t : Finset J, Fits B q (Leaf.join X t) (g, t.biUnion s)) := by
  obtain ⟨s,g,f,d,w,x⟩ := r.coupled X m count
  refine ⟨s,g,d,fun j => ⟨⟨(w j).1, f j, ?_⟩,(w j).2⟩, fun t => ⟨?_,?_⟩⟩
  · apply le_trans _ x
    exact (unif _).event_mono fun p ne h => ne (congrFun h j)
  · rw [m.H_join t]
    apply le_trans _ (sum_le_sum (fun j _ => (w j).1))
    unfold weight
    simp only [card_biUnion (show (↑t : Set J).PairwiseDisjoint s from fun _ _ _ _ h => d h),
      Nat.cast_sum, div_eq_mul_inv,sum_mul]
    exact le_rfl

  · let u p (j : (↑t : Set J)) := read (g,s j.val) p
    let v p (j : (↑t : Set J)) := f j.val (raw I B (X j.val) p)
    have step : Costs u v (10*q*eps q) :=
      ⟨id, le_trans ((unif _).event_mono fun p ne h =>
          ne (funext fun j => congrFun h j.val)) x⟩
    have dom : Factors (read (g,t.biUnion s)) u := by
      intro a b e; funext i
      obtain ⟨j,jt,ji⟩ := mem_biUnion.mp i.property
      exact congrFun (congrFun e ⟨j,jt⟩) ⟨i,ji⟩
    have dom' : Factors v (raw I B (Leaf.join X t)) := by
      intro a b e; funext j
      have h : Factors (X j.val) (Leaf.join X t) := fun _ _ k => congrFun k j
      exact congrArg (f j.val) (raw_factor h e)
    simpa using ((Costs.of dom).trans step).trans (Costs.of dom')

/-- Single encoder guarantee. -/
theorem encode {A : Type} [Finite A] (X : S → A) :
    Fits B q X (enc I B q X) ∧ H X ≤ weight B (enc I B q X) + 4/q^2 := by
  have m : Mutual (fun _ : Unit => X) := by
    let e := (Equiv.funUnique Unit S).symm
    have k : Mutual (fun (_ : Unit) (p : S) => p) :=
      Mutual.pi.pull (Uniform.equiv e)
    exact k.of (fun _ _ _ => congrArg X)
  obtain ⟨s,g,_,w,_⟩ := r.bundle (fun _ => X) m
    (by simpa using (show 1 ≤ q by linarith [r.big]))
  exact Classical.epsilon_spec (p := fun c : Code I => Fits B q X c ∧
    H X ≤ weight B c + 4/q^2) ⟨_,w ()⟩
