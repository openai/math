module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Semiring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Height

/-!
# Signs and tame witnesses

Refine supply approximations so that every digital summand's raw
output entries are bounded at each archimedean place by the max of the
input Frobenius norms times a factor depending only on field and output size.

We sign source indices locally, iteratively. A good signing does
not increase the current quadratic potential, measured for grouped
output by coordinates still to be signed. Removing this signed
piece leaves (up to scale) a restriction supported on at most half the
letters of the local alphabet; iterating costs logarithmically per party.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open Filter

variable {V A B P K : Type}

structure Quadratic (V : Type) [AddCommGroup V] where
  q : V → ℝ
  nonneg (v) : 0 ≤ q v
  zero : q 0 = 0
  parallelogram (u v) : q (u + v) + q (u - v) = 2*(q u + q v)

namespace Quadratic

variable [AddCommGroup V] (Q : Quadratic V)

lemma neg (u) : Q.q (-u) = Q.q u := by
  have p := Q.parallelogram 0 u
  rw [zero_add, zero_sub, Q.zero] at p
  linarith

def pi (A : Type) [Fintype A] : Quadratic (A → V) where
  q v := ∑ i, Q.q (v i)
  nonneg _ := Finset.sum_nonneg (fun _ _ ↦ Q.nonneg _)
  zero := by simp [Q.zero]
  parallelogram u v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Q.parallelogram ..

open Finset

lemma sign_aux (v : A → V) (s : Finset A) :
    ∃ t ⊆ s, Q.q ((∑ i ∈ s, v i) - 2 • ∑ i ∈ t, v i) ≤ ∑ i ∈ s, Q.q (v i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅, le_rfl, by simp [Q.zero]⟩
  | @insert a s e ih =>
    obtain ⟨t,ts,h⟩ := ih
    rw [sum_insert e, sum_insert e]
    let u := (∑ i ∈ s, v i) - 2 • ∑ i ∈ t, v i
    rcases le_total (Q.q (u+v a)) (Q.q (u-v a)) with l|l
    · refine ⟨t, ts.trans (subset_insert ..), ?_⟩
      rw [add_sub_assoc, add_comm]
      linarith only [l, Q.parallelogram u (v a), h]
    · refine ⟨insert a t, insert_subset_insert _ ts, ?_⟩
      rw [sum_insert (fun g ↦ e (ts g)), show _ - 2 • (v a + _) = u - v a by unfold u; abel]
      linarith only [l, Q.parallelogram u (v a), h]

lemma sign (v : A → V) (s : Finset A) :
    ∃ t ⊆ s, 2*t.card ≤ s.card ∧
      Q.q ((∑ i ∈ s, v i) - 2 • ∑ i ∈ t, v i) ≤ ∑ i ∈ s, Q.q (v i) := by
  classical
  obtain ⟨t,h,e⟩ := Q.sign_aux v s
  by_cases l : 2*t.card ≤ s.card
  · exact ⟨_,h,l,e⟩
  refine ⟨s \ t, sdiff_subset, by rw [card_sdiff_of_subset h]; omega, ?_⟩
  rw [sum_sdiff_eq_sub h, ← Q.neg]
  convert e using 2
  abel

end Quadratic

variable [Field K]
open Finset

lemma Combo.signs {J : Type} [AddCommGroup V] [Fintype A]
    {R : (J → K) → Prop} (Q : Quadratic V) (v : A → V) (f : V →+ J → K)
    {L d : ℝ} (h : ∑ i, Q.q (v i) ≤ L)
    (hyp : ∀ (s t : Finset A), t ⊆ s → ∀ w : V,
      (∑ i ∈ s, v i) - 2 • ∑ i ∈ t, v i = w → Q.q w ≤ L →
        ∀ c : K, Combo R d 0 (c • f w))
    {m : ℕ} (hm : Fintype.card A < 2^m) (c : K) :
    Combo R (m*d) 0 (c • f (∑ i, v i)) := by
  suffices ∀ s : Finset A, s.card < 2^m → ∀ c : K,
      Combo R (m*d) 0 (c • f (∑ i ∈ s, v i)) from this _ hm c
  clear hm c
  induction m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff, card_eq_zero]
    rintro _ rfl c
    simpa using Combo.zero
  | succ m ih =>
    intro s hs c
    obtain ⟨t,e,k,g⟩ := Q.sign v s
    have ht : t.card < 2^m := by rw [pow_succ] at hs; omega
    have p := hyp s t e _ rfl (g.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun _ _ _ ↦ Q.nonneg _)).trans h)) c
    rw [map_sub, map_nsmul, two_smul, smul_sub, smul_add, ← add_smul] at p
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    simpa only [add_zero, sub_add_cancel] using p.add (ih _ ht (c+c))

namespace Sign

variable {b : Box P} (x : Ten P K)

open Classical in
def group (k : Ker x.toBox b K) (p : x.I → B) (j : B) (z : b.I) : K :=
  ∑ᶠ i, if p i = j then x.val i * k.val i z else 0

lemma group_eq [DecidableEq B] [Fintype x.I]
    (k : Ker x.toBox b K) (p : x.I → B) (j : B) (z : b.I) :
    group x k p j z = ∑ i, if p i = j then x.val i * k.val i z else 0 := by
  unfold group
  rw [finsum_eq_sum_of_fintype]
  congr! 2

lemma group_sum [Fintype B] (k : Ker x.toBox b K) (p : x.I → B) :
    ∑ j, group x k p j = k.act x.val := by
  classical
  let := Fintype.ofFinite x.I
  funext z
  simp only [Finset.sum_apply, group_eq]
  rw [sum_comm]
  simp [Ker.act, finsum_eq_sum_of_fintype]

lemma group_inj [Fintype B] [Fintype x.I] (k : Ker x.toBox b K)
    (Q : Quadratic (b.I → K)) (p : x.I → B) (hp : Function.Injective p) :
    ∑ j, Q.q (group x k p j) = ∑ i, Q.q (fun z ↦ x.val i * k.val i z) := by
  classical
  symm
  apply Fintype.sum_of_injective p hp
  · intro j hj
    rw [show group x k p j = 0 from funext fun z ↦ by
      simp [group_eq, show ∀ i, p i ≠ j from fun i h ↦ hj ⟨i,h⟩], Q.zero]
  · intro i
    rw [show group x k p (p i) = (fun z ↦ x.val i * k.val i z) from funext fun z ↦ by simp [group_eq, hp.eq_iff]]

lemma group_sign (k : Ker x.toBox b K) (hk : k.Digital)
    (r : P) (p : x.I → B) (s t : Finset (x.alphabet r)) (e : t ⊆ s) :
    let v := fun a j ↦ group x k (fun i ↦ (x.coord r i, p i)) (a,j)
    ∃ l : Ker x.toBox b K, l.Digital ∧
      ∑ a ∈ s, v a - 2 • ∑ a ∈ t, v a = group x l p := by
  classical
  let := Fintype.ofFinite x.I
  intro v
  let f a : K := if a ∈ t then -1 else if a ∈ s then 1 else 0
  have hf a : f a ∈ Gate.digital K := by
    unfold f
    split
    · exact Or.inr (Or.inr rfl)
    · split <;> simp
  let l : Ker x.toBox b K :=
    ⟨fun i z ↦ k.val i z * f (x.coord r i), k.sep.mul
      (H.Format.Local.sep (p := r) fun _ _ h ↦ congrArg f (Box.coord_eq.mpr h.1))⟩
  refine ⟨l, fun i z ↦ Gate.mul _ (hk ..) (hf _), funext fun j ↦ funext fun z ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, v, group_eq, Prod.mk.injEq]
  rw [sum_comm, sum_comm (s := t), smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  change _ = if p i = j then x.val i * (k.val i z * f (x.coord r i)) else 0
  by_cases hj : p i = j
  swap; · simp [hj]
  by_cases ht : x.coord r i ∈ t
  · simp [hj, f, ht, e ht, two_smul]
  · by_cases hs : x.coord r i ∈ s <;> simp [hj, f, ht, hs]

lemma grouped_split (Q : Quadratic (b.I → K)) (R : (b.I → K) → Prop) (L : ℝ)
    (base : ∀ k : Ker x.toBox b K, k.Digital → Q.q (k.act x.val) ≤ L →
      ∀ c : K, R (c • k.act x.val))
    {m : ℕ} (hm : Nat.card x.I < 2^m) (u : Finset P) :
    ∃ (B : Type) (_ : Fintype B) (p : x.I → B),
      (∀ i j, p i = p j → ∀ r ∈ u, x.fmt.agrees r i j) ∧
      ∀ k : Ker x.toBox b K, k.Digital →
        (∑ j, Q.q (group x k p j)) ≤ L →
        ∀ c : K, Combo R ((m:ℝ)^u.card) 0 (c • k.act x.val) := by
  classical
  induction u using Finset.induction with
  | empty =>
    let p : x.I → Unit := fun _ ↦ ()
    refine ⟨_,inferInstance,p,by simp,fun k hk h c ↦ ?_⟩
    rw [card_empty, pow_zero]
    refine Combo.term (base k hk ?_ c)
    rw [← group_sum x k p]
    simpa using h
  | @insert r u er ih =>
    obtain ⟨B,_,p,ep,h⟩ := ih
    let := Fintype.ofFinite (x.alphabet r)
    let p' i := (x.coord r i,p i)
    refine ⟨_,inferInstance,p',fun i j h ↦ (forall_mem_insert _ _ _).mpr
      ⟨Box.coord_eq.mp (congrArg Prod.fst h), ep _ _ (congrArg Prod.snd h)⟩,
      fun k hk g c ↦ ?_⟩
    rw [card_insert_of_notMem er, pow_succ']
    rw [Fintype.sum_prod_type] at g
    let v a j := group x k p' (a,j)
    let f : (B → b.I → K) →+ b.I → K := AddMonoidHom.mk' (fun w ↦ ∑ j, w j)
      (by simp [sum_add_distrib])
    rw [← group_sum x k p', Fintype.sum_prod_type]
    change Combo _ _ _ (c • ∑ a, f (v a))
    rw [← map_sum]
    refine Combo.signs (Q.pi B) v f g ?_ ?_ c
    · intro s t e w hw q z
      obtain ⟨l,hl,e'⟩ := group_sign x k hk r p s t e
      obtain rfl : w = _ := hw.symm.trans e'
      change Combo _ _ _ (z • (∑ j, _))
      rw [group_sum]
      exact h l hl q z
    · rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_le_card_of_surjective _ (x.fmt.coord_surjective r)).trans_lt hm

end Sign

def Tidy (x : Ten P K) (b : Box P) (r : ℝ) (u : b.I → K) : Prop :=
  ∃ (k : Ker x.toBox b K) (s : K), k.Digital ∧ Small r (k.act x.val) ∧
    u = s • k.act x.val

variable [NumberField K] [Places K]

open NumberField H

namespace Sign

lemma abs_inf (v : IPlace K) (x : K) : v.abs x = v.toInfinite x :=
  v.norm_eq x

variable [Fintype (IPlace K)]

variable (K) in
def energy : Quadratic K where
  q x := ∑ v : IPlace K, v.abs x ^ 2
  nonneg _ := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  zero := by simp
  parallelogram x y := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [abs_inf, ← InfinitePlace.norm_embedding_eq, map_add, map_sub]
    exact parallelogram_law_with_norm ℝ _ _

lemma small_of_energy [Fintype A] (u : A → K) {r : ℝ} (hr : 0 ≤ r)
    (h : ((energy K).pi A).q u ≤ r^2) : Small r u := by
  intro i σ
  obtain ⟨v,e⟩ := IPlace.equivInfinite.surjective (.mk σ)
  change v.toInfinite = _ at e
  change InfinitePlace.mk σ (u i) ≤ r
  rw [← e, ← abs_inf]
  refine (sq_le_sq₀ (v.abs.nonneg _) hr).mp (le_trans ?_ h)
  exact (single_le_sum (f := fun w : IPlace K ↦ w.abs (u i) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ v)).trans
      (single_le_sum (fun _ _ ↦ (energy K).nonneg _) (mem_univ i))

lemma energy_dig (x : K) {d} (h : d ∈ Gate.digital K) :
    (energy K).q (x*d) ≤ (energy K).q x := by
  rcases h with rfl|rfl|rfl
  · rw [mul_zero, (energy K).zero]; exact (energy K).nonneg _
  · rw [mul_one]
  · rw [mul_neg_one, (energy K).neg]

lemma energy_input {x : Ten P K} {b : Box P} [Fintype x.I] [Fintype b.I]
    {a : ℝ} (hx : ∀ v, archNorm v x.val ≤ a)
    {k : Ker x.toBox b K} (hk : k.Digital) :
    ∑ i, ((energy K).pi b.I).q (fun z ↦ x.val i * k.val i z) ≤
      Nat.card b.I * (Nat.card (IPlace K) * a^2) := by
  have h : ∑ i, (energy K).q (x.val i) ≤ Nat.card (IPlace K) * a^2 := by
    change ∑ i, ∑ v : IPlace K, _ ≤ _
    rw [sum_comm]
    have each v : ∑ i, (v : IPlace K).abs (x.val i) ^ 2 ≤ a^2 := by
      rw [← Real.sq_sqrt (sum_nonneg (fun _ _ ↦ sq_nonneg _)), ← archNorm_eq]
      exact pow_le_pow_left₀ (archNorm_nonneg ..) (hx v) _
    exact (sum_le_sum (fun v _ ↦ each v)).trans (by simp [Nat.card_eq_fintype_card])
  change ∑ i, ∑ z, _ ≤ _
  rw [sum_comm]
  exact (sum_le_sum (fun z _ ↦ (sum_le_sum
    (fun i _ ↦ energy_dig (x.val i) (hk i z))).trans h)).trans
      (by simp [Nat.card_eq_fintype_card])

end Sign

open Sign

variable [Finite P]

theorem term_tame {x : Ten P K} {b : Box P} {a r}
    (hx : ∀ v, archNorm v x.val ≤ a) (hr : 0 ≤ r)
    (bound : Nat.card b.I * (Nat.card (IPlace K) * a^2) ≤ r^2)
    {m : ℕ} (hm : Nat.card x.I < 2^m)
    {u : b.I → K} (h : Term x b u) :
    Combo (Tidy x b r) ((m:ℝ)^Nat.card P) 0 u := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite x.I
  let := Fintype.ofFinite b.I
  let := Fintype.ofFinite (IPlace K)
  obtain ⟨k,c,hk,rfl⟩ := h
  obtain ⟨_,_,p,e,g⟩ := grouped_split x ((energy K).pi b.I) (Tidy x b r) (r^2)
    (fun _ hd he _ ↦ ⟨_,_,hd,small_of_energy _ hr he,rfl⟩) hm univ
  have hp : Function.Injective p :=
    fun _ _ h ↦ x.fmt.sep (fun z ↦ e _ _ h z (mem_univ z))
  rw [Nat.card_eq_fintype_card, ← card_univ]
  refine g k hk ?_ c
  rw [group_inj _ _ _ _ hp]
  exact (energy_input hx hk).trans bound

omit [Finite P] in
lemma archNorm_pow (v : IPlace K) (x : Ten P K) (n : ℕ) :
    archNorm v (x^n).val = archNorm v x.val ^ n := by
  rw [show (x^n).val = _ from funext (x.pow_val n)]
  simpa using! archNorm_pi (fun _ : Fin n ↦ x.val) v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
