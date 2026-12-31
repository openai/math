module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Hardware
import OAI.MathematicalPhysics.NewtonianGravity.Polynomial
import Mathlib.NumberTheory.Bertrand
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

variable {n k : ℕ} {L α : Type}

@[expose] public section

abbrev Bit (n : ℕ) := Fin (2800 * n)

def side (p : Bool) (x : Color n) : Bits n :=
  match p with
  | false => x.1
  | true => x.2

def pair (p : Bool) (u v : Bits n) : Color n :=
  match p with
  | false => (u, v)
  | true => (v, u)

theorem pair_side (p : Bool) (x : Color n) : pair p (side p x) (side (!p) x) = x := by
  cases p <;> rfl

/-- Two arrays of colors permit the required couplings. -/
def Matched (k : ℕ) (a b : α → Color n) : Prop :=
  ∀ p : Bool, ∀ s : Finset (Bit n), s.card ≤ k →
    ∃ σ : Equiv.Perm α, ∀ j,
      side p (a j) = side p (b (σ j)) ∧
      ∀ i ∈ s, side (!p) (a j) i = side (!p) (b (σ j)) i

/-- Color assignment for low label × job. The label domain needn't be all of
`L` (e.g., a singleton). -/
structure Pattern (n k : ℕ) {L : Type} (D : Set L) (α : Type) where
  color : L → α → Color n
  inj : ∀ ⦃x y : L⦄ ⦃j j' : α⦄, x ∈ D → y ∈ D → color x j = color y j' → x = y ∧ j = j'
  mat (x y : L) : Matched k (color x) (color y)

def Pattern.single (n k : ℕ) [Subsingleton α] (x : L) : Pattern n k {x} α where
  color _ _ := (dark _, dark _)
  inj _ _ _ _ h h' _ := ⟨(Set.mem_singleton_iff.mp h).trans (Set.mem_singleton_iff.mp h').symm,
    Subsingleton.elim _ _⟩
  mat _ _ _ _ _ := ⟨.refl _, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Displacement depending additively on bits. -/
def offset (v : Bit n → E) (y : Bits n) : E :=
  ∑ i, if y i then v i else 0

/-- Matching sums for dependent polynomial readings. -/
theorem Matched.sum [Fintype α] {a b : α → Color n} (h : Matched k a b)
    (p : Bool) (term : Color n → E)
    (forms : ∀ x, ∃ v : Bit n → E, ∃ f : E → E, IsPoly k f ∧
      ∀ y, term (pair p x y) = f (offset v y)) :
    ∑ j, term (a j) = ∑ j, term (b j) := by
  choose v f hf he using forms
  have eq (c : Color n) :
      term c = taylor k (f (side p c)) 0 (offset (v (side p c)) (side (!p) c)) := by
    rw [(hf _).taylor_at_zero, ← he, pair_side]
  -- Compare one homogeneous degree at a time.
  simp only [eq, taylor]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  -- Expand by multilinearity. Each summand only sees the fixed field
  -- and ≤k bits of the varying field. Use matching for just that summand.
  simp only [hom, offset, ContinuousMultilinearMap.map_sum, ← Finset.smul_sum]
  apply congrArg
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  obtain ⟨σ, hσ⟩ := h p (Finset.univ.image r) (Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
  apply Fintype.sum_equiv σ
  intro j
  rw [(hσ j).1]
  apply congrArg
  funext l
  rw [(hσ j).2 (r l) (Finset.mem_image_of_mem r (Finset.mem_univ l))]

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
namespace Counts

open Function

/-! ## Coding lemma -/

section Interpolation
open Finset Polynomial Lagrange

variable {K S R W : Type} [Field K] [Fintype S] [Fintype R] [Fintype W]

/-- Reed-Solomon-type secret sharing. Use a polynomial of degree below the
number of nodes on each side (input and output). Interpolate it from values
at the input nodes for the secret and randomness. Output its values at the
output nodes. This is injective by interpolation there. And any subset of
outputs, of size at most the number of random symbols, can be held fixed while
varying the secret by permuting the randomness. -/
lemma code (inX : S ⊕ R ↪ K) (outX : W ↪ K)
    (apart : ∀ i j, inX (.inl i) ≠ outX j)
    (hcard : Fintype.card W = Fintype.card (S ⊕ R)) :
    ∃ c : (S → K) × (R → K) ↪ (W → K),
      ∀ s t, ∀ A : Finset W, #A ≤ Fintype.card R →
        ∃ σ : Equiv.Perm (R → K), ∀ r, ∀ i ∈ A, c (s, r) i = c (t, σ r) i := by
  classical
  let poly (z : (S → K) × (R → K)) := interpolate univ inX (Sum.elim z.1 z.2)
  have deg z : (poly z).degree < (Fintype.card (S ⊕ R) : WithBot ℕ) :=
    degree_interpolate_lt _ inX.injective.injOn
  have atX z i : (poly z).eval (inX i) = Sum.elim z.1 z.2 i :=
    eval_interpolate_at_node _ inX.injective.injOn (mem_univ _)
  let send z i := (poly z).eval (outX i)
  have inj : Injective send := by
    intro z z' h
    have low w : (poly w).degree < ((univ : Finset W).card : WithBot ℕ) := by
      rw [card_univ, hcard]; exact deg w
    have polynomial := eq_of_degrees_lt_of_eval_index_eq univ outX.injective.injOn
      (low z) (low z') (fun i _ => congrFun h i)
    have same i : Sum.elim z.1 z.2 i = Sum.elim z'.1 z'.2 i := by
      rw [← atX, ← atX, polynomial]
    exact Prod.ext (funext (fun i => same (.inl i))) (funext (fun i => same (.inr i)))
  refine ⟨⟨send, inj⟩, fun s t A hA => ?_⟩
  -- Interpolate a change in the secret, leaving selected outputs unchanged.
  let nodes : S ⊕ A → K := Sum.elim (fun i => inX (.inl i)) (fun i => outX i.val)
  have distinct : Injective nodes := Sum.elim_injective.mpr
    ⟨fun _ _ h => Sum.inl.inj (inX.injective h),
      fun _ _ h => Subtype.ext (outX.injective h), fun _ _ => apart _ _⟩
  let q := interpolate univ nodes (Sum.elim (t - s) 0)
  have deg_q : q.degree < (Fintype.card (S ⊕ R) : WithBot ℕ) := by
    apply (degree_interpolate_lt _ distinct.injOn).trans_le
    rw [card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe]
    exact WithBot.coe_le_coe.mpr (Nat.add_le_add_left hA _)
  have eval_q i : q.eval (nodes i) = Sum.elim (t - s) 0 i :=
    eval_interpolate_at_node _ distinct.injOn (mem_univ _)
  let σ := Equiv.addRight (fun i => q.eval (inX (.inr i)))
  refine ⟨σ, fun r j hj => ?_⟩
  have change_secret : poly (s, r) + q = poly (t, σ r) := by
    refine eq_of_degrees_lt_of_eval_index_eq univ inX.injective.injOn
      ((degree_add_le ..).trans_lt (max_lt (deg _) deg_q)) (deg _) ?_
    intro i _
    rw [eval_add, atX, atX]
    cases i with
    | inl i =>
      change s i + q.eval (nodes (.inl i)) = t i
      rw [eval_q]
      exact add_sub_cancel _ _
    | inr => rfl
  have zero : q.eval (outX j) = 0 := eval_q (.inr ⟨_, hj⟩)
  change (poly _).eval (outX j) = (poly _).eval (outX j)
  rw [← change_secret, eval_add, zero, add_zero]

end Interpolation

/-! ## Packing the symbols -/

/-- Encode a tag and a string of symbols, with each bit looking at at most one symbol. -/
lemma pack {T K : Type} [Fintype T] [Fintype K] {n m t b : ℕ}
    (hm : 0 < m) (ht : 0 < t) (htags : Fintype.card T ≤ 2 ^ t)
    (halph : Fintype.card K ≤ 2 ^ b) (room : t + m * b ≤ 2800 * n) :
    ∃ enc : T × (Fin m → K) ↪ Bits n, ∃ sel : Bit n → Fin m,
      ∀ z f g i, f (sel i) = g (sel i) → enc (z, f) i = enc (z, g) i := by
  classical
  obtain ⟨tag⟩ : Nonempty (T ↪ (Fin t → Bool)) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact htags)
  obtain ⟨sym⟩ : Nonempty (K ↪ (Fin b → Bool)) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact halph)
  obtain ⟨w⟩ : Nonempty (Fin t ⊕ Fin m × Fin b ↪ Bit n) := Embedding.nonempty_of_card_le (by
    simpa only [Bit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin])
  have : Nonempty (Fin t ⊕ Fin m × Fin b) := ⟨.inl ⟨0, ht⟩⟩
  let bits (x : T × (Fin m → K)) :=
    Sum.elim (tag x.1) (fun i : Fin m × Fin b => sym (x.2 i.1) i.2)
  let sel := Sum.elim (fun _ : Fin t => (⟨0, hm⟩ : Fin m)) (@Prod.fst _ (Fin b))
  have inj : Injective (fun x i => bits x (invFun w i)) := by
    intro x y he
    have eq i : bits x i = bits y i := by
      rw [← leftInverse_invFun w.injective i]
      exact congrFun he _
    exact Prod.ext (tag.injective (funext fun i => eq (.inl i)))
      (funext fun j => sym.injective (funext fun i => eq (.inr (j, i))))
  refine ⟨⟨_, inj⟩, (fun i => sel (invFun w i)), fun z f g i => ?_⟩
  change _ → bits (z, f) (invFun w i) = bits (z, g) (invFun w i)
  dsimp only
  cases invFun w i with
  | inl => exact fun _ => rfl
  | inr p =>
    change f p.1 = g p.1 → sym (f p.1) p.2 = sym (g p.1) p.2
    intro h; rw [h]

variable {n k : ℕ} {L : Type}

public abbrev Has (L : Type) (n k jobs : ℕ) :=
  Nonempty (Pattern n k (Set.univ : Set L) (Fin jobs))

open Finset

lemma pattern [Fintype L] {K : Type} [Field K] [Fintype K] {jobs r t b : ℕ}
    (hk : 0 < k)
    (nodes : 8 * k ≤ Fintype.card K)
    (labels : Fintype.card L ≤ Fintype.card K ^ k)
    (count : jobs = r * Fintype.card K ^ (3 * k))
    (ht : 0 < t) (tags : r ≤ 2 ^ t)
    (bits : Fintype.card K ≤ 2 ^ b) (room : t + 2 * k * b ≤ 2800 * n) :
    Has L n k jobs := by
  classical
  let S := Fin k
  let R := Fin (3 * k)
  let W := Bool × Fin (2 * k)
  have cw : Fintype.card W = Fintype.card (S ⊕ R) := by
    simp only [W, S, R, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨X⟩ : Nonempty ((S ⊕ R) ⊕ W ↪ K) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, cw, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega)
  obtain ⟨c, hide⟩ := code
    (K := K) (Embedding.inl.trans X) (Embedding.inr.trans X)
    (fun _ _ h => by cases X.injective h) cw
  obtain ⟨label⟩ : Nonempty (L ↪ (S → K)) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_fin]; exact labels)
  let job : Fin jobs ≃ Fin r × (R → K) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact count)
  obtain ⟨enc, sel, loc⟩ := pack (T := Fin r) (Nat.mul_pos (by decide) hk) ht
    (by rw [Fintype.card_fin]; exact tags) bits room
  let vals x (j : Fin r × (R → K)) := c (label x, j.2)
  let string x j p i := vals x j (p, i)
  let put x j p := enc ((job j).1, string x (job j) p)
  let color x j := (put x j false, put x j true)
  have read p x j : side p (color x j) = enc ((job j).1, string x (job j) p) := by
    cases p <;> rfl
  refine ⟨color, ?_, fun x y p s hs => ?_⟩
  · intro x y j j' _ _ h
    have pkt p : ((job j).1, string x (job j) p) = ((job j').1, string y (job j') p) :=
      enc.injective (by rw [← read, ← read, h])
    have same : vals x (job j) = vals y (job j') :=
      funext fun i => congrFun (Prod.mk.inj (pkt i.1)).2 i.2
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (c.injective same)
    exact ⟨label.injective h₁, job.injective (Prod.ext (Prod.mk.inj (pkt false)).1 h₂)⟩
  · let A : Finset W := univ.image (Prod.mk p) ∪ s.image (fun i => (!p, sel i))
    have card : #A ≤ Fintype.card R := by
      refine (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
      rw [card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨σ, hσ⟩ := hide (label x) (label y) A card
    let σ' := (job.trans (Equiv.prodCongr (.refl _) σ)).trans job.symm
    have eq j : job (σ' j) = ((job j).1, σ (job j).2) := job.apply_symm_apply _
    refine ⟨σ', fun j => ?_⟩
    rw [read, read, read, read, eq]
    constructor
    · refine congrArg enc (Prod.ext rfl (funext fun i => hσ (job j).2 (p, i) ?_))
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    · intro i hi
      apply loc
      exact hσ (job j).2 (!p, sel i) (mem_union_right _ (mem_image_of_mem _ hi))

/-! ## Field sizes -/

lemma power (n i : ℕ) : resolution n ^ i = 2 ^ ((4 * i) * n) := by
  rw [mul_right_comm, Nat.pow_mul, Nat.pow_mul]
  rfl

/-- A prime with enough room for symbols and with a controlled cost in replicas and bits. -/
structure Ready (n k p : ℕ) : Prop where
  prime : p.Prime
  nodes : 8 * k ≤ p
  labels : resolution n ^ 65 ≤ p ^ k
  reps : p ^ (3 * k) ≤ resolution n ^ 200
  bits : ∃ b, p ≤ 2 ^ b ∧ 2000 * n + 2 * k * b ≤ 2800 * n

lemma Ready.has {p : ℕ} (hp : Ready n k p)
    (hk : 0 < k) (hn : 0 < n)
    [Finite L] (labels : Nat.card L ≤ resolution n ^ 65)
    (jobs : ℕ) (dvd : p ^ (3 * k) ∣ jobs) (le : jobs ≤ resolution n ^ 500) :
    Has L n k jobs := by
  let := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card] at labels
  have : Fact p.Prime := ⟨hp.prime⟩
  obtain ⟨r, count⟩ := dvd
  obtain ⟨b, alph, room⟩ := hp.bits
  rw [power] at le
  have tags : r ≤ 2 ^ (2000 * n) := by
    rw [count] at le
    exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.prime.pos)).trans le
  refine pattern (K := ZMod p) hk ?_ ?_ ?_ (Nat.mul_pos (by decide) hn) tags ?_ room
  · rw [ZMod.card]; exact hp.nodes
  · rw [ZMod.card]; exact labels.trans hp.labels
  · rw [ZMod.card, count, mul_comm]
  · rw [ZMod.card]; exact alph

lemma primes (v : ℕ) (hk : 0 < k) (hvk : (v + 8 * k) * k ≤ n) :
    ∃ p q, Ready n k p ∧ Ready n k q ∧ v < p ∧ p < q := by
  let c := 260 * n / k + 1
  let b := c + 2
  have hn : v + 8 * k ≤ n := (Nat.le_mul_of_pos_right _ hk).trans hvk
  have lower : 260 * n ≤ c * k := by
    unfold c
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hk).le
  have upper : b * k ≤ 263 * n := by
    have := Nat.div_mul_le_self (260 * n) k
    dsimp [b, c]
    rw [add_mul, add_mul, one_mul]
    omega
  have start : v + 8 * k ≤ 2 ^ c := by
    refine (Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hk).mpr
      (hvk.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 260))))).trans ?_
    exact Nat.lt_two_pow_self.le
  have good {p : ℕ} (prime : p.Prime) (lo : 2 ^ c < p) (hi : p ≤ 2 ^ b) : Ready n k p := by
    refine ⟨prime, (Nat.le_add_left ..).trans (start.trans lo.le), ?_, ?_, b, hi, ?_⟩
    · rw [power]
      refine (Nat.pow_le_pow_right (by decide) lower).trans ?_
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left lo.le _
    · refine (Nat.pow_le_pow_left hi _).trans ?_
      rw [power, ← Nat.pow_mul, mul_left_comm b]
      apply Nat.pow_le_pow_right (by decide)
      omega
    · rw [mul_assoc, mul_comm k]
      omega
  obtain ⟨p, hp, plo, phi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ c)
    (Nat.pow_pos (by decide)).ne'
  obtain ⟨q, hq, qlo, qhi⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hi : q ≤ 2 ^ b := by
    refine qhi.trans ((Nat.mul_le_mul_left _ phi).trans ?_)
    rw [← mul_assoc, mul_comm]
    exact (pow_add (2 : ℕ) c 2).symm.le
  exact ⟨p, q, good hp plo (qlo.le.trans hi), good hq (plo.trans qlo) hi,
    (Nat.le_add_right ..).trans_lt (start.trans_lt plo), qlo⟩

/-! ## Consecutive shifts -/

lemma consecutive {a b : ℕ} (coprime : a.Coprime b) (ha : 0 < a) (hb : 1 < b) :
    ∃ J, a ∣ J + 1 ∧ b ∣ J ∧ J + 1 ≤ a * b := by
  let crt := Nat.chineseRemainder coprime 0 1
  let H := crt.val
  have ha' : a ∣ H := Nat.modEq_zero_iff_dvd.mp crt.property.1
  have hb' : H ≡ 1 [MOD b] := crt.property.2
  have pos : 1 ≤ H := (show 1 = 1 % b from (Nat.mod_eq_of_lt hb).symm).trans_le
    (hb'.symm.trans_le (Nat.mod_le _ _))
  refine ⟨H - 1, ?_, (Nat.modEq_iff_dvd' pos).mp hb'.symm, ?_⟩
  · rw [Nat.sub_add_cancel pos]; exact ha'
  · rw [Nat.sub_add_cancel pos]
    exact (Nat.chineseRemainder_lt_mul coprime _ _ ha.ne' (Nat.zero_lt_of_lt hb).ne').le

lemma factor {u a J : ℕ} (h : u ^ 2 * a ∣ J) : ∃ A, J = A * (u * u) ∧ a ∣ A := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨a * m, ?_, dvd_mul_right ..⟩
  rw [sq, mul_assoc, mul_comm]

lemma coprime_of_lt {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) : p.Coprime a :=
  hp.coprime_iff_not_dvd.mpr fun h => hlt.not_ge (Nat.le_of_dvd ha h)

lemma budget {N u v a b : ℕ} (hN : 0 < N)
    (hu : u ≤ N) (hv : v ≤ N) (ha : a ≤ N ^ 200) (hb : b ≤ N ^ 200) :
    u ^ 2 * a * (v ^ 2 * b) * v ≤ N ^ 500 := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) ha)
    (Nat.mul_le_mul (Nat.pow_le_pow_left hv _) hb)) hv).trans ?_
  rw [← pow_add, ← pow_add, ← pow_succ]
  exact pow_le_pow_right₀ (show 1 ≤ N from hN) (by decide)

/-- Choose role count `Q`, back-shift `J` (forward shift `J+1`), and job counts
`A`, `B`, `D` (forward, reverse, regroup). We can assign colors to low label × job
for each of these stages. Applies at all sufficiently large resolutions. -/
public theorem choose_counts [Finite L] {u v : ℕ}
    (hu : 2 ≤ u) (uv : v = u + 1) (hk : 1 ≤ k) (hn : (v + 8 * k) * k ≤ n)
    (labels : Nat.card L ≤ resolution n ^ 65) :
    ∃ Q J A B D : ℕ, J + 1 < Q ∧ Q ≤ resolution n ^ 500 ∧
      J + 1 = A * (u * u) ∧ J = B * (v * v) ∧ Q = D * (u * v) ∧
      Has L n k A ∧ Has L n k B ∧ Has L n k D := by
  obtain ⟨p, q, hp, hq, hvp, hpq⟩ := primes v hk hn
  let a := p ^ (3 * k)
  let b := q ^ (3 * k)
  have u0 : 0 < u := Nat.zero_lt_of_lt hu
  have huv : u < v := uv ▸ Nat.lt_succ_self _
  have v0 : 0 < v := u0.trans huv
  have cop : Nat.Coprime (u ^ 2 * a) (v ^ 2 * b) := by
    have cuv : u.Coprime v := uv ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)
    have cpv := coprime_of_lt hp.prime v0 hvp
    have cuq := (coprime_of_lt hq.prime u0 (huv.trans (hvp.trans hpq))).symm
    have cpq := (Nat.coprime_primes hp.prime hq.prime).mpr hpq.ne
    exact ((cuv.pow ..).mul_right (cuq.pow ..)).mul_left
      ((cpv.pow ..).mul_right (cpq.pow ..))
  have v1 : 1 < v := Nat.lt_of_le_of_lt u0 huv
  have one : 1 < v ^ 2 * b := (one_lt_pow₀ v1 (by decide)).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq.prime.pos))
  obtain ⟨J, hA, hB, small⟩ := consecutive cop
    (Nat.mul_pos (Nat.pow_pos u0) (Nat.pow_pos hp.prime.pos)) one
  obtain ⟨A, forward, hA⟩ := factor hA
  obtain ⟨B, back, hB⟩ := factor hB
  let Q := (J + 1) * v
  have lt : J + 1 < Q := lt_mul_of_one_lt_right (Nat.succ_pos _) v1
  have reg : Q = A * u * (u * v) := by
    unfold Q; rw [forward]; simp only [mul_assoc]
  have vn : v ≤ n := (Nat.le_add_right ..).trans ((Nat.le_mul_of_pos_right _ hk).trans hn)
  have vN : v ≤ resolution n := vn.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by decide) _))
  have n0 : 0 < n := v0.trans_le vn
  have bound : Q ≤ resolution n ^ 500 :=
    (Nat.mul_le_mul_right v small).trans
      (budget (v0.trans_le vN) (huv.le.trans vN) vN hp.reps hq.reps)
  refine ⟨Q, J, A, B, A * u, lt, bound, forward, back, reg, ?_, ?_, ?_⟩
  · refine hp.has hk n0 labels A hA (le_trans ?_ (lt.le.trans bound))
    rw [forward]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos u0 u0)
  · refine hq.has hk n0 labels B hB (le_trans ?_ ((Nat.le_succ J).trans (lt.le.trans bound)))
    rw [back]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos v0 v0)
  · refine hp.has hk n0 labels _ (dvd_mul_of_dvd_left hA _) (le_trans ?_ bound)
    rw [reg]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos u0 v0)

end Counts
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
