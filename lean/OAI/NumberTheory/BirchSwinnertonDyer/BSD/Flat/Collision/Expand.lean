module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Collision.Jets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Collision.Bags
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

namespace Collision
open Finset Polynomial

variable {ι : Type*}

/-- An expansion over intermediate states, by variables-separated factors
whose support bounds are controlled by the state's energy. -/
def Expansion (g h : Grade ι) (a : ℤ) (P : Poly ι) : Prop :=
  ∃ (L R : Multiset ℕ → Poly ι) (s : Finset (Multiset ℕ)),
    P = ∑ k ∈ s, L k * R k ∧
    ∀ k, Bound g (a + energy k) (L k) ∧ Bound h 0 (R k) ∧ (k ∉ s → L k = 0)

lemma Expansion.factor {g h : Grade ι} {a : ℤ} {P : Poly ι}
    (hex : Expansion g h a P)
    (hz : Disjoint g.zone h.zone) (hs : h.slope = -1)
    {w : ℕ → ℤ} {l : ℤ} {r e p : ℕ}
    (cap : ∀ i j : ℕ, j ≤ r → w (i+j) ≠ 0 → l + g.slope * i ≤ a + e)
    (hp : N e * (r+1) ≤ p) :
    ∃ F G : Expn ι → Fin p → ℤ, ∀ u v, Uses g u → wt g.w u ≤ l →
      Uses h v → wt h.w v ≤ r →
      cf (u+v) (readout w P) = ∑ i, F u i * G v i := by
  obtain ⟨L,R,s,rfl,h⟩ := hex
  let f (u : Expn ι) (k : Multiset ℕ) (j : Fin (r+1)) :=
    cf u (readout (fun i => w (i+j.val)) (L k))
  let g' (u : Expn ι) (k : Multiset ℕ) (j : Fin (r+1)) :=
    cf u ((R k).coeff j.val)
  obtain ⟨m⟩ : Nonempty (States e × Fin (r+1) ↪ Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [N] using hp)
  refine ⟨(fun u => Function.extend m (fun t => f u t.1.val t.2) (fun _ => 0)),
    (fun v => Function.extend m (fun t => g' v t.1.val t.2) (fun _ => 0)), ?_⟩
  intro u v hu bu hv bv
  dsimp only
  let t := univ.map (Function.Embedding.subtype (fun k => energy k ≤ e))
  calc
    _ = ∑ k ∈ s, ∑ j, f u k j * g' v k j := by
      rw [map_sum, map_sum]
      exact sum_congr rfl fun k _ => readout_mul_sep w hz (h k).1 (h k).2.1 hu hv hs bv
    _ = ∑ k ∈ t, ∑ j, f u k j * g' v k j := by
      refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
      · intro k _ hk
        apply sum_eq_zero
        intro j _
        apply mul_eq_zero_of_left
        by_contra! hn
        obtain ⟨_,i,hi,hi'⟩ := (h k).1.readout_ne hn
        have := cap i j (by omega) hi
        exact hk (mem_map.mpr ⟨⟨k,by omega⟩,mem_univ _,rfl⟩)
      · intro k _ hk
        simp [f,(h k).2.2 hk]
    _ = ∑ b : States e × Fin (r+1), f u b.1.val b.2 * g' v b.1.val b.2 := by
      rw [Fintype.sum_prod_type]
      unfold t
      rw [sum_map]
      rfl
    _ = _ := Fintype.sum_of_injective _ m.injective _ _
      (fun _ hi => by rw [Function.extend_apply' _ _ _ hi, zero_mul])
      (fun _ => by rw [m.injective.extend_apply, m.injective.extend_apply])

structure Spin (ι : Type*) where
  x : Poly ι
  y : Poly ι

def bracket (v w : Spin ι) : Poly ι := v.x * w.y + v.y * w.x

lemma bracket_swap (v w : Spin ι) : bracket v w = bracket w v := by
  unfold bracket
  ac_rfl

def Spin.rev (v : Spin ι) : Spin ι := ⟨v.y,v.x⟩

lemma bracket_rev (v w : Spin ι) : bracket v.rev w.rev = bracket v w :=
  add_comm ..

def Charge (g : Grade ι) (q : ℤ) (v : Spin ι) :=
  Bound g (q+1) v.x ∧ Bound g q v.y

def Neutral (g : Grade ι) (v : Spin ι) :=
  Bound g 0 v.x ∧ Bound g 0 v.y

variable {g h : Grade ι}

lemma Charge.bracket {v w : Spin ι} {p q : ℤ} (hv : Charge g p v) (hw : Charge g q w) :
    Bound g (p+q+1) (bracket v w) :=
  ((hv.1.mul hw.2).mono (by omega)).add ((hv.2.mul hw.1).mono (by omega))

lemma Neutral.bracket {v w : Spin ι} (hv : Neutral g v) (hw : Neutral g w) :
    Bound g 0 (bracket v w) :=
  (hv.1.mul0 hw.2).add (hv.2.mul0 hw.1)

lemma Neutral.rev {v : Spin ι} (hv : Neutral g v) : Neutral g v.rev := ⟨hv.2,hv.1⟩

def mon (v : Spin ι) (n k : ℕ) := v.x^k * v.y^(n-k)

lemma Charge.mon {q : ℤ} {v : Spin ι} (hv : Charge g q v) {n k : ℕ} (hk : k ≤ n) :
    Bound g (n*q + k) (mon v n k) :=
  ((hv.1.pow k).mul (hv.2.pow _)).mono (by
    rw [Nat.cast_sub hk, mul_add, mul_one, sub_mul]
    omega)

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A site's interaction across the cut is homogeneous in its two coordinates;
the coefficient of the kth monomial, depending only on the opposite side,
is independent of which site we picked. -/
lemma bracket_coeff {w : β → Spin ι} (hw : ∀ j, Neutral h (w j)) :
    ∃ f : ℕ → Poly ι, (∀ k, Bound h 0 (f k)) ∧
      ∀ v, ∏ j, bracket v (w j) =
        ∑ k : Fin (Fintype.card β + 1), mon v (Fintype.card β) k * f k := by
  classical
  let b (s : Finset β) :=
    (∏ j ∈ s, (w j).y) * (∏ j ∈ univ \ s, (w j).x)
  refine ⟨(fun k => ∑ s ∈ univ.powerset with s.card = k, b s), ?_, ?_⟩
  · exact fun k => Bound.sum fun s _ =>
      (Bound.prod0 fun _ _ => (hw _).2).mul0 (Bound.prod0 fun _ _ => (hw _).1)
  · intro v
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k => mon v _ k *
      ∑ s ∈ univ.powerset with s.card = k, b s)]
    have maps : ∀ s ∈ (univ : Finset β).powerset, s.card ∈ range (Fintype.card β + 1) :=
      fun s _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))
    unfold bracket
    rw [prod_add, ← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
      card_sdiff_of_subset (subset_univ _), card_univ, (mem_filter.mp hs).2]
    unfold mon b
    ac_rfl

lemma Bound.arr {f : ℕ → Poly ι} (hf : ∀ k, Bound h 0 (f k)) (n : ℕ) (l : Multiset ℕ) :
    Bound h 0 (arr f n l) := by
  unfold Collision.arr
  refine Bound.mul0 ?_ ((hf 0).pow0 _)
  induction l using Multiset.induction_on with
  | empty => simpa using (Bound.one (g := h))
  | cons k l ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (hf _).mul0 ih

/-- Factorization across a cut. The powers chosen on the left index the
partition of the intermediate state; each unit of its energy costs one unit
of degree. -/
lemma expansion {v : α → Spin ι} {w : β → Spin ι} {q : α → ℤ}
    {L R : Poly ι} {a : ℤ}
    (hL : Bound g a L) (hR : Bound h 0 R)
    (hv : ∀ i, Charge g (q i) (v i)) (hw : ∀ j, Neutral h (w j)) :
    Expansion g h (a + Fintype.card β * ∑ i, q i)
      (L * R * ∏ i, ∏ j, bracket (v i) (w j)) := by
  classical
  obtain ⟨f,hf,he⟩ := bracket_coeff hw
  let n := Fintype.card β
  let b (k : α → Fin (n+1)) := bag (fun i => (k i).val)
  let s := univ.image b
  let F (k : α → Fin (n+1)) := L * ∏ i, mon (v i) n (k i)
  let G (l : Multiset ℕ) := R * arr f (Fintype.card α) l
  refine ⟨(fun l => ∑ k with b k = l, F k), G, s, ?_, ?_⟩
  · have maps : ∀ k ∈ univ, b k ∈ s := fun _ => mem_image_of_mem _
    simp_rw [he]
    rw [Fintype.prod_sum, mul_sum, ← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [prod_mul_distrib, ← (mem_filter.mp hk).2]
    unfold F G b
    rw [arr_bag]
    unfold n
    ac_rfl
  · intro l
    refine ⟨Bound.sum fun k hk => ?_, hR.mul0 (Bound.arr hf _ _), ?_⟩
    · refine (hL.mul (Bound.prod fun i _ =>
        (hv i).mon (Nat.le_of_lt_succ (k i).isLt))).mono ?_
      rw [← (mem_filter.mp hk).2, sum_add_distrib, ← mul_sum]
      unfold b n
      rw [energy_bag, Nat.cast_sum, add_assoc]
    · exact fun hl => sum_eq_zero fun k hk =>
        (hl (mem_image.mpr ⟨k,mem_univ _,(mem_filter.mp hk).2⟩)).elim

def edge (v w : α → Spin ι) : Poly ι :=
  ∏ i, ∏ j, bracket (v i) (w j)

lemma edge_swap (v w : α → Spin ι) : edge v w = edge w v := by
  unfold edge
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => bracket_swap ..

lemma edge_rev (v w : α → Spin ι) :
    edge (fun i => (v i).rev) (fun j => (w j).rev) = edge v w := by
  simp [edge, bracket_rev]

lemma expansion_four {v v' w w' : α → Spin ι} {q : ℤ} {L R : Poly ι}
    (hL : Bound g 0 L) (hR : Bound h 0 R)
    (hv : ∀ i, Charge g q (v i)) (hv' : ∀ i, Charge g 0 (v' i))
    (hw : ∀ i, Neutral h (w i)) (hw' : ∀ i, Neutral h (w' i)) :
    Expansion g h ((1+3*q) * (Fintype.card α : ℤ)^2)
      ((L * edge v v') * (R * edge w w') *
        ((edge v w * edge v w') * (edge v' w * edge v' w'))) := by
  have hg := hL.mul (Bound.prod_const (s := univ) fun i _ =>
    Bound.prod_const (s := univ) fun j _ => (hv i).bracket (hv' j))
  have hh := hR.mul0 (Bound.prod0 (s := univ) fun i _ =>
    Bound.prod0 (s := univ) fun j _ => (hw i).bracket (hw' j))
  have hex := expansion (v := Sum.elim v v') (w := Sum.elim w w')
    (q := Sum.elim (fun _ => q) (fun _ => 0)) hg hh
    (fun i => by cases i with
      | inl i => exact hv i
      | inr i => exact hv' i)
    (fun i => by cases i with
      | inl i => exact hw i
      | inr i => exact hw' i)
  simp [Fintype.sum_sum_type, Fintype.prod_sum_type, prod_mul_distrib] at hex
  rw [show (1+3*q) * _ = (Fintype.card α : ℤ) * (Fintype.card α * (q+1)) +
    (Fintype.card α + Fintype.card α : ℤ) * (Fintype.card α * q) from by ring]
  unfold edge
  convert hex using 1
  ac_rfl

end Collision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
