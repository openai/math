module

public import OAI.NumberTheory.Langlands.FinLaw.Map
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Bag
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Spool

/-!
# RMS costs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open EN Lab Pump


section RMS

variable {I : Type} (p : FinLaw I) (x y : I → ℝ)

def loud := √(p.expect fun i => x i ^ 2)

lemma loud_nn : 0 ≤ loud p x := Real.sqrt_nonneg _

lemma loud_sq : loud p x ^ 2 = p.expect fun i => x i ^ 2 :=
  Real.sq_sqrt (p.expect_nonneg fun _ _ => sq_nonneg _)

lemma loud_const {c : ℝ} (h : 0 ≤ c) : loud p (fun _ => c) = c := by
  rw [loud,p.expect_const,Real.sqrt_sq h]

lemma loud_cs : p.expect (fun i => x i * y i) ≤ loud p x * loud p y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (loud_nn ..) (loud_nn ..))
  rw [mul_pow,loud_sq,loud_sq]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (p.nonneg _) (sq_nonneg _))
    (fun i _ => mul_nonneg (p.nonneg _) (sq_nonneg _))
    (fun i _ => by ring_nf; exact le_rfl)

lemma expect_loud : p.expect x ≤ loud p x := by
  simpa only [mul_one, loud_const _ zero_le_one] using loud_cs p x (fun _ => 1)

lemma loud_add : loud p (fun i => x i + y i) ≤ loud p x + loud p y := by
  refine le_of_sq_le_sq ?_ (add_nonneg (loud_nn ..) (loud_nn ..))
  rw [add_sq, loud_sq, loud_sq,loud_sq]
  simp only [add_sq,p.expect_add,mul_assoc,p.expect_const_mul]
  gcongr
  exact loud_cs ..

lemma loud_mul {c : ℝ} (h : 0 ≤ c) : loud p (fun i => c * x i) = c * loud p x := by
  rw [loud,loud]
  simp only [mul_pow,p.expect_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h]

variable {x y}

lemma loud_congr (h : ∀ i ∈ p.support, x i = y i) : loud p x = loud p y :=
  congrArg Real.sqrt (p.expect_congr fun i hi => by rw [h i hi])

lemma loud_mono (hx : ∀ i, 0 ≤ x i) (h : ∀ i ∈ p.support, x i ≤ y i) :
    loud p x ≤ loud p y :=
  Real.sqrt_le_sqrt (p.expect_mono fun i hi => pow_le_pow_left₀ (hx i) (h i hi) _)

lemma loud_bound (hx : ∀ i, 0 ≤ x i) {b : ℝ} (h : ∀ i ∈ p.support, x i ≤ b) :
    loud p x ≤ b :=
  let ⟨i,hi⟩ := p.support_nonempty
  (loud_mono p hx h).trans_eq (loud_const p ((hx i).trans (h i hi)))

end RMS

section Unif

open FinLaw

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

lemma selectMass {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (i : I) :
    x i ≤ Fintype.card I * (unif I).expect x := by
  rw [expect_unif,Nat.card_eq_fintype_card,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]
  exact Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ i)

lemma sparseMass {x : I → ℝ} {b : ℝ} (i : I) (hi : x i ≤ b) (h : ∀ j ≠ i, x j ≤ 0) :
    (unif I).expect x ≤ b / Fintype.card I := by
  classical
  refine ((unif I).expect_mono (g := fun j => if j = i then b else 0) ?_).trans ?_
  · intro j _
    by_cases e : j = i
    · simpa [e]
    · simpa [e] using h j e
  · simp [expect_unif,Nat.card_eq_fintype_card,div_eq_inv_mul]

lemma shiftMass {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {f : J → I} (hf : Function.Injective f)
    (hc : Fintype.card I ≤ 2 * Fintype.card J) :
    (unif J).expect (x ∘ f) ≤ 2 * (unif I).expect x := by
  classical
  rw [expect_unif,expect_unif,←mul_assoc,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => hx _) (by positivity)
  · rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos),one_mul]
    exact_mod_cast hc
  · have h : ∑ j, (x ∘ f) j = ∑ i ∈ Finset.univ.image f, x i :=
      (Finset.sum_image hf.injOn).symm
    rw [h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hx _

end Unif

/-- Burst multipliers, 0 through 2u. -/
abbrev Burst (u : ℕ) := Fin (2*u+1)

lemma halfBurst (u : ℕ) (v : ℕ → ℝ) (h : ∀ n, 0 ≤ v n)
    (sub : ∀ a b, v a ≤ 2*(v (a+b) + v b)) (m) (hm : m ≤ u) :
    v m ≤ 8 * (FinLaw.unif (Burst u)).expect (fun i => v i.val) := by
  let p := FinLaw.unif (Fin (u+1))
  let r := (FinLaw.unif (Burst u)).expect (fun i => v i.val)
  have cost (a : ℕ) (ha : a ≤ u) : p.expect (fun i => v (a+i.val)) ≤ 2 * r :=
    shiftMass (x := fun i : Burst u => v i.val) (fun _ => h _)
      (f := fun i : Fin (u+1) => ⟨a+i.val,by omega⟩)
      (fun _ _ h => Fin.ext (add_left_cancel (congrArg Fin.val h)))
      (by rw [Fintype.card_fin,Fintype.card_fin]; omega)
  refine (p.le_expect (fun i _ => sub m i.val)).trans ?_
  have c : p.expect (fun i => v i.val) ≤ 2*r := by simpa using cost 0 (by omega)
  rw [p.expect_const_mul,p.expect_add]
  change _ ≤ 8 * r
  linarith [cost m hm]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (P : Spool B)

/-- Spool shake, in finite ports notation. -/
abbrev buzz {A : Type} [Finite A] [Nonempty A]
    (b : Band B) (x : Node P.Y A) (f : b.Cell → Equiv.Perm A) :=
  loud b.p (fun c => cost (P.window b c) x (f c))

lemma buzz_shake {A : Type} [Finite A] [Nonempty A]
    (b : Band B) (x : Node P.Y A) (f : b.Cell → Equiv.Perm A) :
    buzz P b x f = P.shake b x (fun c => regate (f c)) := rfl

variable {A T R : Bus} (b : Band B) (x : Bag P.Y A) (y : Bag P.Y T) (z : Bag P.Y R)
    (f f' : b.Cell → A →+ T)

/-- Aperture RMS fee on bags. -/
abbrev hiss := loud b.p (fun c => x.give y (P.window b c) (f c))

lemma hiss_nn : 0 ≤ hiss P b x y f := loud_nn ..

lemma hiss_add : hiss P b x y (fun i => f i + f' i) ≤ hiss P b x y f + hiss P b x y f' :=
  le_trans (loud_mono _ (fun _ => cost_nn ..) (fun _ _ => x.give_add ..)) (loud_add ..)

lemma hiss_neg : hiss P b x y (fun i => -f i) = hiss P b x y f :=
  loud_congr _ fun _ _ => x.give_neg ..

lemma hiss_zero : hiss P b x y (fun _ => 0) = 0 :=
  (loud_congr _ (fun _ _ => x.give_zero ..)).trans (loud_const _ le_rfl)

lemma hiss_chain (g : b.Cell → T →+ R) :
    hiss P b x z (fun i => (g i).comp (f i)) ≤
      2 * (hiss P b x y f + hiss P b y z g) := by
  refine le_trans (loud_mono _ (fun _ => cost_nn ..)
    (fun i _ => x.give_chain y z _ (f i) (g i))) ?_
  rw [loud_mul _ _ (by norm_num)]
  exact mul_le_mul_of_nonneg_left (loud_add ..) (by norm_num)

lemma hiss_bound {r}
    (h : ∀ i ∈ b.p.support, x.give y (clearFog P.Y) (f i) ≤ r) :
    hiss P b x y f ≤ r :=
  loud_bound _ (fun _ => cost_nn ..) fun i hi => (cost_clear ..).trans (h i hi)


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
