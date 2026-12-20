module
public import OAI.NumberTheory.BSD.C02.Shear.FmtPrice

/-!
# Matrix-unit portability of a tensor index

`Portable w f t b` means each matrix-unit operation on the last index
of `t` can also be executed at a distinguished index (first argument
of `t`, often called center), with cost ≤ `b` including center scores.
The middle argument bundles all spectator indices and is acted on by
neither operation.

Preservation under processing spectators, products, and mutual obtainability
by center operations, with quantitative bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.T (Tariff)
open scoped Classical Kronecker

variable {K A X ι : Type} [Field K] [Fintype A]

def Portable (w : K → WithBot ℝ) (f : A → ℝ) (t : A → X → ι → K) (b : ℝ) : Prop :=
  ∀ i j : ι, ∃ M : Matrix A A K, Ticket w f f M b ∧
    ∀ a x k, (∑ a', M a a' * t a' x k) = if k = i then t a x j else 0

namespace Portable

variable {w : K → WithBot ℝ} {c : Tariff K} {f : A → ℝ} {t : A → X → ι → K}
variable {B Y κ : Type} {b : ℝ}

theorem witness [DecidableEq ι] (h : Portable w f t b) (i j : ι) :
    ∃ M : Matrix A A K, Ticket w f f M b ∧
    ∀ a x k, (∑ a', M a a' * t a' x k) = if k = i then t a x j else 0 := by
  obtain ⟨M,hb,he⟩ := h i j
  refine ⟨M,hb,fun a x k => (he a x k).trans ?_⟩
  split_ifs <;> rfl

theorem of_witness [DecidableEq ι]
    (h : ∀ i j : ι, ∃ M : Matrix A A K, Ticket w f f M b ∧
      ∀ a x k, (∑ a', M a a' * t a' x k) = if k = i then t a x j else 0) :
    Portable w f t b := by
  intro i j
  obtain ⟨M,hb,he⟩ := h i j
  refine ⟨M,hb,fun a x k => (he a x k).trans ?_⟩
  split_ifs <;> rfl

theorem mono (h : Portable w f t b) {b' : ℝ} (le : b ≤ b') : Portable w f t b' := by
  intro i j
  obtain ⟨M,hb,he⟩ := h i j
  exact ⟨M,hb.mono le,he⟩

theorem shift (h : Portable w f t b) (s : ℝ) :
    Portable w (fun a => f a + s) t b := by
  intro i j
  obtain ⟨M,hb,he⟩ := h i j
  refine ⟨M,fun a a' => ?_,he⟩
  dsimp only
  rw [← add_assoc, add_sub_add_right_eq_sub]
  exact hb a a'

theorem spectator (h : Portable w f t b) (p : Y → X) :
    Portable w f (fun a y => t a (p y)) b := by
  intro i j
  obtain ⟨M,hb,he⟩ := h i j
  exact ⟨M,hb,fun a y => he a (p y)⟩

theorem post (h : Portable w f t b) (L : Y → (X → K) →ₗ[K] K) :
    Portable w f (fun a y i => L y (fun x => t a x i)) b := by
  intro i j
  obtain ⟨M,hb,he⟩ := h i j
  refine ⟨M,hb,fun a y k => ?_⟩
  have e : (∑ a', M a a' • (fun x => t a' x k)) = if k = i then (fun x => t a x j) else 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he]
    split <;> rfl
  have E := congrArg (L y) e
  simpa only [map_sum, map_smul, smul_eq_mul, apply_ite (L y), map_zero] using E

theorem index (h : Portable w f t b) (p : κ → ι) (hp : Function.Injective p) :
    Portable w f (fun a x k => t a x (p k)) b := by
  intro i j
  obtain ⟨M,hb,he⟩ := h (p i) (p j)
  refine ⟨M,hb,fun a x k => ?_⟩
  simpa only [hp.eq_iff] using he a x (p k)

theorem center [Fintype B] (h : Portable w f t b) (e : B ≃ A) :
    Portable w (fun a => f (e a)) (fun a => t (e a)) b := by
  intro i j
  obtain ⟨M,hb,he⟩ := h i j
  refine ⟨M.submatrix e e, fun a a' => hb (e a) (e a'), fun a x k => ?_⟩
  exact (e.sum_comp (fun a' => M (e a) a' * t a' x k)).trans (he _ _ _)

theorem zero (c : Tariff K) (f : A → ℝ) (b : ℝ) :
    Portable c.scalar f (fun _ (_ : X) (_ : ι) => 0) b :=
  fun _ _ => ⟨0,Ticket.zero _ _ _ _,by simp⟩

theorem single (c : Tariff K) [Subsingleton ι] (f : A → ℝ) (t : A → X → ι → K) :
    Portable c.scalar f t 0 := by
  intro i j
  refine ⟨1,Ticket.one _ _, fun a x k => ?_⟩
  simp [Matrix.one_apply, Subsingleton.elim k i, Subsingleton.elim j i]

theorem wire (c : Tariff K) (A : Type) [Fintype A] [DecidableEq A] (X : Type) :
    Portable c.scalar (fun _ : A => 0)
      (fun a (_ : X) i => if a = i then 1 else 0) 0 := by
  apply of_witness
  intro i j
  refine ⟨Matrix.of fun a a' => if a' = i then (if a = j then 1 else 0) else 0,
    fun a a' => ?_, fun a x k => ?_⟩
  · rw [Matrix.of_apply]
    split_ifs <;> simp
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.of_apply]

variable [Fintype B] {g : B → ℝ}

theorem prod (h : Portable c.scalar f t b) {u : B → Y → κ → K} {d : ℝ}
    (h' : Portable c.scalar g u d) :
    Portable c.scalar (fun a : A × B => f a.1 + g a.2)
      (fun a (x : X × Y) (i : ι × κ) => t a.1 x.1 i.1 * u a.2 x.2 i.2) (b+d) := by
  apply of_witness
  rintro ⟨i,i'⟩ ⟨j,j'⟩
  obtain ⟨M,hb,he⟩ := h i j
  obtain ⟨N,hb',he'⟩ := h' i' j'
  refine ⟨M ⊗ₖ N,hb.kronecker hb',?_⟩
  rintro ⟨a,a'⟩ ⟨x,x'⟩ ⟨k,k'⟩
  rw [Fintype.sum_prod_type]
  simp_rw [Matrix.kroneckerMap_apply, mul_mul_mul_comm (M _ _) (N _ _),
    ← Finset.mul_sum, ← Finset.sum_mul, he, he']
  simp only [Prod.mk.injEq, ite_and]
  split_ifs <;> simp

private theorem assoc {Z : Type} (M : Matrix Z A K) (N : Matrix A B K)
    (v : B → K) (z : Z) :
    (∑ x, (M * N) z x * v x) = ∑ a, M z a * ∑ x, N a x * v x := by
  simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

theorem change_center (h : Portable c.scalar f t b) (hna : ¬c.arch)
    {u : B → X → ι → K}
    {M : Matrix B A K} {N : Matrix A B K} {r s : ℝ}
    (hm : Ticket c.scalar f g M r) (hn : Ticket c.scalar g f N s)
    (fm : ∀ y x i, (∑ a, M y a * t a x i) = u y x i)
    (fn : ∀ a x i, (∑ y, N a y * u y x i) = t a x i) :
    Portable c.scalar g u (r+b+s) := by
  intro i j
  obtain ⟨D,hb,he⟩ := h i j
  refine ⟨M * D * N,(hm.mul hb hna).mul hn hna,fun y x k => ?_⟩
  rw [assoc _ _ (fun z => u z x k)]
  simp_rw [fn, assoc _ _ (fun a => t a x k), he]
  split
  · exact fm ..
  · simp

theorem tensor (h : Portable c.scalar f t b) (g : B → ℝ) (u : B → Y → K) :
    Portable c.scalar (fun a : A × B => f a.1 + g a.2)
      (fun a (x : X × Y) i => t a.1 x.1 i * u a.2 x.2) b := by
  have p := (h.prod (single c g (fun a x (_ : Unit) => u a x))).index
    (fun i => (i,())) (fun _ _ e => congrArg Prod.fst e)
  rwa [add_zero] at p

theorem wire_right [DecidableEq B] (c : Tariff K) (f : A → ℝ) (u : A → X → K) :
    Portable c.scalar (fun a : A × B => f a.1)
      (fun a x i => if a.2 = i then u a.1 x else 0) 0 := by
  have p := (((single c f (fun a x (_ : Unit) => u a x)).prod (wire c B Unit)).index
    (fun i => ((),i)) (fun _ _ e => congrArg Prod.snd e)).spectator (fun x => (x,()))
  simpa using p

/-- Transfer an entire matrix operation from the last index to the center.
This uses nonarchimedeanness (no loss on summation). -/
theorem transfer [Fintype ι] (h : Portable c.scalar f t b) (hna : ¬c.arch)
    (R : Matrix ι ι K) {r : ℝ} (hr : ∀ i j, c.scalar (R i j) ≤ ↑r) :
    ∃ M : Matrix A A K, Ticket c.scalar f f M (r+b) ∧
      ∀ a x i, (∑ a', M a a' * t a' x i) = ∑ j, R i j * t a x j := by
  choose D hb he using h
  -- Sum over target index inside, for cancellation with the evaluated index.
  refine ⟨∑ j, ∑ i, R i j • D i j,
    Ticket.sum hna (fun j _ => Ticket.sum hna (fun i _ => (hb i j).smul (hr i j))), ?_⟩
  intro a x k
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, he]
  simp

end Portable
end OAI.NumberTheory.BSD.C02
