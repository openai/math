module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain

/-!
# Accounting steps

`Paid R T n F` is affordability with a multiplicative allowance `n` on both log
radius and loss. For instance, to show `SubQ` it suffices to show `Paid .lin` with
a `Sublin`-rate allowance. This aids accounting for nested computations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real BSD.Bound
namespace BSD.P5

variable {ι κ C : Type*} [Category* C] [Preadditive C] [Price C]
variable {X Y Z : ι → C} {T m n : ι → ℝ} {F G : ∀ i, X i ⟶ Y i} {R : Rate}

structure Paid (R : Rate) (T n : ι → ℝ) (F : ∀ i, X i ⟶ Y i) : Prop where
  nonneg : ∀ i, 0 ≤ n i
  envelope : ∀ M : ℝ, ∃ s : ℝ → ℝ, R.Allows id s ∧ (∀ t, 0 ≤ s t) ∧
    ∀ i, price (F i) (n i * s (T i)) (n i * exp (-M * pace (T i)))

theorem Affordable.paid (h : Affordable R T F) : Paid R T (fun _ => 1) F :=
  ⟨fun _ => zero_le_one, by simpa using h.envelope⟩


namespace Paid

theorem reindex (h : Paid R T n F) (r : κ → ι) :
    Paid R (fun j => T (r j)) (fun j => n (r j)) (fun j => F (r j)) := by
  refine ⟨fun _ => h.nonneg _, fun M => ?_⟩
  obtain ⟨s,k,p,b⟩ := h.envelope M
  exact ⟨s,k,p,fun _ => b _⟩

theorem congr (h : Paid R T n F) (eq : ∀ i, F i = G i) : Paid R T n G :=
  funext eq ▸ h

theorem mono (h : Paid R T n F) (le : ∀ i, n i ≤ m i) : Paid R T m F := by
  refine ⟨fun i => (h.nonneg i).trans (le i), fun M => ?_⟩
  obtain ⟨s,k,p,b⟩ := h.envelope M
  exact ⟨s,k,p,fun i => price_mono (b i)
    (mul_le_mul_of_nonneg_right (le i) (p _))
    (mul_le_mul_of_nonneg_right (le i) (exp_pos _).le)⟩

theorem id (X : ι → C) : Paid R T (fun _ => 0) (fun i => 𝟙 (X i)) :=
  ⟨fun _ => le_rfl,fun _ => ⟨_,.const _ _ 0, fun _ => le_rfl,fun i => by simpa using price_id (X i)⟩⟩

theorem neg (h : Paid R T n F) : Paid R T n (fun i => -F i) := by
  refine ⟨h.nonneg,fun M => ?_⟩
  obtain ⟨s,k,p,b⟩ := h.envelope M
  exact ⟨s,k,p,fun i => price_neg (b i)⟩

theorem comp {G : ∀ i, Y i ⟶ Z i} (h : Paid R T n F) (h' : Paid R T m G) :
    Paid R T (fun i => n i + m i) (fun i => F i ≫ G i) := by
  refine ⟨fun i => add_nonneg (h.nonneg _) (h'.nonneg _), fun M => ?_⟩
  obtain ⟨s,k,p,b⟩ := h.envelope M
  obtain ⟨s',k',p',b'⟩ := h'.envelope M
  refine ⟨_,k.add k',fun _ => add_nonneg (p _) (p' _),fun i => ?_⟩
  rw [add_mul,add_mul]
  exact price_mono (price_comp (b i) (b' i)) (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (p' _)) (h.nonneg _))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (p _)) (h'.nonneg _))) le_rfl

theorem add (h : Paid R T n F) (h' : Paid R T m G) :
    Paid R T (fun i => n i + m i + 1) (fun i => F i + G i) := by
  refine ⟨fun i => add_nonneg (add_nonneg (h.nonneg _) (h'.nonneg _)) zero_le_one, fun M => ?_⟩
  obtain ⟨s,k,p,b⟩ := h.envelope M
  obtain ⟨s',k',p',b'⟩ := h'.envelope M
  refine ⟨_,(k.add k').add (.const _ _ 1),fun _ =>
    add_nonneg (add_nonneg (p _) (p' _)) zero_le_one,fun i => ?_⟩
  refine price_mono (price_add (b i) (b' i) ?_) le_rfl ?_
  · have sn := p (T i)
    have sn' := p' (T i)
    have hn := h.nonneg i
    have hm := h'.nonneg i
    calc
      _ ≤ 2 * exp ((n i + m i) * (s (T i) + s' (T i))) := by
        rw [two_mul]
        gcongr <;> linarith
      _ ≤ exp 1 * exp ((n i + m i) * (s (T i) + s' (T i))) := by
        gcongr
        linarith [Real.add_one_le_exp 1]
      _ ≤ _ := by rw [←exp_add,exp_le_exp]; linarith
  · rw [←add_mul]
    gcongr 1
    exact le_add_of_nonneg_right zero_le_one

theorem sub (h : Paid R T n F) (h' : Paid R T m G) :
    Paid R T (fun i => n i + m i + 1) (fun i => F i - G i) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem cases (p : ι → Prop)
    (h : Paid R (fun i : {i // p i} => T i) (fun i => n i) (fun i => F i))
    (h' : Paid R (fun i : {i // ¬p i} => T i) (fun i => n i) (fun i => F i)) :
    Paid R T n F := by
  have hn (i) : 0 ≤ n i := by
    by_cases hi : p i
    · exact h.nonneg ⟨i,hi⟩
    exact h'.nonneg ⟨i,hi⟩
  refine ⟨hn,fun M => ?_⟩
  obtain ⟨s,k,g,b⟩ := h.envelope M
  obtain ⟨s',k',g',b'⟩ := h'.envelope M
  refine ⟨_,k.add k',fun _ => add_nonneg (g _) (g' _),fun i => ?_⟩
  by_cases hi : p i
  · exact price_mono (b ⟨i,hi⟩)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (g' _)) (hn i)) le_rfl
  exact price_mono (b' ⟨i,hi⟩)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (g _)) (hn i)) le_rfl

theorem affordable_of_mul (h : Paid R T n F) {R' : Rate}
    (hn : ExpLin T n)
    (mul : ∀ s, R.Allows T s → R'.Allows T (fun i => n i * s i)) :
    Affordable R' T F := by
  intro M
  obtain ⟨M',hM⟩ := allocation hn M
  obtain ⟨s,k,_,b⟩ := h.envelope M'
  exact ⟨_,mul _ (k.comp T), fun i => price_mono (b i) le_rfl (hM i)⟩

theorem mild (h : Paid R T n F) (hn : Poly T n) : Mild T F :=
  h.affordable_of_mul hn.expLin fun _ hs => hn.mul hs.poly

theorem subQ (h : Paid .lin T n F) (hn : Sublin T n) : SubQ T F :=
  h.affordable_of_mul hn.lin.expLin fun _ hs => hn.mul_lin hs

end Paid

theorem Rate.Allows.const_mul (h : R.Allows T m) (c : ℝ) :
    R.Allows T (fun i => c * m i) := by
  cases R
  · exact Lin.const_mul _ h
  · exact Subquad.const_mul h _
  · exact (Poly.const _ _).mul h

theorem Paid.affordable (h : Paid R T n F) (hn : ∃ c, ∀ i, n i ≤ c) :
    Affordable R T F := by
  obtain ⟨c,le⟩ := hn
  exact (h.mono le).affordable_of_mul (.const _ _) fun _ hs => hs.const_mul _

theorem price_chain {N : ℕ} {V : Fin (N+1) → C} {f : ∀ j : Fin N, V (src j) ⟶ V (tgt j)}
    {s b : Fin N → ℝ} (h : ∀ j, price (f j) (s j) (b j)) :
    price (chain f) (∑ j, s j) (∑ j, b j) := by
  induction N with
  | zero => simpa using price_id (V fstV)
  | succ n ih =>
    rw [chain_cons, sum_tgt s, sum_tgt b]
    exact price_comp (h _) (ih (fun j => h (tgt j)))

section Chain
variable {N : ι → ℕ} {V : ∀ i, Fin (N i+1) → C}
variable {f : ∀ i (j : Fin (N i)), V i (src j) ⟶ V i (tgt j)}

theorem Paid.chain {a : (Σ i, Fin (N i)) → ℝ}
    (h : Paid R (fun p => T p.1) a (fun p => f p.1 p.2)) :
    Paid R T (fun i => ∑ j, a ⟨i,j⟩) (fun i => BSD.chain (f i)) := by
  refine ⟨fun i => Finset.sum_nonneg fun _ _ => h.nonneg _,fun M => ?_⟩
  obtain ⟨s,k,g,b⟩ := h.envelope M
  refine ⟨s,k,g,fun i => ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul]
  exact price_chain (fun j => b ⟨i,j⟩)

theorem Affordable.chain_paid
    (h : Affordable R (fun p : Σ i, Fin (N i) => T p.1) (fun p => f p.1 p.2)) :
    Paid R T (fun i => N i) (fun i => chain (f i)) := by
  simpa using Paid.chain (f:=f) h.paid

theorem Affordable.chain
    (h : Affordable R (fun p : Σ i, Fin (N i) => T p.1) (fun p => f p.1 p.2))
    (len : ∃ c : ℕ, ∀ i, N i ≤ c) :
    Affordable R T (fun i => BSD.chain (f i)) := by
  obtain ⟨c,hc⟩ := len
  exact (Affordable.chain_paid (f:=f) h).affordable ⟨c, fun i => by exact_mod_cast hc i⟩

theorem Affordable.chain_subQ
    (h : Cheap (fun p : Σ i, Fin (N i) => T p.1) (fun p => f p.1 p.2))
    (len : Sublin T (fun i => N i)) :
    SubQ T (fun i => BSD.chain (f i)) :=
  (Affordable.chain_paid (f:=f) h).subQ len

theorem Affordable.chain_mild
    (h : Mild (fun p : Σ i, Fin (N i) => T p.1) (fun p => f p.1 p.2))
    (len : Poly T (fun i => N i)) :
    Mild T (fun i => BSD.chain (f i)) :=
  (Affordable.chain_paid (f:=f) h).mild len

theorem Ordinary.chain
    (h : Ordinary (fun p : Σ i, Fin (N i) => T p.1) (fun p => f p.1 p.2))
    (len : Poly T (fun i => N i)) :
    Ordinary T (fun i => BSD.chain (f i)) := by
  rw [ordinary_iff_pad]
  let r (p : Σ q : ι × ℝ, Fin (N q.1)) : Σ i, Fin (N i) := ⟨_,p.2⟩
  exact Affordable.chain_mild ((h.reindex r).mild ((lin_padded _).poly.comp Sigma.fst))
    ((len.comp Prod.fst).mono (lin_padded _).poly)

end Chain

section End

theorem price_map_prod {X : C} {M : Type*} [CommMonoid M] (φ : M →* End X)
    {a : κ → M} {s b : κ → ℝ} {u : Finset κ}
    (h : ∀ i ∈ u, price (φ (a i)) (s i) (b i)) :
    price (φ (∏ i ∈ u, a i)) (∑ i ∈ u, s i) (∑ i ∈ u, b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa [End.one_def] using price_id X
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi,mul_comm, map_mul, End.mul_def, Finset.sum_insert hi,
      Finset.sum_insert hi]
    exact price_comp (h i (Finset.mem_insert_self ..)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem price_noncommProd {X : C} {a : κ → End X} {s b : κ → ℝ} {u : Finset κ}
    (h : ∀ i ∈ u, price (a i) (s i) (b i)) {comm} :
    price (u.noncommProd a comm : End X) (∑ i ∈ u, s i) (∑ i ∈ u, b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa [End.one_def] using price_id X
  | @insert i u hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, End.mul_def, Finset.sum_insert hi,
      Finset.sum_insert hi, add_comm (s i), add_comm (b i)]
    exact price_comp (ih fun j hj => h _ (Finset.mem_insert_of_mem hj)) (h i (Finset.mem_insert_self ..))

variable {K : ι → Type*} [∀ i, Fintype (K i)] {c : Sigma K → ℝ}

theorem Paid.collect {A B : Sigma K → C} {G : ∀ j, A j ⟶ B j}
    (h : Paid R (fun p => T p.1) c G)
    (asm : ∀ i (s b : K i → ℝ),
      (∀ j, price (G ⟨i,j⟩) (s j) (b j)) → price (F i) (∑ j, s j) (∑ j, b j)) :
    Paid R T (fun i => ∑ j, c ⟨i,j⟩) F := by
  refine ⟨fun i => Finset.sum_nonneg (fun _ _ => h.nonneg _),fun M => ?_⟩
  obtain ⟨s,k,g,p⟩ := h.envelope M
  refine ⟨s,k,g,fun i => ?_⟩
  rw [Finset.sum_mul,Finset.sum_mul]
  exact asm i _ _ (fun j => p ⟨i,j⟩)

theorem Paid.map_prod {M : ι → Type*} [∀ i, CommMonoid (M i)]
    (φ : ∀ i, M i →* End (X i)) {f : ∀ i, K i → M i}
    (h : Paid R (fun p => T p.1) c (fun p => φ p.1 (f p.1 p.2))) :
    Paid R T (fun i => ∑ j, c ⟨i,j⟩) (fun i => φ i (∏ j, f i j)) :=
  h.collect fun _ _ _ p => price_map_prod _ fun j _ => p j

theorem Paid.noncommProd {f : ∀ i, K i → End (X i)}
    (h : Paid R (fun p => T p.1) c (fun p => f p.1 p.2))
    {comm : ∀ i, ((Finset.univ : Finset (K i)) : Set (K i)).Pairwise
      (Function.onFun Commute (f i))} :
    Paid R T (fun i => ∑ j, c ⟨i,j⟩)
      (fun i => (Finset.univ.noncommProd (f i) (comm i) : End (X i))) :=
  h.collect fun _ _ _ p => price_noncommProd fun j _ => p j

end End
end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
