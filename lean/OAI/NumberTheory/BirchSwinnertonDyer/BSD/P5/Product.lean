module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic
public import OAI.NumberTheory.BirchSwinnertonDyer.NProd

/-!
# Pricing products
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
open CategoryTheory Real Filter BSD.Bound

variable {ι C : Type*} [Category* C] [Preadditive C] [Price C]
variable {T : ι → ℝ} {X Y : ι → C}

private theorem price_list {K : Type*} {Z : C} (f : K → End Z) (s b : K → ℝ)
    (l : List K) (h : ∀ j ∈ l, price (f j) (s j) (b j)) :
    price ((l.map f).prod : End Z) (l.map s).sum (l.map b).sum := by
  induction l with
  | nil => simpa [End.one_def] using price_id Z
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,List.sum_cons,
      add_comm (s i),add_comm (b i)]
    exact price_comp (ih (fun j hj => h j (by simp [hj]))) (h i (by simp))

theorem price_nprod {K : Type*} {Z : C} {f : K → End Z} {s b : K → ℝ} {u : Finset K}
    (h : ∀ j ∈ u, price (f j) (s j) (b j)) :
    price (nprod u f) (∑ j ∈ u, s j) (∑ j ∈ u, b j) := by
  simpa [nprod] using price_list f s b u.toList (by simpa)

variable {J : ι → Type*} {F : ∀ i, J i → End (X i)} {R : Rate}

theorem Paid.nprod {a : Sigma J → ℝ}
    (h : Paid R (fun p => T p.1) a (fun p => F p.1 p.2)) (s : ∀ i, Finset (J i)) :
    Paid R T (fun i => ∑ j ∈ s i, a ⟨i,j⟩) (fun i => nprod (s i) (F i)) := by
  refine ⟨fun i => Finset.sum_nonneg (fun _ _ => h.nonneg _),fun M => ?_⟩
  obtain ⟨r,k,p,b⟩ := h.envelope M
  refine ⟨r,k,p,fun i => ?_⟩
  rw [Finset.sum_mul,Finset.sum_mul]
  exact price_nprod (fun j _ => b ⟨i,j⟩)

theorem Affordable.nprod_paid
    (h : Affordable R (fun p : Sigma J => T p.1) (fun p => F p.1 p.2))
    (s : ∀ i, Finset (J i)) :
    Paid R T (fun i => (s i).card) (fun i => nprod (s i) (F i)) := by
  simpa using Paid.nprod (F:=F) h.paid s

theorem nprod_subQ
    (h : Cheap (fun p : Sigma J => T p.1) (fun p => F p.1 p.2))
    {s : ∀ i, Finset (J i)}
    (sz : Sublin T (fun i => (s i).card)) :
    SubQ T (fun i => nprod (s i) (F i)) :=
  (Affordable.nprod_paid h s).subQ sz

theorem expLin_pow {n : ι → ℕ} (h : Lin T (fun i => n i)) (c : ℝ) :
    ExpLin T (fun i => c ^ n i) := by
  refine (Lin.const_mul |c| h).exp.of_le' (fun i => ?_)
  rw [abs_pow,mul_comm, exp_nat_mul]
  gcongr
  linarith [Real.add_one_le_exp |c|]

variable [∀ i, Fintype (J i)]

theorem expLin_card_finset (h : Lin T (fun i => Fintype.card (J i))) :
    ExpLin T (fun i => Fintype.card (Finset (J i))) := by
  simpa [Fintype.card_finset] using expLin_pow h 2

theorem nprod_neg_or {K Z : Type*} [Ring Z] (s : Finset K) (f : K → Z) :
    nprod s (fun j => - f j) = nprod s f ∨ nprod s (fun j => - f j) = - nprod s f := by
  unfold nprod
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rcases ih with h|h <;> simp [h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
