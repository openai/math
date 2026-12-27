module
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.ENNReal.BigOperators

/-!
Motions of the grid respect a binary tree of residues (low bits first).
We encode this inductively (`Comb`) and prove a switching/averaging
lemma for any such tree.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
open scoped ENNReal

/-- A family of actions preserving some binary tree structure down to
singletons. At a step `e` pairs siblings, identifying them as the two
children of a given element of `β`. -/
inductive Comb {M : Type*} : ℕ → {α : Type} → (M → α → α) → Prop
| tip {α : Type} [Nonempty α] [Subsingleton α] (f) : @Comb _ 0 α f
| step {n} {α β : Type} {f : M → α → α} {g : M → β → β}
    (e : α ≃ β × Fin 2)
    (square : ∀ i x, (e (f i x)).1 = g i (e x).1)
    (inj : ∀ i, Function.Injective (f i))
    (next : Comb n g) : Comb (n+1) f

namespace Comb

variable {M : Type*} {α : Type} {n : ℕ} {f : M → α → α}

private lemma inj (h : Comb n f) (i : M) : Function.Injective (f i) := by
  cases h with
  | tip => exact fun _ _ _ => Subsingleton.elim _ _
  | step _ _ hi => exact hi i

lemma transfer (h : Comb n f) {β : Type} {g : M → β → β}
    (d : β ≃ α) (hd : ∀ i x, d (g i x) = f i (d x)) : Comb n g := by
  cases h with
  | tip =>
    let := d.nonempty_congr.mpr inferInstance
    let := d.subsingleton_congr.mpr inferInstance
    exact tip g
  | step e he hi next =>
    refine step (d.trans e) ?_ (fun i x y h => ?_) next
    · simp [hd, he]
    · apply d.injective
      apply hi i
      rw [← hd, ← hd, h]

private lemma pull (h : Comb n f) {N : Type*} (k : N → M) :
    Comb n (fun i => f (k i)) := by
  induction h with
  | tip => exact tip _
  | step e he hi next ih =>
    exact step e (fun i => he (k i)) (fun i => hi (k i)) ih

/-- Under a triangular product, using outer levels first to resolve
the base and deeper levels to resolve the fiber. -/
lemma skew (h : Comb n f) {β : Type} {g : M × α → β → β} {m}
    (h' : Comb m g) :
    Comb (n+m) (fun i (x : α × β) => (f i x.1, g (i,x.1) x.2)) := by
  induction h' with
  | @tip β _ _ g =>
    let d : α × β ≃ α :=
      ⟨Prod.fst, fun x => (x,Classical.ofNonempty), fun _ => Prod.ext rfl (Subsingleton.elim _ _),
        fun _ => rfl⟩
    exact h.transfer d fun _ _ => rfl
  | @step m β γ g g' e he hi next ih =>
    let d : α × β ≃ (α × γ) × Fin 2 :=
      ((Equiv.refl _).prodCongr e).trans (Equiv.prodAssoc ..).symm
    refine step d ?_ ?_ ih
    · exact fun i x => Prod.ext rfl (he (i,x.1) x.2)
    rintro i ⟨x,b⟩ ⟨y,c⟩ hxy
    obtain rfl : x = y := h.inj i (congrArg Prod.fst hxy)
    exact Prod.ext rfl (hi _ (congrArg Prod.snd hxy))

private lemma product (h : Comb n f) {β : Type} {g : M → β → β} {m}
    (h' : Comb m g) :
    Comb (n+m) (fun i (x : α × β) => (f i x.1, g i x.2)) :=
  h.skew (h'.pull Prod.fst)

lemma fin {k} (g : Fin k → M → α → α) (h : ∀ i, Comb n (g i)) :
    Comb (k*n) (fun m (x : Fin k → α) i => g i m (x i)) := by
  induction k with
  | zero => rw [zero_mul]; exact tip _
  | succ k ih =>
    rw [Nat.succ_mul, add_comm]
    refine ((h 0).product (ih (fun i => g i.succ) (fun i => h _))).transfer
      (Fin.consEquiv (fun _ => α)).symm ?_
    exact fun _ _ => rfl

lemma cyclic (n : ℕ) (g : M → Fin (2^n)) :
    Comb n (fun i x => x + g i) := by
  induction n with
  | zero =>
    let : Subsingleton (Fin (2^0)) := inferInstanceAs (Subsingleton (Fin 1))
    exact tip _
  | succ n ih =>
    let d : Fin (2^(n+1)) ≃ Fin (2^n) × Fin 2 :=
      (finCongr (pow_succ' 2 n)).trans
        (finProdFinEquiv.symm.trans (Equiv.prodComm ..))
    refine step d ?_ (fun _ => add_left_injective _) (ih (fun i => (d (g i)).1))
    intro i x
    apply Fin.ext
    rw [Fin.val_add]
    change (x + g i).val % (2^n) =
      (x.val % (2^n) + (g i).val % (2^n)) % (2^n)
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ n))]
    exact Nat.add_mod _ _ _

lemma triangular (d : ℕ)
    (v : M → (Fin d → Fin (2^n)) → (Fin d → Fin (2^n)))
    (hv : ∀ m x y i, (∀ j < i, x j = y j) → v m x i = v m y i) :
    Comb (d*n) (fun m x i => x i + v m x i) := by
  induction d with
  | zero => rw [zero_mul]; exact tip _
  | succ d ih =>
    rw [Nat.succ_mul]
    let more (x : Fin d → Fin (2^n)) : Fin (d+1) → Fin (2^n) := Fin.snoc x 0
    let u m x (i : Fin d) := v m (more x) i.castSucc
    have hu : ∀ m x y i, (∀ j < i, x j = y j) → u m x i = u m y i := by
      intro m x y i h
      apply hv
      refine Fin.lastCases (by intro; simp [more]) ?_
      intro j h'
      simpa [more] using h j (Fin.castSucc_lt_castSucc_iff.mp h')
    let s (p : M × (Fin d → Fin (2^n))) := v p.1 (more p.2) (Fin.last d)
    refine ((ih u hu).skew (cyclic n s)).transfer
      ((Fin.snocEquiv _).symm.trans (Equiv.prodComm ..)) ?_
    intro m x
    have h (i : Fin (d+1)) : v m x i = v m (more (Fin.init x)) i := by
      apply hv
      refine Fin.lastCases (fun e => ((Fin.le_last i).not_gt e).elim) ?_
      intro j _
      simp [more,Fin.init]
    exact Prod.ext (funext (fun i => congrArg (_ + ·) (h i.castSucc)))
      (congrArg (_ + ·) (h (Fin.last d)))

universe u

variable {D : Type u} {β : Type}

private lemma siblings (e : α ≃ β × Fin 2) {f : α → α} {g : β → β}
    (sq : ∀ x, (e (f x)).1 = g (e x).1) (inj : Function.Injective f)
    (P : α → D) (op : D → D → D) (hc : ∀ x y, op x y = op y x)
    (b : β) :
    op (P (f (e.symm (b,0)))) (P (f (e.symm (b,1)))) =
      op (P (e.symm (g b,0))) (P (e.symm (g b,1))) := by
  let x := fun i => (e (f (e.symm (b,i)))).2
  have ex i : f (e.symm (b,i)) = e.symm (g b, x i) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext (by simp [sq]) rfl
  have h : x 0 ≠ x 1 := by
    intro E
    have : (0 : Fin 2) = 1 := by
      refine congrArg Prod.snd (show (b,(0:Fin 2)) = (b,1) from e.symm.injective (inj ?_))
      rw [ex, ex 1, E]
    omega
  rw [ex, ex 1]
  rcases show (x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 0) by omega with h | h
  · rw [h.1,h.2]
  · rw [h.1,h.2,hc]

variable (op : Bool → D → D → D) (w : D → ℝ) (fee : M → D → D → ℝ≥0∞)

private lemma pick_bool [Fintype α] [Fintype β] (e : α ≃ β × Fin 2) {a c : ℝ}
    (hw : ∀ x y, w (op false x y) + w (op true x y) ≤ w x + w y + 2*c)
    (P : α → D) (h : ∑ x, w (P x) ≤ Fintype.card α * a) :
    ∃ v, ∑ b, w (op v (P (e.symm (b,0))) (P (e.symm (b,1)))) ≤ Fintype.card β * (a+c) := by
  have h' := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => hw (P (e.symm (b,0))) (P (e.symm (b,1))))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.card_congr e,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
  simp_rw [Fin.sum_univ_two] at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h'
  have h'' := h'.trans (add_le_add h le_rfl)
  by_contra! hg
  apply (add_lt_add (hg false) (hg true)).not_ge
  refine h''.trans ?_
  rw [mul_assoc, ← mul_add, ← mul_add, ← mul_add, two_mul]

/-- Switch the whole level synchronously to decide the operation at each
parent. The decision only concerns mean `w`; the `fee` doubles regardless. -/
lemma switch {c : ℝ}
    (hcomm : ∀ v x y, op v x y = op v y x)
    (hw : ∀ x y, w (op false x y) + w (op true x y) ≤ w x + w y + 2*c)
    (hf : ∀ i v x y z t, fee i (op v x y) (op v z t) ≤ fee i x z + fee i y t)
    (width : D → ℝ → Prop)
    (step_width : ∀ v x y g, width x g → width y g → width (op v x y) (g+1))
    (tree : Comb n f) [ft : Fintype α] (P : α → D) {a : ℝ} {b : ℝ≥0∞}
    (h : ∑ x, w (P x) ≤ Fintype.card α * a) (j : ∀ i x, fee i (P x) (P (f i x)) ≤ b)
    {g : ℝ} (hp : ∀ x, width (P x) g) :
    ∃ d, w d ≤ a + n*c ∧ width d (g+n) ∧ ∀ i, fee i d d ≤ 2^n * b := by
  induction tree generalizing ft a b g with
  | @tip α _ _ f =>
    let : Unique α := ⟨⟨Classical.ofNonempty⟩,fun _ => Subsingleton.elim _ _⟩
    refine ⟨P default, by simpa using h, by simpa using hp default, ?_⟩
    intro i
    simpa [Subsingleton.elim (f i default) default] using j i default
  | @step n α β f g' e sq inj next ih =>
    let : Fintype β := Fintype.ofInjective (fun y => e.symm (y,0))
      (fun _ _ h => congrArg Prod.fst (e.symm.injective h))
    obtain ⟨v,hv⟩ := pick_bool op w e hw P h
    let Q y := op v (P (e.symm (y,0))) (P (e.symm (y,1)))
    have j' i y : fee i (Q y) (Q (g' i y)) ≤ 2*b := by
      dsimp [Q]
      rw [← siblings e (sq i) (inj i) P _ (hcomm v) y, two_mul]
      exact (hf ..).trans (add_le_add (j ..) (j ..))
    obtain ⟨d,hd,hp',hd'⟩ := ih Q hv j' (fun y => step_width _ _ _ _ (hp _) (hp _))
    refine ⟨d,?_,?_,?_⟩
    · rwa [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _) c, ← add_assoc]
    · rwa [Nat.cast_succ,add_comm _ (1:ℝ), ← add_assoc]
    · rwa [pow_succ,mul_assoc]

end Comb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
