module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Crane

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Function DC

variable {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {t : Bar P S B} {X : Twist P S → Submodule R E}

local notation "D" => Twist P S

variable {F : Fabric R (Twist P S)} {η : E →ₗ[R] F.A} {g : t.Wind}
variable (c : t.Cast X F η) (h : t.Fueled X g)
include c h

namespace Cast

private lemma raise {I : Finset ℕ} (j : ℕ) (d) (nd : t.Null d)
    (out : ∀ i ∉ insert j I, 0 ≤ t.bed.w d i)
    (w : B) (hw : 0 ≤ w) (shift : 0 ≤ t.bed.w d j + w) (n : ℤ)
    (go : ∀ e, t.Null e → (∀ i ∉ I, 0 ≤ t.bed.w e i) →
      (∀ i, i ≠ j → t.bed.w e i = t.bed.w d i) →
      ∀ k, (k = n - 1 ∨ k = n ∧ t.bed.w e j = t.bed.w d j + w) →
      (F.w e).cx.Van k) :
    (F.w d).cx.Van n := by
  obtain ⟨a,b,ha,hb,m,p,q⟩ := h.ok.bed.split hw
  have step (x : P) (l : w ≤ t.bed.pole x) (k) (r : k=n-1 ∨ k=n ∧ t.bed.pole x = w) :
      (F.w (d + mark j x)).cx.Van k := by
    have same i (ij : i ≠ j) : t.bed.w (d+mark j x) i = t.bed.w d i := by
      simp [Bed.w_add,ij]
    apply go _ (nd.add (t.null_mark _ _)) _ same
    · simpa [Bed.w_add]
    intro i hi
    by_cases ij : i = j
    · subst i; simpa [Bed.w_add] using shift.trans (add_le_add le_rfl l)
    · rw [same i ij]
      exact out i (by simp [ij,hi])
  apply van_down ((c.covered h) j m) n (step a p.ge n (.inr ⟨rfl,p⟩))
    (step b q.ge n (.inr ⟨rfl,q⟩))
  rw [add_assoc, ← map_add]
  exact step _ (by rw [map_add,p,q]; exact le_add_of_nonneg_right hw) _ (.inl rfl)

lemma null_upper (I : Finset ℕ) : ∀ d, t.Null d →
    (∀ i ∉ I, 0 ≤ t.bed.w d i) → (F.w d).cx.AtMost I.card := by
  induction I using Finset.induction with
  | empty =>
    intro d nd out
    simpa using c.van d ⟨nd, by simpa using out⟩
  | @insert j I hj ih =>
    rw [Finset.card_insert_of_notMem hj]
    intro d nd out n hn
    apply raise c h j d nd out (- t.bed.w d j ⊔ 0) le_sup_right
      (neg_le_iff_add_nonneg'.mp le_sup_left)
    intro e ne ll _ k l
    exact ih e ne ll k (by rcases l with rfl|⟨rfl,-⟩ <;> omega)

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
private lemma zero (d) (hd : t.High d) {j} (hj : t.bed.w d j = 0) :
    (F.w d).cx.Van 0 := by
  have e : F.W d = ⊥ := by rw [← c.w_high d hd,h.zero j d hd hj,Submodule.map_bot]
  have : Subsingleton (F.W d) := by rw [e]; infer_instance
  have : Subsingleton ((F.w d).cx.cycles 0) := (F.Wcycles d).surjective.subsingleton
  exact ((F.w d).cx.mkH_surjective 0).subsingleton

private lemma lower_aux (I : Finset ℕ) : ∀ d, t.Null d →
    (∀ i ∉ I, 0 ≤ t.bed.w d i) → (∀ i ∈ I, t.bed.w d i ≤ 0) →
    ∀ n, (n < (I.card : ℤ) ∨ ∃ i ∉ I, t.bed.w d i = 0) → (F.w d).cx.Van n := by
  induction I using Finset.induction with
  | empty =>
    intro d nd out _ n hn
    have hd : t.High d := ⟨nd, by simpa using out⟩
    rcases lt_trichotomy n 0 with l|rfl|l
    · exact (c.pos.w d).atLeast n l
    · obtain ⟨j,e⟩ : ∃ j, t.bed.w d j = 0 := by simpa using hn
      exact zero c h d hd e
    exact c.van d hd n l
  | @insert j I hj ih =>
    rw [Finset.card_insert_of_notMem hj]
    intro d nd out neg n hn
    apply raise c h j d nd out (- t.bed.w d j)
      (neg_nonneg.mpr (neg j (Finset.mem_insert_self ..))) (by simp)
    intro e ne ll same k l
    apply ih e ne ll
    · intro i hi
      rw [same i (by rintro rfl; contradiction)]
      exact neg i (Finset.mem_insert_of_mem hi)
    rcases l with rfl | ⟨_,z⟩
    · rcases hn with l|⟨i,hi,v⟩
      · exact .inl (by omega)
      · simp at hi
        exact .inr ⟨i,hi.2,by rw [same i hi.1,v]⟩
    exact .inr ⟨j,hj,by rw [z,add_neg_cancel]⟩

lemma null_lower (I : Finset ℕ) (d) (nd : t.Null d)
    (neg : ∀ i ∈ I, t.bed.w d i ≤ 0) : (F.w d).cx.AtLeast I.card := by
  refine h.ok.bed.liftWide (fun e => (F.w e).cx.AtLeast I.card)
    ?_ d (I : Set ℕ)ᶜ (fun _ => 0)
    ((h.ok.bed.debts d).subset (fun _ i => i.2)) ?_
  · intro d i _ _ _ _ eq ih ik il n hn
    exact van_down ((c.covered h) i eq) n (ih _ hn) (ik _ hn) (il _ (by omega))
  · intro e eq same out n hn
    have ne : t.Null e := by unfold Null; rw [eq]; exact nd
    exact lower_aux c h I e ne out
      (fun i hi => by rw [same i (by simpa)]; exact neg i hi) n (.inl hn)

end Cast
end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
