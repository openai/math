module

public import OAI.Geometry.Langlands.EF.XorCore
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Volume calculus for finite covers
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

variable {L : Type} [AddGroup L] [Finite L]
variable {α β γ : Type} [Bits α] [Bits β] [Bits γ]
variable {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Bits (A i)] {m n : ℕ}

private def pull (f : α → β) (h : Rewire f) (F : Factor β) : Factor α :=
  ⟨fun x => F.arg (f x), F.rewire.comp h, F.tab, F.small⟩

private theorem pair_sum {α β L : Type} [Finite α] [Finite β] [Finite L]
    (f : (L → α × β) → ℤ) :
    ∑ᶠ x, f x = ∑ᶠ x : L → α, ∑ᶠ y : L → β, f (fun i => (x i, y i)) := by
  let := Fintype.ofFinite (L → α)
  let := Fintype.ofFinite (L → β)
  let := Fintype.ofFinite (L → α × β)
  let e : ((L → α) × (L → β)) ≃ (L → α × β) :=
    ⟨fun x i => (x.1 i,x.2 i), fun x => (fun i => (x i).1, fun i => (x i).2),
      fun _ => rfl, fun _ => rfl⟩
  simp_rw [finsum_eq_sum_of_fintype]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

theorem XV.mono {T : (L → α) → ℤ} (h : XV m T) (le : m ≤ n) : XV n T := by
  obtain ⟨H, i, V, j, F, c, e⟩ := h
  exact ⟨H, i, V, j, F, c.trans le, e⟩

theorem XV.one : XV 0 (fun _ : L → α => 1) := by
  classical
  exact ⟨Unit, inferInstance, Empty, inferInstance, Empty.elim, by simp, by
    simp [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]⟩

theorem XV.trace {T : (L → α × β) → ℤ} (h : XV n T) :
    XV (n + width β) (fun x : L → α => ∑ᶠ y : L → β, T (fun i => (x i,y i))) := by
  obtain ⟨H, _, V, _, F, c, e⟩ := h
  let g (x : L → α × β × H) (i : L) := (((x i).1,(x i).2.1),(x i).2.2)
  have hg : Rewire g :=
    .pi fun i => Rewire.comp
      (.pair (.pair .fst (.comp .fst .snd)) (.comp .snd .snd)) (.eval i)
  refine ⟨β × H, inferInstance, V, inferInstance, fun v => pull g hg (F v),
    by rw [width_prod]; omega, fun x => ?_⟩
  conv => rhs; rw [pair_sum]
  simp_rw [e]
  rfl

theorem XV.mul {S T : (L → α) → ℤ} (h : XV m S) (h' : XV n T) :
    XV (m+n) (fun x => S x * T x) := by
  obtain ⟨H, _, V, _, F, c, e⟩ := h
  obtain ⟨H', _, V', _, F', c', e'⟩ := h'
  let g (x : L → α × H × H') (i : L) := ((x i).1,(x i).2.1)
  let g' (x : L → α × H × H') (i : L) := ((x i).1,(x i).2.2)
  have hg : Rewire g :=
    .pi fun i => Rewire.comp (.pair .fst (.comp .fst .snd)) (.eval i)
  have hg' : Rewire g' :=
    .pi fun i => Rewire.comp (.pair .fst (.comp .snd .snd)) (.eval i)
  refine ⟨H × H', inferInstance, V ⊕ V', inferInstance,
    Sum.elim (pull g hg ∘ F) (pull g' hg' ∘ F'),
    by rw [width_prod, Nat.card_sum]; omega, fun x => ?_⟩
  conv => rhs; rw [pair_sum]
  let := Fintype.ofFinite L
  let := Fintype.ofFinite (L → H)
  let := Fintype.ofFinite (L → H')
  let := Fintype.ofFinite V
  let := Fintype.ofFinite V'
  simp_rw [e, e', finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.mul_sum,
    finprod_eq_prod_of_fintype, Fintype.prod_sum_type, Finset.prod_mul_distrib]
  rfl

theorem XV.finprod {T : ι → (L → α) → ℤ} {n : ι → ℕ} (h : ∀ i, XV (n i) (T i)) :
    XV (∑ᶠ i, n i) (fun x => ∏ᶠ i, T i x) := by
  classical
  let := Fintype.ofFinite ι
  simp_rw [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using (XV.one (L := L) (α := α))
  | @insert i s hi ih => simpa [hi] using (h i).mul ih

theorem XV.rewireGlobal {T : (L → β) → ℤ} (h : XV n T)
    {f : (L → α) → L → β} (hr : Rewire f)
    (he : ∀ x l i, f (fun j => x (l+j)) i = f x (l+i)) :
    XV n (fun x => T (f x)) := by
  obtain ⟨H, _, V, _, F, c, e⟩ := h
  let g (x : L → α × H) (i : L) := (f (fun j => (x j).1) i,(x i).2)
  have hg : Rewire g :=
    .pi fun i => .pair
      (.comp (.eval i) (hr.comp (.pi fun j => .comp .fst (.eval j))))
      (.comp .snd (.eval i))
  refine ⟨H, inferInstance, V, inferInstance, fun v => pull g hg (F v), c, fun x => ?_⟩
  simp only [e,pull,Factor.eval,g,he]

theorem XV.rewire {T : (L → β) → ℤ} (h : XV n T) {f : α → β} (hr : Rewire f) :
    XV n (fun x => T (fun i => f (x i))) :=
  h.rewireGlobal (.pi fun i => hr.comp (.eval i)) (fun _ _ _ => rfl)

theorem XV.comp {T : (L → β) → ℤ} (h : XV m T)
    {f : (L → α) → L → β} (hf : XC n f) :
    XV (m+n) (fun x => T (f x)) :=
  (hf.run (γ := Unit) (h.rewire .snd)).rewire (.pair (.const ()) .id)

namespace XC

variable {f : (L → α) → L → β}

theorem mono (h : XC m f) (le : m ≤ n) : XC n f :=
  ⟨fun ht => (h.run ht).mono (by omega)⟩

theorem comp {g : (L → β) → L → γ} (hg : XC m g) (hf : XC n f) :
    XC (m+n) (fun x => g (f x)) :=
  ⟨fun ht => (hf.run (hg.run ht)).mono (by omega)⟩

theorem rewire {f : α → β} (hr : Rewire f) :
    XC 0 (fun x : L → α => fun i => f (x i)) :=
  ⟨fun ht => ht.rewire (.pair .fst (hr.comp .snd))⟩

theorem id : XC 0 (fun x : L → α => x) := rewire .id

theorem const (b : β) : XC 0 (fun _ : L → α => fun _ => b) := rewire (.const b)

theorem fst : XC 0 (fun x : L → α × β => fun i => (x i).1) := rewire .fst

theorem snd : XC 0 (fun x : L → α × β => fun i => (x i).2) := rewire .snd

theorem eval (j : ι) : XC 0 (fun x : L → ∀ i, A i => fun l => x l j) :=
  rewire (.eval j)

theorem shift (j : L) : XC 0 (fun x : L → α => fun i => x (i+j)) :=
  ⟨fun ht => ht.rewireGlobal
    (.pi fun i => .pair (.comp .fst (.eval i)) (.comp .snd (.eval (i+j))))
    (fun _ _ _ => by simp only [add_assoc])⟩

theorem rewireShift {f : (L → α) → β} (hr : Rewire f) :
    XC 0 (fun x => fun i => f (fun j => x (i+j))) :=
  ⟨fun ht => ht.rewireGlobal
    (.pi fun i => .pair (.comp .fst (.eval i))
      (hr.comp (.pi fun j => .comp .snd (.eval (i+j)))))
    (fun _ _ _ => by simp only [add_assoc])⟩

theorem pair {g : (L → α) → L → γ} (hf : XC m f) (hg : XC n g) :
    XC (m+n) (fun x i => (f x i,g x i)) := by
  constructor
  intro δ _ k T ht
  have h₁ := hf.run (ht.rewire (f := fun x : (δ × γ) × β => (x.1.1,x.2,x.1.2))
    (.pair (.comp .fst .fst) (.pair .snd (.comp .snd .fst))))
  have h₂ := hg.run (h₁.rewire (f := fun x : (δ × α) × γ => ((x.1.1,x.2),x.1.2))
    (.pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst)))
  exact (h₂.mono (show k+m+n ≤ k+(m+n) by omega)).rewire (.pair .id .snd)

theorem pi {f : (i : ι) → (L → α) → L → A i} {n : ι → ℕ}
    (hf : ∀ i, XC (n i) (f i)) :
    XC (∑ᶠ i, n i) (fun x l i => f i x l) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ g : (L → α) → L → ∀ i, A i,
      XC (∑ i ∈ s, n i) g ∧ ∀ x l i, i ∈ s → g x l i = f i x l := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨_, const (bits.symm (fun _ => false)), by simp⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨g,hg,e⟩ := ih
      have hr : Rewire (fun x : A i × (∀ j, A j) => Function.update x.2 i x.1) := by
        refine Rewire.pi (fun j => ?_)
        by_cases h : j = i
        · subst j
          simp only [Function.update_self]
          exact .fst
        · simp only [Function.update_of_ne h]
          exact .comp (.eval j) .snd
      refine ⟨_, ((rewire hr).comp ((hf i).pair hg)).mono (by omega),
        fun x l j hj => ?_⟩
      by_cases h : j = i
      · subst j
        rw [Function.update_self]
      · rw [Function.update_of_ne h]
        exact e x l j ((Finset.mem_insert.mp hj).resolve_left h)
  obtain ⟨g,hg,e⟩ := aux Finset.univ
  have he : (fun x l i => f i x l) = g :=
    funext fun x => funext fun l => funext fun i => (e x l i (Finset.mem_univ i)).symm
  rw [he,finsum_eq_sum_of_fintype]
  exact hg

end XC

theorem XV.toTV {T : (L → α) → ℤ} (h : XV n T) : TV (Nat.card L * n) T := by
  obtain ⟨H, _, V, _, F, c, e⟩ := h
  let g (l : L) (x : (L → α) × (L → H)) (j : L) := (x.1 (l+j),x.2 (l+j))
  have hg (l) : Rewire (g l) :=
    .pi fun j => .pair (.comp (.eval _) .fst) (.comp (.eval _) .snd)
  refine tv_iff.mpr ⟨L → H, inferInstance, L × V, inferInstance,
    fun p => pull _ (hg p.1) (F p.2), ?_, fun x => ?_⟩
  · rw [width_fun,Nat.card_prod, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ c
  · let := Fintype.ofFinite L
    let := Fintype.ofFinite V
    simp_rw [e, finprod_eq_prod_of_fintype, Fintype.prod_prod_type]
    rfl

theorem XV.ofTV {T : α → ℤ} (h : TV n T) :
    XV n (fun x : L → α => ∏ᶠ l : L, T (x l)) := by
  obtain ⟨H, _, V, _, F, c, e⟩ := tv_iff.mp h
  refine ⟨H, inferInstance, V, inferInstance, fun v => pull _ (.eval 0) (F v), c, fun x => ?_⟩
  classical
  let := Fintype.ofFinite L
  let := Fintype.ofFinite H
  simp only [e, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_sum,
    Factor.eval,pull,add_zero]


private theorem replicate {ι Y H : Type} [Finite ι] [Finite Y] [Finite H]
    (T : ι → H → ℤ) (r : ι → H → Y) (x : ι → Y)
    (h : ∀ i (t : Y → ℤ), t (x i) = ∑ᶠ b, T i b * t (r i b))
    (t : (ι → Y) → ℤ) :
    t x = ∑ᶠ b : ι → H, (∏ᶠ i, T i (b i)) * t (fun i => r i (b i)) := by
  classical
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite H
  let := Fintype.ofFinite ι
  have aux (x : ι → Y) :
      t x = ∑ y : ι → Y, (∏ i, iv (x i = y i)) * t y := by
    rw [Finset.sum_eq_single x]
    · simp [iv]
    · intro y _ ne
      obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! hn; exact ne (funext hn).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show iv (x i = y i) = 0 from by simp [iv,hi]),
        zero_mul]
    · simp
  have e (i : ι) (y : Y) :
      iv (x i = y) = ∑ b, T i b * iv (r i b = y) := by
    simpa only [finsum_eq_sum_of_fintype] using h i (fun z => iv (z = y))
  conv => lhs; rw [aux]; simp only [e, Fintype.prod_sum, Finset.prod_mul_distrib,
      Finset.sum_mul,mul_assoc]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (aux (fun i => r i (b i))).symm

theorem XC.ofTC {f : α → β} (hf : TC n f) :
    XC n (fun x : L → α => fun i => f (x i)) := by
  obtain ⟨H, _, r, T, m, c, hr, hT, he⟩ := hf
  constructor
  intro γ _ k S hs
  have eqn :
      (fun x : L → γ × α => S (fun i => ((x i).1,f (x i).2))) =
      fun x => ∑ᶠ b : L → H, (∏ᶠ i, T () ((x i).2,b i)) *
        S (fun i => ((x i).1,r ((x i).2,b i))) :=
    funext fun x => replicate
      (fun i b => T () ((x i).2,b)) (fun i b => r ((x i).2,b))
      (fun i => f (x i).2) (fun i => he () (x i).2)
      (fun y => S (fun i => ((x i).1,y i)))
  have ht : TV m (T ()) := hT
  have hw : Rewire (fun x : (γ × α) × H => (x.1.2,x.2)) :=
    .pair (.comp .snd .fst) .snd
  rw [eqn]
  exact (((XV.ofTV ht).rewire hw).mul
    (hs.rewire (.pair (.comp .fst .fst) (hr.comp hw)))).trace.mono (by omega)

end OAI.Geometry.Langlands.EF
