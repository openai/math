module

public import OAI.Geometry.Langlands.EF.DSLCore
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Closure properties of TV and TC -/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

variable {σ : Type} {O : Slots σ} {α β γ : Type} [Bits α] [Bits β] [Bits γ]
  {m n : ℕ}

def Factor.pre {f : β → α} (hf : Rewire f) (F : Factor α) : Factor β where
  arg x := F.arg (f x)
  rewire := F.rewire.comp hf
  tab := F.tab
  small := F.small

def Portal.pre {f : β → α} (hf : Rewire f) (P : Portal O α) : Portal O β where
  i := P.i
  arg x := P.arg (f x)
  rewire := P.rewire.comp hf

@[simp] lemma Factor.eval_pre {f : β → α} (hf : Rewire f) (F : Factor α) (x) :
    (F.pre hf).eval x = F.eval (f x) := rfl

@[simp] lemma Portal.eval_pre {f : β → α} (hf : Rewire f) (P : Portal O α) (s x) :
    (P.pre hf).eval s x = P.eval s (f x) := rfl

namespace TV'

variable {T T' : σ → α → ℤ}

lemma mono (h : TV' O n T) (hn : n ≤ m) : TV' O m T :=
  let ⟨H, h, V, i, F, W, j, P, c, t⟩ := h
  ⟨H, h, V, i, F, W, j, P, c.trans hn, t⟩

lemma congr (h : TV' O n T) (e : ∀ s x, T s x = T' s x) : TV' O n T' :=
  (show T = T' from funext fun s => funext (e s)) ▸ h

lemma one : TV' O 0 (fun _ (_ : α) => 1) := by
  refine ⟨Unit, inferInstance, Empty, inferInstance, Empty.elim,
    Empty, inferInstance, Empty.elim, by simp, ?_⟩
  simp [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]

lemma factor (F : Factor α) : TV' O 1 (fun _ => F.eval) := by
  refine ⟨Unit, inferInstance, Unit, inferInstance, fun _ => F.pre .fst,
    Empty, inferInstance, Empty.elim, by simp, ?_⟩
  simp [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]

lemma portal (P : Portal O α) : TV' O 1 P.eval := by
  refine ⟨Unit, inferInstance, Empty, inferInstance, Empty.elim,
    Unit, inferInstance, fun _ => P.pre .fst, by simp, ?_⟩
  simp [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]

lemma rewire (h : TV' O n T) {f : β → α} (hf : Rewire f) :
    TV' O n (fun s x => T s (f x)) := by
  obtain ⟨H, iH, V, i, F, W, j, P, c, t⟩ := h
  have hr : Rewire (fun x : β × H => (f x.1, x.2)) := .pair (hf.comp .fst) .snd
  exact ⟨H, iH, V, i, fun v => (F v).pre hr, W, j, fun w => (P w).pre hr, c, fun _ _ => t ..⟩

lemma trace {T : σ → α × β → ℤ} (h : TV' O n T) :
    TV' O (n + width β) (fun s x => ∑ᶠ y, T s (x, y)) := by
  obtain ⟨H, iH, V, i, F, W, j, P, c, t⟩ := h
  have hr : Rewire (fun x : α × β × H => ((x.1, x.2.1), x.2.2)) :=
    .pair (.pair .fst (.comp .fst .snd)) (.comp .snd .snd)
  refine ⟨β × H, inferInstance, V, i, fun v => (F v).pre hr,
    W, j, fun w => (P w).pre hr, by rw [width_prod]; omega, fun s x => ?_⟩
  let := Fintype.ofFinite β
  let := Fintype.ofFinite H
  simp [t, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

lemma mul (h : TV' O n T) (h' : TV' O m T') :
    TV' O (n + m) (fun s x => T s x * T' s x) := by
  obtain ⟨H, iH, V, i, F, W, j, P, c, t⟩ := h
  obtain ⟨H', iH', V', i', F', W', j', P', c', t'⟩ := h'
  have hr : Rewire (fun x : α × H × H' => (x.1, x.2.1)) := .pair .fst (.comp .fst .snd)
  have hr' : Rewire (fun x : α × H × H' => (x.1, x.2.2)) := .pair .fst (.comp .snd .snd)
  refine ⟨H × H', inferInstance,
    V ⊕ V', inferInstance, Sum.elim (fun v => (F v).pre hr) (fun v => (F' v).pre hr'),
    W ⊕ W', inferInstance, Sum.elim (fun w => (P w).pre hr) (fun w => (P' w).pre hr'), ?_,
    fun s x => ?_⟩
  · rw [width_prod, Nat.card_sum, Nat.card_sum]
    omega
  let := Fintype.ofFinite H
  let := Fintype.ofFinite H'
  let := Fintype.ofFinite V
  let := Fintype.ofFinite V'
  let := Fintype.ofFinite W
  let := Fintype.ofFinite W'
  dsimp only
  rw [t, t']
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Fintype.sum_prod_type,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Factor.eval_pre, Portal.eval_pre]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma finprod {ι : Type} [Finite ι] {T : ι → σ → α → ℤ} {n : ι → ℕ}
    (h : ∀ i, TV' O (n i) (T i)) :
    TV' O (∑ᶠ i, n i) (fun s x => ∏ᶠ i, T i s x) := by
  classical
  let := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using one
  | @insert i l hi ih =>
    simpa only [Finset.sum_insert hi, Finset.prod_insert hi] using (h i).mul ih

lemma comp (h : TV' O n T) {f : σ → β → α} (hf : TC' O m f) :
    TV' O (n + m) (fun s x => T s (f s x)) := by
  obtain ⟨H, i, r, U, k, c, hr, hu, e⟩ := hf
  refine ((hu.mul (h.rewire hr)).trace.mono (by omega)).congr (fun s x => ?_)
  exact (e s x _).symm

lemma lift (O : Slots σ) {U : α → ℤ} (h : TV n U) :
    TV' O n (fun _ => U) := by
  obtain ⟨H, iH, V, i, F, c, t⟩ := tv_iff.1 h
  exact ⟨H, iH, V, i, F, Empty, inferInstance, Empty.elim,
    by simpa using c, fun s x => by simpa [finprod_eq_prod_of_fintype] using t x⟩
end TV'

namespace TC'

variable {f f' : σ → α → β}

lemma mono (h : TC' O n f) (hn : n ≤ m) : TC' O m f :=
  let ⟨H, i, r, T, k, c, hr, ht, e⟩ := h
  ⟨H, i, r, T, k, c.trans hn, hr, ht, e⟩

lemma congr (h : TC' O n f) (e : ∀ s x, f s x = f' s x) : TC' O n f' :=
  (show f = f' from funext fun s => funext (e s)) ▸ h

lemma rewire {g : α → β} (h : Rewire g) : TC' O 0 (fun _ => g) := by
  exact ⟨Unit, inferInstance, _, _, _, by simp, h.comp .fst, .one,
    by simp [finsum_eq_sum_of_fintype]⟩

lemma comp {g : σ → β → γ} (hg : TC' O n g) (hf : TC' O m f) :
    TC' O (n + m) (fun s x => g s (f s x)) := by
  obtain ⟨A, i, a, T, k, ck, ha, ht, e⟩ := hf
  obtain ⟨B, j, b, U, l, cl, hb, hu, e'⟩ := hg
  have h : Rewire (fun x : α × A × B => (x.1, x.2.1)) := .pair .fst (.comp .fst .snd)
  have h' := (ha.comp h).pair (.comp .snd .snd)
  refine ⟨A × B, inferInstance, _, _, _, ?_, hb.comp h',
    (ht.rewire h).mul (hu.rewire h'), fun s x t => ?_⟩
  · rw [width_prod]
    omega
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  refine (e s x (fun y => t (g s y))).trans ?_
  simp [e', finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

lemma pairId (h : TC' O n f) :
    TC' O n (fun s x => (x, f s x)) := by
  obtain ⟨A, i, a, T, k, ck, ha, ht, e⟩ := h
  exact ⟨A, i, _, T, k, ck, .pair .fst ha, ht,
    fun s x t => e s x (fun y => t (x, y))⟩

lemma pair (hf : TC' O n f) {g : σ → α → γ} (hg : TC' O m g) :
    TC' O (n + m) (fun s x => (f s x, g s x)) := by
  have h : Rewire (fun x : (α × γ) × β => (x.2, x.1.2)) := .pair .snd (.comp .snd .fst)
  exact (((rewire h).comp (hf.comp (rewire .fst)).pairId).comp hg.pairId).mono (by omega)

lemma ofGraph (h : TV' O n (fun s (x : α × β) => iv (f s x.1 = x.2))) :
    TC' O (n + width β) f := by
  refine ⟨β, inferInstance, _, _, _, by omega, .snd, h, fun s x t => ?_⟩
  classical
  let := Fintype.ofFinite β
  simp [iv, finsum_eq_sum_of_fintype]

lemma lift (O : Slots σ) {g : α → β} (h : TC n g) : TC' O n (fun _ => g) := by
  obtain ⟨H, i, r, T, k, c, hr, ht, e⟩ := h
  exact ⟨H, i, r, fun _ => T (), k, c, hr, .lift _ ht, fun _ => e ()⟩

lemma pi {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Bits (A i)]
    {g : σ → α → ∀ i, A i} {n : ι → ℕ}
    (h : ∀ i, TC' O (n i) (fun s x => g s x i)) :
    TC' O (∑ᶠ i, n i) g := by
  classical
  let := Fintype.ofFinite ι
  let d (i : ι) : A i := bits.symm (fun _ => false)
  suffices hs : ∀ l : Finset ι, TC' O (∑ i ∈ l, n i)
      (fun s x i => if i ∈ l then g s x i else d i) by
    simpa [finsum_eq_sum_of_fintype] using hs Finset.univ
  intro l
  induction l using Finset.induction_on with
  | empty => simpa using (rewire (O := O) (α := α) (.const d))
  | @insert i l hi ih =>
    have hm : Rewire (fun y : A i × (∀ j, A j) => Function.update y.2 i y.1) := by
      apply Rewire.pi
      intro j
      by_cases e : j = i
      · subst j
        simpa using Rewire.fst
      · simpa [e] using (Rewire.eval j).comp .snd
    rw [Finset.sum_insert hi]
    refine (((rewire hm).comp ((h i).pair ih)).mono (by omega)).congr ?_
    intro s x
    funext j
    by_cases e : j = i
    · subst j
      simp
    · simp [e]
end TC'

namespace TV

variable {T T' : α → ℤ}

lemma mono (h : TV n T) (hn : n ≤ m) : TV m T := TV'.mono h hn

lemma congr (h : TV n T) (e : ∀ x, T x = T' x) : TV n T' := funext e ▸ h

lemma one : TV 0 (fun _ : α => 1) := TV'.one

lemma factor (F : Factor α) : TV 1 F.eval := TV'.factor F

lemma rewire (h : TV n T) {f : β → α} (hf : Rewire f) :
    TV n (fun x => T (f x)) := TV'.rewire h hf

lemma trace {T : α × β → ℤ} (h : TV n T) :
    TV (n + width β) (fun x => ∑ᶠ y, T (x, y)) := TV'.trace h

lemma mul (h : TV n T) (h' : TV m T') :
    TV (n + m) (fun x => T x * T' x) := TV'.mul h h'

lemma finprod {ι : Type} [Finite ι] {T : ι → α → ℤ} {n : ι → ℕ}
    (h : ∀ i, TV (n i) (T i)) :
    TV (∑ᶠ i, n i) (fun x => ∏ᶠ i, T i x) := TV'.finprod h

lemma comp (h : TV n T) {f : β → α} (hf : TC m f) :
    TV (n + m) (fun x => T (f x)) := TV'.comp h hf

end TV

namespace TC

variable {f f' : α → β}

lemma mono (h : TC n f) (hn : n ≤ m) : TC m f := TC'.mono h hn

lemma congr (h : TC n f) (e : ∀ x, f x = f' x) : TC n f' := funext e ▸ h

lemma rewire (h : Rewire f) : TC 0 f := TC'.rewire h

lemma comp {g : β → γ} (hg : TC n g) (hf : TC m f) :
    TC (n + m) (fun x => g (f x)) := TC'.comp hg hf

lemma pair (hf : TC n f) {g : α → γ} (hg : TC m g) :
    TC (n + m) (fun x => (f x, g x)) := TC'.pair hf hg

lemma ofGraph (h : TV n (fun x : α × β => iv (f x.1 = x.2))) :
    TC (n + width β) f := TC'.ofGraph h

lemma pi {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Bits (A i)]
    {g : α → ∀ i, A i} {n : ι → ℕ}
    (h : ∀ i, TC (n i) (fun x => g x i)) :
    TC (∑ᶠ i, n i) g := TC'.pi h

end TC

end OAI.Geometry.Langlands.EF
