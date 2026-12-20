module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.DigitMove.Updates
import OAI.NumberTheory.HeckeWeil.T.Score.Reindex

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Digit
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K : Type} [Field K] {C : Tariff K} {X Z : Type}

section

variable {R B : Type}

/-- Separate one digit `R`; spectators include the remaining digits `B`. -/
def cut (T : R × B → X → Z → K) :
    R × (X × B) × (R × B) × Z → K
  | (r, (x,b), d, z) => if d = (r,b) then T (r,b) x z else 0

lemma mobile [Finite R] [Finite B] [Finite Z] {T : R × B → X → Z → K}
    {t : Z → ℝ} {u : ℝ} (mv : ∀ b i j, Moves C t u (T (j,b)) (T (i,b))) :
    Shear.Mobile C (fun p : (R × B) × Z => t p.2) (cut T) u := by
  intro i j
  choose M hc he using fun b => mv b i j
  let block (d d' : R × B) := d.1 = i ∧ d' = (j,d.2)
  refine ⟨Matrix.of (fun p p' => if block p.1 p'.1 then M p.1.2 p.2 p'.2 else 0),
    fun p p' => ?_, ?_⟩
  · rw [Matrix.of_apply]
    split
    · exact hc ..
    · simp
  · rintro r ⟨x,b⟩ ⟨d,z⟩
    let := Fintype.ofFinite (R × B)
    let := Fintype.ofFinite Z
    simp_rw [finsum_eq_sum_of_fintype] at he ⊢
    rw [Fintype.sum_prod_type]
    simp only [Matrix.of_apply, cut]
    rw [Fintype.sum_eq_single (r,b)]
    · have iff : block d (r,b) ↔ r = j ∧ d = (i,b) := by
        simp [block, Prod.ext_iff]
        exact ⟨fun ⟨h,g,k⟩ => ⟨g,h,k.symm⟩, fun ⟨h,g,k⟩ => ⟨g,h,k.symm⟩⟩
      by_cases hr : r = j
      · subst r
        by_cases hd : d = (i,b)
        · subst d; simpa [iff] using he b x z
        · simp [iff, hd]
      · simp [iff, hr]
    · intro d' h
      simp [h]

end

variable [Finite X] [Finite Z]
variable {ι : Type} [Fintype ι] {D : ι → Type} [∀ i, Finite (D i)]

@[expose] public def raw (P : Price Site C) (V : View Site X) (s : X → ℝ) (t : Z → ℝ)
    (T : (∀ i, D i) → X → Z → K) (e : Site) (d : ι → ℝ) :=
  P.score
    ((View.pi (fun i => View.atom (d i • e) (D i))).prod
      (V.prod (View.atom 0 ((∀ i, D i) × Z))))
    (fun p => s p.2.1 + t p.2.2.2)
    (fun p => if p.2.2.1 = p.1 then T p.1 p.2.1 p.2.2.2 else 0)

def rearr {A R B : Type} (f : A ≃ R × B) :
    (A × X × A × Z) ≃ (R × (X × B) × (R × B) × Z) where
  toFun := fun (a,x,c,z) => ((f a).1,(x,(f a).2), f c, z)
  invFun := fun (r,(x,b),d,z) => (f.symm (r,b),x,f.symm d,z)
  left_inv := by rintro ⟨a,x,c,z⟩; simp
  right_inv := by rintro ⟨r,⟨x,b⟩,d,z⟩; simp

def rest (D : ι → Type) (e : Site) (d : ι → ℝ) (i : ι) :=
  View.pi (fun j : {j // j ≠ i} => View.atom (d j • e) (D j))

lemma raw_cut (P : Price Site C) (V : View Site X) (s : X → ℝ) (t : Z → ℝ)
    (T : (∀ i, D i) → X → Z → K) (e : Site)
    {d d₀ : ι → ℝ} {i : ι} (hd : ∀ j, j ≠ i → d j = d₀ j) :
    raw P V s t T e d + ↑(-(d i * Real.log (Nat.card (D i))) : ℝ) =
      Shear.q P (V.prod (rest D e d₀ i)) (fun p => s p.1) (fun p => t p.2)
        (cut (T ∘ (Equiv.piSplitAt i D).symm)) e (d i) := by
  unfold raw Shear.q
  let f := Equiv.piSplitAt i D
  refine congrArg (· + _) (P.sc_iso (rearr f) ?_ (fun _ => rfl) ?_)
  · rintro a ⟨u,x,c,z⟩ ⟨u',x',c',z'⟩
    change ((∀ j, a = d j • e → u j = u' j) ∧ V.rel a x x' ∧
      (a = 0 → (c,z) = (c',z'))) ↔
      (a = d i • e → u i = u' i) ∧
        (V.rel a x x' ∧ (∀ j : {j // j ≠ i}, a = d₀ j • e → u j = u' j)) ∧
        (a = 0 → (f c,z) = (f c',z'))
    simp only [Prod.mk.injEq, f.injective.eq_iff]
    constructor
    · rintro ⟨h,hx,hz⟩
      exact ⟨h i, ⟨hx, fun j => by rw [← hd _ j.2]; exact h j⟩, hz⟩
    · rintro ⟨hi,⟨hx,h⟩,hz⟩
      refine ⟨fun j => ?_,hx,hz⟩
      by_cases hj : j = i
      · subst j; exact hi
      rw [hd j hj]
      exact h ⟨j,hj⟩
  · rintro ⟨u,x,c,z⟩
    change _ = cut (T ∘ f.symm) ((f u).1,(x,(f u).2),f c,z)
    simp [cut]

lemma undoRent {x y : WithBot ℝ} {a b c d : ℝ}
    (h : x + ↑(-a) ≤ y + ↑(-b) + ↑c) (e : -b + c + a = d) :
    x ≤ y + ↑d := by
  have t := add_le_add_left h (↑a : WithBot ℝ)
  rw [add_assoc x, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero,
      add_assoc y, ← WithBot.coe_add, add_assoc, ← WithBot.coe_add, e] at t
  exact t

variable [CharZero K] [Shear.Estimate] [∀ i, Nonempty (D i)]
variable {V : View Site X} {s : X → ℝ} {t : Z → ℝ}
  {T : (∀ i, D i) → X → Z → K} {e : Site}

lemma step (na : ¬ C.arch) (P : Price Site C)
    (sep : V.Separates) (hs : V.Score s) (unit : ‖e‖ = 1)
    {i : ι} {b : ℝ} (nn : 0 ≤ b)
    (mv : ∀ u w : ∀ i, D i, (∀ j, j ≠ i → u j = w j) →
      Moves C t (6 * b) (T u) (T w))
    {d d' : ι → ℝ} (hd : ∀ j, j ≠ i → d j = d' j)
    (pos : 0 < d i) (le : d i ≤ d' i) :
    raw P V s t T e d ≤ raw P V s t T e d' +
      ↑((d i - d' i)*Real.log (Nat.card (D i)) + 288*b^2/d i : ℝ) := by
  let f := Equiv.piSplitAt i D
  have hs' : (V.prod (rest D e d' i)).Score (fun p => s p.1) := by
    exact hs.comap Prod.fst (by intro _ _ _ h; exact h.1)
  have sep' : (rest D e d' i).Separates := by
    intro x y h
    exact funext fun j => h _ j rfl
  have mob : Shear.Mobile C (fun p => t p.2) (cut (T ∘ f.symm)) (2*(6*b)) := by
    refine mobile (fun c x y => (mv (f.symm (y,c)) (f.symm (x,c)) ?_).mono ?_)
    · intro j hj; simp [f, Equiv.piSplitAt, hj]
    · linarith only [nn]
  have est := (Shear.Estimate.bound na P (sep.prod sep') hs' (by positivity) mob unit pos le).2
  rw [← raw_cut P V s t T e hd,
      ← raw_cut P V s t T e (d := d') (fun _ _ => rfl)] at est
  exact undoRent est (by ring)

/-- Shift all digits. -/
public lemma shift (na : ¬ C.arch) (P : Price Site C)
    (sep : V.Separates) (hs : V.Score s) (unit : ‖e‖ = 1)
    {b : ι → ℝ} (nn : ∀ i, 0 ≤ b i)
    (mv : ∀ i (u w : ∀ i, D i), (∀ j, j ≠ i → u j = w j) →
      Moves C t (6 * b i) (T u) (T w))
    {J A : ℝ} (pos : 0 < J) (le : J ≤ A) :
    raw P V s t T e (fun _ => J) ≤ raw P V s t T e (fun _ => A) +
      ↑((J-A)*Real.log (Nat.card (∀ i, D i)) + ∑ i, 288*(b i)^2/J : ℝ) := by
  let d (B : Finset ι) (i : ι) := if i ∈ B then J else A
  let f i := (J-A)*Real.log (Nat.card (D i)) + 288*(b i)^2/J
  have aux (B : Finset ι) : raw P V s t T e (d B) ≤
      raw P V s t T e (fun _ => A) + ↑(∑ i ∈ B, f i : ℝ) := by
    induction B using Finset.induction_on with
    | empty =>
      rw [show d ∅ = fun _ => A by ext; simp [d]]
      simp
    | insert i B hi ih =>
      have hiJ : d (insert i B) i = J := ite_eq_left (Finset.mem_insert_self ..)
      have hiA : d B i = A := ite_eq_right hi
      have h (j) (hj : j ≠ i) : d (insert i B) j = d B j := by simp [d, hj]
      refine (step na P sep hs unit (nn i) (mv i) h (by rwa [hiJ]) (by rwa [hiJ,hiA])).trans ?_
      rw [hiJ, hiA, Finset.sum_insert hi, add_comm (f i), WithBot.coe_add _ (f i), ← add_assoc]
      exact add_le_add_left ih _
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← show d Finset.univ = fun _ => J by ext; simp [d]]
  · exact aux _
  · intro i _
    exact_mod_cast (Nat.card_pos (α := D i)).ne'

end OAI.NumberTheory.BSD.RADCOM.Stamp.Digit
