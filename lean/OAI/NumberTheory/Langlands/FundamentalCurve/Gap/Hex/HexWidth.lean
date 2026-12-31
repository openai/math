module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Hex.HexBit
public import OAI.NumberTheory.Langlands.BiproductWidth
import OAI.NumberTheory.Langlands.Score.WidthSupport
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Vanishing of width after stabilization
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators

namespace Hex

open bipro Recording
open scoped Ac

variable {C : Ac} [Abel C] {S : Type*} [Finite S] {X : S → C}

theorem cycl (E : C) (x : El (Two E)) :
    x - (rot E).hom x + (rot E).hom ((rot E).hom x) = 0 := by
  apply el_ext
  intro b
  change pr E b _ = pr E b _
  cases b <;> simp

abbrev boolOrd := (inferInstance : LinearOrder Bool)

theorem last_mem (A : Sb (Two (bipro X))) (x) :
    x ∈ A.head boolOrd true ↔ ∃ y ∈ A, pr (bipro X) true y = x := by
  simp [Sb.mem_head,boolOrd,pr]

def IsStable (B : Sb (bipro X)) (f : S → Bool) : Prop :=
  ∀ (x : El (bipro X)), x ∈ B → ∀ c : Bool,
    ∃ y ∈ B, ∀ s, proj X s y = if f s = c then proj X s x else 0

theorem stable_last (A : Sb (Two (bipro X))) (f : S → Bool)
    (h : (spin X (fun s => if f s then 1 else 0)).hom.Sends A A) :
    IsStable (A.head boolOrd true) f := by
  intro x hx c
  obtain ⟨z,hz,rfl⟩ := (last_mem _ _).mp hx
  let u := (spin X (fun s => if f s then 1 else 0)).hom
  let y := z - u z + u (u z)
  have hy : y ∈ A := A.add_mem (A.sub_mem hz (h hz)) (h (h hz))

  have he s : sec X s y = if f s then 0 else sec X s z := by
    cases e : f s <;> simp [y,u,e,cycl]
  cases c with
  | false =>
    refine ⟨_, (last_mem _ _).mpr ⟨y,hy,rfl⟩, fun s => ?_⟩
    rw [← pr_sec, he]
    cases f s <;> simp
  | true =>
    refine ⟨_, (last_mem _ _).mpr ⟨z-y,A.sub_mem hz hy,rfl⟩, fun s => ?_⟩
    rw [← pr_sec, Mor.map_sub, he]
    cases f s <;> simp

def Split (B : Sb (bipro X)) (q : S → ℝ) : Prop :=
  ∀ i j, q i ≠ q j → ∃ f : S → Bool, f i ≠ f j ∧ IsStable B f

theorem head_le (B : Sb (bipro X)) (q : S → ℝ) (h : Split B q)
    (o p : LinearOrder S) (ht : ∀ i j, q i = q j → p.lt i j → o.lt i j)
    (i : S) : B.head o i ≤ B.head p i := by
  classical
  intro x hx
  obtain ⟨z,hz,h0,rfl⟩ := (Sb.mem_head _ _).mp hx
  have trim (T : Finset S) : ∃ y ∈ B, proj X i y = proj X i z ∧
      ∀ j, o.lt i j ∨ (p.lt i j ∧ j ∈ T) → proj X j y = 0 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨z,hz,rfl,by simpa⟩
    | @insert j T _ ih =>
      obtain ⟨y,hy,e,off⟩ := ih
      by_cases same : q i = q j
      · refine ⟨y,hy,e, fun k hk => off k ?_⟩
        rcases hk with hl|⟨hl,hk⟩
        · exact Or.inl hl
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact Or.inl (ht _ _ same hl)
        · exact Or.inr ⟨hl,hk⟩
      obtain ⟨f,hf,st⟩ := h i j same
      obtain ⟨w,hw,projw⟩ := st y hy (f i)
      refine ⟨w,hw,by simp [projw,e],fun k hk => ?_⟩
      rw [projw]
      split
      next eq =>
        apply off
        rcases hk with hl|⟨hl,hk⟩
        · exact Or.inl hl
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact (hf eq.symm).elim
        · exact Or.inr ⟨hl,hk⟩
      next => rfl
  let := Fintype.ofFinite S
  obtain ⟨y,hy,e,off⟩ := trim Finset.univ
  exact (Sb.mem_head _ _).mpr ⟨y,hy,fun j hj => off j (Or.inr ⟨hj,Finset.mem_univ _⟩),e⟩

omit [Finite S] in
theorem tie (q : S → ℝ) (o : LinearOrder S) :
    ∃ p : LinearOrder S, Antitone (-q) ∧ ∀ i j, q i = q j → (p.lt i j ↔ o.lt i j) := by
  let f (i : S) : Lex (ℝ × S) := toLex (q i,i)
  refine ⟨LinearOrder.lift' f (fun _ _ h => congrArg (fun a => (ofLex a).2) h), ?_, ?_⟩
  · intro i j h
    apply neg_le_neg
    rcases Prod.Lex.le_iff.mp (show f i ≤ f j from h) with h|h
    · exact h.le
    · exact h.1.le
  · intro i j he
    change f i < f j ↔ i < j
    simp [Prod.Lex.lt_iff, f, he]

variable [Measured C] [LengthComplete C]

theorem width_zero (Y : Score (Sb (bipro X))) (hl : Y.L2)
    (q : S → ℝ) (h : ∀ t, Split (Y.ge t) q) :
    Y.width q = 0 := by
  let := Fintype.ofFinite S
  obtain ⟨o,ho⟩ := Score.exists_antitone_order q
  obtain ⟨p,hp,ht⟩ := tie q o
  rw [Score.width_eq hl o ho p hp]
  have eq i : Y.head o i = Y.head p i := by
    apply Score.ext
    funext t
    exact le_antisymm (head_le _ _ (h t) o p (fun i j e => (ht i j e).mp) i)
      (head_le _ _ (h t) p o (fun i j e => (ht i j e).mpr) i)
  simp [Score.support, eq]

theorem width_zero_last
    {I D : Type*} [Fintype I] [Fintype D]
    (p : S → Equiv.Perm I) (label : D → I → Bool)
    (q : S → ℝ) (hq : ∀ s t, (∀ k i, label k (p s i) = label k (p t i)) → q s = q t)
    (A : Score (Sb (Two (bipro X)))) (ha : A.L2)
    (hst : ∀ u, (spin X (phaseCode p label u)).score A = A) :
    (A.head boolOrd true).width q = 0 := by
  apply width_zero _ (ha.head _ _)
  intro x s t hne
  have hs : ¬ ∀ k i, label k (p s i) = label k (p t i) := fun he => hne (hq _ _ he)
  push Not at hs
  obtain ⟨k,i,hi⟩ := hs
  refine ⟨fun s => label k (p s i),hi,stable_last (A.ge x) _ ?_⟩
  obtain ⟨u,hu⟩ := phaseCode_unit p label k i
  rw [← hu]
  exact Mor.sends_iff_push.mpr ((hst u).le x)

theorem last_bound
    (F : Score (Sb (bipro X))) (hf : F.L2)
    (A : Score (Sb (Two (bipro X)))) (ha : A.L2) :
    F.nd2 (A.head boolOrd true) ≤ 2 * (F.diag Bool).nd2 A := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Score.nd2_nonneg ..))
  have h := Score.sum_d2_head_sq_le (diag_l2 F hf) ha boolOrd
  have eq : (F.diag Bool).head boolOrd true = F := Score.head_direct boolOrd (fun _ => F) _
  have hs : ((F.diag Bool).head boolOrd true).d2 (A.head boolOrd true) ^ 2 ≤
      (F.diag Bool).d2 A ^ 2 := by
    apply le_trans _ h
    exact Finset.single_le_sum (f := fun i =>
      ((F.diag Bool).head boolOrd i).d2 (A.head boolOrd i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ true)
  rw [eq] at hs
  rw [Score.nd2_sq_eq, mul_pow, Score.nd2_sq_eq, Sb.rk_top, Sb.rk_top, copies.len_eq]
  norm_num
  have aux (x y : ℝ) : 4 * (x / (2*y)) = 2*x/y := by ring
  rw [aux]
  apply div_le_div_of_nonneg_right _ ((len C).nonneg _)
  nlinarith only [hs,sq_nonneg ((F.diag Bool).d2 A)]

end Hex
end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
