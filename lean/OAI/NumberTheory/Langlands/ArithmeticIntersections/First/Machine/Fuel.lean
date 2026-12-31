module

public import OAI.NumberTheory.Langlands.Search.Check
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
public import OAI.NumberTheory.Langlands.AR.Room.Prism

/-!
# Search budget transfer

Rules used for moving a test in first-band or extra axes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
open Search

variable {o : OrdFrame} {T : PlaceTower} (M : Machine o T) {X : o.plan.rows}
  {S : Type} [CompleteLattice S] [Ranked S]

def Priced (f : Score (Sb (M.gen X))) (c : ℝ) : Prop :=
  ∀ t, M.h (f.ge t) ≤ ↑(rk (f.ge t) * c)

def Match (k : ℕ) (v : FinPlace (T.K k)) (α err : ℝ) (f g : Score (Sb (M.gen X))) : Prop :=
  ∀ Q : (M.ar k).Room (M.shift k) v X,
    let x := Q.prism.send (f.scale α)
    let y := Q.prism.send (g.scale α)
    gap y x ≤ α * err ∧ gap x y ≤ α * err

/-- Fuel for movements in all search axes, transferred height and
local match costs. The finite-place rule is uniform in the place,
though only summing over places at one tower level at a time. -/
structure Motor (Λ : ℝ) (H : Score (Sb (M.gen X)) → Score S)
    (h : S → EReal) : Prop where
  pos : 0 < Λ
  rank : 0 < den (Sb (M.gen X))
  budget {f c t} : f.InRange 0 1 → 0 ≤ c → M.Priced f c →
    f.mean / den (Sb (M.gen X)) * c ≤ t → Budgeted H h Λ f t
  pay_error (k : ℕ) (ε : ℝ) : 0 < ε →
    ∃ err > 0,
      ∀ (s : Finset (FinPlace (T.K k))) (α : s → ℝ)
        (goal : Score (Sb (M.gen X)) → Score (Sb (M.gen X)) → Prop) (c : ℝ),
        (∀ v, 0 < α v) → c ≤ ∑ v, v.val.toPlace.weight * α v →
        (∀ v, ∃ f g, f.InRange 0 1 ∧ g.InRange 0 1 ∧
          goal f g ∧ M.Match k v.val (α v) err f g) →
        canPay H h c ε goal

variable {M}

theorem Priced.mono {f : Score (Sb (M.gen X))} {c d : ℝ}
    (hp : M.Priced f c) (le : c ≤ d) : M.Priced f d :=
  fun t => (hp t).trans (EReal.coe_le_coe (mul_le_mul_of_nonneg_left le (rk_nonneg _)))

theorem Match.symm {f g : Score (Sb (M.gen X))} {k v α err}
    (hm : M.Match k v α err f g) : M.Match k v α err g f :=
  fun Q => (hm Q).symm

theorem Match.mono {f g : Score (Sb (M.gen X))} {k v α err err'}
    (hm : M.Match k v α err f g) (hα : 0 ≤ α) (le : err ≤ err') :
    M.Match k v α err' f g := by
  intro Q
  have h := mul_le_mul_of_nonneg_left le hα
  exact ⟨(hm Q).1.trans h, (hm Q).2.trans h⟩

theorem Match.exact {f g : Score (Sb (M.gen X))} {k v α}
    (eq : ∀ Q : (M.ar k).Room (M.shift k) v X, Q.prism.send (f.scale α) = Q.prism.send (g.scale α)) :
    M.Match k v α 0 f g := by
  intro Q
  simp [eq]

theorem Motor.pay {Λ : ℝ} {H : Score (Sb (M.gen X)) → Score S} {h}
    (P : M.Motor Λ H h) (k : ℕ) (s : Finset (FinPlace (T.K k))) (α : s → ℝ)
    {goal : Score (Sb (M.gen X)) → Score (Sb (M.gen X)) → Prop} {c ε : ℝ}
    (he : 0 < ε) (hα : ∀ v, 0 < α v) (hc : c ≤ ∑ v, v.val.toPlace.weight * α v)
    (hw : ∀ v, ∃ f g, f.InRange 0 1 ∧ g.InRange 0 1 ∧
      goal f g ∧ M.Match k v.val (α v) 0 f g) :
    canPay H h c ε goal := by
  obtain ⟨_, he', hpay⟩ := P.pay_error k ε he
  refine hpay s α goal c hα hc fun v => ?_
  obtain ⟨f,g,hf,hg,hfg,hmatch⟩ := hw v
  exact ⟨_,_,hf,hg,hfg,hmatch.mono (hα v).le he'.le⟩

variable (M)

/-- The two scores exchange for at least cost `c`. -/
def Trades (f g : Score (Sb (M.gen X))) (c : ℝ) : Prop :=
  ∃ (k : ℕ) (s : Finset (FinPlace (T.K k))) (α : s → ℝ),
    (∀ v, 0 < α v) ∧ c ≤ ∑ v, v.val.toPlace.weight * α v ∧
    ∀ v, M.Match k v.val (α v) 0 f g

variable {M}

theorem Trades.symm {f g : Score (Sb (M.gen X))} {c} (h : M.Trades f g c) :
    M.Trades g f c := by
  obtain ⟨k,s,α,hα,hc,hm⟩ := h
  exact ⟨k,s,α,hα,hc,fun v => (hm v).symm⟩

theorem Motor.trade {Λ : ℝ} {H : Score (Sb (M.gen X)) → Score S} {h}
    (P : M.Motor Λ H h) {c ε} (he : 0 < ε) {goal}
    {f g : Score (Sb (M.gen X))} (hf : f.InRange 0 1) (hg : g.InRange 0 1)
    (ht : M.Trades f g c) (hw : goal f g) :
    canPay H h c ε goal := by
  obtain ⟨k,s,α,hα,hc,hm⟩ := ht
  exact P.pay k s α he hα hc (fun v => ⟨_,_,hf,hg,hw,hm v⟩)
