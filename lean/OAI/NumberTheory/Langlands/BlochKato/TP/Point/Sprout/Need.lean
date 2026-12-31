module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Fee

/-!
# Contexts as generators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set
open scoped ENNReal

variable {W : Field} {V V' : Type}

inductive Conj (Γ : Set (Obs W V)) : Obs W V → Prop
  | gen {A} : A ∈ Γ → Conj Γ A
  | top : Conj Γ ⊤
  | meet {A B} : Conj Γ A → Conj Γ B → Conj Γ (A ⊓ B)

def ask (Γ : Set (Obs W V)) (B : Obs W V) : ℝ≥0∞ :=
  ⨅ A, ⨅ _ : Conj Γ A, fee A B

def Need (Γ : Set (Obs W V)) (B : Obs W V) : Prop :=
  ask Γ B = 0

variable {Γ Δ : Set (Obs W V)} {A B C : Obs W V}

theorem Conj.mono (h : Conj Γ A) (le : Γ ⊆ Δ) : Conj Δ A := by
  induction h with
  | gen t => exact .gen (le t)
  | top => exact .top
  | meet _ _ a b => exact .meet a b

theorem Conj.bound (h : Conj Γ A) (B) : ask Γ B ≤ fee A B :=
  iInf₂_le A h

theorem Conj.need (h : Conj Γ A) : Need Γ A :=
  le_zero_iff.mp ((h.bound _).trans_eq (fee_zero le_rfl))

theorem ask_mono (h : Γ ⊆ Δ) (A) : ask Δ A ≤ ask Γ A :=
  le_iInf₂ (fun _ t => (t.mono h).bound A)

theorem Need.mono (h : Need Γ A) (le : Γ ⊆ Δ) : Need Δ A :=
  le_zero_iff.mp ((ask_mono le A).trans_eq h)

theorem Need.bound (h : Need Γ A) (B) : ask Γ B ≤ fee A B := by
  calc
    _ ≤ ask Γ A + fee A B := by
      simp only [ask,ENNReal.iInf_add]
      exact le_iInf₂ (fun _ t => (t.bound _).trans (fee_triangle ..))
    _ = _ := by rw [show ask Γ A = 0 from h,zero_add]

theorem Need.next (h : Need Γ A) (t : fee A B = 0) : Need Γ B :=
  le_zero_iff.mp ((h.bound _).trans_eq t)

theorem Need.up (h : Need Γ A) (le : A ≤ B) : Need Γ B := h.next (fee_zero le)

theorem need_top : Need Γ ⊤ := Conj.top.need

theorem Need.meet (ha : Need Γ A) (hb : Need Γ B) : Need Γ (A ⊓ B) := by
  have : ask Γ (A ⊓ B) ≤ ask Γ A + ask Γ B := by
    conv => rhs; rw [ask]; simp only [ENNReal.iInf_add]
    refine le_iInf₂ (fun C hc => ?_)
    conv => rhs; rhs; rw [ask]
    simp only [ENNReal.add_iInf]
    exact le_iInf₂ (fun D hd =>
      ((hc.meet hd).bound _).trans ((fee_pay ..).trans (add_le_add (fee_mono _ inf_le_left)
        (fee_mono _ (inf_le_left.trans inf_le_right)))))
  exact le_zero_iff.mp (this.trans_eq (by unfold Need at *; rw [ha,hb,zero_add]))

theorem need_sub {Δ : Set (Obs W V')} (f : V → V')
    (gen : ∀ A ∈ Γ, Need Δ (A.sub f))
    (h : Need Γ B) : Need Δ (B.sub f) := by
  have : ask Δ (B.sub f) ≤ ask Γ B := by
    refine le_iInf₂ (fun C t => ?_)
    have k : Need Δ (C.sub f) := by
      induction t with
      | gen a => exact gen _ a
      | top => exact need_top
      | meet _ _ a b => exact (a.meet b).up le_rfl
    exact (k.bound _).trans (fee_pull ..)
  exact le_zero_iff.mp (this.trans_eq h)

/-- A nonempty directed basis of constraints. -/
structure System (W : Field) (V : Type) where
  basis : Set (Obs W V)
  top : ⊤ ∈ basis
  directed : ∀ A ∈ basis, ∀ B ∈ basis, ∃ C ∈ basis, C ≤ A ⊓ B

def System.generate (Γ : Set (Obs W V)) : System W V :=
  ⟨{A | Conj Γ A},.top, fun _ a _ b => ⟨_,Conj.meet a b,le_rfl⟩⟩

theorem System.refine (S : System W V) (h : Conj S.basis A) : ∃ B ∈ S.basis, B ≤ A := by
  induction h with
  | gen a => exact ⟨_,a,le_rfl⟩
  | top => exact ⟨_,S.top,le_rfl⟩
  | meet _ _ a b =>
    obtain ⟨_,a,ha⟩ := a
    obtain ⟨_,b,hb⟩ := b
    obtain ⟨_,c,hc⟩ := S.directed _ a _ b
    exact ⟨_,c,hc.trans (inf_le_inf ha hb)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
