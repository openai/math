module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ControlMore

/-!
Sparse credit allowance and invoice stamps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ}

/-- Controlled positive amount with controlled inverse. -/
structure Scale (d : Ctrl u ℝ) : Prop where
  pos (i) : 0 < d i
  inv : ExpLin u (fun i => (d i)⁻¹)

variable {d : Ctrl u ℝ}

lemma Scale.credit (h : Scale d) (e : Ctrl u Seam) :
    ∃ a b, Allowance e a b ∧ a ≤ d ∧
      (∀ i, b i ≤ (e i).credit (d i)) ∧
      (∀ i, e i = 0 → a i = 0 ∧ b i = 0) := by
  classical
  obtain ⟨_,_,⟨t,f,rfl,rfl⟩,l,r⟩ := e.credit_allowance d h.pos h.inv
  have c : SwitchPair.Controlled u (fun i => if e i = 0 then 0 else t.eval i) :=
    ⟨fun b => ((Controlled.const u 0).ite (t.controlled_eval.plus b) (fun i => e i = 0)).congr
        (fun i => by split <;> rfl),
      fun b => ((Controlled.const u 0).ite (t.controlled_eval.minus b) (fun i => e i = 0)).congr
        (fun i => by split <;> rfl)⟩
  refine ⟨_,_,⟨_,c.fits ?_,rfl,rfl⟩,?_,?_,?_⟩
  · intro i; split
    · rename_i z; rw [z]; exact .zero
    · exact f.eval i
  · intro i
    rw [Ctrl.mass_apply,c.bundle_total]; split
    · simpa using (h.pos i).le
    exact l i
  · intro i
    rw [Ctrl.mass_apply,Ctrl.rev_apply,c.bundle_total]; split
    · simpa using Seam.credit_nonneg (e i) (d i)
    exact r i
  · intro i z
    simp [z]

variable {dir : Dir} {counted : Prop} {e : Ctrl u Seam} {b c : Ctrl u ℝ}

lemma wt_apply (dir : Dir) (d : Ctrl u ℝ) (i) : dir.wt d i = dir.wt (d i) := by
  cases dir <;> rfl

lemma Stamp.credit (h : Scale d)
    (z : ∀ i, e i = 0 → (counted → 0 ≤ b i) ∧ 0 ≤ c i)
    (l : counted → ∀ i, e i ≠ 0 → dir.wt (mass (e i)) + d i ≤ b i)
    (r : ∀ i, e i ≠ 0 → dir.wt (mass (rev (e i))) + (-e i).credit (d i) ≤ c i) :
    Stamp dir counted e b c := by
  obtain ⟨x,y,a,hx,hy,m⟩ := h.credit (-e)
  have t : dir.wt (mass (rev e)) + y ≤ c := by
    intro i; by_cases p : e i = 0
    · simpa [wt_apply,p,(m i (by simp [p])).2] using (z i p).2
    rw [Ctrl.add_apply,wt_apply,Ctrl.mass_apply,Ctrl.rev_apply]
    exact (add_le_add le_rfl (hy i)).trans (r i p)
  refine ⟨(le_add_of_nonneg_right a.nonneg_right).trans t,fun u => ⟨_,_,a,?_,t⟩⟩
  intro i; by_cases p : e i = 0
  · simpa [wt_apply,p,(m i (by simp [p])).1] using (z i p).1 u
  rw [Ctrl.add_apply,wt_apply,Ctrl.mass_apply]
  exact (add_le_add le_rfl (hx i)).trans (l u i p)

lemma Stamp.exists_credit (h : Scale d)
    (z : counted → ∀ i, e i = 0 → 0 ≤ b i)
    (l : counted → ∀ i, e i ≠ 0 → dir.wt (mass (e i)) + d i ≤ b i) :
    ∃ c, Stamp dir counted e b c := by
  let f : Ctrl u ℝ := ⟨_,e.controlled.neg.credit d.controlled h.inv⟩
  refine ⟨dir.wt (mass (rev e)) + f,.credit h (fun i p => ⟨fun a => z a i p,?_⟩) l ?_⟩
  · simpa [wt_apply,p] using (show 0 ≤ f i from Seam.credit_nonneg ..)
  · intro i _
    rw [Ctrl.add_apply,wt_apply,Ctrl.mass_apply,Ctrl.rev_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice
