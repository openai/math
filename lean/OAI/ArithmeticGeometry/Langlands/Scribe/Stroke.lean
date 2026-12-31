module

public import OAI.ArithmeticGeometry.Langlands.Scribe.Weight

/-!
# Visible part of weight and its calculus
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Scribe

open NumberTheory.Langlands

open scoped Ac
open bip

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {C E : Ac.{0}} [Abel E] [Measured E] (H : AF C E)
variable {U W V : C} {X Y Z : E}

/-- Visible size along v with hidden coordinate s: subtract the
vertical weight (weight over visible zero). -/
def stroke (v : Mor X Z) (s : Mor X (H W)) (P : Sb X) : ℝ :=
  wt H s P - wt H s (P ⊓ v.ker)

theorem stroke_mono (v : Mor Y Z) (s : Mor X (H W)) (t : Mor Y (H V))
    (b : Mor X Y) (f : Mor W V) (h : b ≫ₐ t = s ≫ₐ H.map f)
    (P : Sb X) (Q : Sb Y) (le : P ≤ b.pull Q) :
    stroke H (b ≫ₐ v) s P ≤ stroke H v t Q := by
  have e := wt_exchange H s t b f h P (Q ⊓ v.ker)
  rw [Mor.pull_inf, ← inf_assoc, inf_eq_left.mpr le] at e
  rw [stroke, stroke, Mor.ker_seq, le_sub_iff_add_le,
    sub_add_eq_add_sub, sub_le_iff_le_add, add_comm (wt H t Q)]
  exact e.trans (add_le_add le_rfl (wt_mono H t (sup_le (Mor.push_le_iff.mpr le) inf_le_left)))

theorem stroke_push (v : Mor Y Z) (t : Mor Y (H W)) (b : Mor X Y) (P : Sb X) :
    stroke H (b ≫ₐ v) (b ≫ₐ t) P = stroke H v t (b.push P) := by
  rw [stroke, stroke, Mor.ker_seq, wt_push, wt_push, Mor.push_inf_pull,
      inf_assoc, inf_eq_right.mpr (b.ker_le_pull _), add_sub_add_right_eq_sub]

theorem stroke_add (v : Mor X Y) (s : Mor X (H W)) (P : Sb X) (a : Mor Y Z) :
    stroke H v s P =
      stroke H v s (P ⊓ v.pull a.ker) + stroke H (v ≫ₐ a) s P := by
  rw [stroke, stroke, stroke, inf_assoc, inf_eq_right.mpr (v.ker_le_pull _), Mor.ker_seq,
      add_comm, sub_add_sub_cancel]

theorem stroke_graph (s : Mor X (H W)) (P : Sb X) :
    stroke H fst snd (s.graph ⊓ fst.pull P) = wt H s P := by
  have h := stroke_push H fst snd (lift (aid X) s) P
  have e : (lift (aid X) s).push P = s.graph ⊓ fst.pull P := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      simp [hx]
    · intro z hz
      have a : s (fst.act z) = snd.act z := hz.1
      exact ⟨_,hz.2,by simp [a]⟩
  simpa [stroke,e] using h.symm

end OAI.ArithmeticGeometry.Langlands.Scribe
