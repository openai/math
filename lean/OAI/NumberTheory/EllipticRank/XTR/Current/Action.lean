module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Energy
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

variable {I : NSA.Obj.{0}} [Nonempty I] [Testable I] {X : I → V.Flag} (lx : Legal X)

@[simp] theorem cost_one : cost X 1 = 0 := by simp [cost]

include lx

theorem cost_nonneg (g : HPerm I) : 0 ≤ cost X g := by
  unfold cost; focus_sum; intro; exact e_nonneg ..

theorem cost_inv (g : HPerm I) : cost X g⁻¹ = cost X g := by
  unfold cost; conv_lhs => rw [← ravg_equiv g _]
  focus_sum; intro; simp; rw [e_comm]

theorem cost_comp (g h : HPerm I) :
    cost X (g*h) ≤ 2 * cost X g + 2 * cost X h := by
  rw [add_comm]
  unfold cost; conv_rhs => rhs; rw [← ravg_equiv h _]
  focus_sum; intro; rw [HPerm.mul_apply]
  exact e_via ..

theorem cost_enflo (g h : HPerm I)
    (inv : ∀ i, h (h i) = i)
    (comm : ∀ i, h (g i) = g (h i)) :
    cost X (g*h) ≤ cost X g + cost X h := by
  have m : cost X (g*h) + cost X (g*h) ≤
      cost X g + cost X h + cost X g + cost X h := by
    unfold cost
    conv_lhs => rhs; rw [← ravg_equiv h _]
    conv_rhs => lhs; lhs; rhs; rw [← ravg_equiv g _]
    conv_rhs => lhs; rhs; rw [← ravg_equiv h _]
    focus_sum; intro i
    simp only [HPerm.mul_apply, inv, comm]
    rw [e_comm (X (h i)) (X (g (h i))), e_comm (X i) (X (h i)), e_comm (X (h i)) (X (g i))]
    have z := (X i).quadGap_nonneg (X (g i)) (X (g (h i))) (X (h i))
    unfold Flag.quadGap at z
    unfold e
    linarith only [z]
  linarith only [m]

open IPred hiding cost

theorem cost_sections {J : NSA.Obj.{0}} [G.Small J] (g : IPred J → HPerm I) (h : J → HPerm I)
    (z : g emptyP = 1) (inv : ∀ j i, h j (h j i) = i)
    (c : ∀ s j, j ∉ s → ∀ i,
      g (plus j s) i = g s (h j i) ∧ g (plus j s) i = h j (g s i))
    (lg : Legal g := by legal) (lh : Legal h := by legal) :
    cost X (g fullP) ≤ Scale.sum (fun j => cost X (h j)) := by
  have b := ipred_le_sum (fun s => cost X (g s)) (fun j => cost X (h j)) ?_
  · simpa [z] using b
  · intro s j m
    rw [show g (plus j s) = g s * h j from HEquiv.ext fun i => by simp [(c s j m i).1]]
    exact cost_enflo lx _ _ (inv j) fun i => by rw [← (c s j m i).2, (c s j m i).1]

theorem cost_shift {J : NSA.Obj.{0}} [Testable J] [Nonempty J]
    (g : J → HPerm I) (p : HPerm J) (h : HPerm I) (c : ∀ j, g (p j) = h * g j)
    (lg : Legal g := by legal) :
    cost X h ≤ 4 * ravg (fun j => cost X (g j)) := by
  rw [show 4 = (2:G.R)+2 by norm_num, add_mul]
  conv_rhs => lhs; rw [← ravg_equiv p _]
  focus_sum; intro j
  have a := cost_comp lx (g (p j)) (g j)⁻¹
  rw [cost_inv lx, show g (p j) * (g j)⁻¹ = h by rw [c,mul_inv_cancel_right]] at a
  exact a
