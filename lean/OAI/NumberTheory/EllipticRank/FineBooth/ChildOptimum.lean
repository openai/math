module

public import OAI.NumberTheory.EllipticRank.FineBooth.ReelTree
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

open NSA Growth ScaleSeq

private theorem masked_peak {I : Obj.{0}} [Testable I] {p : I → Prop}
    {f : I → gS.R} (lp : Legal p) (lf : Legal f) {x} (h : p x) :
    ∃ y, p y ∧ ∀ z, p z → f z ≤ f y := by
  classical
  let pick z := if p z then z else x
  have : Nonempty I := ⟨x⟩
  obtain ⟨y,k⟩ := Legal.exists_max (f := fun z => f (pick z)) (by unfold pick; legal)
  exact ⟨pick y,by unfold pick; split <;> assumption,
    fun z e => by simpa only [show pick z = z from ite_eq_left e] using k z⟩

/-- Find state doing at least as well as the initial one and all allowed one-step
children. Times decrease; state space need not be testable. -/
theorem child_optimum {A : Obj.{0}} {n : ℕˢ}
    (h : (n:ℝˢ) = U^3072)
    (push : ℕˢ ⟶ᵢ (ℕˢ ⟶ᵢ (HFin UN ⟶ᵢ (A ⟶ᵢ A))))
    (p : ℕˢ → A → Prop) (f : ℕˢ → A → gS.R)
    (lp : Legal p) (lf : Legal (fun i : HFin (n+1) => f (hval i)))
    {root : A} (e : p n root) :
    ∃ i x, i ≤ n ∧ p i x ∧ f n root ≤ f i x ∧
      ∀ j w, j < i → p j (push i j w x) → f j (push i j w x) ≤ f i x := by
  obtain ⟨d,base,child⟩ := tree (n := n) push root
  have t : Testable (HFin (n+1)) := by
    have c : ((n+1:ℕˢ):ℝˢ) = n+1 := by standardize; norm_cast
    rw [testable_iff_card, hcard_hFin,c]
    trop only [h]
  have := negative_testable h
  let I := HFin (n+1) ×ᵢ Negative n UN
  let a (x : I) := hval (ifst x)
  let y (x : I) := d (isnd x) (a x)
  have ap : Legal (fun x => p (a x) (y x)) := by unfold y a; legal
  have af : Legal (fun x => f (a x) (y x)) := by
    let g (i : HFin (n+1)) := f (hval i)
    change Legal g at lf
    change Legal (fun x => g (ifst x) (y x))
    unfold y a; legal
  have onto {j} (h : j ≤ n) (w : Negative n UN) :
      ∃ x, a x = j ∧ y x = d w j := by
    obtain ⟨i,k⟩ : ∃ i : HFin (n+1), hval i = j := by
      standardize with h
      exact ⟨⟨j,by omega⟩,rfl⟩
    exact ⟨ipair i w,by simp [a,k],by simp [y,a,k]⟩
  obtain ⟨o,b,r⟩ := onto le_rfl (negative_nonempty (QN_pos 0)).some
  rw [base] at r
  have ok : p (a o) (y o) := by rwa [b,r]
  obtain ⟨x,xp,top⟩ := masked_peak ap af ok
  have c : a x ≤ n := by
    change hval _ ≤ n
    standardize; omega
  refine ⟨a x,y x,c,xp, by simpa only [b,r] using top _ ok,?_⟩
  intro j w l
  obtain ⟨v,z⟩ := child (isnd x) _ j w l c
  obtain ⟨u,a',y'⟩ := onto (l.le.trans c) v
  have z' : y u = push (a x) j w (y x) := y'.trans z
  simpa only [a',z'] using top u

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
