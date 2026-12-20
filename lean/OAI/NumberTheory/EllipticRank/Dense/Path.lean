module
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Dense
open Growth

private def trajectory {X S : Type} (next : X → S → X) (x : X)
    {n : ℕ} (s : Fin n → S) : ℕ → X
  | 0 => x
  | i+1 =>
    if h : i < n then next (trajectory next x s i) (s ⟨i,h⟩) else x

private lemma change {X S : Type} (next : X → S → X) (x : X)
    {n : ℕ} (s : Fin n → S) (i : ℕ) (hi : i < n) (a : S) :
    ∃ s' : Fin n → S,
      trajectory next x s' (i+1) = next (trajectory next x s i) a := by
  let s' := Function.update s ⟨i,hi⟩ a
  have agree {j} (hj : j ≤ i) : trajectory next x s' j = trajectory next x s j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h : j < n := by omega
      have e : s' ⟨j,h⟩ = s ⟨j,h⟩ := Function.update_of_ne (by simp; omega) ..
      rw [trajectory, dite_eq_left h, ih (by omega),e]
      symm; rw [trajectory,dite_eq_left h]
  exact ⟨s',by rw [trajectory,dite_eq_left hi,agree]; simp [s']; rfl⟩

variable {G : Scale} {X S : Obj.{0}}

@[internal] private def walk (next : Arr X (Arr S X)) (x : X)
    {n : ℕˢ} (s : HFin n ⟶ᵢ S) (j : ℕˢ) : X :=
  ★(trajectory next x s j)

/-- Contradict positive merit at x by always advancing the merit strictly
while a step budget decreases strictly. -/
lemma descend (n : ℕˢ) [Testable (HFin (n+1))] [Testable (HFin n ⟶ᵢ S)] [e : Nonempty S]
    (next : Arr X (Arr S X)) (grade : X → ℕˢ) (ok : X → Prop)
    (merit : ∀ x : X, ok x → G.R)
    (step : ∀ y hy, 0 < merit y hy →
      ∃ s, ∃ hy', grade (next y s) < grade y ∧ merit y hy < merit (next y s) hy')
    (x : X) (hx : ok x) (gn : grade x ≤ n)
    (lg : Legal grade := by legal) (lo : Legal ok := by legal) (lm : Legal merit := by legal) :
    merit x hx ≤ 0 := by
  classical
  by_contra! mx
  let I := HFin (n+1) ×ᵢ (HFin n ⟶ᵢ S)
  let w (p : I) := walk next x (isnd p) (hval (ifst p))
  let f (p : I) :=
    if h : ok (w p) ∧ grade (w p) + hval (ifst p) ≤ n then merit (w p) h.1 else 0
  obtain ⟨r,rz,wr⟩ : ∃ p : I, hval (ifst p) = 0 ∧ w p = x := by
    unfold w
    standardize with e
    exact ⟨(0, fun _ => e.some),rfl,rfl⟩

  have : Nonempty I := ⟨r⟩
  obtain ⟨p,hp⟩ := Legal.exists_max (f := f) (by unfold f w; legal)
  have pf : 0 < f p := lt_of_lt_of_le (by simpa [f,wr,rz,hx,gn] using mx) (hp r)
  unfold f at pf
  split at pf
  · rename_i okp
    obtain ⟨s,oky,lt,gt⟩ := step _ _ pf
    have hy := okp.2
    have ht : hval (ifst p) < n ∧
        grade (next (w p) s) + (hval (ifst p) + 1) ≤ n := by
      standardize with hy lt
      omega
    obtain ⟨q,qt,wq⟩ : ∃ q : I, hval (ifst q) = hval (ifst p) + 1 ∧ w q = next (w p) s := by
      unfold w
      have lt := ht.1
      standardize with lt
      obtain ⟨u,hu⟩ := change next x p.2 _ lt s
      exact ⟨(⟨_,by omega⟩,u),rfl,hu⟩
    apply gt.not_ge
    simpa [f,wq,qt,oky,ht.2,okp.1,okp.2] using hp q
  · exact lt_irrefl _ pf

end OAI.NumberTheory.RankCircuits.NSA.Dense
