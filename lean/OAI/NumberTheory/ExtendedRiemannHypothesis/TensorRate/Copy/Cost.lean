module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws

/-!
# Cost of copying readable labels

Apply the copying mask to tensor powers, then pass to the limit to remove the affine error.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

namespace Copy.Mask

variable {K S X J A B : Type} [Field K]

lemma extract [Nonempty J] (L : Layout S X) (s : S) (P : X → J → Prop)
    (h : ∀ x y j k, P x j → P y k → L.rel s x y → j = k) :
    ∃ r, L.At s r ∧ ∀ x j, P x j → r x = j := by
  have e (i : L.Leg s) : ∃ j, ∀ x k, P x k → L.coord s x = i → j = k := by
    by_cases hx : ∃ x j, P x j ∧ L.coord s x = i
    · obtain ⟨x,j,hx,rfl⟩ := hx
      exact ⟨j, fun y k hy he => h x y _ _ hx hy ((L.coord_eq_iff ..).mp he.symm)⟩
    exact ⟨Classical.ofNonempty, fun x k hx' he => (hx ⟨x,k,hx',he⟩).elim⟩
  choose f hf using e
  exact ⟨_,(L.at_coord s).then_apply f, fun _ _ hp => hf _ _ _ hp rfl⟩

/-- Remove affine errors. -/
lemma homogenize (c : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ n : ℕ, n*x ≤ n*(y+ε*c) + d) : x ≤ y := by
  by_contra! hx
  obtain ⟨ε,hε,e⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*c < x-y := by
    obtain ⟨ε,hε,e⟩ := exists_between (div_pos (sub_pos.mpr hx)
      (show 0 < |c|+1 by positivity))
    exact ⟨ε,hε,(mul_le_mul_of_nonneg_left
      (show c ≤ |c|+1 by linarith only [le_abs_self c]) hε.le).trans_lt <|
        (lt_div_iff₀ (by positivity)).mp e⟩
  obtain ⟨d,hd⟩ := h ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (d/(x-y-ε*c))
  linarith only [(div_lt_iff₀ (by linarith only [e])).mp hn, hd n]

lemma many [Infinite K] [Finite X] [Fintype A] [Fintype B] [Nonempty A]
    [Fintype J] [Nonempty J]
    (p : Price K S) (a : A → S) (b : B → S)
    (L : Layout S X) (t : X → K) (j : X → J)
    (read : ∀ i x y, t x ≠ 0 → t y ≠ 0 → L.rel (a i) x y → j x = j y) :
    let M := L.prod (Layout.shared b J)
    let y (z : X × (B → J)) := if ∀ k, z.2 k = j z.1 then t z.1 else 0
    p (lot M y) ≤ p (lot L t) + (p.width (Sum.elim a b) - p.width a)*bits J := by
  intro M y
  by_cases hy : lot M y = 0
  · simp only [hy, Price.zero]
    refine add_nonneg (p.nonneg _) (mul_nonneg (sub_nonneg.mpr <| p.width_mono ?_)
      (bits_nonneg _))
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  choose r hr er using fun i => extract L (a i) (fun x k => t x ≠ 0 ∧ j x = k)
    (by rintro x z _ _ ⟨hx,rfl⟩ ⟨hz,rfl⟩; exact read i x z hx hz)
  apply homogenize (p.width (Sum.elim a b)*bits J)
  intro ε hε
  obtain ⟨c,hc⟩ := masks K a b hε
  refine ⟨p.width (Sum.elim a b)*c, fun n => ?_⟩
  obtain ⟨P,chk,hP⟩ := hc (Fin n → J)
  have bill := Fits.mul ((fits_self p (lot L t)).pow n) (hP p)
  let catalyst := (Raw.label K a (Fin n → J)).obj
  have get : (((lot L t)^n) *
      lot (sites a b _) (fun z => if P z then (1:K) else 0)).Res
      ((lot M y)^n * catalyst) := by
    change Obj.Res _ (_ * lot (Layout.shared a _) (shared A (Fin n → J) K))
    rw [← lot_power, ← lot_power, ← lot_prod, ← lot_prod]
    apply res_pull (f := fun z => ((fun d => (z.1 d).1),
      (fun i d => r i (z.1 d).1), (fun k d => (z.1 d).2 k), z.2))
    · intro s x x' h
      refine ⟨fun d => (h.1 d).1, ?_, ?_, h.2⟩
      · rintro i rfl
        exact funext fun d => hr i _ _ (h.1 d).1
      exact fun k e => funext fun d => (h.1 d).2 k e
    · rintro ⟨z,u⟩
      simp only [tmul_apply, tpow_apply]
      by_cases nz : ∀ d, t (z d).1 ≠ 0
      · simp only [er _ _ _ ⟨nz _,rfl⟩, chk, shared, y]
        simp [Finset.prod_ite_zero, funext_iff, forall_comm (α := B) (β := Fin n)]
        rw [← ite_and]
        congr 1
        exact propext and_comm
      · obtain ⟨d,hd⟩ := not_forall.mp nz
        have h := not_ne_iff.mp hd
        have h' : y (z d) = 0 := by simp [y,h]
        rw [Finset.prod_eq_zero (Finset.mem_univ d) h',
          Finset.prod_eq_zero (Finset.mem_univ d) h, zero_mul, zero_mul]
  have pay := ((bill.res get).cancel (Raw.label_ne _ _ _)) (pow_ne_zero _ hy)
  dsimp only [catalyst] at pay
  rw [p.pow, p.label, bits_fun, Nat.card_fin] at pay
  linarith only [pay]

end Copy.Mask

theorem labelCopyBound : LabelCopyBound where
  copy {K S X J A B} _ _ _ _ _ _ _ _ p L t a b read := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    obtain ⟨o⟩ := ‹Nonempty A›
    obtain ⟨j,_,e⟩ := Copy.Mask.extract L (a o) (fun x k => t k x ≠ 0)
      (fun x y j k => read o j k x y)
    let v := ∑ k, t k
    have off x k (h : k ≠ j x) : t k x = 0 :=
      not_ne_iff.mp fun g => h (e x k g).symm
    have hv x : v x = t (j x) x := by
      unfold v
      rw [Finset.sum_apply,Fintype.sum_eq_single (j x)]
      exact off x
    have h := Copy.Mask.many p a b L v j fun i x y hx hy =>
      read i _ _ x y ((hv x) ▸ hx) ((hv y) ▸ hy)
    refine le_trans (p.res ?_) h
    unfold stamp
    apply Copy.res_pull (Layout.local_id _)
    intro z
    rw [Finset.sum_apply, Fintype.sum_eq_single (j z.1)]
    · simp [funext_iff,hv]
    · intro k hk
      simp [off _ _ hk]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
