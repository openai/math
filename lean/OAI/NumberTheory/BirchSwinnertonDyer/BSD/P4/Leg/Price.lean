module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Closed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PinSupply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Bounded

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 Real

variable {α β : Type} {b : Budget α}

/-- Duration of the pole divided by each physical frequency of the leg
is polynomially bounded. -/
def Priced (p : Ctrl b.u Pole) (a : ClosedLeg b) : Prop :=
  ∃ k : α → ℝ, Poly b.u k ∧
    ∀ i t, 0 < a i t → ∀ g, p i g ≤ k i * exp t

variable {a c : ClosedLeg b} {p q : Ctrl b.u Pole}

namespace Priced

theorem mono (h : Priced p a) (hp : q ≤ p) (ha : c ≤ a) :
    Priced q c := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨_,hk,fun i t ht g => (hp i g).trans (h i t (ht.trans_le (ha i t)) g)⟩

theorem add_pole (h : Priced p a) (h' : Priced q a) :
    Priced (p + q) a := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,h'⟩ := h'
  refine ⟨_,hk.add hl,fun i t ht g => ?_⟩
  rw [add_mul]
  exact add_le_add (h i t ht g) (h' i t ht g)

theorem add_leg (h : Priced p a) (h' : Priced p c) :
    Priced p (a + c) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,h'⟩ := h'
  refine ⟨_,hk.max hl,fun i t ht g => ?_⟩
  rw [ClosedLeg.add_apply, add_apply] at ht
  rcases lt_or_ge 0 (a i t) with h₁|h₁
  · exact (h i t h₁ g).trans (by gcongr; exact le_max_left ..)
  · exact (h' i t (by omega) g).trans (by gcongr; exact le_max_right ..)

theorem reindex {d : Budget β} (h : Priced p a) (r : β → α) (hr : (b.comp r).LinLe d) :
    Priced (Ctrl.reindex r hr.lin p) (ClosedLeg.reindex r hr a) := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨_,(hk.comp r).mono hr.lin.poly, fun i => h (r i)⟩

end Priced

theorem neg_rad_le {x : Leg} {t : ℝ} (h : 0 < x t) :
    -x.rad ≤ t := by
  by_contra! ht
  rw [apply_eq_sum, Finset.sum_eq_zero] at h
  · exact lt_irrefl _ h
  · exact fun b hb => _root_.ite_eq_right (ht.trans_le (abs_le.mp (abs_le_rad hb)).1).not_ge

theorem priced_bounded (h : b.Bounded) (p : Ctrl b.u Pole) (a : ClosedLeg b) :
    Priced p a := by
  obtain ⟨A,ha⟩ := h.lin_bound (controlled_iff.mp a.controlled).2
  obtain ⟨B,hB,hp⟩ := p.controlled.pole_bound
  obtain ⟨D,hd⟩ := h.expLin_bound hB
  refine ⟨_,Poly.const _ (|D| * exp A), fun i t ht g => ?_⟩
  have e : -A ≤ t := (neg_le_neg (abs_le.mp (ha i)).2).trans (neg_rad_le ht)
  calc
    p i g ≤ B i := (abs_le.mp ((hp i).depth _)).2
    _ ≤ |D| := (abs_le.mp (hd i)).2.trans (le_abs_self _)
    _ ≤ |D| * exp A * exp t := by
      rw [mul_assoc, ← exp_add]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr (by linarith))


theorem exists_priced_pin (a : ClosedLeg b) (w : Ctrl b.u ℝ) (hw : 0 ≤ w)
    (avoid : Ctrl b.u Pole) :
    ∃ p : Ctrl b.u Pole, 0 ≤ p ∧ (∀ i, (p i).IsPin) ∧ apart p avoid ∧
      P2.mass p = w ∧ Priced p a := by
  obtain ⟨p,hp,pin,ap,e,h⟩ :=
    exists_thin_pin w hw (controlled_iff.mp a.controlled).2.neg avoid
  exact ⟨p,hp,pin,ap,e,_,Poly.const _ 1,fun i t ht g =>
    (h i g).trans (by rw [one_mul]; exact exp_le_exp.mpr (neg_rad_le ht))⟩

/-- If the frequency-price requirement holds on a band, we can arrange
that the lower endpoint pays for the pole, even for occasionally
empty bands. -/
theorem priced_band (hb : b.Light) {s t : α → ℝ}
    {hs : Lin b.u s} {ht : Lin b.u t} (le : s ≤ t)
    (h : Priced p (ClosedLeg.band hb hs ht)) :
    ∃ s' t' : α → ℝ, ∃ hs' : Lin b.u s', ∃ ht' : Lin b.u t',
      ClosedLeg.band hb hs' ht' = ClosedLeg.band hb hs ht ∧ s' ≤ t' ∧
      ∃ k : α → ℝ, Poly b.u k ∧ ∀ i g, p i g ≤ k i * exp (s' i) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨B,hB,hp⟩ := p.controlled.pole_bound
  refine ⟨_,_,hs.ite (fun i => s i < t i) hB.ell, ht.ite (fun i => s i < t i) hB.ell,
    ?_, ?_, _, hk.max (Poly.const _ 1), ?_⟩

  · apply ClosedLeg.val_injective
    funext i
    simp only [ClosedLeg.band_apply]
    split
    · rfl
    · rename_i e
      rw [le_antisymm (le i) (not_lt.mp e), band_self, band_self]
  · intro i; dsimp; split <;> [exact le i; exact le_rfl]
  · intro i g
    split
    · rename_i e
      refine (h i (s i) ?_ g).trans (by gcongr; exact le_max_left ..)
      simp [band_apply_of_le (le i),e]
    · rw [ell,exp_log (by positivity)]
      exact (abs_le.mp ((hp i).depth g)).2.trans <|
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)).trans
        (le_mul_of_one_le_left (by positivity) (le_max_right ..))


/-- Family version of leg induction. -/
theorem closed_induction_nonneg {motive : ClosedLeg b → Prop} (ha : 0 ≤ a)
    (zero : motive 0)
    (add : ∀ x y : ClosedLeg b, 0 ≤ x → 0 ≤ y → x + y ≤ a →
      motive x → motive y → motive (x + y))
    (band : ∀ (hb : b.Light) (s t : α → ℝ) (hs : Lin b.u s) (ht : Lin b.u t),
      s ≤ t → ClosedLeg.band hb hs ht ≤ a → motive (ClosedLeg.band hb hs ht)) :
    motive a := by
  by_cases hb : b.Light
  swap
  · rwa [ClosedLeg.heavy hb a]
  obtain ⟨n,s,t,hs,ht,e,h⟩ := ctrl_decomposition a.toCtrl
  let x i := ClosedLeg.band hb (hs i) (ht i)
  have sum : ∑ i, x i = a := by
    have hh := congrArg (ClosedLeg.ofCtrl hb) e
    rwa [map_sum] at hh
  have le i j := (h i j).2.2 (ha j)
  have pos i : 0 ≤ x i := fun j => band_nonneg.mpr (le i j)
  rw [← sum]
  generalize (Finset.univ : Finset (Fin n)) = u
  have bound (v : Finset (Fin n)) : ∑ i ∈ v, x i ≤ a := by
    rw [← sum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => pos i)
  induction u using Finset.induction_on with
  | empty => rwa [Finset.sum_empty]
  | @insert i u hi ih =>
    have h := bound (insert i u)
    rw [Finset.sum_insert hi] at h ⊢
    exact add _ _ (pos i) (Finset.sum_nonneg fun j _ => pos j) h
      (band _ _ _ _ _ (le i) (by simpa using bound {i})) ih

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
