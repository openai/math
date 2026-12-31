module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Rect

/-!
# Light: separation and guarded propagation at every high rectangle

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Beam

variable {P D C L : Type} [AddCommGroup P] [Lattice P] [AddCommGroup C]
  [CompleteLattice L]
variable {l : Beam P D C L} {A B : P} {d : C} {F : D}

variable {G H : P}

/-- Joint seam splitting at this corner. -/
def Splits (l : Beam P D C L) (F : D) (A B : P) (d : C) : Prop :=
  l.w d ≤ l.marked F A d ⊔ l.w (d-l.y B)

omit [Lattice P] in
theorem Splits.swap (h : l.Splits F A B d) : l.swap.Splits F B A d := by
  unfold Splits marked at h
  rw [sup_assoc, sup_comm (l.w _), ← sup_assoc] at h
  exact h

namespace Valid

variable (hl : l.Valid)
include hl

theorem fresh_raise (d) (ha : 0 ≤ A) (r : ℝ) :
    ∃ H e, A ⊓ H = 0 ∧ d = e - l.x H ∧ r < l.u e := by
  obtain ⟨H,h,h'⟩ := hl.fresh ha (max (r+1-l.u d) 0) (le_max_right ..)
  have hd : d + l.x H - l.x H = d := add_sub_cancel_right ..
  refine ⟨H,_,h,hd.symm,?_⟩
  have t := hl.u_x (d+l.x H) H
  rw [hd,h'] at t
  linarith [le_max_left (r+1-l.u d) 0]

variable [IsModularLattice L]

private theorem split_down (g : l.Good F) (h : A ⊓ H = 0) (hb : 0 ≤ B)
    (t : l.High F (d - l.x H - l.x A - l.y B))
    (k : l.Splits F A B d) : l.Splits F A B (d - l.x H) := by
  have s := hl.stable_x g h (hl.high_y hb t)
  rw [sub_right_comm _ _ (l.y B), sub_right_comm _ _ (l.y B)] at t
  have step := (hl.stable_x g h t).fill
  rw [sub_right_comm _ (l.y B)] at step
  have hf : l.w (d-l.x H) ≤ l.marked F A d ⊔ l.w (d-l.x H-l.y B) := by
    refine (hl.shrink (posR h) _).trans (k.trans (sup_le le_sup_left ?_))
    exact step.ge.trans (sup_le le_sup_right ((hl.marked_y g A hb d).trans le_sup_left))
  rw [Splits, ←s.reflects,inf_sup_assoc_of_le]
  case h => exact hl.swap.shrink hb (d-l.x H)
  exact le_inf le_rfl hf

theorem split (g : l.Good F) (ha : 0 ≤ A)
    (h : l.Apart F A B) (t : l.High F (d - l.x A - l.y B)) : l.Splits F A B d := by
  obtain ⟨G,⟨r,c⟩,h⟩ := h
  have hb := posR h
  obtain ⟨H,e,s,rfl,t₁⟩ := hl.fresh_raise d ha r
  apply hl.split_down g s hb t
  obtain ⟨K,i,p,k,t₂⟩ := hl.swap.fresh_raise e hb (max r (l.mass G + l.mass B))
  change e = i - l.y K at k
  change _ < l.v i at t₂
  rw [sub_right_comm _ _ (l.y B), sub_right_comm _ _ (l.y B),
    sub_right_comm _ (l.x H)] at t
  subst e
  apply Splits.swap (l := l.swap)
  refine hl.swap.split_down g p ha (hl.high_x (posR s) t).swap (Splits.swap ?_)
  rw [hl.u_y] at t₁
  have q := c i t₁ ((le_max_left ..).trans_lt t₂)
  have tt : 0 ≤ l.v (i - l.y G - l.y B) := by
    rw [hl.v_y, hl.v_y]
    linarith only [(le_max_right ..).trans_lt t₂]
  exact (hl.swap.w_sup (d:=i) h tt).ge.trans (sup_le_sup q le_rfl)

theorem stable_y (g : l.Good F) (ha : 0 ≤ A) (h : l.Apart F A B)
    (t : l.High F (d - l.y B - l.x A)) : l.Stable F A (d - l.y B) d := by
  have hb := posR h.choose_spec.2
  have t' : l.High F (d - l.x A - l.y B) := by rwa [sub_right_comm]
  apply hl.stable g ha t (hl.high_y hb t') (hl.f_y d B) (hl.marked_y g A hb d)
  rw [sup_comm]
  exact le_antisymm (sup_le (hl.marked_le g ha d) (hl.swap.shrink hb d))
    (hl.split g ha h t')

theorem propagate (g : l.Good F) (ha : 0 ≤ A) (hg : 0 ≤ G)
    (h : l.Covers F A G) (t : l.High F (d - l.x A)) :
    l.w (d-l.y G) ≤ l.marked F A d := by
  obtain ⟨r,c⟩ := h
  obtain ⟨H,e,j,rfl,t₁⟩ := hl.fresh_raise d ha r
  rw [←(hl.stable_x g j t).reflects]
  refine le_inf (hl.swap.shrink hg _) ?_
  rw [sub_right_comm]
  refine (hl.shrink (posR j) _).trans ?_
  rw [sub_right_comm] at t
  obtain ⟨K,i,p,k,t₂⟩ := hl.swap.fresh_raise e hg r
  change e = i - l.y K at k
  subst e
  rw [hl.u_y] at t₁
  rw [←(hl.stable_y g ha ⟨G,⟨r,c⟩,p⟩ (hl.high_x (posR j) t)).reflects]
  refine le_inf (hl.swap.shrink hg _) ?_
  rw [sub_right_comm]
  exact (hl.swap.shrink (posR p) _).trans (c i t₁ t₂)

end Valid
end Beam
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
