module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Rect
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Lattice

/-!
# Light: skinny kinetic vanishing

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Beam

variable {P D C L : Type} [AddCommGroup P] [Lattice P] [AddCommGroup C]
  [CompleteLattice L]
variable {l : Beam P D C L} {A B : P} {d : C} {F : D}

namespace Valid
variable (hl : l.Valid)
include hl



/-- Jaw bound using a single x-probe and y-width deficit ε. -/
private theorem jaw_step {a : L} (s : l.Small a) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {ε : ℝ} (p : 0 ≤ ε) (q : l.v d ≤ l.mass B + ε)
    (h : a ≤ l.w (d-l.x A) ⊔ l.w (d-l.y B)) :
    l.len a ≤ l.len (a ⊓ l.w (d-l.x A)) + l.mass A*ε*l.f d := by
  have i := hl.small_w (d-l.x A)
  have j := hl.small_w (d-l.y B)
  have k := hl.len_mono (hl.small_sup s i) (hl.small_sup i j) (sup_le h le_sup_left)
  have c := hl.valuation s i
  have r := hl.valuation i j
  rw [hl.meet_xy ha hb] at r
  suffices l.len (l.w (d-l.y B)) - l.len (l.w (d-l.x A-l.y B)) ≤ l.mass A*ε*l.f d by
    linarith only [this,r,k,c]
  simp only [hl.len_w,hl.u_y,hl.v_y,hl.f_y,hl.u_x,hl.v_x,hl.f_x]
  rw [←sub_mul,←sub_mul]
  apply mul_le_mul_of_nonneg_right _ (hl.f_nonneg _)
  refine mul_le_mul ?_ (max_le (by linarith only [q]) p) (le_max_right ..) (hl.mass_nonneg ha)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [le_max_left (l.u d-l.mass A) 0])
    (add_nonneg (hl.mass_nonneg ha) (le_max_right ..))

variable [IsOrderedAddMonoid P]

omit hl in
theorem inf_sum_zero {ι : Type*} {f : ι → P} {I : Finset ι} (ha : 0 ≤ A)
    (h : ∀ i ∈ I, A ⊓ f i = 0) : A ⊓ ∑ i ∈ I, f i = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [ha]
  | @insert i I k ih =>
    have hi := h i (Finset.mem_insert_self ..)
    have hI := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert k]
    apply le_antisymm _ (le_inf ha (add_nonneg (posR hi) (posR hI)))
    refine le_trans (le_inf inf_le_left ?_) hI.le
    calc
      _ ≤ (A ⊓ f i) + ∑ j ∈ I, f j := by
        rw [inf_add]
        exact inf_le_inf (le_add_of_nonneg_right (posR hI)) le_rfl
      _ = _ := by rw [hi,zero_add]

/-- Disjoint jaw family of total x-width r forces length ≤ εr. -/
theorem jaws (g : l.Good F) {ε : ℝ} (p : 0 ≤ ε)
    {ι : Type} {a b : ι → P} (I : Finset ι)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : Pairwise (fun i j => a i ⊓ a j = 0))
    (hm : l.u d ≤ l.mass (∑ i ∈ I, a i)) (hq : ∀ i, l.v d ≤ l.mass (b i) + ε)
    (ht : ∀ i, l.z F d ≤ l.w (d-l.x (a i)) ⊔ l.w (d-l.y (b i))) :
    l.len (l.z F d) ≤ l.mass (∑ i ∈ I, a i) * ε * l.f d := by
  classical
  have zero : l.w (d-l.x (∑ i ∈ I, a i)) = ⊥ := by
    apply (hl.eq hl.small_bot (hl.small_w _) bot_le _).symm
    rw [hl.len_bot, hl.len_w, hl.u_x,max_eq_right (sub_nonpos.mpr hm),zero_mul,zero_mul]
  suffices l.len (l.z F d) ≤ l.len (l.z F d ⊓ l.w (d-l.x (∑ i ∈ I, a i)))
      + l.mass (∑ i ∈ I, a i) * ε * l.f d by
    rwa [zero, inf_bot_eq, hl.len_bot, zero_add] at this
  clear zero hm
  induction I using Finset.induction_on with
  | empty => simp [hl.z_le g d]
  | @insert i I k ih =>
    have h := inf_sum_zero (f:=a) (I:=I) (ha i)
      (fun j hj => hs (fun e => k (e ▸ hj)))
    refine ih.trans ?_
    have t := hl.jaw_step (hl.small_inf (hl.small_z g d)
      (hl.small_w (d-l.x (∑ i ∈ I,a i)))) (ha i) (hb i) p (hq i) (inf_le_left.trans (ht i))
    rw [inf_assoc,inf_comm (l.w _),hl.meet h] at t
    rw [Finset.sum_insert k, map_add, map_add, sub_add_eq_sub_sub]
    linarith only [t]

end Valid
end Beam
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
