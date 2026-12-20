module
public import OAI.NumberTheory.HeckeWeil.G.Pad
public import OAI.NumberTheory.HeckeWeil.G.Latitude

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Dup.Pad

open AR Web

variable {F : Frame} {A B C D : F} {W : Web F}

lemma flow_left (B : F) (x : W A) : (left A B).flow x = x ⊗ᵍ 0 := by
  exact W.act_id _

lemma flow_right (A : F) (y : W B) : (right A B).flow y = 0 ⊗ᵍ y := by
  exact W.act_swap y _

lemma flow_iso (g : A ⟶ᵍ B) (x : W A) : (iso g).flow x = g ▷ᵍ x := by
  change (F.unitor A ≫ᵍ g) ▷ᵍ (x ⊗ᵍ 0) = _
  simp

lemma flow_trans (p : Pad A B) (q : Pad B C) (x : W A) :
    (p.trans q).flow x = q.flow (p.flow x) := by
  unfold flow trans
  simp only
  rw [← W.ten_zero p.rest q.rest]
  rw [act_seq, inv_assoc_act, act_seq, act_par, act_id]

lemma flow_par (p : Pad A C) (q : Pad B D) (x : W A) (y : W B) :
    (p.par q).flow (x ⊗ᵍ y) = p.flow x ⊗ᵍ q.flow y := by
  unfold flow par
  simp only
  rw [← W.ten_zero p.rest q.rest]
  rw [act_seq, act_shuffle, act_par]

lemma pair_flow (p : Pad A B) (x y : W A) :
    pair (p.flow x) (p.flow y) = pair x y := by simp [pair]

variable [Lat W] (p : Pad A B)

lemma len_flow (x : W A) : len (p.flow x) = len x := by simp [flow]

lemma flow_shift (x : W A) (t : ℝ) :
    p.flow (shift x t) = shift (p.flow x) t := by
  simp [flow, Lat.shift_ten, Lat.act_shift]

lemma flow_anchor (t : ℝ) :
    p.flow (W := W) (anchor t) = anchor t := by
  simp [anchor, flow_shift]

lemma flow_inf (x y : W A) : p.flow (x ⊓ y) = p.flow x ⊓ p.flow y := by
  simp [flow, Lat.inf_ten, Lat.act_inf]

lemma flow_sup (x y : W A) : p.flow (x ⊔ y) = p.flow x ⊔ p.flow y := by
  simp [flow, Lat.sup_ten, Lat.act_sup]

lemma mono : Monotone (p.flow (W := W)) := by
  intro x y h
  rw [← inf_eq_left, ← flow_inf, inf_eq_left.mpr h]

lemma capped {x : W A} (hx : Capped x) : Capped (p.flow x) :=
  (hx.gten capped_zero).gact _

lemma flow_dil [Conic W] (t : ℝ) (x : W A) :
    p.flow (dil t x) = dil t (p.flow x) := by
  simp [flow, ← act_dil, ← ten_dil]

end OAI.NumberTheory.HeckeWeil.G.Dup.Pad
