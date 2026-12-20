module
public import OAI.NumberTheory.HeckeWeil.G.Stack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Mixing blocks -/

open OAI.NumberTheory.HeckeWeil.AR Blocks Web

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A B : F}
variable (I : Slots) (g : I.GLQ) (x y : W (F.copy I ▣ A))

lemma isometry_mix : Isometry (mix I g (A := A) (W := W)) :=
  Isometry.of_dist_eq (dist_mix I g)

@[fun_prop] lemma continuous_mix : Continuous (mix I g (A := A) (W := W)) :=
  (isometry_mix I g).continuous

lemma mix_ten_zero (z : W A) : mix I g (0 ⊗ᵍ z) = 0 ⊗ᵍ z := by
  rw [← stack_const, mix_const]

@[simp] lemma mix_zero : mix I g (W.o (F.copy I ▣ A)) = 0 := by
  simpa using mix_ten_zero I g (0 : W A)

@[simp] lemma mix_anchor (t : ℝ) :
    mix I g (anchor t : W (F.copy I ▣ A)) = anchor t := by
  simp [anchor, mix_shift]

@[simp] lemma size_mix : size (mix I g x) = size x := by
  simpa [size] using dist_mix I g x (W.o _)

@[simp] lemma pair_mix : pair (mix I g x) (mix I g y) = pair x y := by
  simp [pair, dist_mix]

@[simp] lemma len_mix : len (mix I g x) = len x := by
  simpa using pair_mix I g x (anchor 1)

@[simp] lemma dev_mix : dev (mix I g x) = mix I g (dev x) := by
  simp [dev, mix_shift]

@[simp] lemma mix_symm : mix I g.symm (mix I g x) = x := by
  rw [← mix_trans, LinearEquiv.self_trans_symm, mix_id]

@[simp] lemma mix_symm' : mix I g (mix I g.symm x) = x := mix_symm I g.symm x

@[simp] lemma mix_le_iff : mix I g x ≤ mix I g y ↔ x ≤ y := by
  simp only [← inf_eq_left, ← mix_inf, (isometry_mix I g).injective.eq_iff]

def mixOrd : W (F.copy I ▣ A) ≃o W (F.copy I ▣ A) where
  toFun := mix I g
  invFun := mix I g.symm
  left_inv := mix_symm I g
  right_inv := mix_symm' I g
  map_rel_iff' := mix_le_iff I g _ _

lemma mix_sup : mix I g (x ⊔ y) = mix I g x ⊔ mix I g y :=
  map_sup (mixOrd I g) x y

lemma mix_chord (t : unitInterval) :
    mix I g (chord x y t) = chord (mix I g x) (mix I g y) t :=
  ((fraction_chord x y t).map (isometry_mix I g)).eq

lemma mix_dil [Conic W] (s : ℝ) : mix I g (dil s x) = dil s (mix I g x) := by
  refine radial_extends dil (fun _ h _ => by simp [dil_nonpos h])
    (fun _ h => inv_dil_dil h) (mix I g) ?_ s x
  intro t z
  rw [← chord_zero_left, mix_chord, mix_zero, chord_zero_left]

lemma mix_cadd [Conic W] : mix I g (cadd x y) = cadd (mix I g x) (mix I g y) := by
  simp [cadd_eq, mix_dil, mix_chord]

lemma clip_mix (a b : ℝ) : clip (mix I g x) a b = mix I g (clip x a b) := by
  simp [clip, mix_sup, mix_inf]

lemma coupling_mix (z w : W B) :
    coupling (mix I g x) (mix I g y) z w = coupling x y z w := by
  unfold coupling
  rw [← W.dist_act (F.assoc ..), ← mix_ten, ← mix_ten, dist_mix, dist_act, dist_mix]

@[simp] lemma center_mix : Center (mix I g x) ↔ Center x := by
  rw [center_iff_coupling, center_iff_coupling, ← mix_zero I g,
    coupling_mix, coupling_comm, coupling_mix, mix_zero]

variable {x}

lemma tight_mix (hx : Tight x) : Tight (mix I g x) := by
  apply isClosed_tight.mem_of_tendsto (((continuous_mix I g).tendsto _).comp hx.tendsto_clip)
  exact Filter.Eventually.of_forall fun _ => by
    rw [Function.comp_apply, ← clip_mix]
    exact (capped_clip ..).tight

instance : Subweb.ArrayClosed (fun A => tightSet (W A)) where
  stack_mem I _ _ := tight_stack I
  mix_mem I _ g := tight_mix I g

end OAI.NumberTheory.HeckeWeil.G
