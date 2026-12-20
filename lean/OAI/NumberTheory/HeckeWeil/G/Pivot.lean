module
public import OAI.NumberTheory.HeckeWeil.G.Shear
public import OAI.NumberTheory.HeckeWeil.G.Clock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Array degeneration hypotheses -/

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] [Conic W] {A : F}

lemma clocked_stack (J : Slots) (r : J → ℝ) (y : J → W A) :
    Clocked (stack J (fun j => anchor (r j))) (stack J y) := by
  intro t ht ε hε
  refine ⟨J, inferInstance, fun f => stack J (fun j => anchor (f j)), fun j => t * r j,
    ?_, ?_, ?_⟩
  · simp [← Blocks.stack_shift, shift_anchor]
  · simpa [← stack_dil, dil_anchor ht] using hε
  intro I e f
  let zip := (F.assoc ..)⁻¹ᵍ ≫ᵍ F.fuse I J ⊠ᵍ F.id A
  let E : Equiv.Perm (I.prod J) :=
    ⟨fun p => (e p.2 p.1, p.2), fun p => ((e p.2).symm p.1, p.2),
     by intro; simp, by intro; simp⟩
  let g := zip ≫ᵍ (F.perm _ _ E.symm ⊠ᵍ F.id A) ≫ᵍ zip⁻¹ᵍ
  have k (x : I → J → W A) :
      g ▷ᵍ stack I (fun i => stack J (x i)) =
      stack I (fun i => stack J (fun j => x (e j i) j)) := by
    unfold g zip
    rw [Web.act_seq, Web.act_seq, Web.inv_act_eq_iff, Blocks.fuse_stack,
      Blocks.fuse_stack I J (fun i j => x (e j i) j), Blocks.perm_stack]
    rfl
  refine ⟨g, by simpa only [Blocks.stack_const] using k (fun _ => y), ?_⟩
  simpa using k (fun i _ => anchor (f i))

lemma shear_cadd (x y u v : W A) (h₁ : u ≤ x) (h₂ : u ≤ y) (h₃ : x ≤ v) (h₄ : y ≤ v) :
    cadd (v ⊕ᵍ u) (shear x y) = cadd (v ⊕ᵍ u) ((x ⊓ y) ⊕ᵍ (x ⊔ y)) := by
  have e := Blocks.shear_elim x y u v h₁ h₂ h₃ h₄
  have f : x ⊓ y ≤ v := inf_le_left.trans h₃
  have g : u ≤ x ⊔ y := h₁.trans le_sup_left
  rw [cadd_comm, cadd_comm (v ⊕ᵍ u), ← cadd_sort, ← cadd_sort (_ ⊕ᵍ _),
    e.1, e.2, pairStack_inf, pairStack_sup, inf_eq_left.mpr f, inf_eq_right.mpr g,
    sup_eq_right.mpr f, sup_eq_left.mpr g]

lemma touch_shear {x y : W A} (hx : Tight x) (hy : Tight y) :
    Touch (anchor 1 ⊕ᵍ anchor (-1)) (shear x y) ((x ⊓ y) ⊕ᵍ (x ⊔ y)) := by
  let X (t : ℝ) := clip x (-t) t
  let Y (t : ℝ) := clip y (-t) t
  let D (t : ℝ) := dil t ((anchor 1 : W A) ⊕ᵍ anchor (-1))
  let split (x y : W A) := (x ⊓ y) ⊕ᵍ (x ⊔ y)
  have h : Tendsto (fun t => shear (X t) (Y t)) atTop (𝓝 (shear x y)) := by
    refine ((continuous_mix ..).tendsto _).comp (tendsto_stack _ ?_)
    intro i
    cases i
    · exact hx.tendsto_clip
    · exact hy.tendsto_clip
  have k : Tendsto (fun t => split (X t) (Y t)) atTop (𝓝 (split x y)) := by
    refine tendsto_stack _ ?_
    intro i
    cases i
    · exact hx.tendsto_clip.inf_nhds hy.tendsto_clip
    · exact hx.tendsto_clip.sup_nhds hy.tendsto_clip
  have e := ((tendsto_const_nhds (x := shear x y)).dist h).add
    (k.dist (tendsto_const_nhds (x := split x y)))
  rw [dist_self, dist_self, zero_add] at e
  refine squeeze_zero' (.of_forall (fun _ => dist_nonneg)) ?_ e
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have r : -t ≤ t := by linarith
  have Xc := inCap_clip x r
  have Yc := inCap_clip y r
  have p : cadd (D t) (shear (X t) (Y t)) = cadd (D t) (split (X t) (Y t)) := by
    unfold D
    rw [dil_pairStack, dil_anchor ht, dil_anchor ht, mul_one, mul_neg_one]
    exact shear_cadd _ _ _ _ Xc.1 Yc.1 Xc.2 Yc.2
  have d (a b) : dist (cadd (D t) a) (cadd (D t) b) ≤ dist a b := by
    simpa using dist_cadd_le (D t) a (D t) b
  exact (dist_triangle _ _ _).trans (add_le_add (d _ (shear (X t) (Y t))) (by rw [p]; exact d _ _))

end OAI.NumberTheory.HeckeWeil.G
