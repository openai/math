module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel.RelNorm

/-! # Basic calculus with price caps -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching

variable {z : Zone} {ι : Type*}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {Z : ι → Jet z (V 4)} {x : ∀ [UIdx], z.Loc} {k m : ℕ} {a b : Bool} {s t : Hy ℝ}
variable {f f' : Jet z E} {g : Jet z F}

theorem Cap.val (h : Cap Z x k b f s) : ‖f x‖ ≲{b} s := h [] (Nat.zero_le _)

theorem cap_zero_iff : Cap Z x 0 b f s ↔ ‖f x‖ ≲{b} s :=
  ⟨Cap.val, fun h l hl ↦ by cases l with
  | nil => exact h
  | cons => cases hl⟩

theorem Cap.mono (h : Cap Z x k b f s) (hm : m ≤ k) : Cap Z x m b f s :=
  fun l hl ↦ h l (hl.trans hm)

theorem Cap.bound (h : Cap Z x k b f s) : Cap Z x k false f s :=
  fun l hl ↦ (h l hl).bound

theorem Cap.of_little (h : Cap Z x k true f s) : Cap Z x k b f s :=
  fun l hl ↦ Rel.of_little (h l hl)

theorem Cap.trans (h : Cap Z x k b f s) (hst : s ≲ t) : Cap Z x k b f t :=
  fun l hl ↦ (h l hl).trans hst

theorem Cap.trans_rel (h : Cap Z x k a f s) (hst : s ≲{b} t) : Cap Z x k b f t :=
  fun l hl ↦ Rel.pre (h l hl).bound hst

theorem Cap.Ds (h : Cap Z x k b f s) (l : List ι) (hl : l.length + m ≤ k) :
    Cap Z x m b (Jet.Ds Z l f) s := by
  intro p hp
  simp only [← Jet.Ds_append]
  exact h _ (by rw [List.length_append]; omega)

theorem Cap.D (h : Cap Z x (k+1) b f s) (i : ι) :
    Cap Z x k b (Jet.D (Z i) f) s :=
  h.Ds [i] (by rw [List.length_singleton, Nat.add_comm])

theorem Cap.step (h : ‖f x‖ ≲{b} s)
    (hd : ∀ i, Cap Z x k b (Jet.D (Z i) f) s) :
    Cap Z x (k+1) b f s := by
  intro l hl
  induction l using List.reverseRecOn with
  | nil => exact h
  | append_singleton l i =>
    simp only [Jet.Ds_snoc]
    exact hd i l (by simpa using hl)

theorem Cap.zero : Cap Z x k b (0 : Jet z E) s := by
  intro l _
  simp only [Jet.Ds_zero]
  exact Rel.norm_zero

theorem Cap.const {c : Hy E} (h : ‖c‖ ≲{b} s) : Cap Z x k b (Jet.const z c) s := by
  intro l _
  by_cases hl : l = []
  · subst l; exact h
  simp only [Jet.Ds_const _ hl]
  exact Rel.norm_zero

theorem Cap.neg (h : Cap Z x k b f s) : Cap Z x k b (-f) s := by
  intro l hl
  simp only [Ds_neg]
  exact Rel.norm_neg (h l hl)

theorem Cap.add (h : Cap Z x k b f s) (h' : Cap Z x k b f' s) :
    Cap Z x k b (f + f') s := by
  intro l hl
  simp only [Ds_add]
  exact Rel.norm_add (h l hl) (h' l hl)

theorem Cap.sub (h : Cap Z x k b f s) (h' : Cap Z x k b f' s) :
    Cap Z x k b (f - f') s := by
  intro l hl
  simp only [Ds_sub]
  exact Rel.norm_sub (h l hl) (h' l hl)

theorem Cap.sum {β : Type*} {I : Finset β} {p : β → Jet z E}
    (h : ∀ i ∈ I, Cap Z x k b (p i) s) : Cap Z x k b (∑ i ∈ I, p i) s := by
  intro l hl
  simp only [Ds_sum, run_sum]
  exact Rel.norm_sum fun i hi ↦ h i hi l hl

theorem Cap.map (L : E →L[ℝ] F) (h : Cap Z x k b f s) :
    Cap Z x k b (Jet.map L f) s := by
  intro l hl
  simp only [Ds_map]
  exact Rel.norm_map L (h l hl)

theorem Cap.real_smul (c : ℝ) (h : Cap Z x k b f s) : Cap Z x k b (c • f) s :=
  h.map (c • ContinuousLinearMap.id ℝ E)

theorem Cap.pair (h : Cap Z x k b f s) (h' : Cap Z x k b g s) :
    Cap Z x k b (f.pair g) s := by
  intro l hl
  simp only [Ds_pair]
  exact Rel.norm_pair (h l hl) (h' l hl)

theorem Cap.fst {p : Jet z (E × F)} (h : Cap Z x k b p s) : Cap Z x k b p.fst s :=
  h.map (.fst ℝ E F)

theorem Cap.snd {p : Jet z (E × F)} (h : Cap Z x k b p s) : Cap Z x k b p.snd s :=
  h.map (.snd ℝ E F)

variable {α : Type} [Fintype α]

theorem Cap.pi {p : α → Jet z E} (h : ∀ i, Cap Z x k b (p i) s) :
    Cap Z x k b (Jet.pi p) s := by
  intro l hl
  simp only [Ds_pi, run_pi]
  exact Rel.norm_pi fun i ↦ h i l hl

theorem Cap.get {p : Jet z (α → E)} (h : Cap Z x k b p s) (i : α) :
    Cap Z x k b (p.get i) s :=
  h.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => E) i)

/-! ## Products

For the Leibniz estimate, one only needs bound products at the point over
distributions of derivatives. There is also a variant which keeps the principal
term with no derivatives on the first factor.
-/

theorem Ds_bilin_bound (B : E →L[ℝ] F →L[ℝ] G) (l : List ι)
    (h : ∀ p q : List ι, p.length + q.length = l.length →
      ‖Ds Z p f x‖ * ‖Ds Z q g x‖ ≲{b} s) :
    ‖Ds Z l (bilin B f g) x‖ ≲{b} s := by
  induction l using List.reverseRecOn generalizing f g with
  | nil => exact Rel.norm_bilin B (h [] [] rfl)
  | append_singleton l i ih =>
    simp only [Ds_snoc, D_bilin, Ds_add, run_add]
    refine Rel.norm_add (ih ?_) (ih ?_) <;> intro p q hpq
    · simpa only [Ds_snoc] using h (p ++ [i]) q
        (by simp only [List.length_append]; omega)
    · simpa only [Ds_snoc] using h p (q ++ [i])
        (by simp only [List.length_append]; omega)

theorem Ds_bilin_principal (B : E →L[ℝ] F →L[ℝ] G) (l : List ι)
    (h : ∀ p q : List ι, p.length + q.length = l.length → 0 < p.length →
      ‖Ds Z p f x‖ * ‖Ds Z q g x‖ ≲{b} s) :
    ‖Ds Z l (bilin B f g) x - B (f x) (Ds Z l g x)‖ ≲{b} s := by
  induction l using List.reverseRecOn generalizing g with
  | nil => simpa only [Ds_nil, run_bilin, sub_self] using Rel.norm_zero
  | append_singleton l i ih =>
    simp only [Ds_snoc, D_bilin, Ds_add, run_add, add_sub_assoc]
    refine Rel.norm_add (Ds_bilin_bound B l ?_) (ih ?_)
    · intro p q hpq
      simpa only [Ds_snoc] using h (p ++ [i]) q
        (by simp only [List.length_append]; omega) (by simp)
    · intro p q hpq hp
      simpa only [Ds_snoc] using h p (q ++ [i])
        (by simp only [List.length_append]; omega) hp

theorem Cap.bilin (B : E →L[ℝ] F →L[ℝ] G)
    (hf : Cap Z x k a f s) (hg : Cap Z x k b g t) :
    Cap Z x k (a||b) (Jet.bilin B f g) (s*t) :=
  fun l hl ↦ Ds_bilin_bound B l fun p q hpq ↦
    Rel.mul (hf p (by omega)) (hg q (by omega))

theorem Cap.ap {L : Jet z (E →L[ℝ] F)}
    (hL : Cap Z x k a L s) (hf : Cap Z x k b f t) :
    Cap Z x k (a||b) (L.ap f) (s*t) :=
  hL.bilin (.id ℝ _) hf

theorem Cap.smul {r : Jet z ℝ} (hr : Cap Z x k a r s) (hf : Cap Z x k b f t) :
    Cap Z x k (a||b) (r • f) (s*t) :=
  hr.bilin (.lsmul ℝ ℝ) hf

theorem Cap.mul {r r' : Jet z ℝ} (hr : Cap Z x k a r s) (hr' : Cap Z x k b r' t) :
    Cap Z x k (a||b) (r*r') (s*t) :=
  hr.smul hr'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
