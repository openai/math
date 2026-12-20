module
public import OAI.NumberTheory.HeckeWeil.EN.Caps

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open OAI.NumberTheory.Transcendence.Schanuel.CAT AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

/-- Metric projection to tensors. -/
def projected (x : G (A ×ₑ B)) : G (A ×ₑ B) := (split x).1 ⊗ₑ (split x).2

/-- Image of tensor. -/
abbrev splitSet (G : Geo s) (A B : Reg s) : Set (G (A ×ₑ B)) :=
  Set.range (Function.uncurry tensor)

lemma tensor_mem (a : G A) (b : G B) : a ⊗ₑ b ∈ splitSet G A B := ⟨(a, b), rfl⟩

lemma geoconvex_splitSet : Geoconvex (splitSet G A B) := by
  rintro _ ⟨⟨x, y⟩, rfl⟩ _ ⟨⟨z, w⟩, rfl⟩ r
  change chord (x ⊗ₑ y) (z ⊗ₑ w) r ∈ _
  rw [chord_tensor]
  exact tensor_mem _ _

lemma projects_split (x : G (A ×ₑ B)) :
    Projects (splitSet G A B) x (projected x) := by
  have h := geoconvex_splitSet.projects
    closedEmbedding_tensor.isClosed_range.isComplete ⟨_, tensor_mem 0 0⟩ x
  obtain ⟨⟨a, b⟩, e⟩ := h.mem
  rw [← e] at h
  change Projects _ x (a ⊗ₑ b) at h
  have m : ∀ a b, dist x ((split x).1 ⊗ₑ (split x).2) ≤ dist x (a ⊗ₑ b) := by
    unfold split
    exact Classical.epsilon_spec (p := fun p : G A × G B =>
        ∀ c d, dist x (p.1 ⊗ₑ p.2) ≤ dist x (c ⊗ₑ d))
      ⟨(a, b), fun c d => h.dist_le (tensor_mem c d)⟩
  have : projected x = a ⊗ₑ b := h.unique (tensor_mem _ _) (m a b)
  rwa [this]

/-- Pythagorean inequality for metric projection. -/
lemma split_variance (x : G (A ×ₑ B)) (a : G A) (b : G B) :
    dist x (projected x) ^ 2 + dist (projected x) (a ⊗ₑ b) ^ 2 ≤
      dist x (a ⊗ₑ b) ^ 2 :=
  (projects_split x).sq_le (tensor_mem a b)

lemma projected_min (x : G (A ×ₑ B)) (a : G A) (b : G B) :
    dist x (projected x) ≤ dist x (a ⊗ₑ b) :=
  (projects_split x).dist_le (tensor_mem a b)

lemma split_eq {x : G (A ×ₑ B)} {a : G A} {b : G B}
    (h : ∀ c d, dist x (a ⊗ₑ b) ≤ dist x (c ⊗ₑ d)) :
    split x = (a, b) :=
  closedEmbedding_tensor.injective
    ((projects_split x).unique (tensor_mem a b) (h _ _)).symm

@[simp] lemma split_tensor (a : G A) (b : G B) :
    split (a ⊗ₑ b) = (a, b) :=
  split_eq (fun _ _ => by rw [dist_self]; exact dist_nonneg)

@[simp] lemma projected_tensor (a : G A) (b : G B) :
    projected (a ⊗ₑ b) = a ⊗ₑ b := by simp [projected]

@[simp] lemma split_anchor (t : ℝ) :
    split (anch G (A ×ₑ B) t) = (anchor t, anchor t) := by
  rw [anch, ← tensor_anchor, split_tensor]

@[simp] lemma split_zero : split (0 : G (A ×ₑ B)) = (0, 0) := by
  rw [← tensor_zero, split_tensor]

@[simp] lemma split_projected (x : G (A ×ₑ B)) : split (projected x) = split x := by
  simp [projected]

lemma dist_projected (x y : G (A ×ₑ B)) :
    dist (projected x) (projected y) ≤ dist x y :=
  (projects_split x).contract (projects_split y)

lemma dist_sq_split (x y : G (A ×ₑ B)) :
    dist (split x).1 (split y).1 ^ 2 + dist (split x).2 (split y).2 ^ 2 ≤ dist x y ^ 2 := by
  rw [← dist_sq_tensor]
  exact pow_le_pow_left₀ dist_nonneg (dist_projected x y) _

lemma dist_split_fst (x y : G (A ×ₑ B)) :
    dist (split x).1 (split y).1 ≤ dist x y :=
  (dist_left_le ..).trans (dist_projected x y)

lemma dist_split_snd (x y : G (A ×ₑ B)) :
    dist (split x).2 (split y).2 ≤ dist x y :=
  (dist_right_le ..).trans (dist_projected x y)

lemma dist_split (x y : G (A ×ₑ B)) : dist (split x) (split y) ≤ dist x y :=
  max_le (dist_split_fst ..) (dist_split_snd ..)

lemma lipschitz_split : LipschitzWith 1 (split : G (A ×ₑ B) → _) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_split x y

@[fun_prop] lemma continuous_split : Continuous (split : G (A ×ₑ B) → _) :=
  lipschitz_split.continuous

@[fun_prop] lemma continuous_projected : Continuous (projected : G (A ×ₑ B) → _) := by
  unfold projected; fun_prop

lemma split_shift (x : G (A ×ₑ B)) (t : ℝ) :
    split (shift x t) = (shift (split x).1 t, shift (split x).2 t) := by
  apply split_eq
  intro c d
  rw [← shift_tensor, dist_shift, dist_shift_left, shift_tensor]
  exact projected_min ..

lemma split_act_prod (g : Gate A C) (h : Gate B D) (x : G (A ×ₑ B)) :
    split ((g.prod h).act x) = (g.act (split x).1, h.act (split x).2) := by
  apply split_eq
  intro c d
  rw [← Gate.act_prod, Gate.dist_act, Gate.dist_act_eq, Gate.symm_prod, Gate.act_prod]
  exact projected_min ..

lemma projected_act_prod (g : Gate A C) (h : Gate B D) (x : G (A ×ₑ B)) :
    projected ((g.prod h).act x) = (g.prod h).act (projected x) := by
  simp [projected, split_act_prod]

lemma split_swap (x : G (A ×ₑ B)) :
    split ((Gate.swap _ _).act x) = ((split x).2, (split x).1) := by
  apply split_eq
  intro c d
  rw [← Gate.act_swap (split x).1, Gate.dist_act, Gate.dist_act_eq,
    Gate.symm_swap, Gate.act_swap]
  exact projected_min ..

lemma size_variance_projected (x : G (A ×ₑ B)) :
    dist x (projected x) ^ 2 + size (projected x) ^ 2 ≤ size x ^ 2 := by
  simpa [size] using split_variance x 0 0

lemma size_projected_le (x : G (A ×ₑ B)) : size (projected x) ≤ size x := by
  simpa [size, projected] using dist_projected x 0

@[simp] lemma len_projected (x : G (A ×ₑ B)) : len (projected x) = len x := by
  symm
  apply sub_eq_zero.mp (slope_zero (b :=
    (size x ^ 2 - size (projected x) ^ 2 - dist x (projected x) ^ 2) / 2) ?_)
  intro t
  have h := split_variance x (anchor t) (anchor t)
  rw [tensor_anchor, anchor, dist_sq_shift_right, dist_sq_shift_right] at h
  unfold size; linarith

lemma len_split (x : G (A ×ₑ B)) :
    len (split x).1 + len (split x).2 = len x := by
  rw [← len_tensor]; exact len_projected x

section
variable [Conical G]

lemma split_dil (x : G (A ×ₑ B)) (t : ℝ) :
    split (dil t x) = (dil t (split x).1, dil t (split x).2) := by
  rcases le_or_gt t 0 with h | h
  · simp [dil_nonpos h]
  apply split_eq
  intro c d
  rw [← dil_inv_dil h c, ← dil_inv_dil h d, ← dil_tensor, ← dil_tensor,
    dist_dil h.le, dist_dil h.le]
  exact mul_le_mul_of_nonneg_left (projected_min ..) h.le

lemma pair_projected (x : G (A ×ₑ B)) (a : G A) (b : G B) :
    pair x (a ⊗ₑ b) ≤ pair (projected x) (a ⊗ₑ b) := by
  by_contra! h
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 ≤ t ∧
      size x ^ 2 < 2 * t * (pair x (a ⊗ₑ b) - pair (projected x) (a ⊗ₑ b)) := by
    let k := pair x (a ⊗ₑ b) - pair (projected x) (a ⊗ₑ b)
    have hk : 0 < k := sub_pos.mpr h
    obtain ⟨t, ht⟩ := exists_gt (size x ^ 2 / k)
    exact ⟨t, le_trans (by positivity) ht.le, by nlinarith [(div_lt_iff₀ hk).mp ht]⟩
  have e := split_variance x (dil t a) (dil t b)
  rw [← dil_tensor] at e
  rw [mul_assoc, mul_sub, ← pair_dil_right ht, ← pair_dil_right ht] at ht'
  unfold pair at ht'
  nlinarith

lemma size_variance_projected_eq (x : G (A ×ₑ B)) :
    dist x (projected x) ^ 2 + size (projected x) ^ 2 = size x ^ 2 := by
  refine (size_variance_projected x).antisymm ?_
  have h : pair x (projected x) ≤ pair (projected x) (projected x) := pair_projected x ..
  rw [pair, pair, dist_self] at h
  linarith

end

/-! ## Split projection with tests -/

/-- The grouped projection property on one pair. -/
def InterSplit (x : G (A ×ₑ B)) (y : G (C ×ₑ D)) : Prop :=
  split ((Gate.inter _ _ _ _).act (x ⊗ₑ y)) =
    ((split x).1 ⊗ₑ (split y).1, (split x).2 ⊗ₑ (split y).2)

export GroupLaw (split_prod)
export ProjLaw (spectator)

lemma interSplit [GroupLaw G] (x : G (A ×ₑ B)) (y : G (C ×ₑ D)) : InterSplit x y :=
  split_prod ..

lemma GroupLaw.mk' (h : ∀ {A B C D} (x : G (A ×ₑ B)) (y : G (C ×ₑ D)), InterSplit x y) :
    GroupLaw G where
  split_prod := h
  spectator {A B C} x z := by
    let t := Reg.unit s
    have h0 := h x ((0 : G t) ⊗ₑ z)
    unfold InterSplit at h0
    have e : Gate.assoc A B C =
        (((Gate.refl _).prod ((Gate.runit C).symm.trans (.swap C t))).trans
          (.inter _ _ _ _)).trans ((Gate.runit A).prod (.refl _)) := rfl
    rw [e, Gate.act_trans, split_act_prod, Gate.act_trans, Gate.act_prod, Gate.act_refl,
      Gate.act_trans, Gate.act_runit_symm, Gate.act_swap, h0, split_tensor]
    simp

lemma InterSplit.symm {x : G (A ×ₑ B)} {y : G (C ×ₑ D)} (h : InterSplit x y) :
    InterSplit y x := by
  have e : Gate.inter C D A B =
      ((Gate.swap _ _).trans (.inter _ _ _ _)).trans ((Gate.swap _ _).prod (.swap _ _)) :=
    rfl
  unfold InterSplit at *
  rw [e, Gate.act_trans, split_act_prod, Gate.act_trans, Gate.act_swap, h]
  simp

lemma split_last [ProjLaw G] (x : G (A ×ₑ B)) (z : G C) :
    split ((Gate.last _ _ _).act (x ⊗ₑ z)) = ((split x).1 ⊗ₑ z, (split x).2) := by
  have e : Gate.last A B C =
      (((Gate.swap _ _).prod (.refl _)).trans (.assoc _ _ _)).trans (.swap _ _) := rfl
  rw [e, Gate.act_trans, Gate.act_trans, Gate.act_prod, Gate.act_refl,
    split_swap, spectator, split_swap]

lemma interSplit_right [ProjLaw G] (x : G (A ×ₑ B)) (y : G C) (z : G D) :
    InterSplit x (y ⊗ₑ z) := by
  have e : Gate.inter A B C D =
      ((Gate.assoc _ _ _).symm.trans ((Gate.last _ _ _).prod (.refl _))).trans (.assoc _ _ _) :=
    rfl
  rw [InterSplit, e, Gate.act_trans, Gate.act_trans, Gate.act_assoc_symm, Gate.act_prod,
    Gate.act_refl, spectator, split_last, split_tensor]

lemma interSplit_anchor [ProjLaw G] (x : G (A ×ₑ B)) (t : ℝ) :
    InterSplit x (anch G (C ×ₑ D) t) := by
  rw [anch, ← tensor_anchor]; exact interSplit_right ..

/-- Master bound on displacement: under pairwise spectator hypothesis
`InterSplit`, a product test contracts through split projection. In
particular under `ProjLaw` a test on either part (in either direction)
against a spectator contracts through split projection. -/
lemma disp_sq_split (x : G (A ×ₑ B)) (f : Value A C) (g : Value B D) (y : G (C ×ₑ D))
    (sp : InterSplit x y) :
    disp (split x).1 f (split y).1 ^ 2 + disp (split x).2 g (split y).2 ^ 2 ≤
      disp x (f.prod g) y ^ 2 := by
  let p := Gate.inter A B C D
  let q := (Gate.shear f).prod (Gate.shear g)
  have h := dist_sq_split (p.act (x ⊗ₑ y)) (q.act (p.act (x ⊗ₑ y)))
  have e : q.act (p.act (x ⊗ₑ y)) = p.act ((Gate.shear (f.prod g)).act (x ⊗ₑ y)) := by
    rw [← Gate.act_trans, ← Gate.act_trans]
    rfl
  rw [split_act_prod, sp, e, p.dist_act] at h
  exact h

lemma disp_split_prod_fst (x : G (A ×ₑ B)) (f : Value A C) (g : Value B D) (y : G (C ×ₑ D))
    (sp : InterSplit x y) :
    disp (split x).1 f (split y).1 ≤ disp x (f.prod g) y := by
  apply le_of_sq_le_sq _ (disp_nonneg ..)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (disp_sq_split x f g y sp)

lemma disp_split_fst [ProjLaw G] (x : G (A ×ₑ B)) (f : Value A C) (y : G C) :
    disp (split x).1 f y ≤ disp x (f ∘ₑ Value.fst _ _) y := by
  let g : Value B C := 0
  have h := disp_split_prod_fst x f g (y ⊗ₑ y) (interSplit_right ..)
  rw [split_tensor, show f.prod g =
    Value.inl _ _ ∘ₑ f ∘ₑ Value.fst _ _ from rfl, disp_inl] at h
  exact h

lemma disp_split_target_fst [ProjLaw G] (x : G C) (f : Value C A) (y : G (A ×ₑ B)) :
    disp x f (split y).1 ≤ disp x (Value.inl _ _ ∘ₑ f) y := by
  let g : Value C B := 0
  have h := disp_split_prod_fst (x ⊗ₑ x) f g y (interSplit_right ..).symm
  rw [split_tensor, show f.prod g =
    (Value.inl _ _ ∘ₑ f) ∘ₑ Value.fst _ _ from rfl, disp_fst] at h
  exact h

lemma Emit.split_prod_fst {x : G (A ×ₑ B)} {f : Value A C} {g : Value B D} {y : G (C ×ₑ D)}
    (h : Emit x (f.prod g) y) (sp : InterSplit x y) : Emit (split x).1 f (split y).1 :=
  (disp_nonpos ..).mp ((disp_split_prod_fst x f g y sp).trans h.disp.le)

lemma Lower.split_fst [ProjLaw G] {x : G (A ×ₑ B)} {t : ℝ} (h : Lower x t) :
    Lower (split x).1 t := by
  have hh := Emit.split_prod_fst (f := Value.id A) (g := Value.id B) (x := x)
    h.arrow (interSplit_anchor ..)
  rw [split_anchor] at hh
  exact hh

lemma Upper.split_fst [ProjLaw G] {x : G (A ×ₑ B)} {t : ℝ} (h : Upper x t) :
    Upper (split x).1 t := by
  have hh := Emit.split_prod_fst (f := Value.id A) (g := Value.id B) (y := x)
    h.arrow (interSplit_anchor ..).symm
  rw [split_anchor] at hh
  exact hh

lemma disp_split_prod_snd (x : G (A ×ₑ B)) (f : Value A C) (g : Value B D) (y : G (C ×ₑ D))
    (sp : InterSplit x y) :
    disp (split x).2 g (split y).2 ≤ disp x (f.prod g) y := by
  apply le_of_sq_le_sq _ (disp_nonneg ..)
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (disp_sq_split x f g y sp)

lemma disp_split_snd [ProjLaw G] (x : G (A ×ₑ B)) (f : Value B C) (y : G C) :
    disp (split x).2 f y ≤ disp x (f ∘ₑ Value.snd _ _) y := by
  let g : Value A C := 0
  have h := disp_split_prod_snd x g f (y ⊗ₑ y) (interSplit_right ..)
  rw [split_tensor, show g.prod f =
    Value.inr _ _ ∘ₑ f ∘ₑ Value.snd _ _ from rfl, disp_inr] at h
  exact h

lemma disp_split_target_snd [ProjLaw G] (x : G C) (f : Value C B) (y : G (A ×ₑ B)) :
    disp x f (split y).2 ≤ disp x (Value.inr _ _ ∘ₑ f) y := by
  let g : Value C A := 0
  have h := disp_split_prod_snd (x ⊗ₑ x) g f y (interSplit_right ..).symm
  rw [split_tensor, show g.prod f =
    (Value.inr _ _ ∘ₑ f) ∘ₑ Value.snd _ _ from rfl, disp_snd] at h
  exact h

lemma Emit.split_prod_snd {x : G (A ×ₑ B)} {f : Value A C} {g : Value B D} {y : G (C ×ₑ D)}
    (h : Emit x (f.prod g) y) (sp : InterSplit x y) : Emit (split x).2 g (split y).2 :=
  (disp_nonpos ..).mp ((disp_split_prod_snd x f g y sp).trans h.disp.le)

lemma Lower.split_snd [ProjLaw G] {x : G (A ×ₑ B)} {t : ℝ} (h : Lower x t) :
    Lower (split x).2 t := by
  have hh := Emit.split_prod_snd (f := Value.id A) (g := Value.id B) (x := x)
    h.arrow (interSplit_anchor ..)
  rw [split_anchor] at hh
  exact hh

lemma Upper.split_snd [ProjLaw G] {x : G (A ×ₑ B)} {t : ℝ} (h : Upper x t) :
    Upper (split x).2 t := by
  have hh := Emit.split_prod_snd (f := Value.id A) (g := Value.id B) (y := x)
    h.arrow (interSplit_anchor ..).symm
  rw [split_anchor] at hh
  exact hh

end OAI.NumberTheory.HeckeWeil.Ent
