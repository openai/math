module

public import OAI.NumberTheory.Langlands.Arena.Quad

/-!
# Basic API for two-step algebras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Arena.Quad

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  (q : Quad V W)

lemma homog_form (v) : q.arena.gr.Homog 1 (q.form v) := by
  intro t; apply q.ext <;> simp

lemma homog_last (w) : q.arena.gr.Homog 2 (q.last w) := by
  intro t; apply q.ext <;> simp

lemma decomp (x) :
    q.aug x • (1:q.arena) + q.form (q.mid x) + q.last (q.top x) = x := by
  apply q.ext <;> simp

lemma proj_eq (i x) :
    q.arena.gr.proj i x =
      (if i = 0 then q.aug x • (1:q.arena) else 0) +
      (if i = 1 then q.form (q.mid x) else 0) +
      (if i = 2 then q.last (q.top x) else 0) := by
  conv_lhs => rw [← q.decomp x]
  rw [map_add,map_add,(q.arena.homog_one.smul _).proj,(q.homog_form _).proj,
    (q.homog_last _).proj]

lemma eq_aug {x} (hx : q.arena.gr.Homog 0 x) : x = q.aug x • (1:q.arena) := by
  simpa [q.proj_eq] using hx.proj_self.symm

lemma eq_form {x} (hx : q.arena.gr.Homog 1 x) : x = q.form (q.mid x) := by
  simpa [q.proj_eq] using hx.proj_self.symm

lemma eq_last {x} (hx : q.arena.gr.Homog 2 x) : x = q.last (q.top x) := by
  simpa [q.proj_eq] using hx.proj_self.symm

@[elab_as_elim]
lemma induction {P : q.arena → Prop} (x : q.arena)
    (one : P 1) (form : ∀ v, P (q.form v)) (last : ∀ w, P (q.last w))
    (smul : ∀ (z : ℂ) x, P x → P (z • x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  rw [← q.decomp x]
  exact add _ _ (add _ _ (smul _ _ one) (form _)) (last _)

attribute [local simp] aug_mul mid_mul top_mul

lemma form_mul (v x) :
    q.form v * x = q.aug x • q.form v + q.last (q.μ v (q.mid x)) := by
  apply q.ext <;> simp

lemma form_mul_form (u v) : q.form u * q.form v = q.last (q.μ u v) := by
  simp [form_mul]

lemma last_mul (w x) : q.last w * x = q.aug x • q.last w := by
  apply q.ext <;> simp

lemma mul_last (x w) : x * q.last w = q.aug x • q.last w := by
  apply q.ext <;> simp

@[simp] lemma norm_unitL (z) : ‖q.arena.unitL z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [q.norm_sq _,unitL_apply]

@[simp] lemma norm_form (v) : ‖q.form v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [q.norm_sq _]

@[simp] lemma norm_last (w) : ‖q.last w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [q.norm_sq _]

variable {V' W' : Type}
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [NormedSpace ℂ W'] [CompleteSpace W']
  (q' : Quad V' W') {σ : ℂ →+* ℂ} [RingHomIsometric σ]
  (f : V →SL[σ] V') (g : W →SL[σ] W')

/-- Extend on the two positive degrees. -/
def diag : q.arena →SL[σ] q'.arena :=
  let s : ℂ →SL[σ] ℂ := ⟨σ.toSemilinearMap, σ.isometry.continuous⟩
  q'.arena.unitL.comp (s.comp q.aug) +
    q'.form.comp (f.comp q.mid) + q'.last.comp (g.comp q.top)

lemma diag_apply (x) :
    q.diag q' f g x = σ (q.aug x) • (1:q'.arena) +
      q'.form (f (q.mid x)) + q'.last (g (q.top x)) := rfl

@[simp] lemma aug_diag (x) : q'.aug (q.diag q' f g x) = σ (q.aug x) := by simp [diag_apply]
@[simp] lemma mid_diag (x) : q'.mid (q.diag q' f g x) = f (q.mid x) := by simp [diag_apply]
@[simp] lemma top_diag (x) : q'.top (q.diag q' f g x) = g (q.top x) := by simp [diag_apply]

@[simp] lemma diag_one : q.diag q' f g 1 = 1 := by simp [diag_apply]
@[simp] lemma diag_form (v) : q.diag q' f g (q.form v) = q'.form (f v) := by simp [diag_apply]
@[simp] lemma diag_last (w) : q.diag q' f g (q.last w) = q'.last (g w) := by simp [diag_apply]

lemma diag_pres : q.arena.gr.Pres q'.arena.gr (q.diag q' f g) := by
  intro i x hx
  by_cases h : i = 0
  · subst i; rw [q.eq_aug hx,map_smulₛₗ,diag_one]; exact q'.arena.homog_one.smul _
  by_cases h1 : i = 1
  · subst i; rw [q.eq_form hx,diag_form]; exact q'.homog_form _
  by_cases h2 : i = 2
  · subst i; rw [q.eq_last hx,diag_last]; exact q'.homog_last _
  rw [← hx.proj_self,q.proj_eq]
  simp [h,h1,h2]

/-- The associated morphism when compatible with the pairing. -/
def hom (h : ∀ u v, g (q.μ u v) = q'.μ (f u) (f v)) :
    SHom σ q.arena q'.arena where
  L := q.diag q' f g
  one' := q.diag_one ..
  mul' x y := by
    apply q'.ext <;> simp [h]
  pres := q.diag_pres ..

lemma hom_apply (h x) : q.hom q' f g h x = q.diag q' f g x := rfl

variable {A : Arena}

omit [RingHomIsometric σ] in
lemma hom_ext {f g : SHom σ q.arena A}
    (h : ∀ v, f (q.form v) = g (q.form v)) (k : ∀ w, f (q.last w) = g (q.last w)) :
    f = g := by
  apply SHom.ext'
  intro x
  induction x using q.induction with
  | one => simp
  | form => exact h _
  | last => exact k _
  | smul _ _ hx => rw [map_smulₛₗ,map_smulₛₗ,hx]
  | add _ _ hx hy => simp [hx,hy]

def augHom : q.arena.Hom scalar where
  L := q.aug
  one' := rfl
  mul' := q.aug_mul
  pres := CGrade.pres_of_eq (fun _ _ => rfl)

end Arena.Quad
end OAI.NumberTheory.Langlands
