module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Fock

/-!
# CAR shear for sweep submodularity

On doubled modes make a shear from right to left.
Also split homogeneous creations as sums of products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Fock

open scoped Kronecker Matrix

variable (F K : Fock)

theorem c_sq (i) : F.c i * F.c i = 0 := by
  ext x y
  exact self_eq_neg.mp (congrArg (fun A : F.M => A x y) (F.cc i i))

private theorem exists_single {i j : F.α} (h : i ≠ j) :
    ∃ s : F.M →ₐ[ℚ] F.M,
    (∀ A, F.τ (s A) = F.τ A) ∧
    (∀ k, k ≠ j → s (F.c k) = F.c k) ∧ s (F.c j) = F.c j - F.c i := by
  let X := F.c i * (F.c j)ᵀ
  have hi : F.c i * X = 0 := by rw [← mul_assoc,c_sq,zero_mul]
  have cm : ∀ k, k ≠ j → F.c k * X = X * F.c k := by
    intro k hk
    rw [← mul_assoc,cc,neg_mul,mul_assoc,F.ca hk,mul_neg,neg_neg,mul_assoc]
  have sq : X * X = 0 := by
    calc
      _ = X * F.c i * (F.c j)ᵀ := (mul_assoc ..).symm
      _ = _ := by rw [← cm i h,hi,zero_mul]
  have Xj : X * F.c j = F.c j * X + F.c i := by
    have h' : (F.c j)ᵀ * F.c j = -(F.c j * (F.c j)ᵀ) + 1 :=
      eq_neg_add_iff_add_eq.mpr (F.ca' j)
    rw [mul_assoc,h',mul_add,mul_neg,mul_one,← mul_assoc,cc,neg_mul,neg_neg,mul_assoc]
  have LR : (1-X) * (1+X) = 1 := by simp [sub_mul,mul_add,sq]
  have RL : (1+X) * (1-X) = 1 := by simp [add_mul,mul_sub,sq]
  let s : F.M →ₐ[ℚ] F.M := {
    toFun := fun A => (1-X) * A * (1+X)
    map_one' := by simpa using LR
    map_zero' := by simp
    map_add' := fun _ _ => by rw [mul_add (1-X),add_mul]
    map_mul' := fun A B => by
      simp only [← mul_assoc]
      rw [mul_assoc _ (1+X),RL,mul_one]
    commutes' := fun q => by rw [← Algebra.commutes,mul_assoc,LR,mul_one] }
  have send (A B) (hAB : (1-X)*A=B*(1-X)) : s A = B := by
    change ((_ * A) * _) = _
    rw [hAB,mul_assoc,LR,mul_one]
  refine ⟨s, ?_, ?_, ?_⟩
  · have tx (A) : F.τ (A * X) = 0 := by
      rw [← mul_assoc,τ_apply,Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro x _
      rw [Matrix.transpose_apply, show F.c j F.vac x = 0 from ?_, mul_zero]
      by_contra c
      have := F.raise _ c
      rw [F.deg_vac] at this
      omega
    have xt (A) : F.τ (X * A) = 0 := by
      change F.τ ((F.c i * _) * A) = _
      rw [F.ca h,neg_mul,map_neg,mul_assoc,τ_apply,Matrix.mul_apply,neg_eq_zero]
      apply Finset.sum_eq_zero
      intro x _
      rw [Matrix.transpose_apply, show F.c j x F.high = 0 from ?_, zero_mul]
      by_contra c
      have := F.raise _ c
      rw [F.deg_high] at this
      have := F.deg_le x
      omega
    intro A
    change F.τ ((1-X)*A*(1+X)) = _
    rw [mul_add,map_add,tx,add_zero,mul_one,sub_mul,map_sub,xt,sub_zero,one_mul]
  · intro k hk; apply send
    rw [sub_mul,mul_sub,one_mul,mul_one,cm k hk]
  · apply send
    rw [sub_mul,Xj,mul_sub,one_mul,mul_one,sub_mul,hi]
    abel

private theorem exists_shear_aux [DecidableEq F.α] (t : Finset F.α) :
    ∃ s : (F.pair F).M →ₐ[ℚ] (F.pair F).M,
    (∀ A, (F.pair F).τ (s A) = (F.pair F).τ A) ∧
    (∀ i, s (F.L F (F.c i)) = F.L F (F.c i)) ∧
    (∀ i, s (F.R F 1 (F.c i)) =
      F.R F 1 (F.c i) - if i ∈ t then F.L F (F.c i) else 0) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨.id _ _, by simp, by simp, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨s,ts,L,R⟩ := ih
    obtain ⟨r,tr,f,m⟩ := (F.pair F).exists_single (i:=Sum.inl j) (j:=Sum.inr j)
      (by simp)
    refine ⟨s.comp r, fun A => (ts _).trans (tr _), ?_, ?_⟩
    · intro i
      change s (r ((F.pair F).c (Sum.inl i))) = _
      rw [f _ (by simp)]
      exact L i
    · intro i
      change s (r ((F.pair F).c (Sum.inr i))) = _
      by_cases e : i=j
      · subst i
        rw [m,map_sub]
        change s (F.R F 1 (F.c j)) - s (F.L F (F.c j)) = _
        simp [R,L,hj]
      · rw [f _ (fun h => e (Sum.inr.inj h))]
        change s (F.R F 1 (F.c i)) = _
        simp [R,e]

theorem exists_shear :
    ∃ s : (F.pair F).M →ₐ[ℚ] (F.pair F).M,
    (∀ A, (F.pair F).τ (s A) = (F.pair F).τ A) ∧
    (∀ i, s (F.L F (F.c i)) = F.L F (F.c i)) ∧
    (∀ i, s (F.R F 1 (F.c i)) = F.R F 1 (F.c i) - F.L F (F.c i)) := by
  classical
  simpa using F.exists_shear_aux Finset.univ

def shear := F.exists_shear.choose

theorem τ_shear (A) : (F.pair F).τ (F.shear A) = (F.pair F).τ A :=
  F.exists_shear.choose_spec.1 A

def D (d : ℕ) : F.M →ₗ[ℚ] (F.pair F).M :=
  F.shear.toLinearMap.comp (F.R F d)

theorem D_def (d A) : F.D d A = F.shear (F.R F d A) := rfl

@[simp] theorem D_one : F.D 0 1 = 1 := by simp [D_def]

theorem D_mul (d e A B) : F.D (d+e) (A*B) = F.D d A * F.D e B := by
  rw [D_def,R_mul,map_mul]; rfl

theorem D_c (i) : F.D 1 (F.c i) = F.R F 1 (F.c i) - F.L F (F.c i) :=
  F.exists_shear.choose_spec.2.2 i

variable {F K}

theorem Gr.shear_left {d A} (h : F.Gr d A) :
    F.shear (F.L F A) = F.L F A := by
  induction h with
  | zero => simp
  | one => simp
  | c i => exact F.exists_shear.choose_spec.2.1 i
  | add _ _ ih jh => rw [map_add,map_add,ih,jh]
  | smul _ _ ih => rw [map_smul,map_smul,ih]
  | mul _ _ ih jh => rw [L_mul,map_mul,ih,jh]

theorem Gr.D {d A} (h : F.Gr d A) : (F.pair F).Gr d (F.D d A) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | one => rw [D_one]; exact .one
  | c i =>
    rw [D_c, sub_eq_add_neg]
    exact .add ((Gr.c i).right F) (((Gr.c i).left F).neg)
  | add _ _ ih jh => rw [map_add]; exact .add ih jh
  | smul _ _ ih => rw [map_smul]; exact .smul ih _
  | mul _ _ ih jh => rw [D_mul]; exact .mul ih jh

theorem Gr.rD {d A W} (h : F.Gr d A) (w : F.Gr F.n W) :
    F.R F d A * F.D F.n W = F.L F A * F.D F.n W := by
  induction h with
  | zero => simp
  | one => simp
  | add _ _ ih jh => rw [map_add,map_add,add_mul,add_mul,ih,jh]
  | smul _ _ ih => rw [map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,ih]
  | c i =>
    rw [← sub_eq_zero, ← sub_mul, ← D_c, ← D_mul]
    rw [((Gr.c i).mul w).eq_zero (by omega),map_zero]
  | mul _ g ih jh =>
    rw [R_mul,L_mul,mul_assoc,mul_assoc,jh,(g.left F).super w.D,
      mul_smul_comm,mul_smul_comm,← mul_assoc,ih,mul_assoc]

theorem τ_shear_rule {d e U V W}
    (u : F.Gr d U) (v : F.Gr e V) (w : F.Gr F.n W) :
    (F.pair F).τ (F.L F U * F.R F e V * F.D F.n W) = F.τ (U*V) * F.τ W := by
  rw [mul_assoc,v.rD w,← mul_assoc,← L_mul,D_def,
    ← (u.mul v).shear_left, ← map_mul, τ_shear, τ_lr]

/-! ### Split by left degree -/

theorem Gr.sum {I : Type} [Fintype I] {A : I → F.M} {d} (h : ∀ i, F.Gr d (A i)) :
    F.Gr d (∑ i, A i) :=
  (F.space d).sum_mem (fun i _ => h i)

private theorem Full.zero_of_col (f : F.Full) {d A} (h : F.Gr d A)
    (h0 : ∀ x, A x F.vac = 0) : A = 0 := by
  ext x y
  obtain ⟨B,g,b⟩ := f.col y
  calc
    A x y = (A * B) x F.vac := by simp [Matrix.mul_apply,b]
    _ = 0 := by rw [h.super g]; simp [Matrix.mul_apply,h0]

theorem Full.split (f : F.Full) (g : K.Full) {d} (A) (h : (F.pair K).Gr d A) :
    ∃ u : Fin (d+1) → F.X × K.X → F.M, ∃ v : Fin (d+1) → F.X × K.X → K.M,
      (∀ a i, F.Gr a.val (u a i)) ∧ (∀ a i, K.Gr (d-a.val) (v a i)) ∧
      A = ∑ a, ∑ i, F.L K (u a i) * F.R K (d-a.val) (v a i) := by
  choose C c hc using f.col
  choose D e he using g.col
  let u (a : Fin (d+1)) (i : F.X × K.X) :=
    if F.deg i.1 = a.val then C i.1 else 0
  let v (a : Fin (d+1)) (i : F.X × K.X) :=
    if K.deg i.2 = d-a.val then A i (F.pair K).vac • D i.2 else 0
  have uc (a i) : F.Gr (a : Fin (d+1)).val (u a i) := by
    unfold u
    split
    · rename_i hi; rw [← hi]; exact c _
    exact .zero _
  have ve (a i) : K.Gr (d-(a : Fin (d+1)).val) (v a i) := by
    unfold v
    split
    · rename_i hi; rw [← hi]; exact .smul (e _) _
    exact .zero _
  refine ⟨u,v,uc,ve,?_⟩
  rw [← sub_eq_zero,sub_eq_add_neg]
  apply (f.pair g).zero_of_col (h.add (Gr.neg (Gr.sum fun a => Gr.sum fun i => ?_)))
  · intro x
    simp only [Matrix.add_apply,Matrix.neg_apply,← sub_eq_add_neg,sub_eq_zero,
      Matrix.sum_apply,lr_apply,show F.deg (F.pair K).vac.1 = 0 from F.deg_vac,
      mul_zero,pow_zero,mul_one]
    have one (a : Fin (d+1)) :
        ∑ i, u a i x.1 F.vac * v a i x.2 K.vac =
          if F.deg x.1 = a.val ∧ K.deg x.2 = d-a.val then A x (F.pair K).vac else 0 := by
      rw [Finset.sum_eq_single (x.1,x.2)]
      · by_cases p : F.deg x.1 = a.val
        · by_cases q : K.deg x.2 = d-a.val <;> simp [u,v,p,q,hc,he]
        simp [u,p]
      · rintro i _ hi
        unfold u v
        split
        · split
          · simp only [hc,Matrix.smul_apply,he]
            split <;> split <;> simp
            rename_i p q; exact (hi (Prod.ext p.symm q.symm)).elim
          · simp
        · simp
      simp
    change _ = ∑ a, ∑ i, u a i x.1 F.vac * v a i x.2 K.vac
    simp only [one]
    by_cases z : A x (F.pair K).vac = 0
    · simp [z]
    have deg : F.deg x.1 + K.deg x.2 = d := by simpa [deg_vac] using! h.raises z
    rw [Finset.sum_eq_single (⟨F.deg x.1,by omega⟩ : Fin (d+1))]
    · rw [_root_.ite_eq_left ⟨rfl,by dsimp; omega⟩]
    · intro a _ ha
      rw [_root_.ite_eq_right (fun he => ha (Fin.ext he.1.symm))]
    · simp
  · have := ((uc a i).left K).mul ((ve a i).right F)
    rwa [Nat.add_sub_of_le (by omega : a.val ≤ d)] at this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Fock
