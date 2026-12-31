module

public import OAI.NumberTheory.Langlands.Arena.Relations
public import OAI.NumberTheory.Langlands.Arena.Power

/-!
# Presentations on tensor powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

namespace Presentation

variable {A B C D : Arena} {p : A.Hom B} {r : C.Hom D}
  (P : Presentation p) (R : Presentation r)

def tensorSolve : A.tensor C →L[ℂ] (A.tensor C).Q :=
  lift ((actR _).bilinearComp ((left A C).mapQ.comp P.solve) (right A C).L +
    (actL _).bilinearComp ((left A C).L.comp (P.sectionL.comp p.L))
      ((right A C).mapQ.comp R.solve))

lemma tensorSolve_box (x y) :
    P.tensorSolve R (box x y) =
      (A.tensor C).actR ((left A C).mapQ (P.solve x)) (right A C y) +
      (A.tensor C).actL (left A C (P.sectionL (p x))) ((right A C).mapQ (R.solve y)) := by
  simp [tensorSolve]

def tensor : Presentation (tensMap p r) where
  sectionL := both P.sectionL R.sectionL
  split x := by
    induction x using B.tensor_induction D with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | box => simp [split]
  solve := P.tensorSolve R
  test x := by
    induction x using A.tensor_induction C with
    | closed => exact isClosed_eq (by fun_prop) continuous_const
    | add _ _ hx hy => simp [hx,hy]
    | box x y =>
      rw [tensorSolve_box,map_add,
        SHom.test_actR _ (p.test_mapQ _ (tensMap_left p r) (P.test x)),
        SHom.test_actL _ (r.test_mapQ _ (tensMap_right p r) (R.test y)), zero_add]
  defect x := by
    induction x using A.tensor_induction C with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy,add_sub_add_comm]
    | box x y =>
      simp [tensorSolve_box,mu_actR,mu_actL,SHom.mu_mapQ,defect,sub_mul,mul_sub,left_right]

variable {P R}

lemma Comm.tensor {f : A.Hom A} {g : B.Hom B} {j : C.Hom C} {k : D.Hom D}
    (h : P.Comm f g) (h' : R.Comm j k) :
    (P.tensor R).Comm (tensMap f j) (tensMap g k) where
  on_p x := by
    induction x using A.tensor_induction C with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | box => simp [h.on_p,h'.on_p]
  on_section x := by
    induction x using B.tensor_induction D with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | box => simp [Presentation.tensor,h.on_section,h'.on_section]
  on_solve x := by
    induction x using A.tensor_induction C with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | box => simp [Presentation.tensor,tensorSolve_box,h.on_p,h.on_section,
        h.on_solve,h'.on_solve,SHom.mapQ_actR,SHom.mapQ_actL,
        SHom.mapQ_mapQ (tensMap_left f j),SHom.mapQ_mapQ (tensMap_right f j)]

def refl : Presentation (SHom.id A) where
  sectionL := .id _ _
  solve := 0
  split _ := rfl
  test _ := map_zero _
  defect _ := by simp

variable (P)

lemma exists_pose (n : ℕ) :
    ∃ T : Presentation (powMap (fun _ : Fin n => p)),
      ∀ (f : Fin n → A.Hom A) (g : Fin n → B.Hom B),
        (∀ i, P.Comm (f i) (g i)) → T.Comm (powMap f) (powMap g) := by
  induction n using powRec with
  | zero =>
    rw [show powMap (fun _ : Fin 0 => p) = SHom.id scalar from
      pow_ext fun i => Fin.elim0 i]
    refine ⟨refl, fun f g _ => ?_⟩
    rw [show powMap f = SHom.id scalar from pow_ext fun i => Fin.elim0 i,
      show powMap g = SHom.id scalar from pow_ext fun i => Fin.elim0 i]
    exact comm_id _
  | one =>
    rw [powMap_one]
    exact ⟨P, fun f g h => by rw [powMap_one,powMap_one]; exact h 0⟩
  | succ n ih =>
    obtain ⟨T,hT⟩ := ih
    rw [powMap_succ]
    refine ⟨P.tensor T, fun f g h => ?_⟩
    rw [powMap_succ f,powMap_succ g]
    exact (h 0).tensor (hT _ _ fun i => h _)

end Presentation

variable {A B : Arena} {n : ℕ}

def perm (A : Arena) (σ : Equiv.Perm (Fin n)) : (A.pow n).Hom (A.pow n) := A.reindex σ

@[simp] lemma perm_leg (σ : Equiv.Perm (Fin n)) (i : Fin n) (x) :
    A.perm σ (A.leg i x) = A.leg (σ i) x := reindex_leg ..

lemma perm_mul (σ τ : Equiv.Perm (Fin n)) (x) :
    A.perm (σ * τ) x = A.perm σ (A.perm τ x) := by
  have : A.perm (σ * τ) = (A.perm σ).comp (A.perm τ) :=
    pow_ext fun i x => by simp
  exact DFunLike.congr_fun this x

@[simp] lemma perm_one : A.perm (n := n) 1 = SHom.id _ := pow_ext fun i x => by simp

@[simp] lemma perm_inv_perm (σ : Equiv.Perm (Fin n)) (x) :
    A.perm σ⁻¹ (A.perm σ x) = x := by simp [← perm_mul]

@[simp] lemma perm_perm_inv (σ : Equiv.Perm (Fin n)) (x) :
    A.perm σ (A.perm σ⁻¹ x) = x := by simp [← perm_mul]

lemma perm_powMap (f : Fin n → A.Hom B) (σ : Equiv.Perm (Fin n)) (x) :
    B.perm σ (powMap f x) = powMap (fun i => f (σ.symm i)) (A.perm σ x) := by
  have : (B.perm σ).comp (powMap f) =
      (powMap (fun i => f (σ.symm i))).comp (A.perm σ) :=
    pow_ext fun i x => by simp
  exact DFunLike.congr_fun this x

namespace Presentation

variable {p : A.Hom B}
  (T : Presentation (powMap (fun _ : Fin n => p)))

local notation "G" => Equiv.Perm (Fin n)
local notation "P" => powMap (fun _ : Fin n => p)
local notation "c" => (Fintype.card G : ℂ)⁻¹

lemma p_perm (σ : G) (x) : P (A.perm σ x) = B.perm σ (P x) :=
  (perm_powMap (fun _ => p) σ x).symm

private lemma avg_const {V : Type} [AddCommGroup V] [Module ℂ V] (x : V) :
    c • (∑ _ : G, x) = x := by
  rw [Finset.sum_const,Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _

def avg : Presentation P where
  sectionL := c • ∑ σ : G, (A.perm σ⁻¹).L.comp (T.sectionL.comp (B.perm σ).L)
  solve := c • ∑ σ : G, (A.perm σ⁻¹).mapQ.comp (T.solve.comp (A.perm σ).L)
  split x := by
    simp only [smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, SHom.L_coe, map_smul,map_sum,p_perm,T.split,
      perm_inv_perm,avg_const]
  test x := by
    simp only [smul_apply,sum_apply,
      ContinuousLinearMap.comp_apply,SHom.L_coe,map_smul,map_sum]
    rw [Finset.sum_eq_zero,smul_zero]
    exact fun σ _ => (P).test_mapQ _ (p_perm σ⁻¹) (T.test _)
  defect x := by
    simp only [smul_apply,sum_apply,
      ContinuousLinearMap.comp_apply,SHom.L_coe,map_smul,map_sum,SHom.mu_mapQ,
      T.defect,map_sub,perm_inv_perm,p_perm,Finset.sum_sub_distrib,smul_sub,avg_const]

private lemma conjugate {σ τ : G} {f f' : (A.pow n).Hom (A.pow n)}
    (h : ∀ x, A.perm σ (f x) = f' (A.perm τ x)) (x) :
    A.perm σ⁻¹ (f' x) = f (A.perm τ⁻¹ x) := by
  rw [← perm_inv_perm (A := A) σ (f _),h,perm_perm_inv]

lemma avg_comm
    (f : (A.pow n).Hom (A.pow n)) (g : (B.pow n).Hom (B.pow n))
    (e : Equiv.Perm G)
    (h : ∀ σ : G, ∃ f' g', T.Comm f' g' ∧
      (∀ x, A.perm σ (f x) = f' (A.perm (e σ) x)) ∧
      (∀ x, B.perm σ (g x) = g' (B.perm (e σ) x))) :
    T.avg.Comm f g where
  on_p x := by
    obtain ⟨f',g',hh,hf,hg⟩ := h 1
    have : B.perm (n := n) 1 (P (f x)) = B.perm (n := n) 1 (g (P x)) := by
      rw [hg,← p_perm,hf,hh.on_p,p_perm]
    simpa using this
  on_section x := by
    simp only [avg,smul_apply,sum_apply,ContinuousLinearMap.comp_apply,SHom.L_coe,
      map_smul,map_sum]
    refine congrArg (c • ·) (Fintype.sum_equiv e _ _ fun σ => ?_)
    obtain ⟨f',g',hh,hf,hg⟩ := h σ
    rw [hg,hh.on_section,conjugate hf]
  on_solve x := by
    simp only [avg,smul_apply,sum_apply,ContinuousLinearMap.comp_apply,SHom.L_coe,
      map_smul,map_sum]
    refine congrArg (c • ·) (Fintype.sum_equiv e _ _ fun σ => ?_)
    obtain ⟨f',g',hh,hf,hg⟩ := h σ
    rw [hf,hh.on_solve,SHom.mapQ_mapQ (conjugate hf)]

/-- Equivariant quadratic presentation on tensor powers. Compared to averaging possible
further symmetry of the splittings, this directly retains any intertwining already present
at the single-leg level, and averages only the finite permutation group. -/
theorem exists_pow (R : Presentation p) :
    ∃ T : Presentation P, T.Graded ∧
      (∀ (f : Fin n → A.Hom A) (g : Fin n → B.Hom B),
        (∀ i, R.Comm (f i) (g i)) → T.Comm (powMap f) (powMap g)) ∧
      (∀ σ : G, T.Comm (A.perm σ) (B.perm σ)) := by
  obtain ⟨S,hS⟩ := R.exists_pose n
  refine ⟨S.avg.project,S.avg.graded_project,fun f g h => ?_,fun σ => ?_⟩
  · apply Comm.project
    exact S.avg_comm _ _ 1 fun σ =>
      ⟨_,_,hS _ _ (fun i => h _),perm_powMap f σ,perm_powMap g σ⟩
  · apply Comm.project
    exact S.avg_comm _ _ (Equiv.mulRight σ) fun τ =>
      ⟨_,_,S.comm_id,fun x => (perm_mul τ σ x).symm,fun x => (perm_mul τ σ x).symm⟩

end Presentation
end OAI.NumberTheory.Langlands.Arena
