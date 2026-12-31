module

public import OAI.NumberTheory.Langlands.DG.Bar.Words.MC
public import OAI.NumberTheory.Langlands.DG.Shape.Recursion
public import OAI.NumberTheory.Langlands.DG.Shape.Counit
import OAI.NumberTheory.Langlands.DG.PreShape.Conil

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable (K : Shape)

theorem eval_delta_right {i k} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (u : K.duo i k →ₗ[ℚ] V)
    (h : ∀ j (x : K.edge j k) (y : K.edge i j), K.eps y = 0 → u (K.join x y) = 0)
    (a : K.edge i k) :
    u (K.delta a) = u (K.join a (K.point i)) := by
  have lab (b : K.edge i k) (e : K.eps b = 0) :
      u (K.delta b) = u (K.join b (K.point i)) := by
    rw [K.eval_delta u (fun _ _ _ _ _ _ _ _ p => h _ _ _ p) b e,h _ _ _ e,zero_add]
  obtain rfl | ne := eq_or_ne i k
  · rw [← sub_add_cancel a (K.eps a • K.point i),map_add,map_add,map_add,
        LinearMap.add_apply,map_add,lab _ (by simp)]
    rw [map_smul,K.delta_point,map_smul K.join,LinearMap.smul_apply]
  · exact lab a (K.eps_off ne a)

@[elab_as_elim] theorem duo_ind {i k} {motive : K.duo i k → Prop} (u : K.duo i k)
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (join : ∀ j p (x : K.edge j k), Deg p x → ∀ q (y : K.edge i j),
      Deg q y → motive (K.join x y)) : motive u :=
  Gr.duo_induction (motive := motive) u zero join add

end Shape

namespace Bar.Words

open Shape

variable {C : DGCat.{0}} (B : Words C) {K : Shape} (f : Diag K C) {i j k : K.Obj}

open Classical in
def N (i j : K.Obj) : K.edge i j →ₗ[ℚ] B.edge (f.ob i) (f.ob j) :=
  K.eps.smulRight (if h : i = j then h ▸ B.nil (f.ob i) else 0)

theorem N_zero {a : K.edge i j} (e : K.eps a = 0) : B.N f i j a = 0 := by simp [N,e]

theorem N_point (i) : B.N f i i (K.point i) = B.nil (f.ob i) := by simp [N]

theorem N_deg (i j) : OfDeg 0 (B.N f i j) := by
  intro n a ha
  obtain rfl | e := eq_or_ne i j
  · obtain rfl | h := eq_or_ne n 0
    · simpa [N] using (B.nil_deg (f.ob i)).smul (K.eps a)
    rw [B.N_zero _ (K.eps_deg h ha)]; exact Deg.zero ..
  · rw [B.N_zero _ (K.eps_off e a)]; exact Deg.zero ..

def recMap : K.Recursion (fun i j => B.edge (f.ob i) (f.ob j)) where
  base := B.N f
  step _ _ _ := B.cons ∘ₗ f.on
  point _ _ := by rw [LinearMap.comp_apply,f.on_point,map_zero]

def R := (B.recMap f).solve

def U (i j) := (B.recMap f).act (B.R f) i j

theorem U_join (a : K.edge j k) (b : K.edge i j) :
    B.U f i k (K.join a b) = B.cons (f.on a) (B.R f i j b) :=
  (B.recMap f).act_join _ a b

theorem R_eq (a : K.edge i k) :
    B.R f i k a = B.N f i k a + B.U f i k (K.delta a) :=
  (B.recMap f).solution i k a

theorem R_deg (i j) : OfDeg 0 (B.R f i j) := by
  refine (B.recMap f).solve_deg 0 (B.N_deg f) ?_ i j
  intro x y z n a m c ha hc
  change Deg _ (B.cons (f.on a) c)
  have h := B.cons_deg (f.deg_on ha) hc
  rwa [show 1+n-1=n by omega] at h

theorem R_point (i) : B.R f i i (K.point i) = B.nil (f.ob i) := by
  rw [R_eq,N_point,K.delta_point,U_join,f.on_point,map_zero,LinearMap.zero_apply,add_zero]

theorem eps_U (u : K.duo i j) : B.eps (B.U f i j u) = 0 := by
  induction u using K.duo_ind with
  | zero => rw [map_zero,map_zero]
  | add _ _ h k => rw [map_add,map_add,h,k,add_zero]
  | join => rw [U_join,eps_cons]

theorem eps_R (a : K.edge i j) : B.eps (B.R f i j a) = K.eps a := by
  rw [R_eq,map_add,eps_U,add_zero]
  obtain rfl | ne := eq_or_ne i j
  · simp [N]
  · rw [B.N_zero f (K.eps_off ne a),map_zero,K.eps_off ne a]

theorem eta_N (a : K.edge i j) : B.eta (B.N f i j a) = 0 := by
  obtain rfl | ne := eq_or_ne i j
  · simp [N]
  · rw [B.N_zero f (K.eps_off ne a),map_zero]

theorem eta_R (a : K.edge i j) : B.eta (B.R f i j a) = f.on a := by
  have h := K.eval_delta_right (B.eta ∘ₗ B.U f i j) (by
    intro _ _ _ e
    rw [LinearMap.comp_apply,U_join,eta_cons,B.unit_zero (by rw [eps_R,e]),map_zero]) a
  rw [LinearMap.comp_apply,LinearMap.comp_apply,U_join,R_point,eta_single] at h
  rw [R_eq,map_add,eta_N,zero_add,h]

/-!
Δ-compatible: both sides solve the same recursion, using coassociativity.
-/

theorem delta_N (a : K.edge i j) :
    B.delta (B.N f i j a) = B.join (B.nil _) (B.N f i j a) := by
  obtain rfl | ne := eq_or_ne i j
  · simp [N,delta_nil]
  · rw [B.N_zero f (K.eps_off ne a),map_zero,map_zero]

def recD : K.Recursion (fun i j => B.duo (f.ob i) (f.ob j)) where
  base i j := B.join (B.nil (f.ob j)) ∘ₗ B.R f i j
  step _ _ _ := B.cMapLin ∘ₗ f.on
  point _ _ := by rw [LinearMap.comp_apply,f.on_point,map_zero]

def L : K.EdgeMaps (fun i j => B.duo (f.ob i) (f.ob j)) :=
  fun i j => B.delta ∘ₗ B.R f i j

theorem sol_L : (B.recD f).Solution (B.L f) := by
  intro i j a
  let A := (B.recD f).act (B.L f) i j
  have h (u : K.duo i j) :
      B.delta (B.U f i j u) = B.join (B.nil _) (B.U f i j u) + A u := by
    induction u using K.duo_ind with

    | zero => rw [map_zero,map_zero,map_zero,map_zero,add_zero]
    | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k,add_add_add_comm]
    | join =>
      unfold A
      rw [Recursion.act_join,U_join,delta_cons]
      rfl
  change B.delta (B.R f i j a) = B.join (B.nil _) (B.R f i j a) + A (K.delta a)
  rw [R_eq,map_add,delta_N,h,map_add,add_assoc]

def V (i k) : K.duo i k →ₗ[ℚ] B.duo (f.ob i) (f.ob k) :=
  Gr.foldDuo fun j => B.join.compl₁₂ (B.R f j k) (B.R f i j)

theorem V_join (a : K.edge j k) (b : K.edge i j) :
    B.V f i k (K.join a b) = B.join (B.R f j k a) (B.R f i j b) :=
  Gr.fold_joinDuo (fun j => B.join.compl₁₂ (B.R f j k) (B.R f i j)) j a b

def M : K.EdgeMaps (fun i j => B.duo (f.ob i) (f.ob j)) :=
  fun i j => B.V f i j ∘ₗ K.delta.val

def Vbase (i k) : K.duo i k →ₗ[ℚ] B.duo (f.ob i) (f.ob k) :=
  Gr.foldDuo fun j => B.join.compl₁₂ (B.N f j k) (B.R f i j)

theorem Vbase_join (a : K.edge j k) (b : K.edge i j) :
    B.Vbase f i k (K.join a b) = B.join (B.N f j k a) (B.R f i j b) :=
  Gr.fold_joinDuo (fun j => B.join.compl₁₂ (B.N f j k) (B.R f i j)) j a b

theorem Vbase_delta (a : K.edge i j) :
    B.Vbase f i j (K.delta a) = (B.recD f).base i j a := by
  rw [K.eval_delta_left _ (fun _ _ _ h => by rw [Vbase_join,B.N_zero f h,map_zero,
    LinearMap.zero_apply]),Vbase_join,N_point]
  rfl

theorem sol_M : (B.recD f).Solution (B.M f) := by
  intro i k a
  have h := K.coassoc (B.V f i k - B.Vbase f i k) ((B.recD f).act (B.M f) i k)
    (fun j => B.join.compl₁₂ (B.U f j k) (B.R f i j))
    (fun j => B.cMapLin.compl₁₂ f.on (B.V f i j))
    (by
      intro j x y
      rw [LinearMap.sub_apply,V_join,Vbase_join,R_eq,map_add,
        LinearMap.add_apply,add_sub_cancel_left]
      rfl)
    (by intro j x y; rw [Recursion.act_join]; rfl)
    (by
      intro j l x y z
      change B.join (B.U f j k (K.join x y)) _ =
        B.cMap (f.on x) (B.V f i l (K.join y z))
      rw [U_join,V_join,c_join]) a
  rw [LinearMap.sub_apply,Vbase_delta] at h
  exact sub_eq_iff_eq_add'.mp h

theorem delta_R (a : K.edge i j) :
    B.delta (B.R f i j a) = B.V f i j (K.delta a) :=
  congrArg (fun X => X i j a) ((B.sol_L f).unique (B.sol_M f))

theorem deg_R {n} {a : K.edge i j} (ha : Deg n a) : Deg n (B.R f i j a) := by
  simpa only [zero_add] using B.R_deg f i j ha

theorem X_V (u : K.duo i j) :
    B.X (B.V f i j u) = cross 1 f.tau f.tau i j u := by
  induction u using K.duo_ind with
  | zero => rw [map_zero,map_zero,map_zero]
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | join _ _ _ ha =>
    rw [V_join, B.X_join (B.deg_R f ha),eta_R,eta_R,cross_join,
      Gr.signs_apply _ ha,one_mul,map_smul,map_smul,LinearMap.smul_apply]
    rfl

def err (i j) := B.d ∘ₗ B.R f i j - B.R f i j ∘ₗ (K.edge i j).d

theorem err_eq (a : K.edge i j) :
    B.err f i j a = B.d (B.R f i j a) - B.R f i j ((K.edge i j).d a) := rfl

theorem eps_err (a : K.edge i j) : B.eps (B.err f i j a) = 0 := by
  rw [err_eq,map_sub,eps_d,eps_R,K.eps_d,sub_self]

theorem eta_err (a : K.edge i j) : B.eta (B.err f i j a) = 0 := by
  have h := B.mc (B.R f i j a)
  rw [eta_R,delta_R,X_V] at h
  rw [err_eq,map_sub,eta_R,sub_eq_zero]
  exact add_left_cancel (add_right_cancel (h.trans (f.on_d a).symm))

def errV (i j) :=
  (B.duo _ _).d ∘ₗ B.V f i j - B.V f i j ∘ₗ (K.duo i j).d

theorem err_point (i) : B.err f i i (K.point i) = 0 := by
  rw [err_eq,R_point,d_nil,K.d_point,map_zero,sub_self]

theorem delta_err (a : K.edge i j) : B.delta (B.err f i j a) = B.errV f i j (K.delta a) := by
  rw [err_eq,map_sub, ← d_delta,delta_R,delta_R,← K.delta.d]; rfl

theorem errV_join {n} {a : K.edge j k} (ha : Deg n a) (b : K.edge i j) :
    B.errV f i k (K.join a b) =
      B.join (B.err f j k a) (B.R f i j b) + sign n • B.join (B.R f j k a) (B.err f i j b) := by
  have d : (K.duo i k).d (K.join a b) =
      K.join ((K.edge j k).d a) b + sign n • K.join a ((K.edge i j).d b) :=
    Ch.d_joinDuo (fun j => K.edge j k) (K.edge i) j ha b
  rw [errV,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,d,
      map_add,map_smul,V_join,V_join,V_join,B.d_join (B.deg_R f ha),
      err_eq,err_eq,map_sub,LinearMap.sub_apply,map_sub,smul_sub]
  abel

theorem err_zero (a : K.edge i j) : B.err f i j a = 0 := by
  refine K.edge_induction (fun i j a => a ∈ (B.err f i j).ker)
    (fun _ _ _ _ => add_mem)
    (fun i q => Submodule.smul_mem _ q (B.err_point f i)) ?_ a
  intro i j _ a _ e
  refine K.conil (fun i j => (B.err f i j).ker) ?_ i j a e
  intro x y n a ha _ p
  refine B.detect _ (B.eps_err f _) (B.eta_err f _) ?_
  rw [delta_err,PreShape.mod_reduced p, B.errV_join f (K.deg_point _),
    B.errV_join f ha, err_point, err_point, R_point, R_point, map_zero, map_zero,
    LinearMap.zero_apply, zero_add, smul_zero, add_zero, sign_zero, one_smul]
  intro _ _ _ _ _ du _ u _ _ v
  rw [LinearMap.mem_ker] at u v
  rw [B.errV_join f du,u,v,map_zero,map_zero,LinearMap.zero_apply,smul_zero,zero_add]

theorem d_R (a : K.edge i j) : B.d (B.R f i j a) = B.R f i j ((K.edge i j).d a) :=
  sub_eq_zero.mp (B.err_zero f a)

end Bar.Words
end OAI.NumberTheory.Langlands.DG
