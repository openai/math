module

public import OAI.NumberTheory.Langlands.DG.Bar.Words.Shape
public import OAI.NumberTheory.Langlands.DG.Bar.BarSpec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Bar.Words

variable {C : DGCat.{0}} (B : Words C) {x y z : C.Obj} {i : ℤ}

/-- Reading cuts only at the initial split. -/
theorem left {V : Type} [AddCommGroup V] [Module ℚ V]
    (p : B.duo x y →ₗ[ℚ] V)
    (h : ∀ u v i j (g : C.hom v y) (b : B.edge u v) (c : B.edge x u),
      Deg i g → Deg j b → p (B.join (B.cons g b) c) = 0)
    (a : B.edge x y) :
    p (B.delta a) = p (B.join (B.nil y) a) := by
  induction a using B.last with
  | zero => simp
  | add _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
  | nil e => subst y; simp [delta_nil]
  | cons v i g a hg =>
    rw [delta_cons,map_add]
    suffices p (B.cMap g (B.delta a)) = 0 by rw [this,add_zero]
    generalize B.delta a = w
    induction w using B.duo_ind with
    | zero => simp
    | add _ _ i j => rw [map_add,map_add,i,j,add_zero]
    | join _ _ _ hb => rw [c_join]; exact h _ _ _ _ _ _ _ hg hb

def X : B.duo x y →ₗ[ℚ] C.hom x y :=
  B.foldDuo fun v =>
    C.comp.compl₁₂ (B.eta ∘ₗ (B.edge v y).signs 1) B.eta

theorem X_join {a : B.edge y z} (ha : Deg i a) (b : B.edge x y) :
    B.X (B.join a b) = sign i • C.comp (B.eta a) (B.eta b) := by
  rw [X,fold_join]
  change C.comp (B.eta ((B.edge y z).signs 1 a)) (B.eta b) = _
  rw [Gr.signs_apply _ ha,one_mul,map_smul,map_smul,LinearMap.smul_apply]

theorem X_delta_cons {f : C.hom y z} (hf : Deg i f) (a : B.edge x y) :
    B.X (B.delta (B.cons f a)) = -(sign i • C.comp f (B.eta a)) := by
  have k := B.left (B.X ∘ₗ B.cMap f) (by
    intro u v j k g b c hg hb
    rw [LinearMap.comp_apply,c_join,B.X_join (B.cons_deg hf (B.cons_deg hg hb)),eta_cons]
    simp) a
  rw [LinearMap.comp_apply,LinearMap.comp_apply,c_join] at k
  rw [delta_cons,map_add,B.X_join (B.nil_deg _),k,B.X_join (B.cons_deg hf (B.nil_deg _)),
      eta_single]
  simp [sign_add,sub_eq_add_neg]

theorem mc (a : B.edge x y) :
    (C.hom x y).d (B.eta a) + B.eta (B.d a) + B.X (B.delta a) = 0 := by
  induction a using B.last with
  | zero => simp
  | add a b h k =>
    rw [map_add,map_add,map_add,map_add,map_add,map_add,
        add_add_add_comm ((C.hom ..).d _), add_add_add_comm,h,k,add_zero]
  | nil e => subst y; simp [delta_nil,B.X_join (B.nil_deg _)]
  | cons _ _ _ _ hf =>
    rw [B.d_cons hf,B.X_delta_cons hf,eta_cons,C.d_comp _ hf]
    simp [eta_cons,eta_mul,d_unit,B.unit_zero (B.eps_d _)]

open Shape

def tau : B.shape.out.Co C (fun x => x) (fun x => x) :=
  mkCo B.eta 1 (fun _ _ => B.eta_deg)

theorem deg_tau : Deg 1 B.tau :=
  deg_co.mpr fun {_ _} => B.eta_deg

theorem equation : Equation B.tau := by
  apply ext_co
  intro x y a
  rw [map_add,map_zero,LinearMap.add_apply,val_d B.deg_tau,val_conv _ B.deg_tau,
      sign_one,neg_smul,one_smul,sub_neg_eq_add]
  exact B.mc a

abbrev raw (B : Words C) : Bar.Raw C where
  shape := B.shape
  eta := ⟨B.tau, B.deg_tau, B.equation, B.eta_nil, fun _ h => h.2⟩
  cons := B.cons

theorem raw_ind (P : ∀ x y, B.edge x y → Prop)
    (p : ∀ x (q : ℚ), P x x (q • B.nil x))
    (a : ∀ x y u v, P x y u → P x y v → P x y (u+v))
    (c : ∀ x y z i (f : C.hom y z) u, Deg i f → P x y u → P x z (B.cons f u))
    (x y u) : P x y u := by
  refine B.ind (P x) ?_ (p x) (a x) (c x) y u
  intro z
  simpa using c x x z 0 _ _ (Deg.zero ..) (p x 0)

def restore : B.duo x z →ₗ[ℚ] B.edge x z :=
  B.foldDuo fun _ => B.cons ∘ₗ B.eta

theorem restore_join (a : B.edge y z) (b : B.edge x y) :
    B.restore (B.join a b) = B.cons (B.eta a) b := by
  rw [restore,fold_join]; rfl

theorem restore_cons (f : C.hom y z) (a : B.edge x y) :
    B.restore (B.delta (B.cons f a)) = B.cons f a := by
  have k := B.left (B.restore ∘ₗ B.cMap f) (by
    intro _ _ _ _ _ _ _ _ _
    rw [LinearMap.comp_apply,c_join,restore_join,eta_cons]
    simp) a
  rw [LinearMap.comp_apply,LinearMap.comp_apply,c_join,restore_join,eta_single] at k
  rw [delta_cons,map_add,k,restore_join]
  simp

theorem restore_delta (a : B.edge x y) (e : B.eps a = 0) :
    B.restore (B.delta a) = a := by
  refine sub_eq_zero.mp (B.eps_span ((B.restore ∘ₗ B.delta) - LinearMap.id).ker ?_ a e)
  intro _ _ _ m p
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply]
  cases m with
  | nil => omega
  | cons => rw [restore_cons,sub_self]

theorem detect (a : B.edge x y) (e : B.eps a = 0) (t : B.eta a = 0)
    (d : B.delta a = B.join (B.nil y) a + B.join a (B.nil x)) : a = 0 := by
  rw [← B.restore_delta a e,d,map_add,restore_join,restore_join,t]
  simp

end Bar.Words
end OAI.NumberTheory.Langlands.DG
