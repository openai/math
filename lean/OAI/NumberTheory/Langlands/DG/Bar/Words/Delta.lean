module

public import OAI.NumberTheory.Langlands.DG.Bar.Words.D

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Bar.Words

variable {C : DGCat.{0}} (B : Words C) {w x y z : C.Obj} {i j : ℤ}

def duo (B : Words C) (x z : C.Obj) : Ch := Ch.duo (fun y => B.ch y z) (B.ch x)

def join : B.edge y z →ₗ[ℚ] B.edge x y →ₗ[ℚ] B.duo x z :=
  Gr.joinDuo (fun y => B.edge y z) (B.edge x) y

def foldDuo {V : Type} [AddCommGroup V] [Module ℚ V]
    (p : ∀ y, B.edge y z →ₗ[ℚ] B.edge x y →ₗ[ℚ] V) :
    B.duo x z →ₗ[ℚ] V :=
  Gr.foldDuo p

theorem fold_join {V : Type} [AddCommGroup V] [Module ℚ V]
    (p : ∀ y, B.edge y z →ₗ[ℚ] B.edge x y →ₗ[ℚ] V)
    (a : B.edge y z) (b : B.edge x y) :
    B.foldDuo p (B.join a b) = p y a b :=
  Gr.fold_joinDuo p y a b

theorem d_join {a : B.edge y z} (ha : Deg i a) (b : B.edge x y) :
    (B.duo x z).d (B.join a b) = B.join (B.d a) b + sign i • B.join a (B.d b) :=
  Ch.d_joinDuo (fun y => B.ch y z) (B.ch x) y ha b

theorem join_deg {a : B.edge y z} {b : B.edge x y} (ha : Deg i a) (hb : Deg j b) :
    Deg (i+j) (B.join a b) :=
  Gr.deg_joinDuo (A := fun y => B.edge y z) (B := B.edge x) y ha hb

@[elab_as_elim] theorem duo_ind {motive : B.duo x z → Prop} (u : B.duo x z)
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (join : ∀ y i (a : B.edge y z), Deg i a → ∀ j (b : B.edge x y), Deg j b → motive (B.join a b)) :
    motive u :=
  Gr.duo_induction (motive := motive) u zero join add

def cMap (f : C.hom y z) : B.duo x y →ₗ[ℚ] B.duo x z :=
  B.foldDuo fun _ => LinearMap.llcomp ℚ _ _ _ B.join (B.cons f)

theorem c_join (f : C.hom y z) (a : B.edge w y) (b : B.edge x w) :
    B.cMap f (B.join a b) = B.join (B.cons f a) b := by
  rw [cMap,fold_join]; rfl

def cMapLin : C.hom y z →ₗ[ℚ] B.duo x y →ₗ[ℚ] B.duo x z where
  toFun := B.cMap
  map_add' f g := by
    ext u
    induction u using B.duo_ind with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,h,k]
    | join => simp [c_join]
  map_smul' q f := by
    ext u
    induction u using B.duo_ind with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,h,k]
    | join => simp [c_join]

def delta : B.edge x y →ₗ[ℚ] B.duo x y :=
  B.read (fun v => B.duo x v) x (B.join (B.nil x) (B.nil x))
    (fun _ v => B.cons.compr₂ (B.join (B.nil v))) (fun _ _ => B.cMapLin) y

theorem delta_nil (x) : B.delta (B.nil x) = B.join (B.nil x) (B.nil x) :=
  B.read_nil ..

theorem delta_cons (f : C.hom y z) (a : B.edge x y) :
    B.delta (B.cons f a) = B.join (B.nil z) (B.cons f a) + B.cMap f (B.delta a) := by
  rw [delta,read_cons]; rfl

theorem c_deg {f : C.hom y z} (hf : Deg i f) :
    OfDeg (i-1) (B.cMap (x:=x) f) := by
  refine Gr.foldDuo_ofDeg (V := B.duo x z) ?_
  intro _ j a ha k b hb
  rw [← add_assoc]
  exact B.join_deg (B.cons_deg hf ha) hb

theorem delta_deg {a : B.edge x y} (ha : Deg i a) : Deg i (B.delta a) := by
  suffices OfDeg 0 (B.delta (x:=x) (y:=y)) by simpa using this ha
  apply B.mono_map
  intro n j b m
  rw [zero_add]
  clear a ha
  induction m with
  | nil =>
    rw [delta_nil]
    simpa only [zero_add] using B.join_deg (B.nil_deg x) (B.nil_deg x)
  | cons hf m h =>
    rw [delta_cons]
    refine Deg.add ?_ (B.c_deg hf h)
    simpa only [zero_add] using
      B.join_deg (B.nil_deg _) (B.cons_deg hf (B.mono_deg m))

def mMap (f : C.hom y z) : B.duo x y →ₗ[ℚ] B.duo x z :=
  B.foldDuo fun _ => LinearMap.llcomp ℚ _ _ _ B.join (B.mul f)

theorem m_join (f : C.hom y z) (a : B.edge w y) (b : B.edge x w) :
    B.mMap f (B.join a b) = B.join (B.mul f a) b := by
  rw [mMap,fold_join]; rfl

theorem m_c (f : C.hom y z) (g : C.hom x y) (u : B.duo w x) :
    B.mMap f (B.cMap g u) = B.cMap (C.comp f g) u := by
  induction u using B.duo_ind with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | join => rw [c_join,m_join,mul_cons,c_join]

theorem delta_mul (f : C.hom y z) (a : B.edge x y) :
    B.delta (B.mul f a) = B.join (B.nil z) (B.mul f a) + B.mMap f (B.delta a) := by
  induction a using B.last with
  | zero => simp
  | add _ _ h k =>
    rw [map_add,map_add,map_add,map_add,map_add,h,k,add_add_add_comm]
  | nil h => subst y; simp [delta_nil,m_join]
  | cons =>
    rw [mul_cons,delta_cons,delta_cons,map_add,m_join,m_c,mul_nil,map_zero,
        LinearMap.zero_apply,zero_add]

theorem d_cMap {f : C.hom y z} (hf : Deg i f) (u : B.duo x y) :
    (B.duo x z).d (B.cMap f u) =
      -B.cMap ((C.hom _ _).d f) u + sign i • B.mMap f u -
        sign i • B.cMap f ((B.duo x y).d u) := by
  induction u using B.duo_ind with
  | zero => simp
  | add _ _ h k =>
    rw [map_add,map_add,map_add,map_add,map_add,map_add,h,k,smul_add,smul_add]
    abel
  | join w j a ha k b hb =>
    rw [c_join,c_join,m_join,B.d_join (B.cons_deg hf ha),B.d_join ha,
        map_add,map_smul,c_join,c_join,B.d_cons hf]
    simp [smul_add, smul_smul, sub_eq_add_neg, sign_add]
    abel

theorem d_delta (a : B.edge x y) :
    (B.duo x y).d (B.delta a) = B.delta (B.d a) := by
  refine B.ind (fun z a => (B.duo x z).d (B.delta a) = B.delta (B.d a)) ?_ ?_ ?_ ?_ y a
  · simp
  · simp [delta_nil,B.d_join (B.nil_deg x)]
  · intro _ _ _ h k; rw [map_add,map_add,map_add,map_add,h,k]
  · intro _ z i f a hf h
    rw [delta_cons,map_add,B.d_cMap hf,h,d_join _ (B.nil_deg z),d_nil,map_zero,
        LinearMap.zero_apply,sign_zero,one_smul,zero_add,B.d_cons hf]
    simp only [map_add,map_sub,map_neg,map_smul,delta_cons,delta_mul,smul_add]
    abel

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def CoassocAt (V : Type) [AddCommGroup V] [Module ℚ V] (a : B.edge x y) : Prop :=
  ∀ (u v : B.duo x y →ₗ[ℚ] V)
    (g : ∀ j, B.duo j y →ₗ[ℚ] B.edge x j →ₗ[ℚ] V)
    (h : ∀ k, B.edge k y →ₗ[ℚ] B.duo x k →ₗ[ℚ] V),
    (∀ j p q, u (B.join p q) = g j (B.delta p) q) →
    (∀ k p q, v (B.join p q) = h k p (B.delta q)) →
    (∀ j k p q r, g j (B.join p q) r = h k p (B.join q r)) →
    u (B.delta a) = v (B.delta a)

theorem coassoc (a : B.edge x y) : B.CoassocAt V a := by
  refine B.ind (fun _ a => B.CoassocAt V a) ?_ ?_ ?_ ?_ y a
  · intro _ _ _ _ _ _ _ _; simp
  · intro q u v g h hu hv e
    rw [map_smul,map_smul,map_smul,delta_nil,hu,hv,delta_nil,e]
  · intro _ _ _ a b u v g h hu hv e
    rw [map_add,map_add,map_add,a u v g h hu hv e,b u v g h hu hv e]
  · intro w z i f a _ ih u v g h hu hv e

    have m := ih ((u - h z (B.nil z)) ∘ₗ B.cMap f) (v ∘ₗ B.cMap f)
      (fun j => g j ∘ₗ B.cMap f) (fun k => h k ∘ₗ B.cons f)
      (by
        intro j p q
        rw [LinearMap.comp_apply,c_join,LinearMap.sub_apply,hu,delta_cons,
          map_add,LinearMap.add_apply,e,add_sub_cancel_left]
        rfl)
      (by intro k p q; rw [LinearMap.comp_apply,c_join,hv]; rfl)
      (by intro j k p q r; rw [LinearMap.comp_apply,c_join,e]; rfl)
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.comp_apply] at m
    rw [delta_cons,map_add,map_add,hu,hv,delta_nil,e,delta_cons,map_add,← m]
    abel

end Bar.Words
end OAI.NumberTheory.Langlands.DG
