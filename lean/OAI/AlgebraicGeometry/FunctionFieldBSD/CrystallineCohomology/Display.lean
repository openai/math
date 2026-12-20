module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.FAction
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Theta
/-!
# Display matrix and syntomic regulator

The linear Frobenius action φ has image the filtered lattice D·M;
define P by φ P = D. On lifts q, compare the action with the test-ring
Frobenius σ. The discrepancy is again a filtered vector; let d q be
that vector divided by φ.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber
open scoped Matrix

variable {p : ℕ} {T T' S S' : Type} [CommRing T] [CommRing T'] [CommRing S] [CommRing S']
  {X Y : Base p} {s : X.R →+* T} {s' : X.R →+* T'} {t : Y.R →+* T}
  {ρ : T →+* S} {a : X.K →+* S} {b : Y.K →+* S}

namespace Initial

open Shell

variable [Fact p.Prime] (H : Initial X) (g : GoodTest p T) (g' : GoodTest p T')
  {σ : T →+* T} {σ' : T' →+* T'} {a' : X.K →+* S}

lemma D_mem (s : X.R →+* T) (h : FrobLift p σ) (v : X.M T) :
    ∃ u, H.φ g.wTest s h u = D p *ᵥ v := by
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
  obtain ⟨u,hu⟩ := r.vDiv (H.V_right_zero g.wTest s h ρ r.kill _ _ (red_D ρ r.kill v))
  refine ⟨u,reg_vec g.regular ?_⟩
  rw [← map_nsmul,← hu,φV]

def linP (s : X.R →+* T) (h : FrobLift p σ) : X.M T →ₗ[T] X.M T where
  toFun v := (H.D_mem g s h v).choose
  map_add' x y := H.φ_inj g s h (by rw [(H.D_mem g ..).choose_spec,map_add,
    (H.D_mem g ..).choose_spec,(H.D_mem g ..).choose_spec,Matrix.mulVec_add])
  map_smul' c x := H.φ_inj g s h (by rw [(H.D_mem g ..).choose_spec,map_smul,
    (H.D_mem g ..).choose_spec,Matrix.mulVec_smul]; rfl)

def P (s : X.R →+* T) (h : FrobLift p σ) : Matrix X.Idx X.Idx T :=
  (H.linP g s h).toMatrix'

lemma φP (s : X.R →+* T) (h : FrobLift p σ) (v : X.M T) :
    H.φ g.wTest s h (H.P g s h *ᵥ v) = D p *ᵥ v := by
  rw [P,LinearMap.toMatrix'_mulVec]
  exact (H.D_mem g s h v).choose_spec

lemma P_unit (s : X.R →+* T) (h : FrobLift p σ) : IsUnit (H.P g s h) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro v
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
  obtain ⟨u,hu⟩ := exists_D r (H.φ_fst_zero g.wTest s h ρ r.kill v)
  exact ⟨u,H.φ_inj g s h (by rw [φP,← hu])⟩

lemma V_PE (s : X.R →+* T) (h : FrobLift p σ) :
    (H.V g.wTest s h).toMatrix' = H.P g s h * E p := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply H.φ_inj g s h
  rw [LinearMap.toMatrix'_mulVec,φV,← Matrix.mulVec_mulVec,φP]
  generalize (Pi.single i 1 : X.Idx → T) = v
  funext j; cases j <;> simp

lemma linP_apply (s : X.R →+* T) (h : FrobLift p σ) (v : X.M T) :
    H.linP g s h v = H.P g s h *ᵥ v := by rw [P,LinearMap.toMatrix'_mulVec]

lemma P_map (i : T →+* T') (hs : i.comp s = s')
    (h : FrobLift p σ) (h' : FrobLift p σ') (w : i.comp σ = σ'.comp i) :
    (H.P g s h).map i = H.P g' s' h' := by
  apply map_matrix_of_comm
  intro v
  apply H.φ_inj g' s' h'
  rw [← H.map_φ g.wTest g'.wTest i hs h h' w,linP_apply,linP_apply,φP,φP,vmap_D]

lemma V_left (s : X.R →+* T) (h : FrobLift p σ) (ρ : T →+* S) (z : (p : S) = 0)
    (v : X.M S) :
    (H.V g.wTest s h).toMatrix'.map ρ *ᵥ v =
      (H.P g s h).map ρ *ᵥ Sum.elim (v ∘ Sum.inl) 0 := by
  rw [H.V_PE g,Matrix.map_mul,map_E,← Matrix.mulVec_mulVec]
  congr 1; funext i; cases i <;> simp [z]

lemma fst_P (h : FrobLift p σ) (r : Reduction p ρ)
    (e : ρ.comp s = a.comp X.π) (f : (fro p r.kill).comp a = a')
    (x : X.A.TanAt a') :
    ((H.P g s h).map ρ *ᵥ Sum.elim (X.coord.aBasis.coord a' x) 0) ∘ Sum.inl =
      X.coord.aBasis.coord a ((HomOver.versch X.A p r.kill f).tanPt x) := by
  let v : X.M S := Sum.elim (X.coord.aBasis.coord a' x) 0
  have := H.V_fst g.wTest r h e f v
  rw [H.V_left g s h ρ r.kill, show v ∘ Sum.inl = X.coord.aBasis.coord a' x from rfl,
    LinearEquiv.symm_apply_apply] at this
  exact this

lemma theta_vtil (h : FrobLift p σ) (r : Reduction p ρ)
    (e : ρ.comp s = a.comp X.π) (f : (fro p r.kill).comp a = a')
    (δ : Derivation ℤ T T) (δ' : Derivation ℤ S S)
    (comm : ∀ x, ρ (δ x) = δ' (ρ x)) (fix : δ'.Fixed (Sp.pt a'))
    (q : H.Q s) (x : X.A.atPt a')
    (hx : H.reduce g.wTest ρ r.kill e q = X.U.vtil p r.kill f x) :
    ρ ∘ H.theta g s δ q.val =
      (H.P g s h).map ρ *ᵥ
        Sum.elim (X.coord.aBasis.coord a' (X.A.dlogD _ δ' fix x)) 0 := by
  have d := h.square e f
  obtain ⟨q',rfl⟩ := H.point_surj g.wTest r d x
  have he : H.reduce g.wTest ρ r.kill e q =
      H.reduce g.wTest ρ r.kill e (H.sendQ H g.wTest (.versch s h) q') := by
    rw [H.reduce_sendQ H _ _ ρ _ d e,Arrow.eval_versch,hx,point,
      AddMonoidHom.comp_apply,UVE.vtil_p]
  rw [H.theta_congr g r e δ _ _ he,val_sendQ,theta_send,
    ← H.fst_theta_dlog g r d δ δ' comm fix,
    ← H.V_left g s h ρ r.kill]
  change ρ ∘ H.V g.wTest s h _ = _
  rw [← LinearMap.toMatrix'_mulVec]
  exact funext (ρ.map_mulVec _ _)

/-- Frobenius discrepancy. -/
def discrep (s : X.R →+* T) (h : FrobLift p σ) : H.Q s →+ H.Q (σ.comp s) :=
  H.sendQ H g.wTest (.fr s h) - H.mapQ g.wTest g.wTest σ rfl

lemma reduce_discrep (h : FrobLift p σ) (r : Reduction p ρ)
    (e : ρ.comp s = a.comp X.π) (f : (fro p r.kill).comp a = a')
    (q : H.Q s) :
    H.reduce g.wTest ρ r.kill (h.square e f) (H.discrep g s h q) =
      X.U.i _ (-X.U.pc p r.kill a (H.reduce g.wTest ρ r.kill e q)) := by
  rw [discrep,AddMonoidHom.sub_apply,map_sub,
    H.reduce_sendQ H _ _ ρ r.kill e,Arrow.eval_fr,
    H.reduce_mapQ _ _ σ rfl ρ r.kill e ρ (h.square e f) _ f (h.residue ρ r.kill),
    map_neg,X.U.i_pc _ _ f,neg_sub]

/-- Coordinates of discrepancy in D. -/
def n (s : X.R →+* T) (h : FrobLift p σ) : H.Q s →+ X.M T :=
  liftThrough (H.discrep g s h) _ (H.ins_inj g (σ.comp s)) (by
    intro q
    obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
    obtain ⟨a,e⟩ := X.lifts (ρ.comp s) r.kill
    apply (H.exact g.wTest r (h.square (z := r.kill) e rfl) _).mp
    rw [point,AddMonoidHom.comp_apply,H.reduce_discrep g h r e rfl,UVBase.p_i])

lemma ins_n (h : FrobLift p σ) (q : H.Q s) :
    H.ins g.wTest (σ.comp s) (H.n g s h q) = H.discrep g s h q := by rw [n,liftThrough_spec]

def d (s : X.R →+* T) (h : FrobLift p σ) : H.Q s →+ X.M T :=
  (H.linP g s h).toAddMonoidHom.comp (H.n g s h)

lemma d_eq (h : FrobLift p σ) (q : H.Q s) :
    H.d g s h q = H.P g s h *ᵥ H.n g s h q := H.linP_apply ..

lemma d_spec (h : FrobLift p σ) (q : H.Q s) :
    H.vec g.wTest (σ.comp s) (H.φ g.wTest s h (H.d g s h q)) =
      H.send H g.wTest (.fr s h) q.val - H.map g.wTest g.wTest σ rfl q.val := by
  rw [d_eq,φP,← val_ins,ins_n]
  rfl

lemma d_pc (h : FrobLift p σ) (r : Reduction p ρ)
    (e : ρ.comp s = a.comp X.π)
    (q : H.Q s) (x : X.M S)
    (hd : ρ ∘ H.d g s h q = (H.P g s h).map ρ *ᵥ x) :
    x ∘ Sum.inr = -X.U.pc p r.kill a (H.reduce g.wTest ρ r.kill e q) := by
  have hu : IsUnit ((H.P g s h).map ρ) := (H.P_unit g s h).map ρ.mapMatrix
  have hx : x = ρ ∘ H.n g s h q := by
    apply Matrix.mulVec_injective_of_isUnit hu
    rw [← hd,d_eq]
    exact funext (ρ.map_mulVec _ _)
  have := H.reduce_discrep g h r e rfl q
  rw [← ins_n,reduce_ins] at this
  rw [hx]
  exact X.U.inj _ this

lemma d_ins (h : FrobLift p σ) (v : X.M T) :
    H.d g s h (H.ins g.wTest s v) = D p *ᵥ v - H.P g s h *ᵥ (σ ∘ v) := by
  apply H.φ_inj g s h
  apply H.vec_inj g.wTest (σ.comp s)
  rw [d_spec,val_ins,send_fr_vec,map_vec,vmap_D,map_sub,φP,map_sub]

lemma d_map (i : T →+* T') (hs : i.comp s = s')
    (h : FrobLift p σ) (h' : FrobLift p σ') (w : i.comp σ = σ'.comp i)
    (q : H.Q s) :
    H.d g' s' h' (H.mapQ g.wTest g'.wTest i hs q) = i ∘ H.d g s h q := by
  apply H.φ_inj g' s' h'
  apply H.vec_inj g'.wTest (σ'.comp s')
  rw [d_spec,val_mapQ,← H.map_φ g.wTest g'.wTest i hs h h' w,
    ← H.map_vec g.wTest _ i (tw_sqr i hs w),d_spec,map_sub,
    H.map_send H _ _ _ i hs,Arrow.fr_bc i hs h h' w,map_map,map_map]
  exact congrArg (_ - ·) (H.map_congr w.symm _)

lemma nabla_d (δ : Derivation ℤ T T) (h : FrobLift p σ)
    (rel : ∀ x, δ (σ x) = p * σ (δ x)) (q : H.Q s) :
    H.nabla g s δ (H.d g s h q) =
      H.theta g s δ q.val - H.V g.wTest s h (σ ∘ H.theta g s δ q.val) := by
  apply H.φ_inj g s h
  have eq := H.d_spec g h q
  rw [← send_fr_vec] at eq
  have e := congrArg (H.theta g (σ.comp s) δ) eq
  rw [map_sub,theta_send,theta_send,H.theta_map_scaled g g σ rfl δ δ p rel,
    Nat.cast_smul_eq_nsmul] at e
  rw [map_sub,φV]
  exact e

lemma nabla_P (δ : Derivation ℤ T T) (h : FrobLift p σ)
    (rel : ∀ x, δ (σ x) = p * σ (δ x)) (v : X.M T) :
    H.nabla g s δ (H.P g s h *ᵥ (σ ∘ v)) =
      H.V g.wTest s h (σ ∘ H.nabla g s δ (D p *ᵥ v)) := by
  have := H.nabla_d g δ h rel (H.ins g.wTest s v)
  rw [d_ins,map_sub,val_ins,theta_vec] at this
  exact sub_right_injective this

lemma d_p (h : FrobLift p σ) (q : H.Q s)
    (hq : H.map g.wTest g.wTest σ rfl q.val = 0) :
    H.vec g.wTest s (p • H.d g s h q) = p • q.val := by
  have eq := H.d_spec g h q
  rw [hq,sub_zero,← send_fr_vec] at eq
  have := congrArg (H.send H g.wTest (.versch s h)) eq
  rw [send_vf,send_vf] at this
  rw [map_nsmul,this]

omit [Fact p.Prime] in
lemma map_thin {σ : T[ε] →+* T[ε]} (hε : σ ε = 0)
    (q : H.Q (thickOver s))
    (hq : H.mapQ g.dual.wTest g.wTest _ (red_thickOver s) q = 0) :
    H.map g.dual.wTest g.dual.wTest σ rfl q.val = 0 := by
  have hx : H.map g.dual.wTest g.wTest _ (red_thickOver s) q.val = 0 :=
    congrArg Subtype.val hq
  let v := σ.comp (algebraMap T T[ε])
  have e : σ = v.comp (red T) := by
    apply DualNumber.ringHom_ext
    · rfl
    · rw [hε,RingHom.comp_apply,show red T ε = 0 from rfl,map_zero]
  refine (H.map_congr (d := ?_) e q.val).trans ?_
  · rfl
  · rw [← H.map_map _ g.wTest _ _ (red_thickOver s) v rfl,hx,map_zero]

lemma inf_d (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π)
    {σ : T[ε] →+* T[ε]} (h : FrobLift p σ) (hε : σ ε = 0)
    (q : H.Q (thickOver s))
    (hq : H.mapQ g.dual.wTest g.wTest _ (red_thickOver s) q = 0) (i : Fin X.U.n) :
    ρ (H.d g.dual _ h q (.inl i)).snd =
      X.coord.aBasis.coord a
        (X.A.tanLogAt a (H.point g.dual.wTest _ r.dual.kill (thick_square e) q)) i := by
  obtain ⟨v,hv⟩ := H.exists_jet_q g.wTest q hq
  have hd : H.d g.dual _ h q = ep v := by
    apply reg_vec g.dual.regular
    apply H.vec_inj g.dual.wTest (thickOver s)
    rw [H.d_p _ h q (H.map_thin g hε q hq),hv,← map_nsmul,jet_p,map_nsmul (ep (I := X.Idx) (T := T))]
  rw [hd,point,AddMonoidHom.comp_apply,H.reduce_jet g.wTest ρ r.kill e q v hv,
    TanBasis.jet_vec,← Hom.over_tan,tanLogAt_over,X.coord.tan_coord_symm,
    LinearEquiv.apply_symm_apply]
  rfl

end Initial
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
