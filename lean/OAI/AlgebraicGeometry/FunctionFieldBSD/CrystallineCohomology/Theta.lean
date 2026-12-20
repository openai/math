module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.FirstD

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Q
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.MatrixLift
/-!
# The connection

Use displacement along the edge of pδ, which is always infinitesimal
enough for a canonical comparison, and divide by p. Comparison
along other arrows commutes with this operation because the arrow is
over the special fibre, which does not see the displacement.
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

/-- Maps equal modulo p. -/
structure Near (p : ℕ) (φ ψ : T →+* T') : Prop where
  red : ∀ {R : Type} [CommRing R] (i : T' →+* R), (p : R) = 0 → i.comp φ = i.comp ψ

namespace Near

variable {φ ψ : T →+* T'}

lemma pre (h : Near p φ ψ) (v : S →+* T) : Near p (φ.comp v) (ψ.comp v) := by
  constructor; intro _ _ i z; rw [← RingHom.comp_assoc,h.red i z,RingHom.comp_assoc]

lemma post (h : Near p φ ψ) (v : T' →+* S) : Near p (v.comp φ) (v.comp ψ) :=
  ⟨fun i z => h.red (i.comp v) z⟩

variable {u : X.R →+* T}

def arrow (h : Near p s u) : Arrow X X s u where
  eval i z _ _ e d := Arrow.same X (X.uniq (e.symm.trans ((h.red i z).trans d)))
  nat i z a b e d i' z' a' b' e' d' φ w := by
    obtain rfl := X.uniq (e.symm.trans ((h.red i z).trans d))
    obtain rfl := X.uniq (e'.symm.trans ((h.red i' z').trans d'))
    exact (HomOver.id_bc φ (X.square e e' w)).symm

lemma eval (h : Near p s u) (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) (d : ρ.comp u = a.comp X.π) :
    h.arrow.eval ρ z e d = .id _ _ := rfl

lemma square (h : Near p φ ψ) (f : Arrow X Y s t) :
    (h.pre t).arrow.comp (f.bc φ rfl rfl) = (f.bc ψ rfl rfl).comp (h.pre s).arrow := by
  apply Arrow.ext
  funext R _ i z a b e d
  have e' := ((h.pre s).red i z).symm.trans e
  have d' := ((h.pre t).red i z).trans d
  rw [Arrow.eval_comp _ _ i z e d' d,Arrow.eval_comp _ _ i z e e' d,
    eval,eval,HomOver.id_comp,HomOver.comp_id,Arrow.eval_bc,Arrow.eval_bc]
  exact f.eval_congr (h.red i z)

end Near

namespace Initial

open Shell

variable (H : Initial X) (K : Initial Y)

def move (g : WTest p T) (g' : WTest p T') (φ : T →+* T') (h : Near p (φ.comp s) s') :
    H.H s →+ H.H s' :=
  (H.send H g' h.arrow).comp (H.map g g' φ rfl)

lemma move_eq_map (g : WTest p T) (g' : WTest p T') (φ : T →+* T')
    (h : Near p (φ.comp s) s') (e : φ.comp s = s') :
    H.move g g' φ h = H.map g g' φ e := by
  subst s'
  rw [move,show h.arrow = .id _ _ from rfl,send_id]
  rfl

lemma move_congr {g : WTest p T} {g' : WTest p T'} {φ ψ : T →+* T'}
    {h : Near p (φ.comp s) s'} {d : Near p (ψ.comp s) s'} (w : φ = ψ) (x : H.H s) :
    H.move g g' φ h x = H.move g g' ψ d x := by subst ψ; rfl

lemma map_move (g : WTest p T) (g' : WTest p T') (g'' : WTest p S)
    (φ : T →+* T') (h : Near p (φ.comp s) s') {u : X.R →+* S}
    (i : T' →+* S) (e : i.comp s' = u) (x : H.H s) :
    H.map g' g'' i e (H.move g g' φ h x) =
      H.move g g'' (i.comp φ) (by subst u; exact h.post i) x := by
  rw [move,AddMonoidHom.comp_apply,H.map_send H _ _ _ _ rfl,map_map]
  rfl

lemma move_map (g : WTest p T) (g' : WTest p T') (g'' : WTest p S)
    (φ : T →+* T') (e : φ.comp s = s') {u : X.R →+* S}
    (i : T' →+* S) (h : Near p (i.comp s') u) (x : H.H s) :
    H.move g' g'' i h (H.map g g' φ e x) =
      H.move g g'' (i.comp φ) (by subst s'; exact h) x := by
  subst s'
  rw [move,AddMonoidHom.comp_apply,map_map]
  rfl

lemma move_send (g : WTest p T) (g' : WTest p T') {φ ψ : T →+* T'}
    (h : Near p φ ψ) (f : Arrow X Y s t) (x : H.H s) :
    K.move g g' φ (h.pre t) (H.send K g f x) =
      H.send K g' (f.bc ψ rfl rfl) (H.move g g' φ (h.pre s) x) := by
  rw [move,AddMonoidHom.comp_apply,H.map_send K g g' f φ rfl,
    ← AddMonoidHom.comp_apply,← send_comp,h.square,H.send_comp H]
  rfl

lemma move_vec (g : WTest p T) (g' : WTest p T') (φ : T →+* T')
    (h : Near p (φ.comp s) s') (v : X.M T) :
    H.move g g' φ h (H.vec g s v) =
      H.vec g' s' (H.lin H g' h.arrow (φ ∘ v)) := by
  rw [move,AddMonoidHom.comp_apply,map_vec,send_vec]

def moveQ (g : WTest p T) (g' : WTest p T') (φ : T →+* T') (h : Near p (φ.comp s) s') :
    H.Q s →+ H.Q s' :=
  (H.sendQ H g' h.arrow).comp (H.mapQ g g' φ rfl)

lemma val_moveQ (g : WTest p T) (g' : WTest p T') (φ : T →+* T')
    (h : Near p (φ.comp s) s') (q : H.Q s) :
    (H.moveQ g g' φ h q).val = H.move g g' φ h q.val := rfl

lemma reduce_moveQ (g : WTest p T) (g' : WTest p T') (φ : T →+* T')
    (h : Near p (φ.comp s) s') (ρ : T →+* S) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π)
    (ρ' : T' →+* S') {a' : X.K →+* S'} (e' : ρ'.comp s' = a'.comp X.π)
    (ψ : S →+* S') (hψ : ψ.comp a = a') (w : ψ.comp ρ = ρ'.comp φ) (q : H.Q s) :
    H.reduce g' ρ' (zero_map z ψ) e' (H.moveQ g g' φ h q) =
      X.U.E.mapPt ψ hψ (H.reduce g ρ z e q) := by
  have d := (h.red ρ' (zero_map z ψ)).trans e'
  rw [moveQ,AddMonoidHom.comp_apply,H.reduce_sendQ H g' _ ρ' _ d e',
    Near.eval,UVE.mapOver_id,H.reduce_mapQ g g' φ rfl ρ z e ρ' d ψ hψ w]
  rfl

end Initial

section
variable (δ : Derivation ℤ T T)

/-- A p-scaled edge always moves only within the residue. -/
lemma near_p (p : ℕ) :
    Near p ((p : T) • δ).edge (algebraMap T T[ε]) := by
  constructor
  intro S _ i z
  apply RingHom.ext; intro x
  have : ((p : T) • δ).edge x = algebraMap T T[ε] x + p * .inr (δ x) := by
    ext <;> simp
  rw [RingHom.comp_apply,this,map_add,map_mul,map_natCast,z,zero_mul,add_zero]
  rfl

lemma near_p_base (s : X.R →+* T) :
    Near p (((p : T) • δ).edge.comp s) (thickOver s) :=
  (near_p δ p).pre s

end

namespace Initial

open Shell

/-- Edge displacement. -/
def diff (H : Initial X) (g : WTest p T) (δ : Derivation ℤ T T)
    (h : Near p (δ.edge.comp s) (thickOver s)) :
    H.H s →+ H.H (thickOver s) :=
  H.move g g.dualNumber δ.edge h - H.map g g.dualNumber (algebraMap T T[ε]) rfl

variable (H : Initial X) (K : Initial Y) (g : WTest p T) (g' : WTest p T')
  (δ : Derivation ℤ T T)

lemma diff_apply (h : Near p (δ.edge.comp s) (thickOver s)) (x : H.H s) :
    H.diff g δ h x = H.move g g.dualNumber δ.edge h x -
      H.map g g.dualNumber (algebraMap T T[ε]) rfl x := rfl

lemma map_diff_zero (h : Near p (δ.edge.comp s) (thickOver s))
    (i : T[ε] →+* T') (e : i.comp (thickOver s) = s')
    (w : i.comp δ.edge = i.comp (algebraMap T T[ε])) (x : H.H s) :
    H.map g.dualNumber g' i e (H.diff g δ h x) = 0 := by
  have k : (i.comp δ.edge).comp s = s' := by rw [w]; exact e
  rw [diff_apply,map_sub,map_move,H.move_eq_map _ _ _ _ k,map_map,sub_eq_zero]
  exact H.map_congr w x

lemma red_diff (h : Near p (δ.edge.comp s) (thickOver s)) (x : H.H s) :
    H.map g.dualNumber g _ (red_thickOver s) (H.diff g δ h x) = 0 :=
  H.map_diff_zero g g δ h _ _ rfl x

lemma diff_map (δ' : Derivation ℤ T' T')
    (h : Near p (δ.edge.comp s) (thickOver s))
    (h' : Near p (δ'.edge.comp s') (thickOver s'))
    (φ : T →+* T') (hs : φ.comp s = s')
    (i : T[ε] →+* T'[ε]) (hi : i.comp (thickOver s) = thickOver s')
    (w : δ'.edge.comp φ = i.comp δ.edge)
    (u : (algebraMap T' T'[ε]).comp φ = i.comp (algebraMap T T[ε]))
    (x : H.H s) :
    H.diff g' δ' h' (H.map g g' φ hs x) =
      H.map g.dualNumber g'.dualNumber i hi (H.diff g δ h x) := by
  rw [diff_apply,diff_apply,map_sub,map_move,move_map,map_map,map_map]
  exact congrArg₂ (· - ·) (H.move_congr w x) (H.map_congr u x)

lemma diff_send (f : Arrow X Y s t) (h : Near p δ.edge (algebraMap T T[ε]))
    (x : H.H s) :
    K.diff g δ (h.pre t) (H.send K g f x) =
      H.send K g.dualNumber (f.bc (algebraMap T T[ε]) rfl rfl) (H.diff g δ (h.pre s) x) := by
  rw [diff_apply,diff_apply,map_sub,H.move_send K g g.dualNumber h f x,
    H.map_send K _ _ f (algebraMap T T[ε]) rfl rfl]

def diffQ (h : Near p (δ.edge.comp s) (thickOver s)) :
    H.Q s →+ H.Q (thickOver s) :=
  H.moveQ g g.dualNumber δ.edge h - H.mapQ g g.dualNumber (algebraMap T T[ε]) rfl

lemma val_diffQ (h : Near p (δ.edge.comp s) (thickOver s)) (q : H.Q s) :
    (H.diffQ g δ h q).val = H.diff g δ h q.val := rfl

lemma reduce_diffQ (h : Near p (δ.edge.comp s) (thickOver s))
    (ρ : T →+* S) (z : (p : S) = 0) (e : ρ.comp s = a.comp X.π)
    (δ' : Derivation ℤ S S) (comm : ∀ x, ρ (δ x) = δ' (ρ x))
    (he : δ'.edge.comp a = thickOver a) (q : H.Q s) :
    H.reduce g.dualNumber (mapCoeff ρ) (zero_dual z) (thick_square e) (H.diffQ g δ h q) =
      X.U.E.mapPt _ he (H.reduce g ρ z e q) -
        X.U.E.mapPt (algebraMap S S[ε]) rfl (H.reduce g ρ z e q) := by
  have w := Derivation.edge_map ρ (fun x => (comm x).symm)
  rw [diffQ,AddMonoidHom.sub_apply,map_sub,
    H.reduce_moveQ g g.dualNumber _ h ρ z e _ (thick_square e) _ he w,
    H.reduce_mapQ g g.dualNumber _ rfl ρ z e _ (thick_square e)
      (algebraMap S S[ε]) rfl (mapCoeff_thickOver ρ (RingHom.comp_id ρ)).symm]

lemma diff_q_isJet (h : Near p (δ.edge.comp s) (thickOver s)) (q : H.Q s) :
    ∃ v, H.diff g δ h q.val = H.jet g s v :=
  H.exists_jet_q g (H.diffQ g δ h q) (Subtype.ext (H.red_diff g δ h q.val))

lemma diff_p_isJet (x : H.H s) :
    ∃ v, H.diff g _ (near_p_base δ s) x = H.jet g s (p • v) := by
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
  obtain ⟨v,hv⟩ := H.ker_ep_p g r rfl _ (H.red_diff g _ (near_p_base δ s) x)
    (H.map_diff_zero _ _ _ _ _ _ ((near_p δ p).red _ r.dual.kill) x)
  exact ⟨v,by rw [hv,jet_p]⟩

lemma scale_diff_p (h : Near p (δ.edge.comp s) (thickOver s)) (x : H.H s) :
    H.map g.dualNumber g.dualNumber _ (dualScale_thickOver (p : T) s) (H.diff g δ h x) =
      H.diff g _ (near_p_base δ s) x := by
  rw [← H.diff_map g g δ _ h (near_p_base δ s) _ (RingHom.id_comp s) _
    (dualScale_thickOver (p : T) s) rfl (dualScale_thickOver (p : T) (.id T)).symm,map_id]

end Initial

namespace Initial

open Shell

variable (H : Initial X) (K : Initial Y) (g : GoodTest p T) (g' : GoodTest p T')

def pjet (s : X.R →+* T) : X.M T →+ H.H (thickOver s) :=
  AddMonoidHom.mk' (fun v => H.jet g.wTest s (p • v))
    (by intros; rw [smul_add,map_add])

lemma pjet_inj (s : X.R →+* T) : Injective (H.pjet g s) :=
  fun _ _ h => reg_vec g.regular (H.jet_inj g.wTest s h)

def theta (s : X.R →+* T) (δ : Derivation ℤ T T) : H.H s →+ X.M T :=
  liftThrough (H.diff g.wTest _ (near_p_base δ s)) (H.pjet g s) (H.pjet_inj g s) (by
    intro x; obtain ⟨v,hv⟩ := H.diff_p_isJet g.wTest δ x; exact ⟨v,hv.symm⟩)

lemma pjet_eq (s : X.R →+* T) (v : X.M T) :
    H.pjet g s v = H.jet g.wTest s (p • v) := rfl

lemma theta_eq (δ : Derivation ℤ T T) (x : H.H s) :
    H.diff g.wTest _ (near_p_base δ s) x = H.jet g.wTest s (p • H.theta g s δ x) := by
  rw [← H.pjet_eq g,theta,liftThrough_spec]

lemma theta_send (δ : Derivation ℤ T T) (f : Arrow X Y s t) (x : H.H s) :
    K.theta g t δ (H.send K g.wTest f x) =
      H.lin K g.wTest f (H.theta g s δ x) := by
  apply K.pjet_inj g t
  rw [pjet_eq,pjet_eq,← theta_eq,H.diff_send K g.wTest _ f (near_p δ p),
    H.theta_eq g δ,H.send_jet K g.wTest f,map_nsmul]

lemma theta_q (δ : Derivation ℤ T T) (h : Near p (δ.edge.comp s) (thickOver s))
    (q : H.Q s) :
    H.diff g.wTest δ h q.val = H.jet g.wTest s (H.theta g s δ q.val) := by
  obtain ⟨v,hv⟩ := H.diff_q_isJet g.wTest δ h q
  have e := H.scale_diff_p g.wTest δ h q.val
  rw [hv,scale_jet,Nat.cast_smul_eq_nsmul,theta_eq] at e
  rw [hv,reg_vec g.regular (H.jet_inj _ _ e)]

lemma theta_map_scaled (φ : T →+* T') (hs : φ.comp s = s')
    (δ : Derivation ℤ T T) (δ' : Derivation ℤ T' T') (c : T')
    (comm : ∀ a, δ' (φ a) = c * φ (δ a))
    (x : H.H s) :
    H.theta g' s' δ' (H.map g.wTest g'.wTest φ hs x) =
      c • (φ ∘ H.theta g s δ x) := by
  have e := dualScale_thickOver c s'
  have hi : ((dualScale c).comp (mapCoeff φ)).comp (thickOver s) = thickOver s' := by
    rw [RingHom.comp_assoc,mapCoeff_thickOver φ hs,e]
  apply H.pjet_inj g' s'
  rw [pjet_eq,pjet_eq,← theta_eq,H.diff_map _ _ _ _ (near_p_base δ s)
    (near_p_base δ' s') φ hs _ hi, H.theta_eq g δ,
    ← H.map_map _ g'.wTest.dualNumber _ _ (mapCoeff_thickOver φ hs) _ e,
    H.map_jet g.wTest g'.wTest φ hs,scale_jet]
  · congr 1
    funext i
    simp
    ring
  · ext <;> simp [comm]
    ring
  · ext <;> simp

lemma theta_map (φ : T →+* T') (hs : φ.comp s = s')
    (δ : Derivation ℤ T T) (δ' : Derivation ℤ T' T')
    (comm : ∀ a, φ (δ a) = δ' (φ a))
    (x : H.H s) :
    H.theta g' s' δ' (H.map g.wTest g'.wTest φ hs x) =
      φ ∘ H.theta g s δ x := by
  rw [H.theta_map_scaled g g' φ hs δ δ' 1 (by intro; rw [one_mul,comm]),one_smul]

section

variable (s : X.R →+* T) (δ : Derivation ℤ T T)

def nabla : X.M T →+ X.M T := (H.theta g s δ).comp (H.vec g.wTest s)

lemma nabla_eq (v : X.M T) :
    H.lin H g.wTest.dualNumber (near_p_base δ s).arrow (((p : T) • δ).edge ∘ v) =
      ep (p • H.nabla g s δ v) + algebraMap T T[ε] ∘ v := by
  rw [← sub_eq_iff_eq_add]
  apply H.vec_inj g.wTest.dualNumber (thickOver s)
  have e := H.theta_eq g δ (H.vec g.wTest s v)
  rw [diff_apply,move_vec,map_vec,jet_p] at e
  rw [map_sub,e]
  rfl

lemma nabla_smul (a : T) (v : X.M T) :
    H.nabla g s δ (a • v) = a • H.nabla g s δ v + δ a • v := by
  have he : ((p : T) • δ).edge ∘ (a • v) =
      ((p : T) • δ).edge a • (((p : T) • δ).edge ∘ v) := by funext; simp
  have e := (H.nabla_eq g s δ (a • v)).symm
  rw [he,map_smul (H.lin ..),H.nabla_eq g] at e
  funext i
  apply g.regular.left
  have ei := congrArg TrivSqZeroExt.snd (congrFun e i)
  simp at ei ⊢
  rw [ei]
  ring

def linG : X.M T →ₗ[T] X.M T where
  toFun v := H.nabla g s δ v - δ ∘ v
  map_add' v w := by
    rw [map_add]; funext i; simp; abel
  map_smul' a v := by
    rw [nabla_smul]; funext i; simp [δ.leibniz]; ring

def G : Matrix X.Idx X.Idx T := (H.linG g s δ).toMatrix'

lemma linG_apply (v : X.M T) :
    H.linG g s δ v = H.nabla g s δ v - δ ∘ v := rfl

lemma nabla_G (v : X.M T) :
    H.nabla g s δ v = δ ∘ v + H.G g s δ *ᵥ v := by
  rw [G,LinearMap.toMatrix'_mulVec,linG_apply]
  abel

lemma theta_vec (v : X.M T) :
    H.theta g s δ (H.vec g.wTest s v) = H.nabla g s δ v := rfl

end

lemma G_map (φ : T →+* T') (hs : φ.comp s = s')
    (δ : Derivation ℤ T T) (δ' : Derivation ℤ T' T')
    (comm : ∀ a, φ (δ a) = δ' (φ a)) :
    (H.G g s δ).map φ = H.G g' s' δ' := by
  apply map_matrix_of_comm
  intro v
  rw [linG_apply,linG_apply,← theta_vec,← theta_vec,
    ← H.map_vec g.wTest g'.wTest φ hs,H.theta_map g g' φ hs δ δ' comm]
  funext; simp [comm]

lemma theta_congr (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π)
    (δ : Derivation ℤ T T) (q q' : H.Q s)
    (h : H.reduce g.wTest ρ r.kill e q = H.reduce g.wTest ρ r.kill e q') :
    ρ ∘ H.theta g s δ q.val = ρ ∘ H.theta g s δ q'.val := by
  obtain ⟨v,hv⟩ := H.ker_vec_p g.wTest r (s := s) rfl (x := q.val - q'.val)
    (by rw [map_sub,H.map_q _ _ r.kill e,H.map_q _ _ r.kill e,h,sub_self])
  rw [sub_eq_iff_eq_add.mp hv,map_nsmul,map_add,map_nsmul]
  funext; simp [r.kill]

/-- When the residue base is fixed, the reduction of θ is a logarithmic derivative. -/
lemma theta_dlog (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π)
    (δ : Derivation ℤ T T) (δ' : Derivation ℤ S S)
    (comm : ∀ x, ρ (δ x) = δ' (ρ x)) (fix : δ'.Fixed (Sp.pt a)) (q : H.Q s) :
    ρ ∘ H.theta g s δ q.val =
      X.coord.eBasis.coord a
        (X.U.E.dlogD _ δ' fix (H.reduce g.wTest ρ r.kill e q)) := by
  have he := TanBasis.edge_base δ' fix
  have h : Near p (δ.edge.comp s) (thickOver s) := by
    constructor
    intro _ _ i z
    rw [← r.dual.lift_comp i z,RingHom.comp_assoc,RingHom.comp_assoc,
      thick_square e,← RingHom.comp_assoc s,
      ← Derivation.edge_map ρ (fun x => (comm x).symm),
      RingHom.comp_assoc s,e,← RingHom.comp_assoc X.π,he]
  change _ = X.coord.eBasis.cLog a δ' fix _
  apply X.coord.eBasis.jet_injective a
  rw [← H.reduce_jet g.wTest ρ r.kill e (H.diffQ g.wTest δ h q) _
      (by rw [val_diffQ,H.theta_q g δ h]),
    H.reduce_diffQ g.wTest δ h ρ r.kill e δ' comm he,
    TanBasis.jet_cLog _ _ _ _ he]

lemma fst_theta_dlog (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π)
    (δ : Derivation ℤ T T) (δ' : Derivation ℤ S S)
    (comm : ∀ x, ρ (δ x) = δ' (ρ x)) (fix : δ'.Fixed (Sp.pt a)) (q : H.Q s) :
    (ρ ∘ H.theta g s δ q.val) ∘ Sum.inl =
      X.coord.aBasis.coord a (X.A.dlogD _ δ' fix (H.point g.wTest ρ r.kill e q)) := by
  rw [H.theta_dlog g r e δ δ' comm fix,X.coord.fst_coord,
    point,AddMonoidHom.comp_apply,Hom.dlogD_pt]

end Initial
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
