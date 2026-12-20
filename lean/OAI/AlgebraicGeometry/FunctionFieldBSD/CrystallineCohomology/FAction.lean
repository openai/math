module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Tangent
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Vtil
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomVersch
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.MatrixLift
/-!
# Comparison matrices and Frobenius operators

On a fixed test point the free modules are functorial in the
residue fibres. As a special case we have the action of the relative
Frobenius and of Verschiebung.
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

variable (H : Initial X) (K : Initial Y) (g : WTest p T)

def ws (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π) (d : ρ.comp t = b.comp Y.π) :
    HomOver X.A a Y.A b →+ (H.H s →+ K.H t) :=
  AddMonoidHom.mk' (fun f => H.send K g (.lift r e d f))
    (by intros; rw [Arrow.lift_add,send_add])

/-- Comparison matrix. -/
def cmp (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π) (d : ρ.comp t = b.comp Y.π) :
    HomOver X.A a Y.A b →+ Matrix Y.Idx X.Idx T :=
  AddMonoidHom.mk' (fun f => (H.lin K g (.lift r e d f)).toMatrix')
    (by intros; rw [Arrow.lift_add,lin_add,map_add])

lemma cmp_eq (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π) (d : ρ.comp t = b.comp Y.π)
    (f : HomOver X.A a Y.A b) :
    H.cmp K g r e d f = (H.lin K g (.lift r e d f)).toMatrix' := rfl

lemma cmp_id (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π) :
    H.cmp H g r e e (.id _ _) = 1 := by
  rw [cmp_eq,Arrow.lift_id,lin_id,LinearMap.toMatrix'_id]

lemma cmp_comp {Z : Base p} (L : Initial Z) (r : Reduction p ρ)
    (e : ρ.comp s = a.comp X.π) (d : ρ.comp t = b.comp Y.π)
    {u : Z.R →+* T} {c : Z.K →+* S} (w : ρ.comp u = c.comp Z.π)
    (k : HomOver Y.A b Z.A c) (f : HomOver X.A a Y.A b) :
    H.cmp L g r e w (k.comp f) = K.cmp L g r d w k * H.cmp K g r e d f := by
  rw [cmp_eq,Arrow.lift_comp r e d,H.lin_comp K,LinearMap.toMatrix'_comp,cmp_eq,cmp_eq]

lemma cmp_mod (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π) (d : ρ.comp t = b.comp Y.π)
    (f : HomOver X.A a Y.A b) :
    (H.cmp K g r e d f).map ρ = (tanAction X Y f).toMatrix' := by
  rw [cmp_eq]
  apply map_matrix_of_comm
  intro v
  rw [H.lin_mod K g _ ρ r.kill e d,Arrow.eval_lift]

lemma cmp_red (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π) (d : ρ.comp t = b.comp Y.π)
    (f : HomOver X.A a Y.A b) (x : X.U.E.TanAt a) :
    (H.cmp K g r e d f).map ρ *ᵥ X.coord.eBasis.coord a x =
      Y.coord.eBasis.coord b ((X.U.mapOver Y.U f).tanPt x) := by
  rw [cmp_mod,LinearMap.toMatrix'_mulVec,tanAction_coord]

lemma send_nat (r : Reduction p ρ) (e : ρ.comp s = a.comp X.π)
    (f : Arrow X X s s) (h : f.eval ρ r.kill e e = p • HomOver.id _ _)
    (x : H.H s) :
    H.send H g f x = p • x := by
  have : f = Arrow.lift r e e (p • HomOver.id _ _) := Arrow.ext_red r e e (by rw [Arrow.eval_lift,h])
  have hi : H.ws H g r e e (.id _ _) = .id _ := by
    change H.send _ _ _ = _
    rw [Arrow.lift_id,send_id]
  subst f
  change H.ws _ _ _ _ _ _ x = _
  rw [map_nsmul,hi]
  rfl

end Initial

variable [Fact p.Prime] {σ : T →+* T} {σ' : T' →+* T'}
  {a' : X.K →+* S}

namespace FrobLift

variable (h : FrobLift p σ)
include h

lemma residue (ρ : T →+* S) (z : (p : S) = 0) : (fro p z).comp ρ = ρ.comp σ :=
  RingHom.ext fun x => (fro_apply (h := z) ..).trans (h.π ρ z x).symm

lemma square {z : (p : S) = 0}
    (e : ρ.comp s = a.comp X.π) (f : (fro p z).comp a = a') :
    ρ.comp (σ.comp s) = a'.comp X.π := by
  rw [← RingHom.comp_assoc,← h.residue ρ z,RingHom.comp_assoc,e,← RingHom.comp_assoc,f]

lemma fro (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) (d : ρ.comp (σ.comp s) = a'.comp X.π) :
    (fro p z).comp a = a' :=
  X.uniq ((h.square (z := z) e rfl).symm.trans d)

end FrobLift

omit [Fact p.Prime] in
lemma tw_sqr (φ : T →+* T') (hs : φ.comp s = s') (w : φ.comp σ = σ'.comp φ) :
    φ.comp (σ.comp s) = σ'.comp s' := by
  rw [← RingHom.comp_assoc,w,RingHom.comp_assoc,hs]

namespace Arrow

def fr (s : X.R →+* T) (h : FrobLift p σ) : Arrow X X s (σ.comp s) where
  eval _ z _ _ e d := .fr X.A p z (h.fro z e d)
  nat := by intros; rw [HomOver.fr_bc]

def versch (s : X.R →+* T) (h : FrobLift p σ) : Arrow X X (σ.comp s) s where
  eval _ z _ _ d e := .versch X.A p z (h.fro z e d)
  nat := by intros; rw [HomOver.versch_bc]

lemma eval_fr (h : FrobLift p σ) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) (d : ρ.comp (σ.comp s) = a'.comp X.π) :
    (fr s h).eval ρ z e d = .fr X.A p z (h.fro z e d) := rfl

lemma eval_versch (h : FrobLift p σ) (z : (p : S) = 0)
    (e : ρ.comp s = a.comp X.π) (d : ρ.comp (σ.comp s) = a'.comp X.π) :
    (versch s h).eval ρ z d e = .versch X.A p z (h.fro z e d) := rfl

lemma fr_bc (φ : T →+* T') (hs : φ.comp s = s')
    (h : FrobLift p σ) (h' : FrobLift p σ') (w : φ.comp σ = σ'.comp φ) :
    (fr s h).bc φ hs (tw_sqr φ hs w) = fr s' h' := rfl

end Arrow

namespace Initial

variable (H : Initial X) (g : WTest p T)

lemma send_vf (h : FrobLift p σ) (x : H.H s) :
    H.send H g (.versch s h) (H.send H g (.fr s h) x) = p • x := by
  have := X.U.abVar.smooth
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
  obtain ⟨a,e⟩ := X.lifts (ρ.comp s) r.kill
  obtain ⟨a',d⟩ := X.lifts (ρ.comp (σ.comp s)) r.kill
  rw [← AddMonoidHom.comp_apply,← send_comp]
  apply H.send_nat g r e
  rw [Arrow.eval_comp _ _ _ _ e d e,Arrow.eval_versch,Arrow.eval_fr,HomOver.versch_fr]

lemma send_fv (h : FrobLift p σ) (x : H.H (σ.comp s)) :
    H.send H g (.fr s h) (H.send H g (.versch s h) x) = p • x := by
  have := X.U.abVar.smooth
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
  obtain ⟨a,e⟩ := X.lifts (ρ.comp s) r.kill
  obtain ⟨a',d⟩ := X.lifts (ρ.comp (σ.comp s)) r.kill
  rw [← AddMonoidHom.comp_apply,← send_comp]
  apply H.send_nat g r d
  rw [Arrow.eval_comp _ _ _ _ d e d,Arrow.eval_fr,Arrow.eval_versch,HomOver.fr_versch]

def φ (s : X.R →+* T) (h : FrobLift p σ) : X.M T →ₗ[T] X.M T :=
  H.lin H g (.fr s h)

def V (s : X.R →+* T) (h : FrobLift p σ) : X.M T →ₗ[T] X.M T :=
  H.lin H g (.versch s h)

lemma send_fr_vec (s : X.R →+* T) (h : FrobLift p σ) (v : X.M T) :
    H.send H g (.fr s h) (H.vec g s v) = H.vec g (σ.comp s) (H.φ g s h v) :=
  H.send_vec ..

lemma Vφ (s : X.R →+* T) (h : FrobLift p σ) (v : X.M T) :
    H.V g s h (H.φ g s h v) = p • v := by
  apply H.vec_inj g s
  rw [V,← send_vec,← send_fr_vec,send_vf,map_nsmul]

lemma φV (s : X.R →+* T) (h : FrobLift p σ) (v : X.M T) :
    H.φ g s h (H.V g s h v) = p • v := by
  apply H.vec_inj g (σ.comp s)
  rw [← send_fr_vec,V,← send_vec,send_fv,map_nsmul]

lemma map_φ (g' : WTest p T') (i : T →+* T') (hs : i.comp s = s')
    (h : FrobLift p σ) (h' : FrobLift p σ') (w : i.comp σ = σ'.comp i) (v : X.M T) :
    i ∘ H.φ g s h v = H.φ g' s' h' (i ∘ v) := by
  rw [φ,φ,H.map_lin H g g' _ i hs (tw_sqr i hs w),Arrow.fr_bc i hs h h' w]

lemma φ_fst_zero (s : X.R →+* T) (h : FrobLift p σ) (ρ : T →+* S) (z : (p : S) = 0)
    (v : X.M T) :
    ρ ∘ H.φ g s h v ∘ Sum.inl = 0 := by
  obtain ⟨a,e⟩ := X.lifts (ρ.comp s) z
  obtain ⟨a',d⟩ := X.lifts (ρ.comp (σ.comp s)) z
  rw [← Function.comp_assoc,φ,H.lin_mod H g _ ρ z e d,Arrow.eval_fr,tanAction_fst,
    HomOver.fr_tan,LinearMap.zero_apply,map_zero]

lemma cmp_versch (r : Reduction p ρ) (h : FrobLift p σ)
    {u : X.R →+* T} (hs : σ.comp s = u)
    (e : ρ.comp s = a.comp X.π) (d : ρ.comp u = a'.comp X.π)
    (f : (fro p r.kill).comp a = a') :
    H.cmp H g r d e (.versch X.A p r.kill f) = (H.V g s h).toMatrix' := by
  subst u
  have : Arrow.lift r d e (.versch X.A p r.kill f) = Arrow.versch s h :=
    Arrow.ext_red r d e (by rw [Arrow.eval_lift,Arrow.eval_versch])
  rw [V,cmp_eq,this]

lemma V_fst (r : Reduction p ρ) (h : FrobLift p σ)
    (e : ρ.comp s = a.comp X.π) (f : (fro p r.kill).comp a = a')
    (v : X.M S) :
    ((H.V g s h).toMatrix'.map ρ *ᵥ v) ∘ Sum.inl =
      X.coord.aBasis.coord a ((HomOver.versch X.A p r.kill f).tanPt
        ((X.coord.aBasis.coord a').symm (v ∘ Sum.inl))) := by
  rw [← H.cmp_versch g r h rfl e (h.square e f) f,cmp_mod,
    LinearMap.toMatrix'_mulVec,tanAction_fst]

lemma V_right_zero (s : X.R →+* T) (h : FrobLift p σ) (ρ : T →+* S) (z : (p : S) = 0)
    (v : X.M T) (w : Fin X.U.n → S) (hw : ρ ∘ v = rightV w) :
    ρ ∘ H.V g s h v = 0 := by
  obtain ⟨a,e⟩ := X.lifts (ρ.comp s) z
  obtain ⟨a',d⟩ := X.lifts (ρ.comp (σ.comp s)) z
  have f := h.fro z e d
  have hw0 : X.U.onVecOver X.U (.versch X.A p z f) (.id S) w = 0 := by
    apply X.U.inj (Sp.pt a)
    rw [← UVE.mapOver_here_i,← UVE.vtil_p,UVBase.p_i,map_zero,map_zero]
  rw [V,H.lin_mod H g _ ρ z d e,Arrow.eval_versch,hw,tanAction_right,hw0,map_zero]

lemma φ_inj (g : GoodTest p T) (s : X.R →+* T) (h : FrobLift p σ) :
    Injective (H.φ g.wTest s h) := by
  intro v w hv
  exact reg_vec g.regular (by rw [← H.Vφ g.wTest s h,← H.Vφ g.wTest s h,hv])

end Initial
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
