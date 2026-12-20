module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LiftSolution
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ArrowJet
/-!
# Linearization of the preliminary solution
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]

namespace Lifting

variable (X : Lifting p) {Y : Base p} (H : Shell Y)
  {s : X.R →+* T} {t : Y.R →+* T}
  {s' : X.R →+* S} {t' : Y.R →+* S}

lemma solE_in_sp (z : (p : T) = 0) (f : Arrow X.base Y s t)
    {b : Y.K →+* T} (d : t = b.comp Y.π) (x : X.U.E.atPt s) :
    ∃ y, X.solE H (.of_char z) f x = H.sp z d y := by
  rw [X.solE_special H z,special_eq _ _ _ _ d]
  exact ⟨_,rfl⟩

lemma exists_lin (g : WTest p T) (f : Arrow X.base Y s t) (v : X.M T) :
    ∃ w, X.solE H g.dualNumber f.thick (X.coord.eBasis.jet s v) = H.jet g t w := by
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
  obtain ⟨b,d⟩ := Y.lifts (ρ.comp t) r.kill
  have hx : H.map g.dualNumber g _ (red_thickOver t)
      (X.solE H g.dualNumber f.thick (X.coord.eBasis.jet s v)) = 0 := by
    rw [X.map_solE H _ _ _ _ (red_thickOver s), TanBasis.red_jet, map_zero]
  obtain ⟨y,hy⟩ := X.solE_in_sp H r.dual.kill
    (f.bc ρ rfl rfl).thick (Y.thick d) (X.coord.eBasis.jet _ (ρ ∘ v))
  apply H.exists_jet g r rfl d _ hx (y := y)
  rw [X.map_solE H _ _ _ _ (mapCoeff_thickOver (s := s) ρ rfl),
    f.map_thick ρ rfl rfl,TanBasis.mapCoeff_jet _ ρ rfl,hy]

def lin (g : WTest p T) (f : Arrow X.base Y s t) : X.M T →ₗ[T] Y.M T where
  toFun v := (X.exists_lin H g f v).choose
  map_add' v w := by
    apply H.jet_inj g t
    rw [map_add (H.jet ..),← (X.exists_lin H g f (v+w)).choose_spec,
      ← (X.exists_lin H g f v).choose_spec,← (X.exists_lin H g f w).choose_spec,
      map_add,map_add]
  map_smul' c v := by
    apply H.jet_inj g t
    rw [RingHom.id_apply,← Shell.scale_jet,
      ← (X.exists_lin H g f v).choose_spec,← (X.exists_lin H g f _).choose_spec,
      TanBasis.jet_smul,X.map_solE H _ _ _ _ (dualScale_thickOver c s),Arrow.scale_thick]

lemma solE_jet (g : WTest p T) (f : Arrow X.base Y s t) (v : X.M T) :
    X.solE H g.dualNumber f.thick (X.coord.eBasis.jet s v) = H.jet g t (X.lin H g f v) :=
  (X.exists_lin H g f v).choose_spec

lemma map_lin (g : WTest p T) (h : WTest p S) (f : Arrow X.base Y s t)
    (φ : T →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (v : X.M T) :
    φ ∘ X.lin H g f v = X.lin H h (f.bc φ hs ht) (φ ∘ v) := by
  apply H.jet_inj h t'
  rw [← H.map_jet g h φ ht,← solE_jet,
    X.map_solE H _ _ _ _ (mapCoeff_thickOver φ hs),
    f.map_thick φ hs ht,TanBasis.mapCoeff_jet _ φ hs,solE_jet]

lemma lin_ep (g : WTest p T) (f : Arrow X.base Y s t) (v : X.M T) :
    X.lin H g.dualNumber f.thick (ep v) = ep (X.lin H g f v) := by
  rw [ep_eq,ep_eq,map_smul,X.map_lin H g g.dualNumber f _ rfl rfl]
  rfl

lemma solE_i_lin (g : WTest p T) (f : Arrow X.base Y s t) (v : Fin X.U.n → T) :
    X.solE H g f (X.U.i _ v) = H.vec g t (X.lin H g f (rightV v)) := by
  obtain ⟨l,hl⟩ := X.solE_i H g f
  obtain ⟨m,hm⟩ := X.solE_i H g.dualNumber f.thick
  let φ := algebraMap T T[ε]
  have hs : φ.comp s = thickOver s := rfl
  have ht : φ.comp t = thickOver t := rfl
  have e := X.map_solE H g g.dualNumber f φ hs ht (X.U.i _ v)
  rw [hl,Shell.map_vec,UVBase.mapPt_i,
    show f.bc φ hs ht = f.thick from rfl,hm] at e
  have em : φ ∘ l v = m (φ ∘ v) := H.vec_inj _ _ e
  have me : m (ep v) = ep (l v) := by rw [ep_eq,ep_eq,map_smul,em]
  have he : X.lin H g f (rightV v) = l v := by
    apply H.jet_recog g t
    have hj : X.coord.eBasis.jet s (rightV v) = X.U.i _ (ep v) := X.coord.jet_snd s v
    rw [← solE_jet,hj,hm,me]
  rw [he,hl]

end Lifting
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
