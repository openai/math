module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Response
/-!
# On residue testers, linear action is the action on UVE tangents
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]
  {X Y Z : Base p} {a : X.K →+* T} {b : Y.K →+* T} {c : Z.K →+* T}

def tanAction (X Y : Base p) {a : X.K →+* T} {b : Y.K →+* T}
    (f : HomOver X.A a Y.A b) :
    X.M T →ₗ[T] Y.M T :=
  (Y.coord.eBasis.coord b).toLinearMap ∘ₗ (X.U.mapOver Y.U f).tanPt ∘ₗ
    (X.coord.eBasis.coord a).symm.toLinearMap

lemma tanAction_eq (f : HomOver X.A a Y.A b) (v : X.M T) :
    tanAction X Y f v =
      Y.coord.eBasis.coord b ((X.U.mapOver Y.U f).tanPt ((X.coord.eBasis.coord a).symm v)) :=
  rfl

lemma tanAction_coord (f : HomOver X.A a Y.A b) (x : X.U.E.TanAt a) :
    tanAction X Y f (X.coord.eBasis.coord a x) =
      Y.coord.eBasis.coord b ((X.U.mapOver Y.U f).tanPt x) := by
  rw [tanAction_eq,LinearEquiv.symm_apply_apply]

lemma tanAction_id (a : X.K →+* T) : tanAction X X (.id X.A a) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [tanAction_eq]

lemma tanAction_comp (g : HomOver Y.A b Z.A c) (f : HomOver X.A a Y.A b) :
    tanAction X Z (g.comp f) = (tanAction Y Z g).comp (tanAction X Y f) := by
  apply LinearMap.ext
  intro x
  simp [tanAction_eq,UVE.mapOver_comp _ Y.U]

lemma map_tanAction (f : HomOver X.A a Y.A b)
    {a' : X.K →+* S} {b' : Y.K →+* S}
    (φ : T →+* S) (ha : φ.comp a = a') (hb : φ.comp b = b') (v : X.M T) :
    φ ∘ tanAction X Y f v = tanAction X Y (f.bc φ ha hb) (φ ∘ v) := by
  rw [tanAction_eq,tanAction_eq,UVE.mapOver_bc,
    ← X.coord.eBasis.tanMapPt_coord_symm φ ha,HomOver.tan_tanMapPt,
    TanBasis.coord_tanMapPt]

lemma jet_tanAction (f : HomOver X.A a Y.A b) (v : X.M T) :
    Y.coord.eBasis.jet b (tanAction X Y f v) =
      (X.U.mapOver Y.U (f.bc (algebraMap T T[ε]) rfl rfl)).here (X.coord.eBasis.jet a v) := by
  rw [TanBasis.jet_vec,tanAction_eq,LinearEquiv.symm_apply_apply,HomOver.over_tan,
    UVE.mapOver_bc]
  rfl

lemma tanAction_fst (f : HomOver X.A a Y.A b) (v : X.M T) :
    tanAction X Y f v ∘ Sum.inl =
      Y.coord.aBasis.coord b (f.tanPt ((X.coord.aBasis.coord a).symm (v ∘ Sum.inl))) := by
  rw [tanAction_eq,Coord.fst_coord,UVE.tan_p_mapOver,Coord.tan_coord_symm]

lemma tanAction_right (f : HomOver X.A a Y.A b) (v : Fin X.U.n → T) :
    tanAction X Y f (rightV v) = rightV (X.U.onVecOver Y.U f (.id T) v) := by
  have e : rightV v = X.coord.eBasis.coord a (X.U.tanI _ v) := (X.coord.coord_tanI a v).symm
  rw [e,tanAction_coord,UVE.tan_mapOver_tanI,Coord.coord_tanI]
  rfl

variable (H : Initial X) (K : Initial Y) {s : X.R →+* T} {t : Y.R →+* T}

lemma Arrow.eval_bc_id (f : Arrow X Y s t) (φ : T →+* S)
    (z : (p : S) = 0) {a' : X.K →+* S} {b' : Y.K →+* S}
    (e : φ.comp s = a'.comp X.π) (d : φ.comp t = b'.comp Y.π) :
    (f.bc φ rfl rfl).eval (.id S) z e d = f.eval φ z e d := rfl

lemma Initial.lin_special (f : Arrow X Y s t) (z : (p : T) = 0)
    (e : s = a.comp X.π) (d : t = b.comp Y.π) :
    H.lin K (.of_char z) f = tanAction X Y (f.eval (.id T) z e d) := by
  apply LinearMap.ext
  intro v
  apply K.jet_inj (.of_char z) t
  rw [← send_jet,H.jet_sp z e,K.jet_sp z d,jet_tanAction,
    send_sp _ _ (zero_dual z) _ (X.thick e) (Y.thick d),Arrow.eval_bc_id,
    f.nat (.id T) z e d _ (zero_dual z) (X.thick e) (Y.thick d) _ (RingHom.comp_id _)]

lemma Initial.lin_mod (g : WTest p T) (f : Arrow X Y s t)
    (φ : T →+* S) (z : (p : S) = 0) {a' : X.K →+* S} {b' : Y.K →+* S}
    (e : φ.comp s = a'.comp X.π) (d : φ.comp t = b'.comp Y.π) (v : X.M T) :
    φ ∘ H.lin K g f v = tanAction X Y (f.eval φ z e d) (φ ∘ v) := by
  rw [map_lin _ _ g (.of_char z) _ φ rfl rfl,lin_special _ _ _ z e d,Arrow.eval_bc_id]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
