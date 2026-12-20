module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LiftQuot
/-!
# Shell in the lifted case
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]

def vmap {I : Type} (φ : T →+* S) : (I → T) →+ (I → S) :=
  .mk' (fun v => φ ∘ v) (fun _ _ => funext fun _ => map_add φ _ _)

namespace Lifting

variable (X : Lifting p) {s : X.R →+* T} {t : X.R →+* S}

lemma map_respects (φ : T →+* S) (e : φ.comp s = t) :
    X.Respects ((X.fromE t).comp (X.U.E.mapPt φ e)) ((X.vec t).comp (vmap φ)) where
  i u := by
    change X.fromE t (X.U.E.mapPt φ e _) = X.vec t (φ ∘ rightV u)
    rw [UVBase.mapPt_i,fromE_i,map_rightV]
    rfl
  log _ _ h l := X.fromE_log (h.map φ e (map_natCast ..)) (l.map φ e)

def map (φ : T →+* S) (e : φ.comp s = t) : X.Group s →+ X.Group t :=
  (X.map_respects φ e).desc

lemma map_fromE (φ : T →+* S) (e : φ.comp s = t) (y : X.U.E.atPt s) :
    X.map φ e (X.fromE s y) = X.fromE t (X.U.E.mapPt φ e y) :=
  (X.map_respects φ e).desc_fromE y

lemma map_vec (φ : T →+* S) (e : φ.comp s = t) (v : X.M T) :
    X.map φ e (X.vec s v) = X.vec t (φ ∘ v) :=
  (X.map_respects φ e).desc_vec v

lemma map_id (x : X.Group s) : X.map (.id T) (RingHom.id_comp s) x = x := by
  obtain ⟨y,v,rfl⟩ := X.decomp x
  rw [map_add,map_fromE,map_vec,mapPt_id]
  rfl

lemma map_map (φ : T →+* S) (e : φ.comp s = t)
    {u : X.R →+* D} (ψ : S →+* D) (d : ψ.comp t = u)
    (x : X.Group s) :
    X.map ψ d (X.map φ e x) =
      X.map (ψ.comp φ) (by rw [RingHom.comp_assoc,e,d]) x := by
  obtain ⟨y,v,rfl⟩ := X.decomp x
  simp only [map_add,map_fromE,map_vec,mapPt_mapPt]
  rfl

variable {ρ : T →+* S}

lemma red_surj (g : WTest p T) (r : Reduction p ρ) (e : ρ.comp s = t) :
    Surjective (X.map ρ e) := by
  intro x
  obtain ⟨y,v,rfl⟩ := X.decomp x
  obtain ⟨z,rfl⟩ := g.wc.smooth_lift_uve ρ r.surjective
    (fun _ h => Ideal.le_radical (Ideal.mem_span_singleton.mpr (r.eq_zero.mp h))) X.U e y
  obtain ⟨w,rfl⟩ := r.vSurj v
  exact ⟨X.fromE s z + X.vec s w,by rw [map_add,map_fromE,map_vec]⟩

lemma red_ker (g : WTest p T) (r : Reduction p ρ) (e : ρ.comp s = t)
    (x : X.Group s) (hx : X.map ρ e x = 0) : ∃ v, x = X.vec s v := by
  obtain ⟨y,v,rfl⟩ := X.decomp x
  rw [map_add,map_fromE,map_vec,add_eq_zero_iff_eq_neg,← map_neg] at hx
  obtain ⟨u,hu⟩ := (X.U.exact ..).mp (X.fromE_special r.kill hx)
  obtain ⟨w,rfl⟩ := r.vSurj u
  have h : Faint (p : T) (y - X.U.i _ w) :=
    faint_of_quot ρ e r.surjective (fun _ => r.eq_zero.mp)
      (by rw [map_sub,UVBase.mapPt_i,← hu]; exact sub_self _)
  obtain ⟨l,hl⟩ := X.exists_log g h
  have eq := X.fromE_log h hl
  rw [map_sub,fromE_i,sub_eq_iff_eq_add] at eq
  exact ⟨l + rightV w + v, by rw [map_add,map_add,eq]⟩

def sp {a : X.R →+* T} (e : s = a) : X.U.E.atPt a →+ X.Group s := by
  subst a; exact X.fromE s

lemma sp_eq (s : X.R →+* T) : X.sp (rfl : s = s) = X.fromE s := rfl

def shell : Shell X.base where
  H := X.Group
  map _ _ := X.map
  vec _ := X.vec
  sp _ e := X.sp e
  jet _ s := (X.fromE (thickOver s)).comp (X.coord.eBasis.jet s)
  map_id _ := X.map_id
  map_map _ _ _ φ e := X.map_map φ e
  map_vec _ _ := X.map_vec
  vec_inj := X.vec_inj
  red_surj g _ := X.red_surj g
  red_ker g _ := X.red_ker g
  map_sp := by
    intro T S _ _ s t a b z e d φ w w' x
    change s = a at e; change t = b at d
    subst a b
    exact X.map_fromE φ w x
  sp_i := by
    intro T _ s a z e v
    change s = a at e; subst a
    exact X.fromE_i s v
  sp_exact := by
    intro T _ s a z e x v h
    change s = a at e; subst a
    exact X.fromE_special z h
  map_jet g h φ e v := by
    rw [AddMonoidHom.comp_apply,map_fromE,TanBasis.mapCoeff_jet _ φ e]; rfl
  red_jet g s v := by
    rw [AddMonoidHom.comp_apply,map_fromE,TanBasis.red_jet,map_zero]
  scale_jet g s c v := by
    rw [AddMonoidHom.comp_apply,map_fromE,← TanBasis.jet_smul]; rfl
  jet_p := by
    intro T _ g s v
    have h (i) : (p : T) ∣ (p • v) i := by rw [Pi.smul_apply,nsmul_eq_mul]; exact dvd_mul_right ..
    exact X.fromE_log ((X.coord.eBasis.faint_jet_iff ..).mpr h)
      (X.coord.eBasis.hasLog_jet p s (p • v) h)
  jet_sp := by
    intro T _ s a z e v
    change s = a at e; subst a
    rfl

end Lifting
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
