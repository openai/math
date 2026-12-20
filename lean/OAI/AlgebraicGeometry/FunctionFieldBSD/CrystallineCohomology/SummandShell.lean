module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.SummandPoints
/-!
# Verification of the shell axioms for a direct summand
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]
  {X Y : Base p}

namespace Summand

open UVBase

variable (C : Summand X Y) {s : X.R →+* T} {t : X.R →+* S}
  {a : X.K →+* T} {b : Y.K →+* T}

lemma map_sp {a' : X.K →+* S} (z : (p : T) = 0) (e : s = a.comp X.π)
    (e' : t = a'.comp X.π)
    (φ : T →+* S) (w : φ.comp s = t) (w' : φ.comp a = a') (x : X.U.E.atPt a) :
    C.map (.of_char z) (.of_char (zero_map z φ)) φ w (C.sp z e x) =
      C.sp (zero_map z φ) e' (X.U.E.mapPt φ w' x) := by
  apply C.ext
  obtain ⟨b,d⟩ := Y.lifts (s.comp C.σ) z
  obtain ⟨b',d'⟩ := Y.lifts (t.comp C.σ) (zero_map z φ)
  rw [inc_map,C.inc_sp z e d,C.inc_sp _ e' d',
    C.H.map_sp z d d' φ _ (Y.square d d' w),
    HomOver.mapPt_here _ φ w',← UVE.mapOver_bc,C.i.nat s z e d t _ e' d' φ w]

lemma sp_exact (z : (p : T) = 0) (e : s = a.comp X.π)
    (x : X.U.E.atPt a) (v : X.M T)
    (h : C.sp z e x = C.vec (.of_char z) s v) :
    X.U.p.pt _ x = 0 := by
  obtain ⟨b,d⟩ := Y.lifts (s.comp C.σ) z
  have eq := congrArg (C.inc s) h
  rw [C.inc_sp z e d,inc_vec] at eq
  have hx := C.H.sp_exact z d _ _ eq
  rw [UVE.p_mapOver_here] at hx
  have := congrArg (C.r.eval s z d e).here hx
  rw [← AddMonoidHom.comp_apply,← HomOver.comp_here,C.eval_ri,map_zero] at this
  exact this

lemma sp_i (z : (p : T) = 0) (e : s = a.comp X.π) (v : Fin X.U.n → T) :
    C.sp z e (X.U.i _ v) = C.vec (.of_char z) s (rightV v) := by
  obtain ⟨b,d⟩ := Y.lifts (s.comp C.σ) z
  apply C.ext
  rw [C.inc_sp z e d,UVE.mapOver_here_i,Shell.sp_i,inc_vec,C.mI_special z e d,
    tanAction_right]

lemma jet_sp (z : (p : T) = 0) (e : s = a.comp X.π) (v : X.M T) :
    C.jet (.of_char z) s v =
      C.sp (zero_dual z) (X.thick e) (X.coord.eBasis.jet a v) := by
  obtain ⟨b,d⟩ := Y.lifts (s.comp C.σ) z
  have td : (thickOver s).comp C.σ = (thickOver b).comp Y.π :=
    (RingHom.comp_assoc ..).trans (Y.thick d)
  apply C.ext
  erw [inc_jet,C.H.jet_sp z d,C.inc_sp _ _ td,C.mI_special z e d,jet_tanAction,
    C.i.nat s z e d (thickOver s) (zero_dual z) (X.thick e) td (algebraMap T T[ε]) rfl]

lemma red_surj (g : WTest p T) {ρ : T →+* S} (r : Reduction p ρ) (e : ρ.comp s = t) :
    Surjective (C.map g r.test ρ e) := by
  intro y
  obtain ⟨x,hx⟩ := C.H.red_surj g r (over C.σ e) (C.inc t y)
  exact ⟨C.ret g s x, by rw [map_ret,hx,ret_inc]⟩

lemma red_ker (g : WTest p T) {ρ : T →+* S} (r : Reduction p ρ) (e : ρ.comp s = t)
    (x : C.Group s) (hx : C.map g r.test ρ e x = 0) :
    ∃ v, x = C.vec g s v := by
  have e' := congrArg (C.inc t) hx
  rw [inc_map,map_zero] at e'
  obtain ⟨v,hv⟩ := C.H.red_ker g r _ _ e'
  exact ⟨C.mR s v,by rw [← ret_vec,← hv,ret_inc]⟩

def shell : Shell X where
  H := C.Group
  map := C.map
  vec := C.vec
  sp := C.sp
  jet := C.jet
  map_id g x := by apply C.ext; rw [inc_map,Shell.map_id]
  map_map g h k φ e ψ d x := by
    apply C.ext
    rw [inc_map,inc_map,inc_map,Shell.map_map]
  map_vec g h φ e v := by
    apply C.ext
    rw [inc_map,inc_vec,inc_vec,Shell.map_vec,C.map_mI φ e]
  vec_inj g s v w h := by
    have e := congrArg (C.inc s) h
    rw [inc_vec,inc_vec] at e
    rw [← C.mR_mI s v,C.H.vec_inj _ _ e,mR_mI]
  red_surj := C.red_surj
  red_ker := C.red_ker
  map_sp := C.map_sp
  sp_i := C.sp_i
  sp_exact := C.sp_exact
  map_jet g h φ e v := by
    apply C.ext
    erw [inc_map,inc_jet,inc_jet,← C.map_mI φ e]
    exact C.H.map_jet g h φ (over C.σ e) _
  red_jet g s v := by
    apply C.ext
    erw [inc_map,inc_jet,map_zero]
    exact C.H.red_jet g (s.comp C.σ) _
  scale_jet g s c v := by
    apply C.ext
    erw [inc_map,inc_jet,inc_jet,map_smul]
    exact C.H.scale_jet g (s.comp C.σ) c _
  jet_p g s v := by
    apply C.ext
    erw [inc_jet,inc_vec,mI_ep,map_nsmul]
    exact C.H.jet_p g (s.comp C.σ) _
  jet_sp := C.jet_sp

end Summand
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
