module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LinearBasics
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanOver
/-!
# Crystal shells

Weak axioms on an ambient group H of the crystalline lift torsor:
it contains a full vector subgroup, special fibres contain the UVE,
and there is a natural family of tangent points (jets).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]

abbrev Base.Idx (X : Base p) := Fin X.U.n ⊕ Fin X.U.n
abbrev Base.M (X : Base p) (T : Type) := X.Idx → T

structure Shell (X : Base p) where
  H {T : Type} [CommRing T] (s : X.R →+* T) : AddCommGrpCat.{0}
  map {T S : Type} [CommRing T] [CommRing S] {s : X.R →+* T} {t : X.R →+* S}
    (g : WTest p T) (h : WTest p S) (φ : T →+* S) (e : φ.comp s = t) :
    H s →+ H t
  vec {T : Type} [CommRing T] (g : WTest p T) (s : X.R →+* T) :
    X.M T →+ H s
  sp {T : Type} [CommRing T] {s : X.R →+* T} {a : X.K →+* T}
    (z : (p : T) = 0) (e : s = a.comp X.π) :
    X.U.E.atPt a →+ H s
  jet {T : Type} [CommRing T] (g : WTest p T) (s : X.R →+* T) :
    X.M T →+ H (thickOver s)

  map_id {T : Type} [CommRing T] {s : X.R →+* T}
    (g : WTest p T) (x : H s) :
    map g g (.id T) (RingHom.id_comp s) x = x
  map_map {T S D : Type} [CommRing T] [CommRing S] [CommRing D]
    {s : X.R →+* T} {t : X.R →+* S} {u : X.R →+* D}
    (g : WTest p T) (h : WTest p S) (k : WTest p D)
    (φ : T →+* S) (e : φ.comp s = t) (ψ : S →+* D) (d : ψ.comp t = u)
    (x : H s) :
    map h k ψ d (map g h φ e x) =
      map g k (ψ.comp φ) (by rw [RingHom.comp_assoc,e,d]) x
  map_vec {T S : Type} [CommRing T] [CommRing S] {s : X.R →+* T} {t : X.R →+* S}
    (g : WTest p T) (h : WTest p S) (φ : T →+* S) (e : φ.comp s = t) (v : X.M T) :
    map g h φ e (vec g s v) = vec h t (φ ∘ v)
  vec_inj {T : Type} [CommRing T] (g : WTest p T) (s : X.R →+* T) :
    Injective (vec g s)
  red_surj {T S : Type} [CommRing T] [CommRing S] {s : X.R →+* T} {t : X.R →+* S}
    (g : WTest p T) {ρ : T →+* S} (r : Reduction p ρ) (e : ρ.comp s = t) :
    Surjective (map g r.test ρ e)
  red_ker {T S : Type} [CommRing T] [CommRing S] {s : X.R →+* T} {t : X.R →+* S}
    (g : WTest p T) {ρ : T →+* S} (r : Reduction p ρ) (e : ρ.comp s = t)
    (x : H s) (hx : map g r.test ρ e x = 0) :
    ∃ v, x = vec g s v

  map_sp {T S : Type} [CommRing T] [CommRing S] {s : X.R →+* T} {t : X.R →+* S}
    {a : X.K →+* T} {b : X.K →+* S}
    (z : (p : T) = 0) (e : s = a.comp X.π) (d : t = b.comp X.π)
    (φ : T →+* S) (w : φ.comp s = t) (w' : φ.comp a = b) (x : X.U.E.atPt a) :
    map (.of_char z) (.of_char (zero_map z φ)) φ w (sp z e x) =
      sp (zero_map z φ) d (X.U.E.mapPt φ w' x)
  sp_i {T : Type} [CommRing T] {s : X.R →+* T} {a : X.K →+* T}
    (z : (p : T) = 0) (e : s = a.comp X.π) (v : Fin X.U.n → T) :
    sp z e (X.U.i _ v) = vec (.of_char z) s (rightV v)
  sp_exact {T : Type} [CommRing T] {s : X.R →+* T} {a : X.K →+* T}
    (z : (p : T) = 0) (e : s = a.comp X.π) (x : X.U.E.atPt a) (v : X.M T)
    (h : sp z e x = vec (.of_char z) s v) :
    X.U.p.pt _ x = 0

  map_jet {T S : Type} [CommRing T] [CommRing S] {s : X.R →+* T} {t : X.R →+* S}
    (g : WTest p T) (h : WTest p S) (φ : T →+* S) (e : φ.comp s = t) (v : X.M T) :
    map g.dualNumber h.dualNumber _ (mapCoeff_thickOver φ e) (jet g s v) =
      jet h t (φ ∘ v)
  red_jet {T : Type} [CommRing T] (g : WTest p T) (s : X.R →+* T) (v : X.M T) :
    map g.dualNumber g _ (red_thickOver s) (jet g s v) = 0
  scale_jet {T : Type} [CommRing T] (g : WTest p T) (s : X.R →+* T) (c : T) (v : X.M T) :
    map g.dualNumber g.dualNumber _ (dualScale_thickOver c s) (jet g s v) =
      jet g s (c • v)
  jet_p {T : Type} [CommRing T] (g : WTest p T) (s : X.R →+* T) (v : X.M T) :
    jet g s (p • v) = vec g.dualNumber _ (ep (p • v))
  jet_sp {T : Type} [CommRing T] {s : X.R →+* T} {a : X.K →+* T}
    (z : (p : T) = 0) (e : s = a.comp X.π) (v : X.M T) :
    jet (.of_char z) s v =
      sp (zero_dual z) (X.thick e) (X.coord.eBasis.jet a v)

namespace Shell

variable {X : Base p} (H : Shell X) {s : X.R →+* T} {a : X.K →+* T}
  {t : X.R →+* S} {ρ : T →+* S}

lemma map_congr {g : WTest p T} {h : WTest p S} {φ ψ : T →+* S}
    {e : φ.comp s = t} {d : ψ.comp s = t} (w : φ = ψ) (x : H.H s) :
    H.map g h φ e x = H.map g h ψ d x := by subst ψ; rfl

lemma sp_vec (z : (p : T) = 0) (e : s = a.comp X.π) {x : X.U.E.atPt a} {v : X.M T}
    (h : H.sp z e x = H.vec (.of_char z) s v) :
    ∃ w, x = X.U.i _ w ∧ v = rightV w := by
  obtain ⟨w,rfl⟩ := (X.U.exact _ x).mp (H.sp_exact z e x v h)
  rw [sp_i] at h
  exact ⟨w,rfl,H.vec_inj _ _ h.symm⟩

lemma sp_inj (z : (p : T) = 0) (e : s = a.comp X.π) : Injective (H.sp z e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [← map_zero (H.vec (.of_char z) s)] at hx
  obtain ⟨w,rfl,h⟩ := H.sp_vec z e hx
  rw [show w = 0 from rightV_inj (by rw [map_zero,h]),map_zero]

lemma red_vec (g : WTest p T) (r : Reduction p ρ) (e : ρ.comp s = t)
    {x : H.H s} {w : X.M S} (h : H.map g r.test ρ e x = H.vec r.test t w) :
    ∃ v, x = H.vec g s v := by
  obtain ⟨v,rfl⟩ := r.vSurj w
  obtain ⟨u,hu⟩ := H.red_ker g r e (x - H.vec g s v) (by rw [map_sub,h,map_vec,sub_self])
  exact ⟨u + v,by rw [map_add,← hu,sub_add_cancel]⟩

/-- If a jet equals an infinitesimal vector, its coordinates coincide. -/
lemma jet_recog (g : WTest p T) (s : X.R →+* T) {v w : X.M T}
    (h : H.jet g s v = H.vec g.dualNumber _ (ep w)) : v = w := by
  rcases g.regular with z | reg
  · obtain ⟨a,e⟩ := X.lifts s z
    rw [H.jet_sp z e] at h
    obtain ⟨u,hu,he⟩ := H.sp_vec _ _ h
    let b := w ∘ Sum.inr
    have hb : ep b = u := funext fun i => congrFun he (.inr i)
    have hw : w = rightV b := ep_inj (by rw [ep_rightV,hb,he])
    rw [hw]
    apply X.coord.eBasis.jet_injective a
    rw [hu,← hb,TanBasis.jet_vec]
    rw [show rightV b = Sum.elim (0 : Fin X.U.n → T) b from rfl,X.coord.coord_symm_snd,UVBase.over_tanI]
    rfl
  · apply reg_vec reg
    apply ep_inj
    apply H.vec_inj g.dualNumber (thickOver s)
    rw [← H.jet_p g,map_nsmul,h,map_nsmul,map_nsmul]

lemma jet_inj (g : WTest p T) (s : X.R →+* T) : Injective (H.jet g s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply H.jet_recog g s
  rw [hx,map_zero,map_zero]

lemma ker_vec_p (g : WTest p T) (r : Reduction p ρ) (e : ρ.comp s = t)
    {x : H.H s} (h : H.map g r.test ρ e x = 0) :
    ∃ v, x = H.vec g s (p • v) := by
  obtain ⟨v,rfl⟩ := H.red_ker g r e x h
  rw [map_vec,← map_zero (H.vec r.test t)] at h
  obtain ⟨w,rfl⟩ := r.vDiv (H.vec_inj _ _ h)
  exact ⟨w,rfl⟩

lemma ker_ep_p (g : WTest p T) (r : Reduction p ρ) (e : ρ.comp s = t)
    (x : H.H (thickOver s)) (hx : H.map g.dualNumber g _ (red_thickOver s) x = 0)
    (h : H.map g.dualNumber r.test.dualNumber _ (mapCoeff_thickOver ρ e) x = 0) :
    ∃ v, x = H.vec g.dualNumber _ (ep (p • v)) := by
  obtain ⟨u,rfl⟩ := H.red_ker _ r.dual _ x h
  rw [map_vec,← map_zero (H.vec g s)] at hx
  obtain ⟨w,rfl⟩ := exists_ep (H.vec_inj _ _ hx)
  rw [map_vec,map_ep,← map_zero (H.vec r.test.dualNumber (thickOver t)),← map_zero ep] at h
  obtain ⟨v,rfl⟩ := r.vDiv (ep_inj (H.vec_inj _ _ h))
  exact ⟨v,rfl⟩

lemma exists_jet (g : WTest p T) (r : Reduction p ρ) (e : ρ.comp s = t)
    {b : X.K →+* S} (d : t = b.comp X.π)
    (x : H.H (thickOver s)) (hx : H.map g.dualNumber g _ (red_thickOver s) x = 0)
    {y : X.U.E.atPt (thickOver b)}
    (h : H.map g.dualNumber r.test.dualNumber _ (mapCoeff_thickOver ρ e) x =
      H.sp (zero_dual r.kill) (X.thick d) y) :
    ∃ v, x = H.jet g s v := by
  have hy : X.U.E.mapPt _ (red_thickOver b) y = 0 := by
    apply H.sp_inj r.kill d
    rw [← H.map_sp (zero_dual r.kill) (X.thick d) d _ (red_thickOver t),
      ← h,map_map,map_zero]
    refine Eq.trans ?_ ((congrArg (H.map g r.test ρ e) hx).trans (map_zero _))
    rw [map_map]
    apply map_congr
    rfl
  obtain ⟨w,rfl⟩ := X.coord.eBasis.exists_jet y hy
  obtain ⟨v,rfl⟩ := r.vSurj w
  obtain ⟨u,hu⟩ := H.ker_ep_p g r e (x - H.jet g s v)
    (by rw [map_sub,hx,red_jet,sub_self])
    (by rw [map_sub,h,H.map_jet g r.test _ e,H.jet_sp r.kill d,sub_self])
  rw [← H.jet_p g] at hu
  exact ⟨p • u + v,by rw [map_add,← hu,sub_add_cancel]⟩

end Shell
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
