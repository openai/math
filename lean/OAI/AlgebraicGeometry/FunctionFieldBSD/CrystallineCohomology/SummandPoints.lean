module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Summand
/-!
# Group of fixed points of the projector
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

def fixed (s : X.R →+* T) : AddSubgroup (C.H.H (s.comp C.σ)) where
  carrier := {x | ∀ g, C.proj.val g s x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add,hx,hy]
  neg_mem' hx g := by rw [map_neg,hx]

def Group (s : X.R →+* T) : AddCommGrpCat.{0} := AddCommGrpCat.of (C.fixed s)

def inc (s : X.R →+* T) : C.Group s →+ C.H.H (s.comp C.σ) := (C.fixed s).subtype

lemma ext {x y : C.Group s} (h : C.inc s x = C.inc s y) : x = y := Subtype.ext h

def ret (g : WTest p T) (s : X.R →+* T) : C.H.H (s.comp C.σ) →+ C.Group s :=
  (C.proj.val g s).codRestrict (C.fixed s) (fun x _ => C.proj_proj g s x)

lemma inc_ret (g : WTest p T) (s : X.R →+* T) (x : C.H.H (s.comp C.σ)) :
    C.inc s (C.ret g s x) = C.proj.val g s x := rfl

lemma ret_inc (g : WTest p T) (s : X.R →+* T) (x : C.Group s) :
    C.ret g s (C.inc s x) = x :=
  C.ext (x.2 g)

def map (g : WTest p T) (h : WTest p S) (φ : T →+* S) (e : φ.comp s = t) :
    C.Group s →+ C.Group t :=
  ((C.H.map g h φ (over C.σ e)).comp (C.inc s)).codRestrict (C.fixed t) (by
    intro x _
    change C.proj.val h t (C.H.map _ _ _ _ _) = C.H.map _ _ _ _ _
    rw [← C.proj.nat g h φ e]
    exact congrArg _ (x.2 g))

lemma inc_map (g : WTest p T) (h : WTest p S) (φ : T →+* S) (e : φ.comp s = t)
    (x : C.Group s) :
    C.inc t (C.map g h φ e x) = C.H.map g h φ (over C.σ e) (C.inc s x) := rfl

lemma map_ret (g : WTest p T) (h : WTest p S) (φ : T →+* S) (e : φ.comp s = t)
    (x : C.H.H (s.comp C.σ)) :
    C.map g h φ e (C.ret g s x) = C.ret h t (C.H.map g h φ (over C.σ e) x) := by
  apply C.ext
  rw [inc_map,inc_ret,inc_ret,C.proj.nat _ _ _ e]

def vec (g : WTest p T) (s : X.R →+* T) : X.M T →+ C.Group s :=
  (C.ret g s).comp ((C.H.vec g _).comp (C.mI s).toAddMonoidHom)

lemma inc_vec (g : WTest p T) (s : X.R →+* T) (v : X.M T) :
    C.inc s (C.vec g s v) = C.H.vec g _ (C.mI s v) := by
  change C.proj.val g s (C.H.vec g _ (C.mI s v)) = _
  rw [Response.val_vec,proj_mI]

lemma ret_vec (g : WTest p T) (s : X.R →+* T) (v : Y.M T) :
    C.ret g s (C.H.vec g _ v) = C.vec g s (C.mR s v) := by
  apply C.ext; rw [inc_ret,Response.val_vec,inc_vec,C.mI_mR g]

def jet (g : WTest p T) (s : X.R →+* T) : X.M T →+ C.Group (thickOver s) :=
  (C.ret g.dualNumber _).comp ((C.H.jet g (s.comp C.σ)).comp (C.mI s).toAddMonoidHom)

lemma inc_jet (g : WTest p T) (s : X.R →+* T) (v : X.M T) :
    C.inc _ (C.jet g s v) = C.H.jet g (s.comp C.σ) (C.mI s v) :=
  (C.proj.val_jet g s _).trans (congrArg _ (C.proj_mI g s v))

lemma ret_jet (g : WTest p T) (s : X.R →+* T) (v : Y.M T) :
    C.ret g.dualNumber (thickOver s) (C.H.jet g (s.comp C.σ) v) = C.jet g s (C.mR s v) := by
  apply C.ext; rw [inc_ret,inc_jet,C.mI_mR g]
  exact C.proj.val_jet g s v

lemma eval_ri (z : (p : T) = 0) (e : s = a.comp X.π) (d : s.comp C.σ = b.comp Y.π) :
    (C.r.eval s z d e).comp (C.i.eval s z e d) = .id _ _ := by
  rw [← Arrow.eval_comp,C.ri,Arrow.eval_id]

lemma proj_sp (z : (p : T) = 0) (e : s = a.comp X.π) (d : s.comp C.σ = b.comp Y.π)
    (y : Y.U.E.atPt b) :
    C.proj.val (.of_char z) s (C.H.sp z d y) =
      C.H.sp z d ((X.U.mapOver Y.U (C.i.eval s z e d)).here
        ((Y.U.mapOver X.U (C.r.eval s z d e)).here y)) := by
  rw [C.proj.val_sp s z d d, Arrow.eval_comp _ _ s z d e d,UVE.mapOver_comp _ X.U]
  rfl

def sp (z : (p : T) = 0) (e : s = a.comp X.π) :
    X.U.E.atPt a →+ C.Group s :=
  let d := Y.factors (s.comp C.σ) z
  (C.ret (.of_char z) s).comp
    ((C.H.sp z d).comp (X.U.mapOver Y.U (C.i.eval s z e d)).here)

lemma inc_sp (z : (p : T) = 0) (e : s = a.comp X.π) (d : s.comp C.σ = b.comp Y.π)
    (x : X.U.E.atPt a) :
    C.inc s (C.sp z e x) =
      C.H.sp z d ((X.U.mapOver Y.U (C.i.eval s z e d)).here x) := by
  obtain rfl := Y.uniq (d.symm.trans (Y.factors (s.comp C.σ) z))
  simp only [sp,AddMonoidHom.comp_apply,inc_ret]
  rw [C.proj_sp z e d,
    ← AddMonoidHom.comp_apply (Y.U.mapOver _ _).here,← HomOver.comp_here,
    ← UVE.mapOver_comp,C.eval_ri,UVE.mapOver_id]
  rfl

lemma ret_sp (z : (p : T) = 0) (e : s = a.comp X.π) (d : s.comp C.σ = b.comp Y.π)
    (y : Y.U.E.atPt b) :
    C.ret (.of_char z) s (C.H.sp z d y) =
      C.sp z e ((Y.U.mapOver X.U (C.r.eval s z d e)).here y) := by
  apply C.ext; rw [inc_ret,C.proj_sp z e d,C.inc_sp z e d]

end Summand
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
