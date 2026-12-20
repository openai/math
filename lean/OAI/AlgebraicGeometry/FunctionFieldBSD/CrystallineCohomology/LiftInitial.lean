module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LiftArc
/-!
# Initiality of the lifted crystal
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

lemma respects (g : WTest p T) (f : Arrow X.base Y s t) :
    X.Respects (X.solE H g f) ((H.vec g t).comp (X.lin H g f).toAddMonoidHom) where
  i := X.solE_i_lin H g f
  log _ _ := X.solE_log H g f

def send (g : WTest p T) (f : Arrow X.base Y s t) : X.Group s →+ H.H t :=
  (X.respects H g f).desc

lemma send_fromE (g : WTest p T) (f : Arrow X.base Y s t) (x : X.U.E.atPt s) :
    X.send H g f (X.fromE s x) = X.solE H g f x :=
  (X.respects H g f).desc_fromE x

lemma send_vec (g : WTest p T) (f : Arrow X.base Y s t) (v : X.M T) :
    X.send H g f (X.vec s v) = H.vec g t (X.lin H g f v) :=
  (X.respects H g f).desc_vec v

lemma map_send (g : WTest p T) (h : WTest p S) (f : Arrow X.base Y s t)
    (φ : T →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (y : X.Group s) :
    H.map g h φ ht (X.send H g f y) =
      X.send H h (f.bc φ hs ht) (X.map φ hs y) := by
  obtain ⟨x,v,rfl⟩ := X.decomp y
  rw [map_add,map_add,map_add,map_add,send_fromE,send_vec,X.map_solE H _ _ _ φ hs ht,
    Shell.map_vec,map_lin _ _ _ h _ φ hs ht,map_fromE,map_vec,send_fromE,send_vec]

lemma send_sp (z : (p : T) = 0) (f : Arrow X.base Y s t)
    {a : X.R →+* T} {b : Y.K →+* T}
    (e : s = a) (d : t = b.comp Y.π) (x : X.U.E.atPt a) :
    X.send H (.of_char z) f (X.sp e x) =
      H.sp z d ((X.U.mapOver Y.U (f.eval (.id T) z (a := a) e d)).here x) := by
  subst a
  rw [sp_eq,send_fromE,X.solE_special H z,special_eq _ _ _ _ d]

lemma send_jet (g : WTest p T) (f : Arrow X.base Y s t) (v : X.M T) :
    X.send H g.dualNumber f.thick (X.fromE _ (X.coord.eBasis.jet s v)) =
      H.jet g t (X.lin H g f v) := by rw [send_fromE,X.solE_jet H g]

def response (f : Arrow X.base Y s t) : Response X.shell H f where
  val g i := X.send H g (f.bc i rfl rfl)
  lin g i := X.lin H g (f.bc i rfl rfl)
  nat := by
    intro _ _ _ _ i j g h φ e y
    subst j
    exact X.map_send H g h (f.bc i rfl rfl) φ rfl rfl y
  val_vec g i := X.send_vec H g (f.bc i rfl rfl)
  val_sp i z e d x := X.send_sp H z (f.bc i rfl rfl) e d x
  val_jet g i v := X.send_jet H g (f.bc i rfl rfl) v

def initial : Initial X.base where
  toShell := X.shell
  answer H _ _ _ _ _ := X.response H
  unique H _ _ _ _ g _ := X.unique_response H g

end Lifting
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
