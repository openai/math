module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop

/-!
# Functoriality of module pullback and pushforward
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y Z : Scheme.{0}} {M M' : X.Mod} {N N' : Y.Mod} {P : Z.Mod}
  {f : X ⟶ Y} {g : Y ⟶ Z} {u : Map f.map𝒪 N M} {v : Map g.map𝒪 P N}

lemma Map.IsBC.schemeComp (hu : u.IsBC) (hv : v.IsBC) :
    (u.schemeComp v).IsBC := by
  intro x
  change OAI.NumberTheory.Transcendence.IsBC (R := Z.𝒪 (g (f x))) ((f ≫ g).map𝒪 x)
    (fun m : P (g (f x)) => u x (v (f x) m))
  rw [Scheme.Hom.map𝒪_comp]
  exact (hu.comp hv) x

lemma Map.isBC_schemeId (M : X.Mod) : (schemeId M).IsBC := by
  intro x
  change OAI.NumberTheory.Transcendence.IsBC (R := X.𝒪 x) ((𝟙 X : X ⟶ X).map𝒪 x)
    (fun m : M x => m)
  rw [Scheme.Hom.map𝒪_id]
  exact (isBC_id M) x

lemma Map.IsPush.schemeComp (hu : u.IsPush) (hv : v.IsPush) :
    (u.schemeComp v).IsPush :=
  isPush_iff_app.mpr fun V => (hu.bijective_app _).comp (hv.bijective_app V)

lemma Map.isPush_schemeId (M : X.Mod) : (schemeId M).IsPush :=
  isPush_iff_app.mpr fun _ => bijective_id

lemma Map.IsBC.precompEquiv (hu : u.IsBC) (e : N'.Equiv N) :
    (u.precomp e.toHom).IsBC :=
  (u.precomp_isBC_iff e.toHom (fun _ => (e _).bijective)).mpr hu

lemma Map.IsPush.postcompEquiv (hu : u.IsPush) (e : M.Equiv M') :
    (u.postcomp e.toHom).IsPush := by
  exact isPush_iff_app.mpr fun V => (e.sec _).bijective.comp (hu.bijective_app V)

/-- Comparison with the standard pullback. -/
def Map.IsBC.pbEquiv (hu : u.IsBC) : (N.pb f).Equiv M :=
  (N.isBC_unit f).liftEquiv hu

lemma Map.IsBC.pbEquiv_unit (hu : u.IsBC) (x : X) (m : N (f x)) :
    hu.pbEquiv x (N.unit f x m) = u x m :=
  (N.isBC_unit f).liftEquiv_apply hu x m

/-- Comparison with the standard pushforward. -/
def Map.IsPush.fwdEquiv (hu : u.IsPush) : N.Equiv (M.fwd f) :=
  Equiv.ofBijective ((M.isPush_counit f).lift u) ((M.isPush_counit f).lift_bijective hu)

lemma Map.IsPush.counit_fwdEquiv (hu : u.IsPush) (x : X) (m : N (f x)) :
    M.counit f x (hu.fwdEquiv (f x) m) = u x m :=
  (M.isPush_counit f).lift_apply u x m

def Equiv.pb (e : N.Equiv N') (f : X ⟶ Y) : (N.pb f).Equiv (N'.pb f) :=
  ((N'.isBC_unit f).precompEquiv e).pbEquiv

lemma Equiv.toHom_pb (e : N.Equiv N') (f : X ⟶ Y) :
    (e.pb f).toHom = e.toHom.pb f := rfl

def Equiv.fwd (e : M.Equiv M') (f : X ⟶ Y) : (M.fwd f).Equiv (M'.fwd f) :=
  ((M.isPush_counit f).postcompEquiv e).fwdEquiv

lemma Equiv.toHom_fwd (e : M.Equiv M') (f : X ⟶ Y) :
    (e.fwd f).toHom = e.toHom.fwd f := rfl

variable (M P f g)

def pbId : (M.pb (𝟙 X)).Equiv M := (Map.isBC_schemeId M).pbEquiv

lemma pbId_unit (x : X) (m : M x) :
    M.pbId x (M.unit (𝟙 X) x m) = m := (Map.isBC_schemeId M).pbEquiv_unit x m

def pbComp : (P.pb (f ≫ g)).Equiv ((P.pb g).pb f) :=
  (((P.pb g).isBC_unit f).schemeComp (P.isBC_unit g)).pbEquiv

lemma pbComp_unit (x : X) (m : P (g (f x))) :
    P.pbComp f g x (P.unit (f ≫ g) x m) =
      (P.pb g).unit f x (P.unit g (f x) m) :=
  (((P.pb g).isBC_unit f).schemeComp (P.isBC_unit g)).pbEquiv_unit x m

def fwdId : M.Equiv (M.fwd (𝟙 X)) := (Map.isPush_schemeId M).fwdEquiv

lemma counit_fwdId (x : X) (m : M x) :
    M.counit (𝟙 X) x (M.fwdId x m) = m := (Map.isPush_schemeId M).counit_fwdEquiv x m

def fwdComp : ((M.fwd f).fwd g).Equiv (M.fwd (f ≫ g)) :=
  ((M.isPush_counit f).schemeComp ((M.fwd f).isPush_counit g)).fwdEquiv

lemma counit_fwdComp (x : X) (m : (M.fwd f).fwd g (g (f x))) :
    M.counit (f ≫ g) x (M.fwdComp f g (g (f x)) m) =
      M.counit f x ((M.fwd f).counit g (f x) m) :=
  ((M.isPush_counit f).schemeComp ((M.fwd f).isPush_counit g)).counit_fwdEquiv x m

variable (N) {f} {f' : X ⟶ Y}

def pbCongr (h : f = f') : (N.pb f).Equiv (N.pb f') := h ▸ Equiv.refl _

lemma pbCongr_unit (h : f = f') (s : N.Raw) (x : X) :
    N.pbCongr h x (N.unit f x (s (f x))) = N.unit f' x (s (f' x)) := by
  subst h; rfl

def fwdCongr (h : f = f') : (M.fwd f).Equiv (M.fwd f') := h ▸ Equiv.refl _

lemma counit_fwdCongr (h : f = f') (s : (M.fwd f).Raw) (x : X) :
    M.counit f' x (M.fwdCongr h (f' x) (s (f' x))) = M.counit f x (s (f x)) := by
  subst h; rfl

end OAI.NumberTheory.Transcendence.ModSh
