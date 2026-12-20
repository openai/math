module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Evaluating a module on a test ring

`M.pt x` is the module of sections of the pullback along a point
`x : X.pt R` with values in any ring `R`.

* `M.ptMap φ h`: change test ring.
* `M.secPt x hx`: evaluate a section on an open containing x.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

namespace AlgebraicGeometry


def Sp.sec : R ≃+* (Sp R).𝒪.Sec ⊤ := Sp.global.trans ((Sp R).secEquiv ⊤)

lemma Sp.sec_apply (a : R) (p : Sp R) (hp) :
    Sp.sec a p hp = Sp.raw a p := (Sp.raw_eq_germ a p).symm

lemma Sp.app_sec (φ : R →+* R') (a : R) :
    ((Sp.map φ).map𝒪.app ⊤ (Sp.sec a) : (Sp R').𝒪.Sec ⊤) = Sp.sec (φ a) := by
  ext p hp
  change (Sp.map φ).map𝒪 p (sec a (Sp.map φ p) ⟨trivial⟩) =
    sec (φ a) p ⟨trivial⟩
  rw [sec_apply, sec_apply]
  change (Sp.map φ).spCoord a p = _
  rw [Scheme.Hom.spCoord_apply, Sp.map_pt, Sp.toRingHom_pt]
  rfl

namespace Scheme.pt

/-- Image lies in the open. -/
abbrev Lands (x : X.pt R) (U : X.Opens) := ⊤ ≤ x.hom ⁻¹ᵁ U

variable {x : X.pt R} {x' : X.pt R'} {U V : X.Opens}

lemma Lands.mem (h : x.Lands U) (p : Sp R) : x.hom p ∈ U := h trivial

lemma Lands.map (h : x.Lands U) (φ : R →+* R') : (x.map φ).Lands U :=
  fun p _ => h.mem (Sp.map φ p)

lemma Lands.mono (h : x.Lands U) (e : U ≤ V) : x.Lands V :=
  fun p _ => e (h.mem p)

def evalSec (x : X.pt R) (h : x.Lands U) : X.𝒪.Sec U →+* R :=
  Sp.sec.symm.toRingHom.comp (x.hom.map𝒪.appLE h)

lemma sec_evalSec (h : x.Lands U) (a : X.𝒪.Sec U) :
    Sp.sec (x.evalSec h a) = x.hom.map𝒪.appLE h a :=
  Sp.sec.apply_symm_apply _

lemma map_evalSec (φ : R →+* R') (h : x.Lands U) (a : X.𝒪.Sec U) :
    (x.map φ).evalSec (h.map φ) a = φ (x.evalSec h a) := by
  apply Sp.sec.injective
  rw [← Sp.app_sec φ, sec_evalSec, sec_evalSec]
  change (Sp.map φ ≫ x.hom).map𝒪.appLE (h.map φ) a = _
  rw [Hom.map𝒪_comp]
  rfl

end Scheme.pt
end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable (M : X.Mod) (x : X.pt R)

/-- Sections at a test point. -/
def pt : Type := (M.pb x.hom).Sec ⊤

instance : AddCommGroup (M.pt x) := inferInstanceAs (AddCommGroup ((M.pb x.hom).Sec ⊤))
instance : Module R (M.pt x) := Module.compHom ((M.pb x.hom).Sec ⊤) Sp.sec.toRingHom

variable {M x} {x' : X.pt R'} {x'' : X.pt R''} {U V : X.Opens}

def pt.sec (m : M.pt x) : (M.pb x.hom).Sec ⊤ := m


def pt.germ (m : M.pt x) (p : Sp R) : M.pb x.hom p :=
  m.sec p ⟨trivial⟩

@[ext] lemma pt.ext {m n : M.pt x} (h : ∀ p, m.germ p = n.germ p) : m = n := by
  change m.sec = n.sec
  ext p
  exact h p

@[simp] lemma pt.germ_zero (p : Sp R) : (0 : M.pt x).germ p = 0 := rfl
@[simp] lemma pt.germ_add (m n : M.pt x) (p : Sp R) :
    (m + n).germ p = m.germ p + n.germ p := rfl
lemma pt.germ_smul (a : R) (m : M.pt x) (p : Sp R) :
    (a • m).germ p = Sp.raw a p • m.germ p := by
  rw [← Sp.sec_apply _ _ ⟨trivial⟩]
  rfl


def secPt (M : X.Mod) (x : X.pt R) (h : x.Lands U) :
    M.Sec U →ₛₗ[x.evalSec h] M.pt x where
  toFun := (M.unit x.hom).appLE h
  map_add' := map_add _
  map_smul' a m := by
    change (M.unit x.hom).appLE h (a • m) =
      Sp.sec (x.evalSec h a) • (M.unit x.hom).appLE h m
    rw [Scheme.pt.sec_evalSec, LinearMap.map_smulₛₗ]

lemma germ_secPt (h : x.Lands U) (m : M.Sec U) (p : Sp R) :
    (M.secPt x h m).germ p = M.unit x.hom p (m (x.hom p) ⟨h.mem p⟩) := rfl

-- `dite` barrier to avoid slow kernel checks comparing transports
-- along distinct proofs of equality.
open scoped Classical in
def ptArrow (M : X.Mod) (φ : R →+* R') (_h : x.map φ = x') :
    Map (Sp.map φ).map𝒪 (M.pb x.hom) (M.pb x'.hom) :=
  if h : x.map φ = x' then h ▸ ((M.pb x.hom).unit (Sp.map φ)).postcomp
    (M.pbComp (Sp.map φ) x.hom).symm.toHom
  else ((M.pb x.hom).unit (Sp.map φ)).postcomp 0

lemma isBC_ptArrow (M : X.Mod) (φ : R →+* R') (h : x.map φ = x') :
    (M.ptArrow φ h).IsBC := by
  subst x'
  rw [ptArrow, dite_eq_left rfl]
  exact ((M.pb x.hom).isBC_unit (Sp.map φ)).postcomp
    (M.pbComp (Sp.map φ) x.hom).symm.toHom (fun p => ((M.pbComp _ _).symm p).bijective)

lemma ptArrow_unit (φ : R →+* R') (p : Sp R') (m : M (x.hom (Sp.map φ p))) :
    M.ptArrow φ (x := x) rfl p (M.unit x.hom (Sp.map φ p) m) =
      M.unit (x.map φ).hom p m := by
  rw [ptArrow, dite_eq_left rfl]
  exact (LinearEquiv.symm_apply_eq ((M.pbComp (Sp.map φ) x.hom) p)).mpr
    (M.pbComp_unit (Sp.map φ) x.hom p m).symm

lemma ptArrow_rawMap (φ : R →+* R') (h : x.map φ = x') (m : M.Raw) :
    (M.ptArrow φ h).rawMap ((M.unit x.hom).rawMap m) =
      (M.unit x'.hom).rawMap m := by
  subst x'
  funext p
  exact ptArrow_unit φ p _

def ptMap (M : X.Mod) (φ : R →+* R') (h : x.map φ = x') :
    M.pt x →ₛₗ[φ] M.pt x' where
  toFun := (M.ptArrow φ h).appLE (U := ⊤) (V := ⊤) (fun _ _ => trivial)
  map_add' := map_add _
  map_smul' a m := by
    change (M.ptArrow φ h).appLE (U := ⊤) (V := ⊤) (fun _ _ => trivial) (Sp.sec a • m.sec) =
      Sp.sec (φ a) • (M.ptArrow φ h).appLE (U := ⊤) (V := ⊤) (fun _ _ => trivial) m.sec
    rw [LinearMap.map_smulₛₗ]
    congr 1
    exact Sp.app_sec ..

lemma germ_ptMap (φ : R →+* R') (h : x.map φ = x') (m : M.pt x) (p : Sp R') :
    (M.ptMap φ h m).germ p = M.ptArrow φ h p (m.germ (Sp.map φ p)) := rfl

lemma germ_ptMap_raw (φ : R →+* R') (h : x.map φ = x') (m : M.pt x) :
    (M.ptMap φ h m).germ = (M.ptArrow φ h).rawMap m.germ := rfl

private lemma ext_pb {Z : Scheme.{0}} {f g : Y ⟶ Z} {z : Z ⟶ X} {N : Y.Mod}
    (a : Map f.map𝒪 (M.pb z) N) (b : Map g.map𝒪 (M.pb z) N)
    (e : f = g)
    (h : ∀ m, a.rawMap ((M.unit z).rawMap m) = b.rawMap ((M.unit z).rawMap m))
    (m) : a.rawMap m = b.rawMap m := by
  subst g
  rw [(M.isBC_unit z).ext_raw h]

private lemma ext_germ {m n : M.pt x} (h : m.germ = n.germ) : m = n :=
  pt.ext (congrFun h)

lemma ptMap_id (m : M.pt x) : M.ptMap (.id R) x.map_id m = m := by
  apply ext_germ
  rw [germ_ptMap_raw]
  have e := ext_pb (M.ptArrow (.id R) x.map_id) (.schemeId _) Sp.map_id
    (fun _ => by rw [ptArrow_rawMap, Map.schemeId_rawMap_apply]) m.germ
  rwa [Map.schemeId_rawMap_apply] at e

lemma ptMap_ptMap (φ : R →+* R') (h : x.map φ = x') (ψ : R' →+* R'')
    (k : x'.map ψ = x'') (m : M.pt x) :
    M.ptMap ψ k (M.ptMap φ h m) =
      M.ptMap (ψ.comp φ) (by rw [← x.map_map, h, k]) m := by
  apply ext_germ
  rewrite [germ_ptMap_raw, germ_ptMap_raw, germ_ptMap_raw, ← Map.schemeComp_rawMap_apply]
  refine ext_pb _ _ (Sp.map_comp ψ φ).symm ?_ m.germ
  intro
  rw [Map.schemeComp_rawMap_apply, ptArrow_rawMap, ptArrow_rawMap, ptArrow_rawMap]
lemma ptMap_congr {φ ψ : R →+* R'} (e : φ = ψ) {h : x.map φ = x'} {h' : x.map ψ = x'}
    (m : M.pt x) : M.ptMap φ h m = M.ptMap ψ h' m := by subst ψ; rfl

lemma ptMap_secPt (φ : R →+* R') (h : x.map φ = x')
    (hx : x.Lands U) (m : M.Sec U) :
    M.ptMap φ h (M.secPt x hx m) = M.secPt x' (h ▸ hx.map φ) m := by
  subst x'
  apply pt.ext
  intro p
  rw [germ_ptMap, germ_secPt, germ_secPt, ptArrow_unit]
  rfl

lemma secPt_res (hx : x.Lands V) (i : V ⟶ U) (m : M.Sec U) :
    M.secPt x hx (M.res i m) = M.secPt x (hx.mono (leOfHom i)) m := by
  apply pt.ext; intro; rfl

end OAI.NumberTheory.Transcendence.ModSh
