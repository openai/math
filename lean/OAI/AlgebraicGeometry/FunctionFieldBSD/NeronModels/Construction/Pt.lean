module
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-! Relative points helpers for the Néron model construction. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Scheme.{0}} {X Y : SFT B}
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {s : B.pt R} {s' : B.pt R'} {s'' : B.pt R''}

open SFT

/-- Functoriality to a specified fiber. -/
def mv (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) : X.pt s' :=
  (x.map φ).cast h

@[simp]
lemma mv_val (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) :
    (mv φ h x).val = x.val.map φ := rfl

@[simp]
lemma mv_id (x : X.pt s) : mv _ s.map_id x = x := x.map_id

lemma mv_mv (φ : R →+* R') (h : s.map φ = s') (ψ : R' →+* R'')
    (h' : s'.map ψ = s'') (x : X.pt s) :
    mv ψ h' (mv φ h x) = mv (ψ.comp φ) (by rw [← Scheme.pt.map_map,h,h']) x :=
  Subtype.ext (x.val.map_map ..)

@[simp]
lemma pt_mv (f : X ⟶ Y) (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) :
    f.pt (mv φ h x) = mv φ h (f.pt x) := by subst s'; exact f.pt_map x φ

lemma mv_pair (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) (y : Y.pt s) :
    mv φ h (pairPt x y) = pairPt (mv φ h x) (mv φ h y) := by
  apply prod_pt_ext <;> simp

variable [IsLocalRing R] [IsLocalRing R']

def loc (x : X.pt s) : X.X := x.val.support

@[simp]
lemma base_loc (x : X.pt s) : X.π (loc x) = s.support := by
  rw [loc, ← Scheme.pt.support_pt, x.property]

@[simp]
lemma loc_pt (f : X ⟶ Y) (x : X.pt s) : loc (f.pt x) = f.hom (loc x) :=
  Scheme.pt.support_pt ..

lemma loc_le_mv (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) :
    loc x ≤ loc (mv φ h x) := x.val.specializes_support_map φ

@[simp]
lemma loc_mv (φ : R →+* R') [IsLocalHom φ] (h : s.map φ = s') (x : X.pt s) :
    loc (mv φ h x) = loc x := x.val.support_map φ

def osBase (x : X.X) : B.pt (X.X.Os x) := X.π.pt (X.X.ptOs x)

/-- Tautological point. -/
def osPt (x : X.X) : X.pt (osBase x) := ⟨X.X.ptOs x, rfl⟩

@[simp]
lemma loc_osPt (x : X.X) : loc (osPt x) = x := Scheme.pt.support_ptOs ..

@[simp]
lemma support_osBase (x : X.X) : (osBase x).support = X.π x := by
  rw [← base_loc (osPt x), loc_osPt]

omit [IsLocalRing R] in
lemma mv_osPt_of (x : X.pt s) (z : X.X) (φ : X.X.Os z →+* R)
    (h : (X.X.ptOs z).map φ = x.val) :
    ∃ e : (osBase z).map φ = s, mv φ e (osPt z) = x :=
  ⟨by rw [osBase, ← Scheme.pt.pt_map,h,x.property], Subtype.ext h⟩

lemma mv_osPt (x : X.pt s) {z : X.X} (h : loc x = z) :
    ∃ e : (osBase z).map (x.val.evalOs' z h) = s,
      mv _ e (osPt z) = x :=
  mv_osPt_of x z _ (x.val.ptOs_map_evalOs' z h)

lemma mv_osPt_le {x y : X.X} (h : x ≤ y) :
    ∃ (φ : X.X.Os x →+* X.X.Os y) (e : (osBase x).map φ = osBase y),
      mv φ e (osPt x) = osPt y := by
  -- as in Geo.Log.Pole
  refine ⟨(X.X.presheaf.stalkSpecializes (show y ⤳ x from h)).hom,
    mv_osPt_of _ _ _ (Scheme.pt.ext ?_)⟩
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk h

lemma over_apply (f : X ⟶ Y) (x : X.X) : Y.π (f.hom x) = X.π x := by
  rw [← Scheme.Hom.comp_apply, f.over]

lemma mv_osPt_hom (f : X ⟶ Y) (x : X.X) :
    ∃ e : (osBase _).map (f.hom.mapOs x) = osBase x,
      mv _ e (osPt (f.hom x)) = f.pt (osPt x) :=
  mv_osPt_of _ _ _ (Scheme.pt_ptOs f.hom x).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
