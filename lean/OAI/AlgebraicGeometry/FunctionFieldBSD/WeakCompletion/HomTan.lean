module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomOver
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan

/-!
# Tangent maps on fibres
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {k l m R S T : Type} [CommRing k] [CommRing l] [CommRing m]
    [CommRing R] [CommRing S] [CommRing T]
    {A : AGp (Sp k)} {B : AGp (Sp l)} {C : AGp (Sp m)}
    {s : k →+* R} {t : l →+* R} {u : m →+* R}
    {s' : k →+* S} {t' : l →+* S}
    {s'' : k →+* T}

section
variable {Z : Scheme.{0}} {a b : Z.pt R}

-- Keep opaque. With usual Eq.rec, reducing action risks expensive defeq
-- test between a and b.
lemma exists_reindex (G : AGp Z) (h : a = b) :
    ∃ e : G.pt a ≃+ G.pt b, ∀ x, (e x).val = x.val := by
  subst b; exact ⟨AddEquiv.refl _,fun _ => rfl⟩

/-- Change index without changing underlying value. -/
def ptReindex (G : AGp Z) (h : a = b) : G.pt a ≃+ G.pt b :=
  (G.exists_reindex h).choose

@[simp] lemma val_ptReindex (G : AGp Z) (h : a = b) (x : G.pt a) :
    (G.ptReindex h x).val = x.val := (G.exists_reindex h).choose_spec x

@[simp] lemma ptReindex_rfl (G : AGp Z) (x : G.pt a) : G.ptReindex rfl x = x :=
  pt.ext (val_ptReindex ..)

lemma ptReindex_hom {G H : AGp Z} (f : G ⟶ H) (h : a = b) (x : G.pt a) :
    H.ptReindex h (f.pt a x) = f.pt b (G.ptReindex h x) := by subst b; simp

lemma map_ptReindex (G : AGp Z) {c d : Z.pt S}
    (e : a = b) (e' : c = d) (φ : R →+* S) (h : a.map φ = c) (x : G.pt a) :
    G.map φ (by rw [← e,h,e']) (G.ptReindex e x) =
      G.ptReindex e' (G.map φ h x) := by subst b d; simp
end

abbrev thickOver (s : k →+* R) := (algebraMap R R[ε]).comp s

lemma red_thickOver (s : k →+* R) : (red R).comp (thickOver s) = s := rfl

lemma dualScale_thickOver (a : R) (s : k →+* R) :
    (dualScale a).comp (thickOver s) = thickOver s := by
  ext; all_goals simp [thickOver]

lemma mapCoeff_thickOver (φ : R →+* S) (h : φ.comp s = s') :
    (mapCoeff φ).comp (thickOver s) = thickOver s' := by
  subst s'; ext; all_goals simp [thickOver]

lemma thickSp (s : k →+* R) :
    thick (Sp.pt s) = Sp.pt (thickOver s) := Sp.pt_map ..

def thickEquiv (A : AGp (Sp k)) (s : k →+* R) :
    A.pt (thick (Sp.pt s)) ≃+ A.atPt (thickOver s) :=
  A.ptReindex (thickSp s)

abbrev TanAt (A : AGp (Sp k)) (s : k →+* R) := A.Tan (Sp.pt s)

lemma map_red_thickEquiv (x : A.pt (thick (Sp.pt s))) :
    A.mapPt _ (red_thickOver s) (A.thickEquiv s x) =
      A.redDual (Sp.pt s) x :=
  (A.map_ptReindex (thickSp s) rfl _ (thick_red _) x).trans (A.ptReindex_rfl _)

namespace Tan

def ofOver (x : A.atPt (thickOver s)) (h : A.mapPt _ (red_thickOver s) x = 0) :
    A.TanAt s := Tan.mk ((A.thickEquiv s).symm x) (by rw [← map_red_thickEquiv, AddEquiv.apply_symm_apply, h])

def overHom (A : AGp (Sp k)) (s : k →+* R) : A.TanAt s →+ A.atPt (thickOver s) :=
  (A.thickEquiv s).toAddMonoidHom.comp (ptHom ..)

def over (x : A.TanAt s) : A.atPt (thickOver s) := overHom A s x

@[simp] lemma overHom_apply (x : A.TanAt s) : overHom A s x = x.over := rfl

@[simp] lemma red_over (x : A.TanAt s) : A.mapPt _ (red_thickOver s) x.over = 0 :=
  (map_red_thickEquiv x.pt).trans x.red_pt

@[simp] lemma over_ofOver (x : A.atPt (thickOver s)) (h) : (ofOver x h).over = x :=
  (A.thickEquiv s).apply_symm_apply _

lemma ext_over {x y : A.TanAt s} (h : x.over = y.over) : x = y :=
  Tan.ext ((A.thickEquiv s).injective h)

lemma val_over (x : A.TanAt s) : x.over.val = x.pt.val :=
  A.val_ptReindex (thickSp s) x.pt

@[simp] lemma over_zero : (0 : A.TanAt s).over = 0 := map_zero (overHom A s)
@[simp] lemma over_add (x y : A.TanAt s) : (x+y).over = x.over + y.over :=
  map_add (overHom A s) _ _
@[simp] lemma over_neg (x : A.TanAt s) : (-x).over = -x.over :=
  map_neg (overHom A s) _
@[simp] lemma over_sub (x y : A.TanAt s) : (x-y).over = x.over - y.over :=
  map_sub (overHom A s) _ _

lemma over_smul (a : R) (x : A.TanAt s) :
    (a • x).over = A.mapPt _ (dualScale_thickOver a s) x.over :=
  (A.map_ptReindex (thickSp s) (thickSp s) _ (thick_dualScale _ a) x.pt).symm

end Tan

def tanMapPt (A : AGp (Sp k)) (φ : R →+* S) (h : φ.comp s = s') :
    A.TanAt s →ₛₗ[φ] A.TanAt s' := A.tanMap φ (by rw [Sp.pt_map,h])

@[simp] lemma over_tanMapPt (φ : R →+* S) (h : φ.comp s = s') (x : A.TanAt s) :
    (A.tanMapPt φ h x).over = A.mapPt _ (mapCoeff_thickOver φ h) x.over :=
  (A.map_ptReindex (thickSp s) (thickSp s') _
    (thick_map φ (by rw [Sp.pt_map,h])) x.pt).symm

@[simp] lemma tanMapPt_id (x : A.TanAt s) :
    A.tanMapPt (.id R) (RingHom.id_comp s) x = x := tanMap_id _

lemma tanMapPt_tanMapPt (φ : R →+* S) (h : φ.comp s = s')
    (ψ : S →+* T) (h' : ψ.comp s' = s'') (x : A.TanAt s) :
    A.tanMapPt ψ h' (A.tanMapPt φ h x) =
      A.tanMapPt (ψ.comp φ) (by rw [RingHom.comp_assoc,h,h']) x :=
  tanMap_tanMap ..

lemma tanMapPt_congr {φ ψ : R →+* S} (e : φ = ψ)
    {h : φ.comp s = s'} {h' : ψ.comp s = s'} (x : A.TanAt s) :
    A.tanMapPt φ h x = A.tanMapPt ψ h' x := by subst ψ; rfl

lemma Hom.over_tan {A B : AGp (Sp k)} (f : A ⟶ B) (x : A.TanAt s) :
    (f.tanPt _ x).over = f.pt _ x.over :=
  ptReindex_hom f (thickSp s) x.pt

def tanLogAt (A : AGp (Sp k)) (s : k →+* R) :
    A.atPt (thickOver s) →+ A.TanAt s :=
  (A.tanLog _).comp (A.thickEquiv s).symm.toAddMonoidHom

lemma thickEquiv_liftDual (x : A.atPt s) :
    A.thickEquiv s (A.liftDual _ x) = A.mapPt (algebraMap R R[ε]) rfl x :=
  (A.map_ptReindex (a := Sp.pt s) rfl (thickSp s) (algebraMap R R[ε]) rfl x).symm.trans
    (congrArg _ (A.ptReindex_rfl _))

lemma tanLogAt_thickEquiv (x : A.pt (thick (Sp.pt s))) :
    A.tanLogAt s (A.thickEquiv s x) = A.tanLog _ x :=
  congrArg (A.tanLog _) ((A.thickEquiv s).symm_apply_apply x)

lemma Tan.over_eq (x : A.TanAt s) : x.over = A.thickEquiv s x.pt := rfl

lemma over_tanLogAt (x : A.atPt (thickOver s)) :
    (A.tanLogAt s x).over =
      x - A.mapPt (algebraMap R R[ε]) rfl (A.mapPt _ (red_thickOver s) x) := by
  obtain ⟨x,rfl⟩ := (A.thickEquiv s).surjective x
  rw [tanLogAt_thickEquiv, map_red_thickEquiv, Tan.over_eq, pt_tanLog, map_sub,
    thickEquiv_liftDual]

@[simp] lemma tanLogAt_over (x : A.TanAt s) : A.tanLogAt s x.over = x :=
  Tan.ext_over (by rw [over_tanLogAt,Tan.red_over,map_zero,sub_zero])

lemma tanLogAt_mapCoeff (φ : R →+* S) (h : φ.comp s = s') (x : A.atPt (thickOver s)) :
    A.tanLogAt s' (A.mapPt _ (mapCoeff_thickOver φ h) x) =
      A.tanMapPt φ h (A.tanLogAt s x) := by
  apply Tan.ext_over
  simp only [over_tanMapPt, over_tanLogAt, map_sub, mapPt_mapPt]
  congr 1
  apply DFunLike.congr_fun; apply mapPt_congr
  exact (mapCoeff_thickOver φ (s := red R) (s' := (red S).comp (mapCoeff φ)) rfl).symm

lemma tanLogAt_dualScale (a : R) (x : A.atPt (thickOver s)) :
    A.tanLogAt s (A.mapPt _ (dualScale_thickOver a s) x) =
      a • A.tanLogAt s x := by
  apply Tan.ext_over
  simp only [Tan.over_smul, over_tanLogAt, map_sub, mapPt_mapPt]
  congr 1
  apply DFunLike.congr_fun; apply mapPt_congr
  exact dualScale_thickOver a (red R) |>.symm

namespace HomOver

variable (f : HomOver A s B t)

lemma red_pt (x : A.atPt (thickOver s)) :
    B.mapPt _ (red_thickOver t) (f.pt (algebraMap R R[ε]) x) =
      f.pt' (.id R) (RingHom.id_comp s) (RingHom.id_comp t) (A.mapPt _ (red_thickOver s) x) :=
  (f.naturality ..).symm

def tanPt : A.TanAt s →ₗ[R] B.TanAt t where
  toFun x := Tan.ofOver (f.pt (algebraMap R R[ε]) x.over)
    (by rw [red_pt,Tan.red_over,map_zero])
  map_add' x y := Tan.ext_over (by simp)
  map_smul' a x := Tan.ext_over (by
    simp only [RingHom.id_apply, Tan.over_smul, Tan.over_ofOver]
    exact f.naturality' (dualScale a) (dualScale_thickOver a (.id R)) x.over)

@[simp] lemma over_tan (x : A.TanAt s) :
    (f.tanPt x).over = f.pt (algebraMap R R[ε]) x.over :=
  Tan.over_ofOver _ (by rw [red_pt,Tan.red_over,map_zero])

@[simp] lemma id_tan : (id A s).tanPt = LinearMap.id :=
  LinearMap.ext fun _ => Tan.ext_over (by simp)

@[simp] lemma comp_tan (g : HomOver B t C u) :
    (g.comp f).tanPt = g.tanPt.comp f.tanPt :=
  LinearMap.ext fun _ => Tan.ext_over (by simp)

@[simp] lemma add_tan (g : HomOver A s B t) : (f+g).tanPt = f.tanPt + g.tanPt :=
  LinearMap.ext fun _ => Tan.ext_over (by simp)

lemma tanLog_pt (x : A.atPt (thickOver s)) :
    B.tanLogAt t (f.pt (algebraMap R R[ε]) x) = f.tanPt (A.tanLogAt s x) := by
  apply Tan.ext_over
  rw [over_tan,over_tanLogAt,over_tanLogAt,map_sub,red_pt]
  congr 1
  exact (f.naturality (.id R) _ _).symm

lemma tan_tanMapPt (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t')
    (x : A.TanAt s) :
    (f.bc φ hs ht).tanPt (A.tanMapPt φ hs x) = B.tanMapPt φ ht (f.tanPt x) := by
  subst s' t'; apply Tan.ext_over
  simp only [over_tan,over_tanMapPt]
  exact f.naturality' (i := algebraMap R R[ε]) (j := thickOver φ) (mapCoeff φ)
    (mapCoeff_thickOver φ (RingHom.comp_id φ)) x.over

def tanHom : HomOver A s B t →+ (A.TanAt s →ₗ[R] B.TanAt t) :=
  .mk' tanPt add_tan

@[simp] lemma zero_tan : (0 : HomOver A s B t).tanPt = 0 :=
  map_zero tanHom

@[simp] lemma nsmul_tan (n : ℕ) : (n • f).tanPt = n • f.tanPt :=
  map_nsmul tanHom _ _

end HomOver

@[simp] lemma Hom.atOver_tan {A B : AGp (Sp k)} (f : A ⟶ B) :
    (f.atOver s).tanPt = f.tanPt (Sp.pt s) :=
  LinearMap.ext fun _ => Tan.ext_over (by rw [HomOver.over_tan,Hom.over_tan]; rfl)

end OAI.NumberTheory.Transcendence.AGp
