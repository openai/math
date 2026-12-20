module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Model
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Translate

/-!
# Horizontal logarithmic derivative
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open Module DualNumber Scheme.Hom

variable {B : Base} {A : AGp (Sp B.K)} {X : SFT B.X}
variable {R T U : Type} [CommRing R] [CommRing T] [CommRing U]
variable [IsLocalRing R] [IsLocalRing T] [IsLocalRing U]
variable {s : B.X.pt R} {t : B.X.pt T} {t' : B.X.pt U}

abbrev Tan (x : X.pt s) := X.π.Tangent x.val

namespace Model

variable (m : Model A X)

def dRead (u : Horiz s) (x : X.pt s) : AGp.TSpace (m.rd u x) ≃ₗ[R] Tan x :=
  LinearEquiv.ofBijective (m.hom.dPt _ m.over (m.rd_val u x))
    (bijective_dPt_of_isPullback m.pb _)

def logIso (u : Horiz s) (x : X.pt s) : Tan x ≃ₗ[R] A.Lie u.center :=
  ((AGp.translate (m.rd u x)).trans (m.dRead u x)).symm

/-- Differentiate an integral tangent and read as a Lie vector
after mapping coefficients horizontally. -/
def hlog (x : X.pt s) (φ : R →+* T) (h : s.map φ = t) (u : Horiz t) :
    Tan x →ₛₗ[φ] A.Lie u.center :=
  (m.logIso u (mv φ h x)).toLinearMap.comp (X.π.tangentMap φ rfl)

lemma hlog_dual (x : X.pt s) (φ : R →+* T) (h : s.map φ = t) (u : Horiz t)
    (v : Tan x) :
    ∃ a : A.pt (AGp.thick u.center), m.hom.pt a.val = v.dualPt.map (mapCoeff φ) ∧
      m.hlog x φ h u v = A.dlog _ a := by
  let w := X.π.tangentMap φ (mv_val φ h x).symm v
  let l := m.dRead u (mv φ h x)
  refine ⟨AGp.dualTan (l.symm w),?_,rfl⟩
  calc
    _ = (l (l.symm w)).dualPt := (dPt_dualPt _ _ m.over (m.rd_val ..) _).symm
    _ = _ := by rw [l.apply_symm_apply]; exact tangentMap_dualPt ..

omit [IsLocalRing R] in
lemma val_injective (c : (Sp B.K).pt R) :
    Function.Injective (fun a : A.pt c => m.hom.pt a.val) := by
  have : Mono m.hom := m.pb.mono_fst_of_mono
  exact fun _ _ h => AGp.pt.ext (m.hom.pt_injective h)

lemma hlog_eq (x : X.pt s) (φ : R →+* T) (h : s.map φ = t) (u : Horiz t)
    (v : Tan x) (a : A.pt (AGp.thick u.center))
    (ha : m.hom.pt a.val = v.dualPt.map (mapCoeff φ)) :
    m.hlog x φ h u v = A.dlog _ a := by
  obtain ⟨b,hb,e⟩ := m.hlog_dual x φ h u v
  rwa [m.val_injective _ (ha.trans hb.symm)]

lemma lieMap_hlog (x : X.pt s) (φ : R →+* T) (h : s.map φ = t) (u : Horiz t)
    (v : Tan x) (ψ : T →+* U) (k : t.map ψ = t') (u' : Horiz t') :
    A.lieMap _ (u.center_map ψ k u') (m.hlog x φ h u v) =
      m.hlog x (ψ.comp φ) (by rw [← Scheme.pt.map_map,h,k]) u' v := by
  obtain ⟨a,ha,e⟩ := m.hlog_dual x φ h u v
  rw [e, ← AGp.dlog_map]
  symm
  apply hlog_eq
  rw [AGp.val_map, Scheme.pt.pt_map, ha, Scheme.pt.map_map]
  rfl

lemma hlog_map (x : X.pt s) (y : X.pt t) (φ : R →+* T) (h : s.map φ = t)
    (e : mv φ h x = y)
    (ψ : T →+* U) (k : t.map ψ = t') (u : Horiz t') (v : Tan x) :
    m.hlog y ψ k u (X.π.tangentMap φ (by rw [← e]; rfl) v) =
      m.hlog x (ψ.comp φ) (by rw [← Scheme.pt.map_map,h,k]) u v := by
  obtain ⟨a,ha,d⟩ := m.hlog_dual x (ψ.comp φ) (by rw [← Scheme.pt.map_map,h,k]) u v
  rw [d]
  apply hlog_eq
  rw [ha, tangentMap_dualPt, Scheme.pt.map_map]
  rfl

open SFT

lemma hlog_translate {S : SFT B.X} (f : AH S A)
    {x y : X.pt s} (φ : R →+* T) (h : s.map φ = t) (u : Horiz t) (v : Tan x) (w : Tan y)
    (ud : Horiz (AGp.thick t)) (z : (S.prod X).pt (AGp.thick t))
    (p : S.pt t)
    (hp : ((fst _ _).pt z).val = p.val.map (algebraMap T T[ε]))
    (hv : ((snd _ _).pt z).val = v.dualPt.map (mapCoeff φ))
    (hw : ((m.translate f).app ud z).val = w.dualPt.map (mapCoeff φ)) :
    m.hlog x φ h u v = m.hlog y φ h u w := by
  let i := algebraMap T T[ε]
  have e : ud.center.map (.id _) = AGp.thick u.center :=
    ud.center.map_id.trans (u.center_map i rfl ud).symm
  let j := A.map _ e
  have val (pd) : m.hom.pt (j (m.rd ud pd)).val = pd.val := by
    dsimp only [j]
    rw [AGp.val_map, Scheme.pt.map_id, rd_val]
  have a : j (f.app ud ((fst _ _).pt z)) = A.liftDual _ (f.app u p) := by
    rw [show (fst _ _).pt z = mv i rfl p from Subtype.ext hp, f.natural i rfl u]
    exact AGp.pt.ext (Scheme.pt.map_id _)
  rw [m.hlog_eq _ _ _ _ _ _ ((val _).trans hv), m.hlog_eq _ _ _ _ _ _ ((val _).trans hw),
      rd_translate, map_add, a, map_add, AGp.dlog_liftDual, add_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Model
