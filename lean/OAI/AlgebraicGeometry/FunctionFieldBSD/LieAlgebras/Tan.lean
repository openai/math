module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual

/-!
# Lie via dual numbers over arbitrary test rings

The type `G.Tan s` is the tangent module at zero for `G : AGp S`,
`s : S.pt R`. This generalizes the local-ring API of
`OAI.NumberTheory.Transcendence.MixedTate.AV.Dual`. We use the latter to compare `G.Tan`
and `G.Lie` on local rings, and to establish linearity.
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {G H K : AGp S} {L : AGp T}
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
  {s : S.pt R} {s' : S.pt R'} {s'' : S.pt R''}
  {t : T.pt R} {t' : T.pt R'}

/-- Group tangent module: dual-number points lifting zero. -/
def Tan (G : AGp S) (s : S.pt R) : Type := (G.redDual s).ker

namespace Tan

def mk (pt : G.pt (thick s)) (h : G.redDual s pt = 0) : G.Tan s := ⟨pt, h⟩

instance : AddCommGroup (G.Tan s) := inferInstanceAs (AddCommGroup (G.redDual s).ker)

def pt (x : G.Tan s) : G.pt (thick s) := x.1

@[simp] lemma red_pt (x : G.Tan s) : G.redDual s x.pt = 0 := x.2

@[simp] lemma pt_mk (x : G.pt (thick s)) (h) : (mk x h).pt = x := rfl
@[simp] lemma mk_pt (x : G.Tan s) : mk x.pt x.red_pt = x := rfl

@[ext] lemma ext {x y : G.Tan s} (h : x.pt = y.pt) : x = y := Subtype.ext h

@[simp] lemma pt_zero : (0 : G.Tan s).pt = 0 := rfl
@[simp] lemma pt_add (x y : G.Tan s) : (x + y).pt = x.pt + y.pt := rfl
@[simp] lemma pt_neg (x : G.Tan s) : (-x).pt = -x.pt := rfl
@[simp] lemma pt_sub (x y : G.Tan s) : (x - y).pt = x.pt - y.pt := rfl

def ptHom (G : AGp S) (s : S.pt R) : G.Tan s →+ G.pt (thick s) :=
  .mk' _ pt_add

@[simp] lemma ptHom_apply (x : G.Tan s) : ptHom G s x = x.pt := rfl

def mapAux (G : AGp S) (φ : R →+* R') (h : s.map φ = s') :
    G.Tan s →+ G.Tan s' := .mk'
  (fun x => mk (G.map (mapCoeff φ) (thick_map φ h) x.pt)
    (by
      suffices G.redDual s' (G.map _ (thick_map φ h) x.pt) =
          G.map φ h (G.redDual s x.pt) by rw [this, red_pt, map_zero]
      simp only [redDual, map_map]
      rfl))
  (fun _ _ => ext (map_add _ _ _))

lemma ext_local_aux {x y : G.Tan s}
    (h : ∀ {A : Type} [CommRing A] [IsLocalRing A] (φ : R →+* A),
      mapAux G φ rfl x = mapAux G φ rfl y) : x = y := by
  apply ext
  apply AGp.pt.ext
  apply Scheme.pt.ext_local
  intro A _ _ ψ
  let φ := ψ.comp (algebraMap R _)
  have hε : ψ ε * ψ ε = 0 := by rw [← map_mul]; simp
  let f := (DualNumber.lift ⟨(Algebra.ofId A A, ψ ε), hε, fun _ => Commute.all ..⟩).toRingHom
  have hf : f.comp (mapCoeff φ) = ψ := by
    apply RingHom.ext
    intro z
    change φ z.fst + φ z.snd * ψ ε = ψ z
    simp only [φ, RingHom.comp_apply, ← ψ.map_mul, ← ψ.map_add]
    apply congrArg
    ext <;> simp
  have hv := congrArg (fun t => (Tan.pt t).val) (h φ)
  change x.pt.val.map (mapCoeff φ) = y.pt.val.map (mapCoeff φ) at hv
  rw [← hf, ← Scheme.pt.map_map, ← Scheme.pt.map_map, hv]

instance : SMul R (G.Tan s) :=
  ⟨fun a x => mk (G.map _ (thick_dualScale s a) x.pt) (by
    unfold redDual
    rw [map_map]
    exact red_pt x)⟩

lemma pt_smul (a : R) (x : G.Tan s) :
    (a • x).pt = G.map _ (thick_dualScale s a) x.pt := rfl

lemma mapAux_apply (φ : R →+* R') (h : s.map φ = s') (x : G.Tan s) :
    (mapAux G φ h x).pt = G.map _ (thick_map φ h) x.pt := rfl

lemma mapAux_smul (φ : R →+* R') (h : s.map φ = s') (a : R) (x : G.Tan s) :
    mapAux G φ h (a • x) = φ a • mapAux G φ h x := by
  apply ext
  simp only [mapAux_apply, pt_smul, map_map]
  apply DFunLike.congr_fun
  apply map_congr
  apply RingHom.ext
  intro z
  ext <;> simp

def toLie [IsLocalRing R] : G.Tan s ≃+ G.Lie s where
  toFun x := G.dlog s x.pt
  invFun v := mk v.dualPt (redDual_dualPt _)
  left_inv x := by apply ext; simp
  right_inv x := by simp
  map_add' _ _ := map_add _ _ _

lemma toLie_smul [IsLocalRing R] (a : R) (x : G.Tan s) :
    toLie (a • x) = a • toLie x :=
  dlog_dualScale _ _

instance : Module R (G.Tan s) where
  smul_add a v w := ext (map_add (G.map _ (thick_dualScale s a)) v.pt w.pt)
  smul_zero a := ext (map_zero (G.map _ (thick_dualScale s a)))
  add_smul _ _ _ := ext_local_aux fun _ => toLie.injective (by
    simp only [mapAux_smul, map_add, toLie_smul, add_smul])
  zero_smul _ := ext_local_aux fun _ => toLie.injective (by
    simp only [mapAux_smul, map_zero, toLie_smul, zero_smul])
  one_smul _ := ext_local_aux fun _ => toLie.injective (by
    simp only [mapAux_smul, map_one, toLie_smul, one_smul])
  mul_smul _ _ _ := ext_local_aux fun _ => toLie.injective (by
    simp only [mapAux_smul, map_mul, toLie_smul, mul_smul])

end Tan

def lieTan (G : AGp S) [IsLocalRing R] (s : S.pt R) : G.Lie s ≃ₗ[R] G.Tan s :=
  LinearEquiv.symm
    { __ := Tan.toLie
      map_smul' := Tan.toLie_smul }

@[simp] lemma pt_lieTan [IsLocalRing R] (x : G.Lie s) :
    (G.lieTan s x).pt = x.dualPt := rfl

@[simp] lemma dualPt_symm_lieTan [IsLocalRing R] (x : G.Tan s) :
    ((G.lieTan s).symm x).dualPt = x.pt := by
  rw [← pt_lieTan, LinearEquiv.apply_symm_apply]

/-- Extend scalars. -/
def tanMap (G : AGp S) (φ : R →+* R') (h : s.map φ = s') : G.Tan s →ₛₗ[φ] G.Tan s' where
  __ := Tan.mapAux G φ h
  map_smul' := Tan.mapAux_smul φ h

@[simp] lemma pt_tanMap (φ : R →+* R') (h : s.map φ = s') (x : G.Tan s) :
    (G.tanMap φ h x).pt = G.map _ (thick_map φ h) x.pt := rfl

@[simp] lemma tanMap_id (x : G.Tan s) :
    G.tanMap (.id R) s.map_id x = x := by
  apply Tan.ext
  rw [pt_tanMap]
  exact (DFunLike.congr_fun
    (map_congr (ψ := RingHom.id _) (h' := (thick s).map_id) (by ext <;> simp)) _).trans
    (map_id _)

lemma tanMap_tanMap (φ : R →+* R') (h : s.map φ = s')
    (φ' : R' →+* R'') (h' : s'.map φ' = s'') (x : G.Tan s) :
    G.tanMap φ' h' (G.tanMap φ h x) =
      G.tanMap (φ'.comp φ) (by rw [← s.map_map, h, h']) x := by
  apply Tan.ext
  simp only [pt_tanMap, map_map]
  rfl

lemma tanMap_congr {φ ψ : R →+* R'} (e : φ = ψ) {h : s.map φ = s'} {h' : s.map ψ = s'}
    (x : G.Tan s) : G.tanMap φ h x = G.tanMap ψ h' x := by subst ψ; rfl

lemma Tan.ext_local {x y : G.Tan s}
    (h : ∀ {A : Type} [CommRing A] [IsLocalRing A] (φ : R →+* A),
      G.tanMap φ rfl x = G.tanMap φ rfl y) : x = y :=
  Tan.ext_local_aux h

lemma tanMap_lieTan [IsLocalRing R] [IsLocalRing R']
    (φ : R →+* R') (h : s.map φ = s') (x : G.Lie s) :
    G.tanMap φ h (G.lieTan s x) = G.lieTan s' (G.lieMap φ h x) := by
  apply Tan.ext
  rw [pt_tanMap, pt_lieTan, pt_lieTan, dualPt_lieMap]

/-- Projection of dual-number points to tangent. -/
def tanLog (G : AGp S) (s : S.pt R) : G.pt (thick s) →+ G.Tan s :=
  let f := AddMonoidHom.id _ - (G.liftDual s).comp (G.redDual s)
  AddMonoidHom.codRestrict f (G.redDual s).ker (fun _ => by simp [f])

@[simp] lemma pt_tanLog (x : G.pt (thick s)) :
    (G.tanLog s x).pt = x - G.liftDual s (G.redDual s x) := rfl

@[simp] lemma tanLog_pt (x : G.Tan s) :
    G.tanLog s x.pt = x := Tan.ext (by simp)

@[simp] lemma tanLog_liftDual (x : G.pt s) :
    G.tanLog s (G.liftDual s x) = 0 := Tan.ext (by simp)

lemma tanLog_mapCoeff (φ : R →+* R') (h : s.map φ = s') (x : G.pt (thick s)) :
    G.tanLog s' (G.map _ (thick_map φ h) x) =
      G.tanMap φ h (G.tanLog s x) := by
  apply Tan.ext
  rw [pt_tanLog, pt_tanMap, pt_tanLog, map_sub]
  simp only [liftDual, redDual, map_map]
  congr 1
  apply DFunLike.congr_fun
  apply map_congr
  apply RingHom.ext
  intro
  ext <;> simp
  rfl

lemma tanLog_dualScale (a : R) (x : G.pt (thick s)) :
    G.tanLog s (G.map _ (thick_dualScale s a) x) =
      a • G.tanLog s x := by
  apply Tan.ext
  rw [pt_tanLog, Tan.pt_smul, pt_tanLog, map_sub]
  simp only [liftDual, redDual, map_map]
  congr 1
  apply DFunLike.congr_fun
  apply map_congr
  apply RingHom.ext
  intro
  ext <;> simp
  rfl

lemma lieTan_dlog [IsLocalRing R] (x : G.pt (thick s)) :
    G.lieTan s (G.dlog s x) = G.tanLog s x := Tan.ext (by simp)

/-- Differential. -/
def Hom.tanPt (f : G ⟶ H) (s : S.pt R) : G.Tan s →ₗ[R] H.Tan s where
  toFun x := Tan.mk (f.pt _ x.pt) (by rw [← pt_redDual]; simp)
  map_add' _ _ := Tan.ext (map_add (f.pt _) _ _)
  map_smul' _ _ := Tan.ext (f.naturality ..)

@[simp] lemma Hom.pt_tan (f : G ⟶ H) (x : G.Tan s) :
    (f.tanPt s x).pt = f.pt _ x.pt := rfl

@[simp] lemma id_tan : (𝟙 G : G ⟶ G).tanPt s = LinearMap.id :=
  LinearMap.ext (fun _ => Tan.ext rfl)

@[simp] lemma comp_tan (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).tanPt s = (g.tanPt s).comp (f.tanPt s) :=
  LinearMap.ext (fun _ => Tan.ext rfl)

@[simp] lemma Hom.tan_tanMap (f : G ⟶ H) (φ : R →+* R') (h : s.map φ = s') (x : G.Tan s) :
    f.tanPt s' (G.tanMap φ h x) = H.tanMap φ h (f.tanPt s x) :=
  Tan.ext (f.naturality ..)

@[simp] lemma Hom.tanLog_pt (f : G ⟶ H) (x : G.pt (thick s)) :
    H.tanLog s (f.pt _ x) = f.tanPt s (G.tanLog s x) :=
  Tan.ext (by simp)

lemma Hom.tan_lieTan [IsLocalRing R] (f : G ⟶ H) (x : G.Lie s) :
    f.tanPt s (G.lieTan s x) = H.lieTan s (f.d s x) :=
  Tan.ext (by simp)

@[simp] lemma zero_tan : (0 : G ⟶ H).tanPt s = 0 :=
  LinearMap.ext (fun _ => Tan.ext rfl)

@[simp] lemma add_tan (f g : G ⟶ H) :
    (f + g).tanPt s = f.tanPt s + g.tanPt s :=
  LinearMap.ext (fun _ => Tan.ext rfl)

def tanHom (G H : AGp S) (s : S.pt R) : (G ⟶ H) →+ (G.Tan s →ₗ[R] H.Tan s) :=
  .mk' (fun f => f.tanPt s) add_tan

@[simp] lemma nsmul_tan (n : ℕ) (f : G ⟶ H) :
    (n • f).tanPt s = n • f.tanPt s :=
  map_nsmul (tanHom G H s) n f

namespace Cart

variable {u : S ⟶ T} (a : Cart u G L) (e : u.pt s = t)

lemma redDual_pt (x : G.pt (thick s)) :
    L.redDual t (a.pt (thick_pt e) x) = a.pt e (G.redDual s x) :=
  (a.pt_map ..).symm

lemma liftDual_pt (x : G.pt s) :
    L.liftDual t (a.pt e x) = a.pt (thick_pt e) (G.liftDual s x) :=
  (a.pt_map ..).symm

/-- Tangent identification along a Cartesian arrow. -/
def tanPt (a : Cart u G L) (e : u.pt s = t) : G.Tan s ≃ₗ[R] L.Tan t where
  toFun x := Tan.mk (a.pt (thick_pt e) x.pt) (by simp [redDual_pt a e])
  invFun x := Tan.mk ((a.pt (thick_pt e)).symm x.pt) (by
    apply (a.pt e).injective
    rw [← redDual_pt a e, map_zero, AddEquiv.apply_symm_apply, Tan.red_pt])
  left_inv _ := Tan.ext (AddEquiv.symm_apply_apply ..)
  right_inv _ := Tan.ext (AddEquiv.apply_symm_apply ..)
  map_add' x y := Tan.ext (map_add (a.pt (thick_pt e)) x.pt y.pt)
  map_smul' _ _ := Tan.ext (a.pt_map ..)

@[simp] lemma pt_tan (x : G.Tan s) :
    (a.tanPt e x).pt = a.pt (thick_pt e) x.pt := rfl

@[simp] lemma pt_symm_tan (x : L.Tan t) :
    ((a.tanPt e).symm x).pt = (a.pt (thick_pt e)).symm x.pt := rfl

lemma tan_tanMap (e' : u.pt s' = t') (φ : R →+* R') (h : s.map φ = s')
    (h' : t.map φ = t') (x : G.Tan s) :
    a.tanPt e' (G.tanMap φ h x) = L.tanMap φ h' (a.tanPt e x) :=
  Tan.ext (a.pt_map ..)

lemma tanLog_pt (x : G.pt (thick s)) :
    L.tanLog t (a.pt (thick_pt e) x) = a.tanPt e (G.tanLog s x) :=
  Tan.ext (by simp [redDual_pt a e, liftDual_pt a e])

lemma tan_lieTan [IsLocalRing R] (x : G.Lie s) :
    a.tanPt e (G.lieTan s x) = L.lieTan t (a.d e x) :=
  Tan.ext (by simp)

lemma Comm.tanPt {a : Cart u G L} {M : AGp T} {b : Cart u H M} {f : G ⟶ H} {g : L ⟶ M}
    (h : a.Comm b f g) (e : u.pt s = t) (x : G.Tan s) :
    b.tanPt e (f.tanPt s x) = g.tanPt t (a.tanPt e x) :=
  Tan.ext (h.pt ..)

end Cart

end OAI.NumberTheory.Transcendence.AGp
