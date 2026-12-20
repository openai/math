module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSSetup
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Lisse
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSLES
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Monodromy

/-!
# Descent on morphisms of lisse sheaves

Apply Hochschild–Serre in degree zero to the finite local system of stalk homs.
-/

open OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Site.FPath

section

variable {S : Site} {A B : AbSh.{_,0} S}
  (ha : A.Lisse) (hb : B.Lisse)

/-- Stalkwise conjugation. -/

private noncomputable def homTr {x y} (p : S.FPath x y) :
    (A.stalk x →+ B.stalk x) ≃+ (A.stalk y →+ B.stalk y) where
  toFun f := (p.trAdd hb).toAddMonoidHom.comp
    (f.comp (p.trAdd ha).symm.toAddMonoidHom)
  invFun f := (p.trAdd hb).symm.toAddMonoidHom.comp
    (f.comp (p.trAdd ha).toAddMonoidHom)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := by ext; simp

private lemma homTr_apply {x y} (p : S.FPath x y) (f v) :
    homTr ha hb p f v = p.tr hb (f ((p.tr ha).symm v)) := rfl

include ha hb in
private lemma exists_hom (conn : S.Preconnected) (b : S.pt) :
    ∃ u : Sheets (fun x => A.stalk x →+ B.stalk x),
      u.Lisse ∧ u.Additive ∧ u.Map₂ A.sheets B.sheets (fun _ f v => f v) := by
  have := ha.finite b
  have := hb.finite b
  have : Finite (A.stalk b →+ B.stalk b) := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨u,l,tr⟩ := realize_tr conn b (B := fun x => A.stalk x →+ B.stalk x)
    (fun p => (homTr ha hb p).toEquiv) (by
      intro x
      ext f v
      change homTr ha hb _ f v = f v
      simp [homTr_apply]) (by
      intro x y z p q
      ext f v
      change homTr ha hb _ f v = homTr ha hb q (homTr ha hb p f) v
      simp [homTr_apply]) (by
      rw [IsLocallyConstant.iff_exists_open]
      intro p
      obtain ⟨U,o,mem,eq⟩ := (IsLocallyConstant.iff_exists_open _).mp
        ((locallyConstant_tr ha).prodMk (locallyConstant_tr hb)) p
      refine ⟨U,o,mem,fun q h => ?_⟩
      obtain ⟨ea,eb⟩ := Prod.mk.inj (eq q h)
      ext f v
      change homTr ha hb q f v = homTr ha hb p f v
      rw [homTr_apply, homTr_apply, ea, eb])
  refine ⟨u,l,⟨?_,?_,?_⟩, ?_⟩
  · apply global_of_tr conn l
    intro x y p
    rw [tr]
    exact map_zero (homTr ha hb _)
  · apply Monodromy.map₂_of_tr conn l l l
    intro x y p f g
    rw [tr]
    exact map_add (homTr ha hb _) _ _
  · apply map_of_tr conn l l
    intro x y p f
    rw [tr]
    exact map_neg (homTr ha hb _) _
  · apply Monodromy.map₂_of_tr conn l ha hb
    intro x y p f v
    rw [tr]
    change _ = homTr ha hb _ f _
    rw [homTr_apply, Equiv.symm_apply_apply]


include ha hb in
private lemma hom_global (conn : S.Preconnected)
    {u : Sheets (fun x => A.stalk x →+ B.stalk x)} (l : u.Lisse)
    (ev : u.Map₂ A.sheets B.sheets (fun _ f v => f v))
    (f : A.Hom B) :
    u.Global f.app := by
  apply global_of_tr conn l
  intro x y p
  ext v
  obtain ⟨x,rfl⟩ := (p.tr ha).surjective v
  rw [← p.tr_map₂ l ha hb ev, p.tr_map ha hb f.map]

end

open CategoryTheory _root_.AlgebraicGeometry

variable {X Y : Scheme.{0}} {π : Y ⟶ X} {φ : Y ⟶ Y}

/-- For finite coefficients, invariant geometric section descends. -/
private lemma lift_global [HS.{0}] (h : HS.Setup π φ)
    (A : AbSh.{1,0} (EtSite X)) (ha : A.Lisse)
    (s : ∀ y, A.stalk (EtSite.map π y))
    (hs : ((EtSite.map π).pullAb A).sheets.Global s)
    (fix : ∀ y, (h.pull A).Φ.app y (s (EtSite.map φ y)) = s y) :
    ∃ t, A.sheets.Global t ∧ ∀ y, t (EtSite.map π y) = s y := by

  let B := (EtSite.map π).pullAb A
  let bs := B.sheets.mkGlobal s hs
  have e := OAI.AlgebraicGeometry.FunctionFieldBSD.HS.qiso (h.valid_pull A) fun x => by
    have := ha.finite x
    exact isAddTorsion_of_finite
  obtain ⟨x,hx⟩ := (h.pull A).lift e (B.hZero bs) (by
    rw [AbSh.Arrow.H_hZero]
    apply congrArg B.hZero
    ext y z
    exact fix y)
  obtain ⟨r,rfl⟩ := A.hZero.surjective x
  rw [AbSh.Arrow.H_hZero] at hx

  exact ⟨fun p => r.app p (), r.map.global (Sheets.global_const _ ()),
    fun y => congrArg (fun f => f.app y ()) (B.hZero.injective hx)⟩


private lemma phi_heq (h : HS.Setup π φ) (A : AbSh.{1,0} (EtSite X)) (y) :
    HEq ((h.pull A).Φ.app y) (AddMonoidHom.id (A.stalk (EtSite.map π y))) :=
  AbSh.Arrow.app_heq_of_eq (h.pull A).comm y

private lemma transport {S : Site} (A B : AbSh.{_,0} S)
    {x y : S.pt} (e : x = y)
    {a : A.stalk x →+ A.stalk y} {b : B.stalk x →+ B.stalk y}
    {c : (A.stalk x →+ B.stalk x) →+ (A.stalk y →+ B.stalk y)}
    (ha : HEq a (AddMonoidHom.id (A.stalk y)))
    (hb : HEq b (AddMonoidHom.id (B.stalk y)))
    (hc : HEq c (AddMonoidHom.id (A.stalk y →+ B.stalk y)))
    {f : A.stalk x →+ B.stalk x} {g : A.stalk y →+ B.stalk y}
    (comm : b.comp f = g.comp a) :
    c f = g := by
  subst e
  cases ha; cases hb; cases hc
  exact comm


public theorem descend_hom [HS.{0}] (h : HS.Setup π φ)
    (conn : (EtSite X).Preconnected) (conn' : (EtSite Y).Preconnected)
    (b : (EtSite X).pt)
    {A B : AbSh.{1,0} (EtSite X)} (ha : A.Lisse) (hb : B.Lisse)
    (f : ((EtSite.map π).pullAb A).Hom ((EtSite.map π).pullAb B))
    (comm : (h.pull B).Φ.comp f.arrow = f.arrow.comp (h.pull A).Φ) :
    ∃ t : A.Hom B, (EtSite.map π).pullAbHom t = f := by
  obtain ⟨u,l,ad,ev⟩ := exists_hom ha hb conn b
  let C : AbSh.{1,0} (EtSite X) :=
    ⟨fun x => .of (A.stalk x →+ B.stalk x), u, ad⟩
  have fix (y) : (h.pull C).Φ.app y (f.app (EtSite.map φ y)) = f.app y := by
    have e : EtSite.map π (EtSite.map φ y) = EtSite.map π y :=
      congrArg (fun p => p.pt y)
        (show (EtSite.map π).comp (EtSite.map φ) = _ from by rw [← EtSite.map_comp,h.over])
    exact transport A B e (phi_heq h A y) (phi_heq h B y) (phi_heq h C y)
      (eq_of_heq (AbSh.Arrow.app_heq_of_eq comm y))
  obtain ⟨t,ht,tp⟩ := lift_global h C l f.app
    (hom_global (ha.pullAb _) (hb.pullAb _) conn' (l.pull _)
      ((EtSite.map π).pull_map₂ ev) f)
    fix
  exact ⟨⟨t, fun U _ hs => ev (ht U) hs⟩, AbSh.Hom.ext (funext tp)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
