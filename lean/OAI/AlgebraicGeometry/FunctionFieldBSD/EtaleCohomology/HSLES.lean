module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HS

/-! LES and naturality for Hochschild–Serre comparison. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.HS.Data
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Cx

universe u v
variable {X Y : Scheme.{0}} {A : AbSh.{1,u} (EtSite X)} {B : AbSh.{1,u} (EtSite Y)}
variable (D : Data A B) {i j : ℤ}

abbrev diff := Hom.id _ - D.frame.Φ

lemma diff_H (i : ℤ) : D.diff.H i = AddMonoidHom.id _ - D.Φ.H i := by
  rw [diff, Hom.sub_H, Hom.id_H]; rfl

lemma π_hs (x : A.H i) :
    (fiber.π D.diff).H i (D.frame.hs.H i x) = D.res.H i x :=
  DFunLike.congr_fun (Hom.comp_H (fiber.π D.diff) D.frame.hs i).symm x

variable (hD : D.frame.hs.Qiso)

/-- Boundary from the geometric to arithmetic cohomology. -/
def δ (hD : D.frame.hs.Qiso) ⦃i j : ℤ⦄ (h : i+1=j) : B.H i →+ A.H j :=
  (AddEquiv.ofBijective _ (hD j)).symm.toAddMonoidHom.comp (fiber.δ D.diff h)

lemma hs_δ (h : i+1=j) (x : B.H i) :
    D.frame.hs.H j (D.δ hD h x) = fiber.δ D.diff h x :=
  (AddEquiv.ofBijective _ (hD j)).apply_symm_apply _

lemma les : LES D.res.H (fun i => AddMonoidHom.id _ - D.Φ.H i) (D.δ hD) := by
  rw [← funext D.diff_H]
  constructor
  · intro i j h x
    rw [← D.π_hs, (fiber.les _).left h]
    exact exists_congr fun y => (D.hs_δ hD h y) ▸ (hD j).1.eq_iff
  · intro i x
    rw [(fiber.les _).mid]
    exact (hD i).2.exists.trans (exists_congr fun y => by rw [D.π_hs])
  · intro i j h x
    rw [← (fiber.les _).right h x]
    exact ((hD j).1.eq_iff).symm.trans (by rw [D.hs_δ, map_zero])

include hD in
lemma lift (x : B.H i) (hx : D.Φ.H i x = x) : ∃ y, D.res.H i y = x :=
  ((D.les hD).mid i x).mp (sub_eq_zero.mpr hx.symm)

variable {X' Y' : Scheme.{0}} {A' : AbSh.{1,v} (EtSite X')} {B' : AbSh.{1,v} (EtSite Y')}
variable (D' : Data A' B') (hD' : D'.frame.hs.Qiso)

lemma δ_naturality (a : A.Arrow A') (b : B.Arrow B')
    (hres : D'.res.comp a = b.comp D.res) (hphi : D'.Φ.comp b = b.comp D.Φ)
    (h : i+1=j) (x : B.H i) :
    D'.δ hD' h (b.H i x) = a.H j (D.δ hD h x) := by
  let f := (a.single 0).rg
  let g := (b.single 0).rg
  have q : D'.frame.res.comp f = g.comp D.frame.res :=
    (CxSh.Arrow.rg_comp ..).symm.trans ((congrArg (fun u => (u.single 0).rg) hres).trans
      (CxSh.Arrow.rg_comp (b.single 0) (D.res.single 0)))
  have p : D'.frame.Φ.comp g = g.comp D.frame.Φ :=
    (CxSh.Arrow.rg_comp ..).symm.trans ((congrArg (fun u => (u.single 0).rg) hphi).trans
      (CxSh.Arrow.rg_comp (b.single 0) (D.Φ.single 0)))
  have w : D'.diff.comp g = g.comp D.diff := by
    refine Hom.ext fun k y => ?_
    change g.f k y - D'.frame.Φ.f k (g.f k y) = g.f k (y - D.frame.Φ.f k y)
    rw [map_sub]
    exact congrArg (_ - ·) (Hom.congr_f p y)
  let m := fiber.map g g w
  have s : D'.frame.hs.comp f = m.comp D.frame.hs :=
    Hom.ext fun k y => fiber.ext (Hom.congr_f q y) (map_zero (g.f _)).symm
  have t : (D'.frame.hs.H j).comp (f.H j) = (m.H j).comp (D.frame.hs.H j) := by
    rw [← Hom.comp_H, ← Hom.comp_H, s]
  apply (hD' j).1
  rw [D'.hs_δ]
  refine (fiber.naturality g g w h x).trans ?_
  rw [← D.hs_δ hD]
  exact DFunLike.congr_fun t.symm _

lemma maps (a : A.Arrow A') (b : B.Arrow B')
    (hres : D'.res.comp a = b.comp D.res) (hphi : D'.Φ.comp b = b.comp D.Φ) :
    (D.les hD).Maps (D'.les hD') a.H b.H b.H where
  comm_f i := by rw [← AbSh.Arrow.comp_H, hres, AbSh.Arrow.comp_H]
  comm_g i := by
    have hp := congrArg (·.H i) hphi
    rw [AbSh.Arrow.comp_H, AbSh.Arrow.comp_H] at hp
    exact AddMonoidHom.ext fun x => by
      change _ = b.H i (x - D.Φ.H i x)
      rw [map_sub]; exact congrArg (_ - ·) (DFunLike.congr_fun hp x)
  comm_δ _ _ h := AddMonoidHom.ext (D.δ_naturality hD D' hD' a b hres hphi h)

end OAI.AlgebraicGeometry.FunctionFieldBSD.HS.Data
