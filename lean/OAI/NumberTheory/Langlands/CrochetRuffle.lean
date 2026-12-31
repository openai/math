module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Arcade
public import OAI.NumberTheory.Langlands.Fringe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pictorial
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# The roof carries the plane's charge character
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.ELine

open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

structure Ruffle (L : ELine G) where
  e {A} (x : X A) : L.val.Frame x
  map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) {x y} (h : X.map φ x = y) : (e x).map φ h = e y

namespace Ruffle

variable {L : ELine G} (r : Ruffle L)
  {A : CommAlgCat.{0} k}

def weight (g : G.arr A) : A :=
  (r.e (G.tgt.app g)).coeff (L.sheaf.act (a := g) ⟨rfl,rfl⟩ (r.e (G.src.app g)).vec)

lemma edge {x y : X A} {g} (h : G.Edge g x y) (m) :
    (r.e y).coeff (L.sheaf.act h m) = r.weight g * (r.e x).coeff m := by
  rcases h with ⟨rfl,rfl⟩
  conv_lhs => rw [← (r.e _).coeff_smul_vec m, map_smul]
  rw [QC.Line.Frame.coeff_smul, mul_comm]
  rfl

def charge : G.Char where
  fn g := r.weight g
  map φ g := by
    have hx := (G.src.naturality φ g).symm
    have hy := (G.tgt.naturality φ g).symm
    change φ (r.weight g) = _
    unfold weight
    rw [← r.map φ hy, ← r.map φ hx, QC.Line.Frame.vec_map,
      ← L.sheaf.map_act φ (a := g) ⟨rfl,rfl⟩ _ hx hy rfl, QC.Line.Frame.coeff_map]
  comp g h e := by
    have hx : G.Edge g (G.src.app g) (G.tgt.app g) := ⟨rfl,rfl⟩
    have hy : G.Edge h (G.tgt.app g) (G.tgt.app h) := ⟨e.symm,rfl⟩
    simpa [r.edge] using
      congrArg (r.e _).coeff (L.sheaf.act_act hx hy (hx.comp hy) rfl (r.e _).vec).symm
  unit g := by
    have hx : G.Edge g (G.src.app g) (G.tgt.app g) := ⟨rfl,rfl⟩
    obtain ⟨m,hm⟩ := (L.sheaf.act_bij hx).surjective (r.e _).vec
    exact isUnit_iff_exists_inv.mpr ⟨(r.e _).coeff m, by
      rw [← r.edge hx m, hm, QC.Line.Frame.coeff_vec]⟩

lemma cls_charge : EPicR.cls r.charge.line = EPicR.cls L := by
  let f : L.val.sheaf ⟶ QC.unit X := QC.Hom.mk' (fun x => (r.e x).coeffL.toLinearMap) (by
    intro A B x y φ h m
    change (r.e y).coeff _ = _
    rw [← r.map φ h, QC.Line.Frame.coeff_map]
    rfl)
  have : IsIso f := QC.isIso_of_app_bijective f (fun _ x => (r.e x).coeffL.bijective)
  let i : L.sheaf ≅ r.charge.eqc := EQC.mkIso (asIso f) (fun h m => r.edge h m)
  exact congrArg RealCoeff.of (ELine.cls_eq i.symm)

end Ruffle
end OAI.NumberTheory.Langlands.AG.ELine

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pictorial

open AG _root_.CategoryTheory Crochet
open scoped Matrix

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
  {X : Model O T} {h : (1 : ℕ∞) ≤ O.level} (P : X.Pictorial h) (j : S.Panel)

abbrev Arcade := Crochet.Arcade R.p (L := (P.Line j).val)
  (ι := (S.fringeStep j).UpperIdx) (P.q j).hom

variable (a : P.Arcade j)
  {Y : Space R.k} {G : GD Y}

def wireV {A} (z : a.space A) := P.v _ j (a.frame z)

lemma wireV_map {A B : R.Alg} (φ : A ⟶ B) (z : a.space A) (i) :
    P.wireV j a (a.space.map φ z) i = φ (P.wireV j a z i) := by
  unfold wireV
  rw [← a.frame_map, v_map]

lemma wireV_lift {A : R.Alg} [PerfectRing A R.p] (x : X.space A) (e : (P.Line j).val.Frame x) :
    ∃ z : a.space A, a.π.app z = x ∧ P.wireV j a z = P.v x j e := by
  obtain ⟨w,hw⟩ := P.sur j x e.vec
  obtain ⟨z,rfl,hz⟩ := a.lift x w e hw.symm
  refine ⟨z,rfl,?_⟩
  have : a.frame z = e := QC.Line.Frame.ext _ _ (by rw [a.vec,hz]; exact hw)
  rw [wireV,this]

private def ruffle (f : Y ⟶ a.space) (F : G.Map X.gd (f ≫ a.π)) :
    ((P.Line j).pull F).Ruffle where
  e y := ⟨(a.frame (f.app y)).coeffL⟩
  map := by
    rintro A B φ x _ rfl
    apply QC.Line.Frame.ext
    rw [QC.Line.Frame.vec_map]
    have e : a.space.map φ (f.app x) = f.app (Y.map φ x) := (f.naturality ..).symm
    have hm (z : a.space B) (hz : a.space.map φ (f.app x) = z) :
        (P.Line j).val.sheaf.map φ ((a.π.naturality ..).symm.trans (congrArg a.π.app hz))
          (a.frame (f.app x)).vec = (a.frame z).vec := by
      subst z
      rw [← a.frame_map, QC.Line.Frame.vec_map]
    exact hm _ e

lemma halo {p : Y ⟶ X.space} (F : G.Map X.gd p)
    (f : Y ⟶ a.space) (he : p = f ≫ a.π) (rank : S.RankOne) :
    ∃ H : S.Halo j G,
      (∀ {A} (y : Y A), H.v y = P.wireV j a (f.app y)) ∧
      EPicR.cls H.charge.line =
        -EPicR.pull (F.trans P.toOne) (EPicR.cls (S.panelLine j)) -
        EPicR.pull F (EPicR.cls (P.Line j)) ∧
      H.Flies (F.trans P.toOne).arr := by
  subst p
  let r := P.ruffle j a f F
  let A₀ := F.trans P.toOne
  let H : S.Halo j G := {
    v := fun y => P.wireV j a (f.app y)
    w := fun y => a.wire (f.app y)
    charge := ((S.fringeStem j).pull A₀).fringeProd r.charge.fringeNeg
    map_v := fun _ _ _ => by rw [f.naturality, wireV_map]
    map_w := fun _ _ _ => by rw [f.naturality, a.map]
    biorthogonal := fun y => by rw [wireV, ← coeff_q, ← a.vec, QC.Line.Frame.coeff_vec] }
  refine ⟨H,fun _ => rfl,?_,?_⟩
  · unfold H
    rw [GD.Char.clsR_fringeProd, GD.Char.clsR_fringeNeg, GD.Char.pull_line,
      r.cls_charge, ← EPicR.pull_cls, ← EPicR.pull_cls, S.clsR_fringeStem, map_neg]
    rfl
  intro A g
  let x := G.src.app g
  let y := G.tgt.app g
  let V := (S.cotangent j).mat (A₀.arr.app g)
  have e (w : (S.fringeStep j).UpperIdx → A) :
      H.v y ⬝ᵥ (V *ᵥ w) = r.charge.fn g * (H.v x ⬝ᵥ w) := by
    have hg : G.Edge g x y := ⟨rfl,rfl⟩
    change P.wireV j a (f.app y) ⬝ᵥ _ = _ * (P.wireV j a (f.app x) ⬝ᵥ _)
    rw [wireV, wireV, ← coeff_q, ← coeff_q]
    exact (congrArg _ ((P.q j).app_act (hg.push F) w)).trans (r.edge hg _)
  refine S.fringe_wing j rank _ _ _ (r.charge.fn (G.inv.app g)) ?_
  change H.v x = Vᵀ *ᵥ (_ • H.v y)
  rw [Matrix.mulVec_smul,Matrix.mulVec_transpose]
  ext i
  have ei := e (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one,mul_one] at ei
  rw [Pi.smul_apply,ei,smul_eq_mul, ← mul_assoc,r.charge.fringe_inv,one_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pictorial
