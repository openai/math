module

public import OAI.AlgebraicGeometry.Langlands.Betti.U.Visible
public import OAI.AlgebraicGeometry.Langlands.Betti.U.Pixel

/-! Potential criterion for comparison of first Chern class. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space QC Aurora

lemma same_dye {Z : Spc} (u : Z ⟶ spec ℂ) (a : Gm.Section Z)
    (b : ((haze 0).val u).X 1)
    (h : An.beam (Over.mk u) a.toMul.val * Form.val b = Form.d (An.beam (Over.mk u) a.toMul.val)) :
    ((send (visible 0)).app u).f 1 (DR.Canvas.dye u (DR.full_tail 1) a) =
      ((pack (haze 0)).app u).f 1 b := by
  apply same
  intro S _ x
  let p := prism (AffCoeff.ring (x ≫ u))
  let f := Form.pull (An.holo (foot u x))
  let r := (Gm.test x a).toMul
  have k : f (An.beam _ a.toMul.val) = p.scalar r := pull_beam _ _
  rw [DR.Canvas.read_dye _ _ _ _ trivial]
  change p.through (Forms.dlog _ r) = f (Form.val b)
  apply (r.isUnit.map p.scalar).mul_right_inj.mp
  calc
    _ = p.ds r := by rw [← Prism.through_C,← map_mul,Forms.C_mul,Forms.smul_dlog,p.through_D]
    _ = Form.d (p.scalar r) := rfl
    _ = _ := by rw [← k,← map_mul,h]; exact (Form.pull_d ..).symm

variable {X : Over (spec ℂ)} {L : Line X.left} {ω : Form (An X)}
  (p : Aurora X L ω) (hw : Form.Cocycle 2 ω)

def body : ((haze 0).val X.hom).X 2 := Form.ofGrade _ (hw.smul Complex.I).grade

def cap {Y : Spc} {v : Y ⟶ X.left} (e : Gm.Window L v) :
    ((haze 0).val (v ≫ X.hom)).X 1 :=
  Form.ofGrade _ (p.grade e)

lemma cap_diff {Y : Spc} {v : Y ⟶ X.left} (e : Gm.Window L v) :
    ((haze 0).val (v ≫ X.hom)).d 1 (cap p e) =
      -(((haze 0).r _ v).f 2 (body hw)) :=
  Form.val_injective (by
    rw [map_neg]
    change Form.d (p.theta e) = - (Form.pull (An.holo (via X v)) (Complex.I • ω))
    rw [map_smul,p.diff e,smul_smul,Complex.I_mul_I,neg_smul,one_smul,neg_neg])

abbrev pack0 := pack (haze 0)

def polar : Pixel ((send (visible 0)).pull X.hom) L ((pack0.app X.hom).f 2 (body hw)) where
  theta e := (pack0.app _).f 1 (cap p e)
  natural _ e := (pack0.natural ..).trans (congrArg ((pack0.app _).f 1)
    (Form.val_injective (p.natural _ e)))
  ratio {Y v} e d := by
    rw [← map_sub]
    exact (same_dye _ _ _ (by rw [map_sub]; exact p.ratio e d)).symm
  diff {Y v} e := ((pack0.app _).comm 1 _).trans (by
    rw [cap_diff p hw e,map_neg, ← pack0.natural]
    rfl)

include p in
lemma curl [IsScheme X.left] (l : Landing (haze 0) X.hom) :
    Form.cls ω hw = (-Complex.I) •
      (show Bt X 2 from roof (visible 0) l 2 ((DR.ink ℂ).chern X L.cls)) := by
  have e : roof (visible 0) l 2 ((DR.ink ℂ).chern X L.cls) =
      Form.cls _ (hw.smul Complex.I) :=
    roof_chern (visible 0) l L (body hw)
      ((Form.isCycle _).mpr (hw.smul Complex.I).closed) (polar p hw)
  rw [e, Form.cls_smul hw, smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

end OAI.AlgebraicGeometry.Langlands.Betti.U
