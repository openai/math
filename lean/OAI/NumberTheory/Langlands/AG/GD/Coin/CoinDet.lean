module

import OAI.NumberTheory.Langlands.HasRankExact

public import OAI.NumberTheory.Langlands.AG.GD.FiberChar
public import OAI.NumberTheory.Langlands.AG.EQCFrob
public import OAI.NumberTheory.Langlands.AG.EQC.Exterior

/-!
# Determinant and Frobenius on coin bundles
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.GD.Coin

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix

variable (c : G.Coin ι)
variable {n : ℕ} (e : ι ≃ Fin n)

def detRow : c.eqc.val.exterior n ⟶ c.det.eqc.val :=
  QC.exteriorLift
    (fun {_} _ => AlternatingMap.domDomCongr e Matrix.detRowAlternating)
    (fun _ _ _ _ φ _ v => (RingHom.map_det φ.hom.toRingHom (Matrix.of (v ∘ e))).symm)

lemma detRow_wedge {A} (x : X A) (v : Fin n → c.eqc.val.obj x) :
    (c.detRow e).app x (c.eqc.val.wedge v) =
      (Matrix.of (v ∘ e) : Matrix ι ι A).det :=
  QC.exteriorLift_app_wedge _ _ _

def determinant : c.eqc.exterior n ⟶ c.det.eqc where
  hom := c.detRow e
  app_act {A x y a} h t := by
    suffices ((c.detRow e).appL y).comp ((c.eqc.exterior n).act h) =
      (c.det.eqc.act h).comp ((c.detRow e).appL x) from DFunLike.congr_fun this t
    apply Exterior.ext
    intro v
    change (c.detRow e).app y ((c.eqc.exterior n).act h (c.eqc.val.wedge v)) =
      c.det.eqc.act h ((c.detRow e).app x (c.eqc.val.wedge v))
    rw [EQC.exterior_act_wedge, detRow_wedge, detRow_wedge]
    let V : Matrix ι ι A := Matrix.of (v ∘ e)
    have hmat : Matrix.of ((c.eqc.act h ∘ v) ∘ e) = (c.mat a * Vᵀ)ᵀ := rfl
    rw [hmat, Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose]
    rfl

instance : IsIso (c.determinant e) := by
  have h : IsIso (c.detRow e) := by
    apply QC.isIso_of_app_bijective
    intro A x
    have hr : c.eqc.val.HasRank n := by
      have : Fintype.card ι = n := by simpa using Fintype.card_congr e
      rw [← this]
      exact c.hasRank
    have surj : Function.Surjective ((c.detRow e).appL x) := by
      let v : Fin n → c.eqc.val.obj x := (1 : Matrix ι ι A) ∘ e.symm
      have hv : (c.detRow e).appL x (c.eqc.val.wedge v) = (1:A) := by
        refine (detRow_wedge ..).trans ?_
        have hv : (Matrix.of (v ∘ e) : Matrix ι ι A) = 1 := by
          ext i j; exact congrArg (fun i => (1 : Matrix ι ι A) i j) (e.symm_apply_apply _)
        rw [hv, Matrix.det_one]
      intro y
      exact ⟨(show A from y) • c.eqc.val.wedge v, (map_smul ..).trans <| by
        rw [hv]; exact mul_one (show A from y)⟩
    exact ⟨(hr.isLine_det x).injective_of_surjective (c.line.isLine x) surj, surj⟩
  let i : c.eqc.exterior n ≅ c.det.eqc :=
    EQC.mkIso (@asIso _ _ _ _ _ h) (c.determinant e).app_act
  change IsIso i.hom
  infer_instance

lemma det_cls : (c.eqc.det c.hasRank).cls = c.line.cls :=
  let i := asIso (c.determinant (Fintype.equivFin _))
  (ELine.cls_eq_iff ..).mpr ⟨i⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

def frobPull : G.Coin ι where
  mat {A} a := c.mat (A := restrictAlg (pfrob k p) A) ((G.relFrob p).arr.app a)
  map φ a := by
    rw [(G.relFrob p).arr.naturality]
    exact c.map (restrictMap (pfrob k p) φ) ((G.relFrob p).arr.app a)
  comp a b e := by rw [(G.relFrob p).comp]; exact c.comp ..
  unit _ := c.unit _

lemma frobPull_mat {A} (a : G.arr A) :
    (c.frobPull p).mat a = (c.mat a).map (pfrob A p) :=
  (c.map (relFrobAlg p A) a).symm

/-- Frobenius of a coin recognized on arrows. -/
lemma frobPull_eq (d : G.Coin ι)
    (h : ∀ {A} (a : G.arr A), d.mat a = (c.mat a).map (pfrob A p)) :
    (EQC.frobPull p G).obj c.eqc = d.eqc := by
  have hd : d = c.frobPull p := Coin.ext fun a => by rw [h, frobPull_mat]
  rw [hd]
  rfl

end OAI.NumberTheory.Langlands.AG.GD.Coin
