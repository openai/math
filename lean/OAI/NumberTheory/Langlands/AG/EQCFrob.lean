module

public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.FrobeniusAbsolute

/-!
# Absolute Frobenius on equivariant sheaves
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}


section

variable {l : Type} [CommRing l] (σ : k →+* l)

namespace GD

def scalarChange (G : GD X) (σ : k →+* l) : GD (X.baseChange σ) where
  arr := G.arr.baseChange σ
  src := G.src.baseChange σ
  tgt := G.tgt.baseChange σ
  id := G.id.baseChange σ
  inv := G.inv.baseChange σ
  comp := G.comp
  map_comp φ := G.map_comp (restrictMap σ φ)
  src_id := G.src_id
  tgt_id := G.tgt_id
  src_inv := G.src_inv
  tgt_inv := G.tgt_inv
  src_comp := G.src_comp
  tgt_comp := G.tgt_comp
  id_comp := G.id_comp
  comp_id := G.comp_id
  comp_inv := G.comp_inv
  inv_comp := G.inv_comp
  assoc := G.assoc

def Map.scalarChange {f : X ⟶ Y} (g : Map G H f) :
    Map (G.scalarChange σ) (H.scalarChange σ) (f.baseChange σ) where
  arr := g.arr.baseChange σ
  src := g.src
  tgt := g.tgt
  comp := g.comp

lemma Edge.ofScalarChange {A : CommAlgCat.{0} l} {x y : (X.baseChange σ) A} {a}
    (e : (G.scalarChange σ).Edge a x y) : G.Edge a x y := ⟨e.src,e.tgt⟩

end GD

def EQC.scalarChange : EQC G ⥤ EQC (G.scalarChange σ) where
  obj M := {
    val := (QC.baseChange σ).obj M.val
    act e := M.act (e.ofScalarChange σ)
    act_bij e := M.act_bij (e.ofScalarChange σ)
    act_act e h j := M.act_act (e.ofScalarChange σ) (h.ofScalarChange σ) (j.ofScalarChange σ)
    map_act φ e h := M.map_act (restrictMap σ φ) (e.ofScalarChange σ) (h.ofScalarChange σ) }
  map f := ⟨(QC.baseChange σ).map f.hom, fun e => f.app_act (e.ofScalarChange σ)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

def GD.relFrob (G : GD X) : GD.Map G (G.scalarChange (pfrob k p)) (X.relFrob p) where
  arr := G.arr.relFrob p
  src := G.src.naturality (relFrobAlg p _)
  tgt := G.tgt.naturality (relFrobAlg p _)
  comp := G.map_comp (relFrobAlg p _)

namespace EQC

def frobPull (G : GD X) : EQC G ⥤ EQC G :=
  scalarChange (pfrob k p) ⋙ pull (G.relFrob p)

/-- Strict compatibility lemma useful when working without transport of
equivariant sheaves. -/
lemma pull_eq_of_arr {f f' : X ⟶ Y} {g : GD.Map G H f} {g' : GD.Map G H f'}
    (e : f = f') (h : g.arr = g'.arr) : pull g = pull g' := by
  subst f'
  cases g; cases g'; cases h
  rfl

lemma pull_frobPull {f : X ⟶ Y} (g : GD.Map G H f) :
    pull g ⋙ frobPull p G = frobPull p H ⋙ pull g := by
  have : pull ((G.relFrob p).trans (g.scalarChange (pfrob k p))) =
      pull (g.trans (H.relFrob p)) :=
    pull_eq_of_arr (Space.relFrob_nat p f) (Space.relFrob_nat p g.arr)
  exact congrArg (scalarChange (pfrob k p) ⋙ ·) this

end EQC

lemma QC.HasRank.underFrob {M : QC X} {n} (h : M.HasRank n) :
    ((frobPull p X).obj M).HasRank n := fun _ x => h ((X.relFrob p).app x)

def ELine.frobPull (L : ELine G) : ELine G :=
  ⟨(EQC.frobPull p G).obj L.sheaf, L.isLine.underFrob p⟩

end OAI.NumberTheory.Langlands.AG
