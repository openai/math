module

public import OAI.NumberTheory.Langlands.AG.Edge
public import OAI.NumberTheory.Langlands.AG.WP.Reindex
public import OAI.NumberTheory.Langlands.AG.PowIso
public import OAI.NumberTheory.Langlands.AG.EQC.Dual

/-! # Naturality and equivariance for WP line-edges -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X}
    {A : CommAlgCat.{0} k} {I : Type}

namespace WordTensor
open QC

private lemma pull_tensorIso (f : Y ⟶ X) {M N M' N' : QC X} (e : M ≅ N) (d : M' ≅ N') :
    (pull f).mapIso (tensorIso e d) = tensorIso ((pull f).mapIso e) ((pull f).mapIso d) := rfl

lemma pull_edgeIso (f : Y ⟶ X) (L K : Line X) (n : ℤ) (e : L.sheaf ≅ K.sheaf)
    {M N : QC X} (d : M ≅ N) :
    (pull f).mapIso (edgeIso L K n e d) =
      edgeIso (L.pull f) (K.pull f) n ((pull f).mapIso e) ((pull f).mapIso d) := by
  unfold edgeIso
  rw [pull_tensorIso,Line.pull_powIso]
  rfl

abbrev eTwist (L : ELine G) (n : ℤ) (M : EQC G) :=
  (L.dual.pow n).sheaf.tensor M

def eEdgeIso (L K : ELine G) (n : ℤ) (e : L.sheaf ≅ K.sheaf)
    {M N : EQC G} (d : M ≅ N) :
    eTwist L n M ≅ eTwist K n N :=
  EQC.tensorIso (ELine.powIso L.dual K.dual (EQC.dualIso _ _ e) n) d

lemma edgeIso_act (L K : ELine G) (n : ℤ) (e : L.sheaf ≅ K.sheaf)
    {M N : EQC G} (d : M ≅ N)
    {x y : X A} {a : G.arr A} (h : G.Edge a x y) (m) :
    let i := edgeIso L.val K.val n ((EQC.forget G).mapIso e) ((EQC.forget G).mapIso d)
    i.hom.app y ((eTwist L n M).act h m) =
      (eTwist K n N).act h (i.hom.app x m) :=
  (eEdgeIso L K n e d).hom.app_act h m

abbrev linesVal (L : I → ELine G) (i) := (L i).val
abbrev eLines (L : I → ELine G) (i) := (L i).sheaf
abbrev eWord (L : I → ELine G) (i : I) (n : ℕ) :=
  EQC.word (eLines L) (List.replicate n i)

lemma act_powerSec (L : I → ELine G) (i : I) (n : ℕ) {M : EQC G}
    (g : eWord L i n ⟶ M) {x y : X A} {a : G.arr A} (h : G.Edge a x y) :
    (eTwist (L i) n M).act h ((powerSec (linesVal L) i n g.hom).eval x) =
      (powerSec (linesVal L) i n g.hom).eval y := by
  refine EQC.act_sec_local _ _ ?_ h
  intro B _ p q b h
  obtain ⟨e⟩ := Line.Frame.nonempty (linesVal L i) p
  have m := (L i).moves_shiftFrame h e
  rw [eval_powerSec _ _ _ _ e, eval_powerSec _ _ _ _ ((L i).shiftFrame h e)]
  refine (EQC.tensor_act_tmul (M := ((L i).dual.pow n).sheaf) (N := M) h _ _).trans ?_
  erw [(m.dual.pow n).vec, ← g.app_act]
  have ht : (eWord L i n).act h (power i e.vec n) =
      power i ((L i).shiftFrame h e).vec n := by
    rw [← m.vec]
    exact map_power (fun i => (L i).sheaf.act h) i e.vec n
  rw [ht]
  rfl

lemma map_pull_powerSec (f : X ⟶ Y) (K : I → Line Y) (L : I → Line X) (i : I) (n : ℕ)
    {M : QC Y} {N : QC X} (g : powerWord K i n ⟶ M) (g' : powerWord L i n ⟶ N)
    (e : ∀ j, (pull f).obj (lines K j) ≅ lines L j)
    (d : (pull f).obj M ≅ N)
    (comm : (pull f).map g ≫ d.hom =
      wordHom (N := lines L) (fun j => (e j).hom) _ ≫ g') :
    ((powerSec K i n g).pull f).map (edgeIso ((K i).pull f) (L i) n (e i) d).hom =
      powerSec L i n g' := by
  rw [pull_powerSec]
  have h := map_powerSec (fun j => (K j).pull f) L i n ((pull f).map g) g' e d comm
  exact h

end WordTensor

namespace WP
open WordTensor
variable [Finite I] (w : Weights I)

section

variable {f : X ⟶ Y} (L : I → QC.Line X) (K : I → QC.Line Y)
    (e : ∀ i, (QC.pull f).obj (lines K i) ≅ lines L i) (i : I)

def reindexEdgeIso :
    (QC.pull ((Arrow.reindex e).map w)).obj (edgeTwist w K i).sheaf ≅
      (edgeTwist w L i).sheaf :=
  edgeIso ((onSpace w K i).pull ((Arrow.reindex e).map w)) (onSpace w L i) (w.mult i)
    ((QC.pull (π w (lines L))).mapIso (e i)) ((Arrow.reindex e).lineIso w)

lemma reindex_edgeLine :
    ((edgeLine w K i).pull ((Arrow.reindex e).map w)).map
        (reindexEdgeIso w L K e i).hom =
      edgeLine w L i := by
  let m := Arrow.reindex e
  have h (i) : m.IsLinear i (e i).hom := Arrow.isLinear_linear _ _
  refine map_pull_powerSec (m.map w) (onSpace w K) (onSpace w L) i (w.mult i)
    (edge w _ i) (edge w _ i) (fun j => (QC.pull (π w (lines L))).mapIso (e j))
    (m.lineIso w) (QC.hom_ext fun _ p a => ?_)
  exact m.lineIso_edge w h p i a

end

variable (L : I → ELine G)

abbrev eOnSpace (i : I) :=
  (L i).pull (action w (eLines L)).map

abbrev eEdgeTwist (i : I) :=
  ((eOnSpace w L i).dual.pow (w.mult i)).mul (eLine w (eLines L))

lemma act_edgeLine (i : I) {x y : space w (lines (linesVal L)) A} {a}
    (h : (action w (eLines L)).gd.Edge a x y) :
    (eEdgeTwist w L i).sheaf.act h ((edgeLine w (linesVal L) i).eval x) =
      (edgeLine w (linesVal L) i).eval y :=
  act_powerSec (eOnSpace w L) i (w.mult i) (M := (eLine w (eLines L)).sheaf)
    (eEdge w (eLines L) i) h

end WP
end OAI.NumberTheory.Langlands.AG
