module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowRow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.Sampling
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow.GlowSeam

/-!
# Scan to the platen bath
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script
open scoped Ac

attribute [local instance] scriptScalar tensorScalar stageSea openSea

variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}


open ED.Torsion
variable [HaveManyScalars]

namespace Glow.Plate
variable {g : Glow q χ w} {D : B.R.G} (P : g.Plate D)


abbrev origin (g : Glow q χ w) := (g.root,g.root)
abbrev bathCut : BiproData.On (fun j => D ⊗ₒ P.blocks j) (D ⊗ₒ g.master.space) :=
  P.platen.across D

def scan (t : g.Step × g.Step) : Mor (g.square t) (D ⊗ₒ g.master.space) :=
  P.bathCut.lift fun j => (P.x j).read t.1 ⊗ₐ (P.y j).read t.2

lemma scan_proj (t) (j) :
    P.scan t ≫ₐ P.bathCut.proj j = (P.x j).read t.1 ⊗ₐ (P.y j).read t.2 :=
  P.bathCut.lift_proj _ _

lemma scan_root : P.scan (origin g) = P.platen.grid.mu := by
  refine P.bathCut.ext_in fun j => ?_
  rw [P.scan_proj]
  exact ((P.platen.mu_proj j).trans
    (congrArg (fun a => _ ⊗ₐ a) (P.match_cut j))).symm

def Cork (i : Mor D g.master.space) : Prop :=
  ∀ j, i ≫ₐ (P.x j).read g.root = aid D

lemma cork_scan {i} (h : P.Cork i) :
    (i ▷ₐ g.master.space) ≫ₐ P.scan (origin g) = aid _ := by
  refine P.bathCut.ext_in fun j => ?_
  rw [Mor.seq_assoc, Mor.aid_seq, P.scan_proj]
  change (i ▷ₐ _) ≫ₐ ((P.x j).read g.root ⊗ₐ _) = D ◁ₐ P.cut.proj j
  rw [tMap_seq_tMap, h j, Mor.aid_seq, P.match_cut]

def Masks (f : Profile T.K) : Prop :=
  ∀ t, g.seam f t ≤ (P.scan t).ker

variable [TorsionData] [TorsionLaws] [HaveDiffuse] [Framed.FlatProductLaw]
  [Division.Laws] [PencilExtension.{0}]

def water : Still (d ⊕ d) (D ⊗ₒ g.master.space) := P.platen.bath

omit [Division.Laws] [PencilExtension] in
private lemma bath_piece (W h j) :
    P.water.look W h ≫ₐ P.bathCut.proj j =
      P.bathCut.proj j ≫ₐ ((P.x j).still.duo (P.y j).still).look W h :=
  P.platen.bath_look W h j

lemma scan_go (t : g.Step × g.Step) {f} (hf : f ∈ gamma (t.1.val.sum t.2.val)) :
    P.scan (origin g) ≫ₐ P.water.look (t.1.val.sum t.2.val) f =
      g.pair.go (origin g) t f ≫ₐ P.scan t := by
  refine gamma_box_induction hf (motive := fun f =>
    P.scan (origin g) ≫ₐ P.water.look (t.1.val.sum t.2.val) f =
      g.pair.go (origin g) t f ≫ₐ P.scan t) ?_ ?_
  · intro a ha b hb
    refine P.bathCut.ext_in fun j => ?_
    rw [Mor.seq_assoc, P.bath_piece, ← Mor.seq_assoc, P.scan_proj, Mor.seq_assoc _ (P.scan t),
      P.scan_proj]
    change (_ ⊗ₐ _) ≫ₐ Still.look _ _ (crossFn a b) =
      g.pair.go _ _ (crossFn a b) ≫ₐ _
    rw [Still.duo_look _ _ ha hb, g.paired, tMap_seq_tMap, tMap_seq_tMap,
      (P.x j).go_read, (P.y j).go_read]
    · rfl
    · change a ∈ gamma (t.1.val - 0); rwa [sub_zero]
    · change b ∈ gamma (t.2.val - 0); rwa [sub_zero]
  · intro a b ha hb
    rw [map_add, map_add, Mor.seq_add, Mor.add_seq, ha,hb]

end Glow.Plate
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
