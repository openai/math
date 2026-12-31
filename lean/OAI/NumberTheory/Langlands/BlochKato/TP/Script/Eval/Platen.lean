module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Silver
public import OAI.NumberTheory.Langlands.BiproData.On.Basket
public import OAI.NumberTheory.Langlands.BiproData
import Mathlib.Algebra.Group.Pi.Units

/-!
# Platens: sampling grids on a master
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea BiproData
open scoped Ac Scalar
variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C]
variable {d : Type} [Fintype d]

namespace Still

variable {I : Type} [Fintype I] {X : I → C} {Y : C} (P : On X Y)

section
variable (t : ∀ i, Tide (X i))

def collage : (∀ i, (t i).R) →ₐ[k C] Mor Y Y where
  toFun a := P.map P (fun i => (t i).op (a i))
  map_zero' := P.ext_in fun i => by simp
  map_add' a b := P.ext_in fun i => by simp [Mor.seq_add, Mor.add_seq]
  map_one' := P.ext_in fun i => by simp [Mor.one_def]
  map_mul' a b := P.ext_in fun i => by
    rw [Mor.mul_def, Mor.seq_assoc, P.map_proj, P.map_proj, ← Mor.seq_assoc, P.map_proj]
    rw [Pi.mul_apply, map_mul, Mor.mul_def, Mor.seq_assoc]
  commutes' c := P.ext_in fun i => by
    rw [P.map_proj]
    simp
    exact (Sea.natural _ _).symm

lemma collage_proj (a) (i) :
    collage P t a ≫ₐ P.proj i = P.proj i ≫ₐ (t i).op (a i) :=
  P.map_proj ..

lemma ink (a) (i) :
    P.incl i ≫ₐ collage P t a ≫ₐ P.proj i = (t i).op (a i) := by
  rw [collage_proj, ← Mor.seq_assoc, P.diag, Mor.aid_seq]

lemma collage_inj : Function.Injective (collage P t) := by
  intro a b h
  funext i
  apply (t i).inj
  rw [← ink P t, ← ink P t, h]

instance : IsLocalHom (collage P t) where
  map_nonunit a h := by
    obtain ⟨g, h₁, h₂⟩ := (Mor.isUnit_iff _).mp h
    refine Pi.isUnit_iff.mpr fun i => isUnit_of_map_unit (t i).op _ ?_
    refine (Mor.isUnit_iff _).mpr ⟨P.incl i ≫ₐ g ≫ₐ P.proj i, ?_, ?_⟩
    · have sq : (t i).op (a i) ≫ₐ P.incl i = P.incl i ≫ₐ collage P t a :=
        (P.incl_map P (fun i => (t i).op (a i)) i).symm
      rw [← Mor.seq_assoc, sq, Mor.seq_assoc, ← Mor.seq_assoc (collage P t a), h₁,
        Mor.aid_seq, P.diag]
    · rw [Mor.seq_assoc, Mor.seq_assoc, ← collage_proj,
        ← Mor.seq_assoc g, h₂, Mor.aid_seq, P.diag]

end

variable [Division] (z : ∀ i, Still d (X i))

def assemble : Still d Y where
  R := ∀ i, (z i).R
  op := collage P (fun i => (z i).toTide)
  inj := collage_inj ..
  point := {
    eval a i := (z i).point.eval a
    eval_id w := funext fun i => (z i).point.eval_id w
    eval_comp a b := funext fun i => (z i).point.eval_comp a b
    eval_add a b := funext fun i => (z i).point.eval_add a b
    eval_smul c a := funext fun i => (z i).point.eval_smul c a
    coprime w v := by
      choose a b h using fun i => (z i).point.coprime w v
      exact ⟨a, b, funext h⟩ }

lemma assemble_proj (a : ∀ i, (z i).R) (i) :
    (assemble P z).op a ≫ₐ P.proj i = P.proj i ≫ₐ (z i).op (a i) :=
  collage_proj ..

end Still

variable [Division]

/-- Sampling platen. Blocks of a decomposition with paired reads. -/
structure Platen (d : Type) [Fintype d] (Y : C) where
  D : C
  J : Type
  [fin : Fintype J]
  B : J → C
  cut : On B Y
  first : J → Mor Y D
  x : J → Still d D
  y : ∀ j, Still d (B j)

attribute [instance] Platen.fin

namespace Platen

variable {Y : C} (p : Platen d Y)

@[instance_reducible] def grid : Generic.Grid Y p.D where
  J := p.J
  B := p.B
  out := p.cut.proj
  back := p.cut.incl
  diagonal := p.cut.diag
  off := p.cut.off
  total := p.cut.total
  first := p.first

def across (Z : C) : On (fun j => Z ⊗ₒ p.B j) (Z ⊗ₒ Y) :=
  ((tLeft Z).mapBipro p.cut.data).toOn

lemma across_proj (Z : C) (j) :
    (p.across Z).proj j = Z ◁ₐ p.cut.proj j := rfl

lemma grid_diag {R S : C} (f : ∀ j, Mor (R ⊗ₒ p.B j) (S ⊗ₒ p.B j)) :
    p.grid.diag f = (p.across R).map (p.across S) f := by
  conv_rhs =>
    rw [← Mor.aid_seq ((p.across R).map _ _), ← (p.across R).total, Mor.sum_seq]
    simp only [Mor.seq_assoc, On.incl_map]
  rfl

lemma mu_proj (j) :
    p.grid.mu ≫ₐ p.D ◁ₐ p.cut.proj j = p.first j ⊗ₐ p.cut.proj j := by
  rw [Generic.Grid.mu, p.grid_diag, ← p.across_proj, On.map_proj, p.across_proj, tMap_seq_tMap]
  simp [grid]

/-- One reading for all second reads. -/
def back : Still d Y := Still.assemble p.cut p.y

variable [TorsionData] [TorsionLaws]

lemma back_look (W f j) :
    p.back.look W f ≫ₐ p.cut.proj j = p.cut.proj j ≫ₐ (p.y j).look W f :=
  Still.assemble_proj p.cut p.y (fun j => (p.y j).val 0 W f) _

variable [OpenSea C] [Framed.FlatProductLaw]

/-- One joint reading for all blocks. Blockwise product frame
on D⊗Y; first D read can vary with block. -/
def bath : Still (d ⊕ d) (p.D ⊗ₒ Y) :=
  Still.assemble (p.across _) (fun j => (p.x j).duo (p.y j))

lemma bath_look (W f j) :
    p.bath.look W f ≫ₐ p.D ◁ₐ p.cut.proj j =
      p.D ◁ₐ p.cut.proj j ≫ₐ ((p.x j).duo (p.y j)).look W f :=
  Still.assemble_proj (p.across _) (fun j => (p.x j).duo (p.y j))
    (fun j => ((p.x j).duo (p.y j)).val 0 W f) _

def reads (j : p.J) := (p.x j).reads (p.y j)

def portUnit (u : p.bath.Rˣ) (j : p.J) : (p.reads j).z.Rˣ :=
  Units.map (Pi.evalMonoidHom (fun j => (p.reads j).z.R) j) u

lemma disp_diag (u : p.bath.Rˣ) (W f) :
    p.grid.diag (fun j => (p.reads j).disp W (p.portUnit u j) f) =
      p.bath.op (p.bath.displacement W u f) := by
  rw [p.grid_diag]
  rfl

end Platen

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
