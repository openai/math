module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse.Light
import OAI.NumberTheory.Langlands.Low.Opposite

/-!
# No hidden conventions on physical tensors

Consequences of using `FB.flip` and `seq_gear`. On all wires:
physical tensors from the negative side mean positive-side tensors
on opposites, not only on through maps (clear from
`TFun`), also the **arrows at each width** and on cylinders.

Thus specifying through speaker meaning and all lens dictionary
entries (prior to slots or on any of them) doesn't require trusting
an opaque opposite tensor product even in gauge-sensitive uses.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse

open CategoryTheory.Langlands

open scoped Ac WindowOp
open LatticeModifications Low

variable [Wires.ExtensionKit.{0,0}]
  {A : Cloud} [A.Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] [StarTensor C] [WindowTensor C]
  {F : TFun A.N (FB C)} {D : Dock A F} (L : LampHouse D)
  [QLinear A.op.C] {X X' Y Y' : A.N}

include L in
theorem all_wires : A.op.armorInner.incl.Full ∧ A.op.armorInner.incl.Faithful := by
  let j := A.op.armorInner.incl
  have u : (j.seq L.gear).Full :=
    L.seq_gear.symm ▸ Low.flip_full _ D.full
  have v : (j.seq L.gear).Faithful :=
    L.seq_gear.symm ▸ Low.flip_faithful _ D.faithful
  refine ⟨?_, fun _ _ _ _ h => v (congrArg L.gear.map h)⟩
  intro _ _ f
  obtain ⟨g,hg⟩ := u (L.gear.map f)
  exact ⟨_,L.faithful hg⟩

variable (d : Width)
local notation "J" => A.op.armorInner.incl

theorem gear_join (X Y : A.N) :
    ((Low.eval L.gear d).mul ((J) X.op) ((J) Y.op)).hom.unop =
      ((Low.eval F d).mul X Y).inv ≫ₐ winComp d _ _ := by
  rfl

theorem tensor_op (f : Mor (win d (F X)) (win d (F X')))
    (g : Mor (win d (F Y)) (win d (F Y'))) :
    (L.lens d).active.map (X := (J) X'.op) (X' := (J) X.op)
        (Y := (J) Y'.op) (Y' := (J) Y.op) f.op g.op =
      ((Low.port F d.property).active.map f g).op := by
  apply ((Low.eval L.gear d).mul ((J) X'.op) ((J) Y'.op)).hom_epic.cancel.mp
  erw [← (Low.gadget L.gear d.property).mul_act]
  -- unop; gear_join.
  refine congrArg Mor.op (show
    (((Low.eval F d).mul X Y).inv ≫ₐ winComp d _ _) ≫ₐ f ⋆ₐ g =
      ((Low.port F d.property).active.map f g) ≫ₐ
        ((Low.eval F d).mul X' Y').inv ≫ₐ winComp d _ _ from ?_)
  apply ((Low.eval F d).mul X Y).hom_epic.cancel.mp
  erw [Mor.seq_assoc, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq,
    ← Mor.seq_assoc, ← (Low.gadget F d.property).mul_act, Mor.seq_assoc,
    ← Mor.seq_assoc ((Low.eval F d).mul X' Y').hom, IsoA.hom_inv, Mor.aid_seq]
  exact winComp_nat (killed_win ..) (killed_win ..) (killed_win ..) (killed_win ..) _ _

theorem cyl_op (u : Sb (win d (F X))) (Y : A.N) :
    (L.lens d).cyl (X := (J) X.op) ((J) Y.op) u.op =
      ((Low.port F d.property).cyl Y u).op :=
  flip_cyl F d.property u Y

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse
