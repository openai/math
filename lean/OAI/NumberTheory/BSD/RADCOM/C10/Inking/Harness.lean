module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Inking
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.LinkComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag

/-!
# Harnessing UL coefficients

Take Ψ = F ∘ (Δ ∘ Φ), Δ diagonal. Declare a wire good if
its column after Δ(row) gives the given link y. Factor y for
existence; use strict add/mul of Δ for operation compatibility.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Filter

set_option autoImplicit false
set_option linter.unusedSectionVars false


open Map Map.Link

section
variable {ι : Type 1} [UPTheory] (U : Ultrafilter ι) {N G J : Sheet}
  [N.Tensor] [G.Tensor] [G.Reg] [G.Rectangle] [G.Length] [G.ProductLength] [J.Tensor]
  {Φ : N.Map G} [Φ.Total] [Φ.PP] [Φ.Sym]

local notation "Δ" => UP.diag U G

def prolong (l : Φ.Link) : ((Δ).comp Φ).Link :=
  ((Δ).link l.tgt).comp l

theorem prolong_seq (l : Φ.Link) : l.Seq ((Δ).link l.tgt) (prolong U l) :=
  seq (by wt)

theorem prolong_zero : prolong U (0 : Φ.Link) = 0 := by
  rw [prolong, tgt_zero, link_zero, comp_zero]

theorem prolong_one : prolong U (1 : Φ.Link) = 1 := by
  rw [prolong, tgt_one, link_one, comp_one]

theorem prolong_plus (l m : Φ.Link) :
    prolong U (l ⊞ m) = prolong U l ⊞ prolong U m := by
  unfold prolong
  rwₒ [tgt_plus, link_plus, comp_plus]

theorem prolong_mul (l m : Φ.Link) :
    prolong U (l * m) = prolong U l * prolong U m := by
  unfold prolong
  rwₒ [tgt_mul, link_mul, comp_mul]

variable {U} (Φ) (F : (UP U (fun _ => G)).Map J) [F.PP] [F.Sym]

def harness : Harness Φ F (F.comp ((Δ).comp Φ)) where
  Good {y} w := (prolong U w.row).Seq w.col.toLink y
  total y := by
    let l := Φ.link y.src
    have hs : l.src = y.src := by dsimp [l]; wt
    have q : (prolong U l).Seq (y.factor (prolong U l)) y :=
      seq_factor (((prolong_seq U l).src.trans hs).symm)
    have ec : UP.ob U (fun _ => l.tgt) = (y.factor (prolong U l)).src := by
      rw [← q.mid, (prolong_seq U l).tgt, (Δ).tgt_link (by wt), UP.diag_ob]
    refine ⟨.mk' l (.ofLink _ (.const U l.tgt) ec) hs rfl q.tgt.symm, ?_⟩
    rw [CoeffWire.row_mk', CoeffWire.col_mk', UPLink.toLink_ofLink]
    exact q
  arr {y z w v f} hw hv h := by
    apply UPLink.arr_of _ _ (.of_forall (fun _ => by constructor <;> simp))
    have h' : f :ₒ w.row.src ⟶ v.row.src := h
    have pw := prolong_seq U w.row
    have pv := prolong_seq U v.row
    rw [hw.arr hv (by rw [pw.src, pv.src]; exact h'), pw.arr pv h']
    rwₒ [link_arr, UP.diag_arr]
  cut {y w X} hw _ := by
    apply UPLink.cut_of _ (.of_forall (fun _ => w.row.cut_le_full X))
    rwₒ [hw.cut, (prolong_seq U w.row).cut, link_cut, UP.diag_cut]

  zero := by
    rw [CoeffWire.zero, CoeffWire.row_mk', CoeffWire.col_mk', prolong_zero, UPLink.toLink_zero]
    exact Seq.zero
  one := by
    rw [CoeffWire.one, CoeffWire.row_mk', CoeffWire.col_mk', prolong_one, UPLink.toLink_one]
    exact Seq.one
  plus hw hv := by
    rw [CoeffWire.plus, CoeffWire.row_mk', CoeffWire.col_mk', prolong_plus, UPLink.toLink_plus]
    exact hw.plus hv
  mul hw hv := by
    rw [CoeffWire.mul, CoeffWire.row_mk', CoeffWire.col_mk', prolong_mul, UPLink.toLink_mul]
    exact hw.mul hv

end

public theorem harnessTheory : Harness.Theory where
  compose {_ι} _ {U} {_N G _J} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _K _ _ _ _ Φ _ _ _ _ _ F _ _ _ _ _ :=
    ⟨F.comp ((UP.diag U G).comp Φ), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ⟨harness Φ F⟩⟩
