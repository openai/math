module

public import OAI.Geometry.PlaneColoring.Cover.WheelBase.Rigidity

/-!
# Label period via a two-regular graph
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

open OAI.Combinatorics.DegreeTwo
namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover}

open ShapeGeometry

namespace WheelBase

variable (W : WheelBase H)

local notation "v" => W.vert
local notation "L" => W.label

private def tag (i : ℤ) : range L := ⟨L i, mem_range_self _⟩

private def link (b c : range L) : Prop :=
  ∃ i j, W.tag i = b ∧ W.tag j = c ∧ (v i).Adj (v j)

variable [H.Knots]

private lemma nbt (i) : W.tag (i-1) ≠ W.tag (i+1) :=
  fun e => W.sh_flank i (congrArg Subtype.val e)

private lemma link_regular : TwoRegular W.link := by
  constructor
  · rintro _ _ ⟨i,j,rfl,rfl,h⟩ e
    exact W.sh_adj_ne h (congrArg Subtype.val e)
  · rintro _ _ ⟨i,j,rfl,rfl,h⟩
    exact ⟨j,i,rfl,rfl,h.symm⟩
  · rintro ⟨_,i,rfl⟩
    refine ⟨_,_,W.nbt i, fun _ => ⟨?_,?_⟩⟩
    · rintro ⟨j,k,e,rfl,h⟩
      have b := W.sh_no_fork (i:=i) (congrArg Subtype.val e.symm) h
      rw [W.sh_R,pair_mem] at b
      exact b.imp Subtype.ext Subtype.ext
    · rintro (rfl | rfl)
      · exact ⟨i,_,rfl,rfl,W.sh_prev i⟩
      · exact ⟨i,_,rfl,rfl,W.adj i⟩

lemma sh_upgrade : ∃ W' : WheelCore H, W'.toWheelBase = W := by
  let := W.link_regular
  let g : Walk W.link := ⟨W.tag,fun i => ⟨_,_,rfl,rfl,W.adj i⟩, W.nbt⟩
  have eq (i j) : L i = L j ↔ i ≡ j [ZMOD g.period] :=
    by rw [← g.eq_iff_modEq,Subtype.ext_iff]; rfl
  have dv : g.period ∣ W.n := by
    rw [g.period_dvd]
    apply Subtype.ext
    change L W.n = L 0
    apply W.sh_label_eq
    rw [W.vert_eq]
    simp [Int.ModEq]
  have one : g.period ≠ 1 := by
    intro one
    have := g.periodic 0
    rw [one] at this
    exact g.ne 0 this.symm
  have inj : Function.Injective (fun i : Fin g.period => L i.val) := by
    intro i j h
    have e := (eq _ _).mp h
    unfold Int.ModEq at e
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at e
    exact Fin.ext (by omega)
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at le
  change g.period ≤ 6 at le
  have odd := Nat.odd_iff.mp (W.n_odd.of_dvd_nat dv)
  exact ⟨⟨W,g.period,by omega,dv,eq _ _⟩, rfl⟩

end WheelBase
end OAI.Geometry.PlaneColoring.Cover
