module

public import OAI.NumberTheory.BSD.C11.E.Conv.API
public import OAI.NumberTheory.BSD.C11.D.Random.Spec
import OAI.NumberTheory.BSD.C11.E.Conv.Support
import OAI.NumberTheory.BSD.C11.E.Conv.Shared
import OAI.NumberTheory.BSD.C03.Slope.GridConverse
import OAI.NumberTheory.BSD.C03.Slope.TiltFull
import OAI.NumberTheory.BSD.C03.Slope.TiltBasic
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
# Convolution on words from penalized box inclusions
-/

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

namespace D.Display

variable {C : Stage} [C.Tensor] [C.TensorVol] [C.TensorFlat] [C.Full] {X Y : C.Obj}
variable {P Q R S U V : Type} [Fintype P] [Fintype Q] [Fintype R]
  [Fintype S] [Fintype U] [Fintype V]
variable {L : Lines P S} {M : Lines Q U} {N : Lines R V}
variable {g : Display X P S}

omit [C.Tensor] [C.TensorVol] [C.TensorFlat] [C.Full] [Fintype P] in
lemma sum_fibers (g : Display X P S) (e : S → U) (c : U → ℝ) :
    ∑ s, c (e s) * len (g.sector {s}) =
      ∑ u, c u * len (g.sector (e ⁻¹' {u})) := by
  conv_rhs =>
    arg 2
    ext u
    rw [g.len_sector, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by
    classical
    simp [Set.indicator]

variable {g' : Display Y Q U} {g'' : Display (X ⊗ₒ Y) R V}
variable {j : P → R} {e : V → S} {k : Q → R} {f : V → U}
variable [AtlasGap]

omit [C.TensorFlat] in
lemma Join.d_top (h : g.Join L g' M g'' N j e k f)
    (hL : L.Good) (hM : M.Good) (hN : N.Good) (z : R → ℤ) :
    (g''.degree N z).d ⊤ =
      (g.degree L (z ∘ j)).d ⊤ * total Y.Cut + total X.Cut * (g'.degree M (z ∘ k)).d ⊤ := by
  rw [g''.degree_d_top hN, g.degree_d_top hL, g'.degree_d_top hM]
  simp only [h.q, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [g''.sum_fibers e (fun s => L.q s (z ∘ j)), g''.sum_fibers f (fun s => M.q s (z ∘ k)),
    Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun s _ => ?_) (Finset.sum_congr rfl fun s _ => ?_)
  · rw [sector, ← h.left.proj, Hom.range_tens, Cut.len_tens, Hom.range_id, ← mul_assoc]
    rfl
  · rw [sector, ← h.right.proj, Hom.range_tens, Cut.len_tens, Hom.range_id, mul_left_comm]
    rfl

lemma Join.tilted [RandomEvalGap] (h : g.Join L g' M g'' N j e k f)
    (hL : L.Good) (hM : M.Good) (hN : N.Good) (z : R → ℤ) :
    (X.rect Y).Tilted (g.degree L (z ∘ j)) (g'.degree M (z ∘ k)) (g''.degree N z) := by
  intro p q
  refine (X.rect Y).conv_of_box_strict ((g.degree_closed hL _).penalize _)
    ((g'.degree_closed hM _).penalize _) ((g''.degree_closed hN _).penalize _) ?_ ?_
  · have hc := (X.rect Y).cost_penalty_left p q ⊤
    simp only [map_top] at hc
    simp only [Degree.d_penalize _ (Degree.reg_top _)]
    rw [hc, h.d_top hL hM hN, sub_mul, mul_sub, add_sub_add_comm]
    exact le_rfl
  · rw [g.degree_eq hL, g'.degree_eq hM, g''.degree_eq hN]
    apply Atlas.box_penalized
    intro m a b
    exact h.product hL hM hN ((m:ℕ) • z) a b

end D.Display

namespace PowGrid
open D

public theorem convAPI [Lines.PowerAPI] [AtlasGap] [RandomEvalGap] : ConvAPI where
  conv {C _ _ _ _ X α P S _ _ g L} h hL := {
    one := fun y => by
      dsimp only [wdeg]
      rw [Display.degree_eq _ hL, Display.degree_eq _ (hL.power _)]
      symm
      apply Degree.extd_ext
      rw [Atlas.extd_degree, Atlas.extd_degree]
      exact congrFun (Wing.value_same (h.one_same hL y))
    add := fun w v z => by
      have t := (h.add_join L w v).tilted (hL.power _) (hL.power _) (hL.power _) z
      have a (w) := (g.word w).degree_closed (hL.power _)
      exact ⟨t.grid (a w _) (a v _) (a _ _), t.cellConv (a w _) (a v _) (a _ _)⟩
  }

end PowGrid
end OAI.NumberTheory.BSD.C11
