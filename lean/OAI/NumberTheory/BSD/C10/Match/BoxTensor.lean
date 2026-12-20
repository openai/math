module
public import OAI.NumberTheory.BSD.C10.Match.SpanOps
public import OAI.NumberTheory.BSD.C10.Match.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.NCutFlat

/-!
# Boxes of independent intervals

Tensor of spans commutes with clipping.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10.Span

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] {ι κ : Type*}
variable {X Y : ι → C.Obj}

theorem tensor_eq_clip [Finite ι] (s : ∀ i, Span (X i)) :
    tensor s = clip (Cut.crossMany fun i => (s i).lo) (Cut.tensor fun i => (s i).hi) := rfl

theorem tensor_all [Finite ι] (X : ι → C.Obj) :
    tensor (fun i => all (X i)) = all (Obj.tensor X) := by
  apply Span.ext <;> simp

theorem vol_tensor [Fintype ι] [C.TensorVol] (s : ∀ i, Span (X i)) :
    (tensor s).obj.vol = ∏ i, (s i).obj.vol := by
  rw [tensor_eq_clip, vol_clip, Cut.gap_tensor_crossMany]
  simp only [obj, Cut.vol_interval]

variable [C.TensorFlat]

section
variable [Finite ι]

private theorem lower_eq (k t : ∀ i, (X i).Cut) :
    Cut.tensor t ⊓ Cut.crossMany k =
    (Hom.tensor fun i => (t i).incl).map (Cut.crossMany fun i => (t i).incl.comap (k i)) := by
  rw [← Hom.comap_crossMany, Hom.map_comap, Hom.range_tensor]
  simp only [Cut.range_incl]

theorem tensor_clip (k t : ∀ i, (X i).Cut) :
    tensor (fun i => clip (k i) (t i)) = clip (Cut.crossMany k) (Cut.tensor t) := by
  refine Span.ext ?_ rfl
  rw [tensor_lo, clip_lo, lower_eq k, Hom.map_crossMany]
  simp only [clip_lo, clip_hi, Hom.map_comap, Cut.range_incl]

theorem map_tensor (s : ∀ i, Span (X i)) (f : ∀ i, X i ⟶ₒ Y i) :
    (tensor s).map (Hom.tensor f) = tensor (fun i => (s i).map (f i)) := by
  refine Span.ext ?_ (Hom.map_tensor ..)
  rw [map_lo, tensor_lo, lower_eq, ← Hom.comp_map, Hom.tensor_comp_tensor,
    Hom.map_crossMany, tensor_lo]
  simp only [Hom.range_comp, Hom.comp_map, Hom.map_comap, Cut.range_incl,
    inf_eq_right.mpr (Span.le _), map_lo, map_hi]
end
end OAI.NumberTheory.BSD.C10.Span
