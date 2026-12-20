module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Platen
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

/-!
# Platen: the visible cuts

Their functoriality follows from that on evaluations by continuity.
For `peel`, first do this with a full right-hand cut. Also get
the version with full left-hand cut, by reversing `peel` and
using coefficient-swap. Conclude by rectangle exchange.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace Portfolio.Record.Presses
variable {s : Kit} {Ω : Samples} {I : Type 1} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  {p : Portfolio s Ω I}
  {G : Sheet} [G.Length] [G.Tensor] [G.Rectangle] [G.Ranked] [G.ProductLength]
  {Φ : s.N.Map G} [Φ.PP] [Φ.Sym]
  {r : p.Record Φ} {S : Slots Φ} (h : r.Presses S)
  {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J] [Nonempty C] [Nonempty C'] [Nonempty J]
  {y z : Φ.Link} {U V : G.Cut}
include h

open Arr Ob

public theorem mem_vis (hU : S.Vis C y U) : r.vis C y U := by
  rwa [h.vis_eq] at hU

public theorem vis_le (hU : S.Vis C y U) : U ≤ (S.host C y).full := by
  refine closure_minimal ?_ (isClosed_Iic (a := (S.host C y).full)) (h.mem_vis hU)
  rintro _ ⟨i, T, rfl⟩
  rw [Set.mem_Iic, Slots.host, ← (h.natural i).top, ← inf_eq_left,
    ← (h.natural i).inf, inf_top_eq]

public theorem vis_closed (C : Type) [Fintype C] (y) :
    IsClosed {U | S.Vis C y U} := by
  rw [h.vis_eq]
  exact isClosed_closure

public theorem vis_eval (i y) (T) : S.Vis C y ((r.eval i).atWord C y T) := by
  rw [h.vis_eq]
  exact subset_closure ⟨i, T, rfl⟩

public theorem vis_bot (C : Type) [Fintype C] [Nonempty C] (y) : S.Vis C y ⊥ := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  rw [← (h.natural i).bot C y]
  exact h.vis_eval i y _

public theorem vis_host (C : Type) [Fintype C] [Nonempty C] (y) :
    S.Vis C y (S.host C y).full := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  rw [Slots.host, ← (h.natural i).top C y]
  exact h.vis_eval i y _

public theorem vis_coeff (C : Type) [Fintype C] [Nonempty C] (y : Φ.Link) {W : s.N.Cut}
    (hW : W ≤ y.src.full) :
    S.Vis C y ((Finset.univ.ten fun _ : C => S.M).full * y.cut W) := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  rw [← (h.natural i).exterior _ y hW]
  exact h.vis_eval i y _

theorem unary {f : G.Cut → G.Cut} (cf : Continuous f) (hU : S.Vis C y U)
    (hf : ∀ i T, ∃ T', (r.eval i).atWord J z T' = f ((r.eval i).atWord C y T)) :
    S.Vis J z (f U) := by
  rw [h.vis_eq, vis]
  refine Set.MapsTo.closure ?_ cf (h.mem_vis hU)
  rintro _ ⟨i, T, rfl⟩
  exact ⟨i, hf i T⟩

theorem binary {f : G.Cut × G.Cut → G.Cut} (cf : Continuous f)
    (hU : S.Vis C y U) (hV : S.Vis C y V)
    (hf : ∀ i T T', ∃ T'', (r.eval i).atWord C y T'' =
      f ((r.eval i).atWord C y T, (r.eval i).atWord C y T')) :
    S.Vis C y (f (U, V)) := by
  let A := {X | ∃ i T, (r.eval i).atWord C y T = X}
  have huv : (U, V) ∈ closure (A ×ˢ A) := by
    rw [closure_prod_eq]
    exact ⟨h.mem_vis hU, h.mem_vis hV⟩
  rw [h.vis_eq, vis]
  refine Set.MapsTo.closure ?_ cf huv
  rintro ⟨X,Y⟩ ⟨⟨i, T, rfl⟩, ⟨j, T', rfl⟩⟩
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  rw [← h.lift hik, ← h.lift hjk]
  exact ⟨k, hf k _ _⟩

public theorem vis_sup (hU : S.Vis C y U) (hV : S.Vis C y V) : S.Vis C y (U ⊔ V) :=
  h.binary continuous_sup hU hV (fun i _ _ => ⟨_, (h.natural i).sup y _ _⟩)

public theorem vis_inf (hU : S.Vis C y U) (hV : S.Vis C y V) : S.Vis C y (U ⊓ V) :=
  h.binary continuous_inf hU hV (fun i _ _ => ⟨_, (h.natural i).inf y _ _⟩)

public theorem vis_map {f : s.N.Arr} (hf : f :ₒ y.src ⟶ z.src) (hU : S.Vis C y U) :
    S.Vis C z ((S.M.withCoeff C (y.arr z f)).map U) :=
  h.unary (continuous_map _) hU (fun i T => ⟨_, (h.natural i).image y z hf T⟩)

public theorem vis_comap {f : s.N.Arr} (hf : f :ₒ y.src ⟶ z.src) (hV : S.Vis C z V) :
    S.Vis C y ((S.M.withCoeff C (y.arr z f)).comap V) :=
  h.unary (continuous_comap _) hV (fun i T => ⟨_, (h.natural i).preimage y z hf T⟩)

public theorem vis_rename (e : C ≃ J) (hU : S.Vis C y U) :
    S.Vis J y ((S.M.rename e y.tgt).comap U) :=
  h.unary (continuous_comap _) hU (fun i T => ⟨_, (h.natural i).rename e y T⟩)

public theorem vis_amp (z : Φ.Link) (hU : S.Vis C y U) :
    S.Vis C (y * z) (U * z.tgt.full) :=
  h.unary (f := (· * z.tgt.full)) (continuous_id.mul continuous_const) hU (fun i T => ⟨_, (h.natural i).amp y z T⟩)

theorem vis_left (e : C ⊕ C' ≃ J) (z : Φ.Link) (hU : S.Vis C y U) :
    S.Vis J (y * z) ((S.M.peel e y.tgt z.tgt).comap (U * (S.M.letter C' z.tgt).full)) :=
  h.unary (f := fun X => (S.M.peel e y.tgt z.tgt).comap (X * (S.M.letter C' z.tgt).full))
    ((continuous_comap _).comp (continuous_id.mul continuous_const)) hU
    (fun i T => ⟨_, (h.natural i).peel e y z T⟩)

theorem vis_right (e : C ⊕ C' ≃ J) (y : Φ.Link) (hV : S.Vis C' z V) :
    S.Vis J (y * z) ((S.M.peel e y.tgt z.tgt).comap ((S.M.letter C y.tgt).full * V)) := by
  have hv : V ≤ (S.M.letter C' z.tgt).full := h.vis_le hV
  rwₒ [← comap_swap_mul le_rfl hv, ← comap_comp, swap_peel, comap_comp,
    ← Map.Link.arr_swap]
  exact h.vis_comap (by wt) (h.vis_left _ y hV)

public theorem vis_peel [G.Ab] [G.Biexact] (e : C ⊕ C' ≃ J)
    (hU : S.Vis C y U) (hV : S.Vis C' z V) :
    S.Vis J (y * z) ((S.M.peel e y.tgt z.tgt).comap (U * V)) := by
  rw [← Cut.exchange (h.vis_le hU) (h.vis_le hV), comap_inf]
  exact h.vis_inf (h.vis_left e z hU) (h.vis_right e y hV)
